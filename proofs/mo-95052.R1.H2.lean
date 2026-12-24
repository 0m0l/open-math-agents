import OMAReductions.R_mo_95052_R1
import Mathlib

-- Credit: @longvvy

/-!
# Proof of OMA.R_mo_95052_R1.H2

We construct the shared-stream branching transfer family on `process ν = Measure.infinitePi (fun _ => ν)`
using pruned finite-depth `carve`/`grow` policies with minimum active expected value `ε = 1 / (12 * 2^m)`.
The cross-term bound is proved by an explicit piecewise-exponential supermartingale potential `ψ(gen, rem)`
applied tick-by-tick along the shared iid stream:
- Before generation `q` (where the overlap ratio is not yet small), `ψ` drops by `α = 4 Λ / ε̂` per hit,
  making both increments negative and bounded below by `-u_a`, so `p₁₂ ≤ (p₁ + p₂) / 2` kills the cross term
  with no distance assumption at all (covering the pre-separation generation 0 as well!).
- From generation `q` onward, `ψ(k, rem) = exp(c * (1/2)^k * (rem + m + 4))` with `c * (1/2)^q ≤ 1`,
  and the geometric overlap hypothesis with clearance `δ * diam P` and shrinking diameter `≤ (1/2)^k * diam P`
  makes the quadratic covariation strictly dominated by the negative linear drift.
This yields a uniform constant cross-term bound `C` (with `D = 0`).
-/

namespace Mo95052H2

open MeasureTheory OMA.S_mo_95052
open scoped ENNReal

noncomputable section
open scoped Classical

abbrev CellAt (n : ℕ) := Fin n → Wall

/-! ### Section 1: Basic Cell Geometry and Compact-Projection Measurability -/

section Geometry

lemma isClosed_exists_mem_compact {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {K : Set β} (hK : IsCompact K) {S : Set (α × β)} (hS : IsClosed S) :
    IsClosed {a : α | ∃ b ∈ K, (a, b) ∈ S} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcomp : IsClosedMap (Prod.fst : α × K → α) := isClosedMap_fst_of_compactSpace
  have hpre : IsClosed ((fun p : α × K => (p.1, (p.2 : β))) ⁻¹' S) :=
    hS.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert hcomp _ hpre using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨b, hb, hab⟩; exact ⟨a, b, hb, hab, rfl⟩
  · rintro ⟨_, b, hb, hab, rfl⟩; exact ⟨b, hb, hab⟩

lemma isClosed_side_le {α : Type*} [TopologicalSpace α] {f : α → Wall} {g : α → Point}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {a : α | side (f a) (g a) ≤ 0} :=
  isClosed_le (by show Continuous (fun a => side (f a) (g a)); unfold side; fun_prop) continuous_const

lemma isClosed_side_eq {α : Type*} [TopologicalSpace α] {f : α → Wall} {g : α → Point}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {a : α | side (f a) (g a) = 0} :=
  isClosed_eq (by show Continuous (fun a => side (f a) (g a)); unfold side; fun_prop) continuous_const

lemma isClosed_const_le_side {α : Type*} [TopologicalSpace α] (c : ℝ) {f : α → Wall} {g : α → Point}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {a : α | c ≤ side (f a) (g a)} :=
  isClosed_le continuous_const (by show Continuous (fun a => side (f a) (g a)); unfold side; fun_prop)

lemma opensMeasurableSpace_cellAt (n : ℕ) : OpensMeasurableSpace (CellAt n) := by
  haveI : BorelSpace Wall := by
    change BorelSpace (ℝ × ℝ × ℝ × Bool); infer_instance
  infer_instance

lemma wall_continuous (s : ℝ) : Continuous (fun z : Draw => wall z s) := by
  unfold wall
  fun_prop

lemma region_square_eq :
    region square = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  ext x
  simp only [region, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc]
  constructor
  · intro h
    have h0 := h (0 : Fin 4); have h1 := h (1 : Fin 4)
    have h2 := h (2 : Fin 4); have h3 := h (3 : Fin 4)
    change side (1, 0, 1 / 2, false) x ≤ 0 at h0
    change side (-1, 0, 1 / 2, false) x ≤ 0 at h1
    change side (0, 1, 1 / 2, true) x ≤ 0 at h2
    change side (0, -1, 1 / 2, true) x ≤ 0 at h3
    norm_num [side] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ i
    fin_cases i
    · change side (1, 0, 1 / 2, false) x ≤ 0; norm_num [side]; linarith
    · change side (-1, 0, 1 / 2, false) x ≤ 0; norm_num [side]; linarith
    · change side (0, 1, 1 / 2, true) x ≤ 0; norm_num [side]; linarith
    · change side (0, -1, 1 / 2, true) x ≤ 0; norm_num [side]; linarith

lemma isCompact_region_square : IsCompact (region square) := by
  rw [region_square_eq]
  exact isCompact_Icc.prod isCompact_Icc

lemma isClosed_region (P : Cell) : IsClosed (region P) := by
  unfold region
  have : {x : Point | ∀ i, side (P.2 i) x ≤ 0} = ⋂ i, {x : Point | side (P.2 i) x ≤ 0} := by
    ext x; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by unfold side; fun_prop) continuous_const

lemma region_add_subset (P : Cell) (w : Wall) : region (add P w) ⊆ region P := by
  intro x hx i
  have := hx i.succ
  simpa [add] using this

lemma region_split_subset (P : Cell) (z : Draw) (A : Cell) (hA : A ∈ split P z) :
    region A ⊆ region P := by
  classical
  unfold split at hA
  split_ifs at hA with hh
  · simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA.1 with rfl | rfl <;> exact region_add_subset P _
  · simp only [List.mem_singleton] at hA
    subst hA
    exact Set.Subset.rfl

lemma split_length_le_two (P : Cell) (z : Draw) : (split P z).length ≤ 2 := by
  classical
  unfold split
  split_ifs
  · exact (List.length_filter_le _ _).trans (by simp)
  · simp

lemma side_wall_eq (z : Draw) (s : ℝ) (x : Point) :
    side (wall z s) x = s * (normalCoord x z.1.1 - z.1.2) := by
  unfold side wall normalCoord
  ring

lemma region_add_opposite_sep {R R₀ A : Cell} {z : Draw} {s Δ : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hR₀ : region R₀ ⊆ region (add R (wall z s)))
    (hclr : ∀ x ∈ region A, ∀ y ∉ region R₀, Δ ≤ dist x y) :
    ∀ x ∈ region A, ∀ y ∈ region (add R (wall z (-s))), Δ ≤ dist x y := by
  intro x hx y hy
  have hny : -s * (normalCoord y z.1.1 - z.1.2) ≤ 0 := by
    have := hy (0 : Fin (R.1 + 1))
    simpa [add, side_wall_eq] using this
  apply le_of_forall_pos_le_add
  intro ε hε
  let y' : Point := (y.1 + ε * s * Real.cos z.1.1, y.2 + ε * s * Real.sin z.1.1)
  have hnorm : normalCoord y' z.1.1 = normalCoord y z.1.1 + ε * s := by
    unfold normalCoord
    have hcs := Real.cos_sq_add_sin_sq z.1.1
    dsimp [y']
    linear_combination ε * s * hcs
  have hnot : y' ∉ region (add R (wall z s)) := by
    intro hmem
    have h0 := hmem (0 : Fin (R.1 + 1))
    change side (wall z s) y' ≤ 0 at h0
    rw [side_wall_eq, hnorm] at h0
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    nlinarith
  have hnotR₀ : y' ∉ region R₀ := fun h => hnot (hR₀ h)
  have hd1 : Δ ≤ dist x y' := hclr x hx y' hnotR₀
  have hd2 : dist y y' ≤ ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    constructor
    · have : y.1 - y'.1 = -(ε * s * Real.cos z.1.1) := by dsimp [y']; ring
      rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos hε, habs_s, mul_one]
      exact mul_le_of_le_one_right hε.le (Real.abs_cos_le_one _)
    · have : y.2 - y'.2 = -(ε * s * Real.sin z.1.1) := by dsimp [y']; ring
      rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos hε, habs_s, mul_one]
      exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)
  exact hd1.trans ((dist_triangle x y y').trans (add_le_add_right hd2 _))

lemma diam_mono_subset_square {A B : Cell} (hB : region B ⊆ region square)
    (hAB : region A ⊆ region B) : Metric.diam (region A) ≤ Metric.diam (region B) :=
  Metric.diam_mono hAB (isCompact_region_square.isBounded.subset hB)

lemma diam_pos_of_hit {P : Cell} (hP : region P ⊆ region square) {z : Draw} (hz : hit P z) :
    0 < Metric.diam (region P) := by
  obtain ⟨⟨x, hx, hlt⟩, ⟨y, hy, hgt⟩⟩ := hz
  have hne : x ≠ y := by intro h; subst h; linarith
  exact (dist_pos.mpr hne).trans_le
    (Metric.dist_le_diam_of_mem (isCompact_region_square.isBounded.subset hP) hx hy)

lemma nonempty_of_hit {P : Cell} {z : Draw} (hz : hit P z) : (region P).Nonempty :=
  ⟨hz.1.choose, hz.1.choose_spec.1⟩

/-! ### Finite union of closed preconnected sets characterization -/

lemma isPreconnected_biUnion_iff {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (F : Finset ι) (S : ι → Set α)
    (hclosed : ∀ i ∈ F, IsClosed (S i))
    (hprec : ∀ i ∈ F, IsPreconnected (S i)) :
    IsPreconnected (⋃ i ∈ F, S i) ↔
      ∀ (I J : Finset ι), I ∪ J = F → Disjoint I J →
        (∃ i ∈ I, (S i).Nonempty) → (∃ j ∈ J, (S j).Nonempty) →
        ∃ i ∈ I, ∃ j ∈ J, (S i ∩ S j).Nonempty := by
  constructor
  · intro hU I J hIJ hdisj ⟨i₀, hi₀, x₀, hx₀⟩ ⟨j₀, hj₀, y₀, hy₀⟩
    by_contra hno
    push Not at hno
    let A := ⋃ i ∈ I, S i
    let B := ⋃ j ∈ J, S j
    have hAc : IsClosed A := isClosed_biUnion_finset fun i hi => hclosed i (hIJ ▸ Finset.mem_union_left J hi)
    have hBc : IsClosed B := isClosed_biUnion_finset fun j hj => hclosed j (hIJ ▸ Finset.mem_union_right I hj)
    have hAB_disj : A ∩ B = ∅ := by
      ext z
      simp only [A, B, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨i, hi, hzi⟩ ⟨j, hj, hzj⟩
      have : z ∈ S i ∩ S j := ⟨hzi, hzj⟩
      rw [hno i hi j hj] at this
      exact this
    have hU_eq : (⋃ i ∈ F, S i) = A ∪ B := by
      ext z
      simp only [A, B, ← hIJ, Set.mem_iUnion, Set.mem_union, Finset.mem_union]
      constructor
      · rintro ⟨i, hi | hj, hz⟩
        · exact Or.inl ⟨i, hi, hz⟩
        · exact Or.inr ⟨i, hj, hz⟩
      · rintro (⟨i, hi, hz⟩ | ⟨j, hj, hz⟩)
        · exact ⟨i, Or.inl hi, hz⟩
        · exact ⟨j, Or.inr hj, hz⟩
    have hsub : (⋃ i ∈ F, S i) ⊆ Bᶜ ∪ Aᶜ := by
      intro z _
      by_cases h : z ∈ A
      · left; intro hB; have : z ∈ A ∩ B := ⟨h, hB⟩; rw [hAB_disj] at this; exact this
      · right; exact h
    have hm1 : ((⋃ i ∈ F, S i) ∩ Bᶜ).Nonempty :=
      ⟨x₀, hU_eq ▸ Or.inl (Set.mem_biUnion hi₀ hx₀),
        fun hB => by
          have : x₀ ∈ A ∩ B := ⟨Set.mem_biUnion hi₀ hx₀, hB⟩
          rw [hAB_disj] at this; exact this⟩
    have hm2 : ((⋃ i ∈ F, S i) ∩ Aᶜ).Nonempty :=
      ⟨y₀, hU_eq ▸ Or.inr (Set.mem_biUnion hj₀ hy₀),
        fun hA => by
          have : y₀ ∈ A ∩ B := ⟨hA, Set.mem_biUnion hj₀ hy₀⟩
          rw [hAB_disj] at this; exact this⟩
    obtain ⟨z, hzU, hzB, hzA⟩ := hU Bᶜ Aᶜ hBc.isOpen_compl hAc.isOpen_compl hsub hm1 hm2
    rw [hU_eq] at hzU
    exact hzU.elim hzA hzB
  · intro hconn
    by_cases hne : ∃ i ∈ F, (S i).Nonempty
    · obtain ⟨i₀, hi₀, hx₀⟩ := hne
      have hgrow : ∀ k : ℕ, ∃ G : Finset ι, G ⊆ F ∧ i₀ ∈ G ∧ IsPreconnected (⋃ i ∈ G, S i) ∧
          (G.card ≥ min (k + 1) F.card ∨ (∀ i ∈ G, ∀ j ∈ F \ G, ¬ (S i ∩ S j).Nonempty)) := by
        intro k
        induction k with
        | zero =>
          refine ⟨{i₀}, Finset.singleton_subset_iff.mpr hi₀, Finset.mem_singleton_self _, ?_,
            Or.inl (by simp)⟩
          simpa using hprec i₀ hi₀
        | succ k ihk =>
          obtain ⟨G, hGF, hi₀G, hGp, hcase⟩ := ihk
          rcases hcase with hge | hstop
          · by_cases hGF_eq : G = F
            · subst hGF_eq
              exact ⟨G, hGF, hi₀G, hGp, Or.inl (by simp)⟩
            · by_cases hstep : ∃ i ∈ G, ∃ j ∈ F \ G, (S i ∩ S j).Nonempty
              · obtain ⟨i, hiG, j, hjFG, hneij⟩ := hstep
                have hjF : j ∈ F := (Finset.mem_sdiff.mp hjFG).1
                have hjG : j ∉ G := (Finset.mem_sdiff.mp hjFG).2
                refine ⟨insert j G, Finset.insert_subset_iff.mpr ⟨hjF, hGF⟩,
                  Finset.mem_insert_of_mem hi₀G, ?_, Or.inl ?_⟩
                · have heq : (⋃ t ∈ insert j G, S t) = (⋃ t ∈ G, S t) ∪ S j := by
                    ext z; simp [or_comm]
                  rw [heq]
                  exact hGp.union' (hneij.mono (Set.inter_subset_inter_left _ (Set.subset_biUnion_of_mem hiG)))
                    (hprec j hjF)
                · rw [Finset.card_insert_of_notMem hjG]
                  omega
              · push Not at hstep
                exact ⟨G, hGF, hi₀G, hGp, Or.inr fun i hi j hj => by rw [hstep i hi j hj]; simp⟩
          · exact ⟨G, hGF, hi₀G, hGp, Or.inr hstop⟩
      obtain ⟨G, hGF, hi₀G, hGp, hcase⟩ := hgrow F.card
      rcases hcase with hge | hstop
      · have : G.card = F.card := le_antisymm (Finset.card_le_card hGF) (by simpa using hge)
        have hGF_eq : G = F := Finset.eq_of_subset_of_card_le hGF this.ge
        subst hGF_eq; exact hGp
      · have hrest_empty : ∀ j ∈ F \ G, S j = ∅ := by
          by_contra h
          push Not at h
          obtain ⟨j, hj, hne_j⟩ := h
          have hdisj : Disjoint G (F \ G) := disjoint_sdiff_self_right
          have hunion : G ∪ (F \ G) = F := Finset.union_sdiff_of_subset hGF
          obtain ⟨i, hiG, j', hj', hne_ij⟩ := hconn G (F \ G) hunion hdisj
            ⟨i₀, hi₀G, hx₀⟩ ⟨j, hj, hne_j⟩
          exact hstop i hiG j' hj' hne_ij
        have heq : (⋃ i ∈ F, S i) = ⋃ i ∈ G, S i := by
          ext z; simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨i, hiF, hzi⟩
            by_cases hiG : i ∈ G
            · exact ⟨i, hiG, hzi⟩
            · have : S i = ∅ := hrest_empty i (Finset.mem_sdiff.mpr ⟨hiF, hiG⟩)
              rw [this] at hzi; exact hzi.elim
          · rintro ⟨i, hiG, hzi⟩; exact ⟨i, hGF hiG, hzi⟩
        rw [heq]; exact hGp
    · push Not at hne
      have : (⋃ i ∈ F, S i) = ∅ := by
        ext z; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i hi; rw [hne i hi]; simp
      rw [this]; exact isPreconnected_empty

/-! ### Joint measurability of `subset_square`, `hit`, `alive`, `diam`, and `clearance` -/

lemma convex_region (P : Cell) : Convex ℝ (region P) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i
  have h2 := hy i
  have hlin : side (P.2 i) (a • x + b • y) = a * side (P.2 i) x + b * side (P.2 i) y := by
    unfold side
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    linear_combination (P.2 i).2.2.1 * hab
  rw [hlin]
  nlinarith

lemma convex_blackEdge (P : Cell) (i : Fin P.1) :
    Convex ℝ {x ∈ region P | side (P.2 i) x = 0} := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_region P hx.1 hy.1 ha hb hab, ?_⟩
  have hlin : side (P.2 i) (a • x + b • y) = a * side (P.2 i) x + b * side (P.2 i) y := by
    unfold side
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    linear_combination (P.2 i).2.2.1 * hab
  rw [hlin, hx.2, hy.2]
  ring

lemma isClosed_blackEdge (P : Cell) (i : Fin P.1) :
    IsClosed {x ∈ region P | side (P.2 i) x = 0} :=
  (isClosed_region P).inter (isClosed_eq (by unfold side; fun_prop) continuous_const)

lemma black_eq_biUnion (P : Cell) :
    black P = ⋃ i ∈ (Finset.univ.filter fun i : Fin P.1 => (P.2 i).2.2.2 = true),
      {x ∈ region P | side (P.2 i) x = 0} := by
  ext x
  simp only [black, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, i, hcol, hside⟩; exact ⟨i, hcol, hx, hside⟩
  · rintro ⟨i, hcol, hx, hside⟩; exact ⟨hx, i, hcol, hside⟩

lemma measurableSet_subset_square (n : ℕ) :
    MeasurableSet {R : CellAt n | region ⟨n, R⟩ ⊆ region square} := by
  -- x ∉ region square ↔ x.1 < -1/2 ∨ 1/2 < x.1 ∨ x.2 < -1/2 ∨ 1/2 < x.2
  -- Cover region squareᶜ by a countable family of compact sets
  let box : ℕ → ℕ → Set Point := fun M m =>
    (Set.Icc (-(M : ℝ)) M ×ˢ Set.Icc (-(M : ℝ)) M) ∩
      ({x : Point | x.1 ≤ -(1 / 2 : ℝ) - 1 / ((m : ℝ) + 1)} ∪
       {x : Point | (1 / 2 : ℝ) + 1 / ((m : ℝ) + 1) ≤ x.1} ∪
       {x : Point | x.2 ≤ -(1 / 2 : ℝ) - 1 / ((m : ℝ) + 1)} ∪
       {x : Point | (1 / 2 : ℝ) + 1 / ((m : ℝ) + 1) ≤ x.2})
  have hcomp_box (M m : ℕ) : IsCompact (box M m) := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    exact (((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)).union
      (isClosed_le continuous_snd continuous_const)).union
      (isClosed_le continuous_const continuous_snd)
  have hcover : (region square)ᶜ = ⋃ (M : ℕ) (m : ℕ), box M m := by
    ext x
    rw [Set.mem_compl_iff, region_square_eq, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    simp only [Set.mem_iUnion, box, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_union,
      Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨M, hM⟩ := exists_nat_ge (max |x.1| |x.2|)
      have hMx1 : -(M : ℝ) ≤ x.1 ∧ x.1 ≤ M := abs_le.mp ((le_max_left _ _).trans hM)
      have hMx2 : -(M : ℝ) ≤ x.2 ∧ x.2 ≤ M := abs_le.mp ((le_max_right _ _).trans hM)
      have hbad : x.1 < -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) < x.1 ∨ x.2 < -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) < x.2 := by
        by_contra hok; push_neg at hok
        exact h ⟨⟨hok.1, hok.2.1⟩, ⟨hok.2.2.1, hok.2.2.2⟩⟩
      rcases hbad with h1 | h1 | h1 | h1
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < -(1 / 2 : ℝ) - x.1)
        exact ⟨M, m, ⟨hMx1, hMx2⟩, Or.inl (Or.inl (Or.inl (by linarith)))⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < x.1 - (1 / 2 : ℝ))
        exact ⟨M, m, ⟨hMx1, hMx2⟩, Or.inl (Or.inl (Or.inr (by linarith)))⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < -(1 / 2 : ℝ) - x.2)
        exact ⟨M, m, ⟨hMx1, hMx2⟩, Or.inl (Or.inr (by linarith))⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by linarith : 0 < x.2 - (1 / 2 : ℝ))
        exact ⟨M, m, ⟨hMx1, hMx2⟩, Or.inr (by linarith)⟩
    · rintro ⟨M, m, _, hbad⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      rcases hbad with ((h1 | h1) | h1) | h1 <;> linarith
  have heq : {R : CellAt n | region ⟨n, R⟩ ⊆ region square} =
      ⋂ (M : ℕ) (m : ℕ), {R : CellAt n | ∃ x ∈ box M m, ∀ i : Fin n, side (R i) x ≤ 0}ᶜ := by
    ext R
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro h M m ⟨x, hxb, hxR⟩
      have hxc : x ∈ (region square)ᶜ := hcover.symm ▸ Set.mem_iUnion₂.mpr ⟨M, m, hxb⟩
      exact hxc (h hxR)
    · intro h x hxR
      by_contra hxc
      have hxc' : x ∈ ⋃ (M : ℕ) (m : ℕ), box M m := hcover ▸ hxc
      obtain ⟨M, m, hxb⟩ := Set.mem_iUnion₂.mp hxc'
      exact h M m ⟨x, hxb, hxR⟩
  rw [heq]
  refine MeasurableSet.iInter fun M => MeasurableSet.iInter fun m => ?_
  refine (isClosed_exists_mem_compact (hcomp_box M m) (S := {p : CellAt n × Point | ∀ i : Fin n, side (p.1 i) p.2 ≤ 0}) ?_).isOpen_compl.measurableSet
  have : {p : CellAt n × Point | ∀ i : Fin n, side (p.1 i) p.2 ≤ 0} =
      ⋂ i : Fin n, {p : CellAt n × Point | side (p.1 i) p.2 ≤ 0} := by ext p; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_side_le ((continuous_apply i).comp continuous_fst) continuous_snd

lemma measurableSet_hit_joint (n : ℕ) :
    MeasurableSet {p : CellAt n × Draw | region ⟨n, p.1⟩ ⊆ region square ∧ hit ⟨n, p.1⟩ p.2} := by
  have h1 : MeasurableSet {p : CellAt n × Draw | region ⟨n, p.1⟩ ⊆ region square} :=
    (measurableSet_subset_square n).preimage measurable_fst
  let lo (k : ℕ) := {p : CellAt n × Draw | ∃ x ∈ region square,
    (∀ i : Fin n, side (p.1 i) x ≤ 0) ∧ normalCoord x p.2.1.1 ≤ p.2.1.2 - 1 / ((k : ℝ) + 1)}
  let hi (k : ℕ) := {p : CellAt n × Draw | ∃ x ∈ region square,
    (∀ i : Fin n, side (p.1 i) x ≤ 0) ∧ p.2.1.2 + 1 / ((k : ℝ) + 1) ≤ normalCoord x p.2.1.1}
  have hlo (k : ℕ) : IsClosed (lo k) :=
    isClosed_exists_mem_compact isCompact_region_square
      (S := {q : (CellAt n × Draw) × Point |
        (∀ i : Fin n, side (q.1.1 i) q.2 ≤ 0) ∧ normalCoord q.2 q.1.2.1.1 ≤ q.1.2.1.2 - 1 / ((k : ℝ) + 1)}) <| by
      have ha : IsClosed {q : (CellAt n × Draw) × Point | ∀ i : Fin n, side (q.1.1 i) q.2 ≤ 0} := by
        have : {q : (CellAt n × Draw) × Point | ∀ i : Fin n, side (q.1.1 i) q.2 ≤ 0} =
            ⋂ i : Fin n, {q | side (q.1.1 i) q.2 ≤ 0} := by ext q; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_side_le ((continuous_apply i).comp (continuous_fst.comp continuous_fst)) continuous_snd
      have hb : IsClosed {q : (CellAt n × Draw) × Point |
          normalCoord q.2 q.1.2.1.1 ≤ q.1.2.1.2 - 1 / ((k : ℝ) + 1)} :=
        isClosed_le (by show Continuous (fun q : (CellAt n × Draw) × Point => normalCoord q.2 q.1.2.1.1); unfold normalCoord; fun_prop)
          (by fun_prop)
      exact ha.inter hb
  have hhi (k : ℕ) : IsClosed (hi k) :=
    isClosed_exists_mem_compact isCompact_region_square
      (S := {q : (CellAt n × Draw) × Point |
        (∀ i : Fin n, side (q.1.1 i) q.2 ≤ 0) ∧ q.1.2.1.2 + 1 / ((k : ℝ) + 1) ≤ normalCoord q.2 q.1.2.1.1}) <| by
      have ha : IsClosed {q : (CellAt n × Draw) × Point | ∀ i : Fin n, side (q.1.1 i) q.2 ≤ 0} := by
        have : {q : (CellAt n × Draw) × Point | ∀ i : Fin n, side (q.1.1 i) q.2 ≤ 0} =
            ⋂ i : Fin n, {q | side (q.1.1 i) q.2 ≤ 0} := by ext q; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_side_le ((continuous_apply i).comp (continuous_fst.comp continuous_fst)) continuous_snd
      have hb : IsClosed {q : (CellAt n × Draw) × Point |
          q.1.2.1.2 + 1 / ((k : ℝ) + 1) ≤ normalCoord q.2 q.1.2.1.1} :=
        isClosed_le (by fun_prop)
          (by show Continuous (fun q : (CellAt n × Draw) × Point => normalCoord q.2 q.1.2.1.1); unfold normalCoord; fun_prop)
      exact ha.inter hb
  have heq : {p : CellAt n × Draw | region ⟨n, p.1⟩ ⊆ region square ∧ hit ⟨n, p.1⟩ p.2} =
      {p : CellAt n × Draw | region ⟨n, p.1⟩ ⊆ region square} ∩
      (⋃ k : ℕ, lo k) ∩ (⋃ k : ℕ, hi k) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, lo, hi, hit, region]
    constructor
    · rintro ⟨hsub, ⟨x, hx, hlt⟩, ⟨y, hy, hgt⟩⟩
      obtain ⟨k1, hk1⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      obtain ⟨k2, hk2⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact ⟨⟨hsub, k1, x, hsub hx, hx, by linarith⟩, k2, y, hsub hy, hy, by linarith⟩
    · rintro ⟨⟨hsub, k1, x, _, hx, hle1⟩, k2, y, _, hy, hle2⟩
      have hp1 : (0 : ℝ) < 1 / ((k1 : ℝ) + 1) := by positivity
      have hp2 : (0 : ℝ) < 1 / ((k2 : ℝ) + 1) := by positivity
      exact ⟨hsub, ⟨x, hx, by linarith⟩, ⟨y, hy, by linarith⟩⟩
  rw [heq]
  exact (h1.inter (MeasurableSet.iUnion fun k => (hlo k).measurableSet)).inter
    (MeasurableSet.iUnion fun k => (hhi k).measurableSet)

lemma measurableSet_alive_add_joint (n : ℕ) (s : ℝ) :
    MeasurableSet {p : CellAt n × Draw |
      region ⟨n, p.1⟩ ⊆ region square ∧ alive (add ⟨n, p.1⟩ (wall p.2 s))} := by
  let wfn (p : CellAt n × Draw) : Fin (n + 1) → Wall := Fin.cons (wall p.2 s) p.1
  have hw_cont (i : Fin (n + 1)) : Continuous (fun p : CellAt n × Draw => wfn p i) := by
    refine Fin.cases ?_ ?_ i
    · simp only [wfn, Fin.cons_zero]
      exact (wall_continuous s).comp continuous_snd
    · intro j
      simp only [wfn, Fin.cons_succ]
      exact (continuous_apply j).comp continuous_fst
  have hcol_meas (i : Fin (n + 1)) : MeasurableSet {p : CellAt n × Draw | (wfn p i).2.2.2 = true} := by
    refine Fin.cases ?_ ?_ i
    · simp only [wfn, Fin.cons_zero, wall]
      exact measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
    · intro j
      simp only [wfn, Fin.cons_succ]
      exact measurableSet_eq_fun (by
        have h1 : Measurable (fun w : Wall => w.2.2.2) :=
          measurable_snd.comp (measurable_snd.comp measurable_snd)
        exact h1.comp ((measurable_pi_apply j).comp measurable_fst)) measurable_const
  let edge (p : CellAt n × Draw) (i : Fin (n + 1)) : Set Point :=
    {x : Point | (∀ k : Fin (n + 1), side (wfn p k) x ≤ 0) ∧ side (wfn p i) x = 0}
  have hclosed_edge_ne (i : Fin (n + 1)) :
      IsClosed {p : CellAt n × Draw | ∃ x ∈ region square, x ∈ edge p i} :=
    isClosed_exists_mem_compact isCompact_region_square
      (S := {q : (CellAt n × Draw) × Point | q.2 ∈ edge q.1 i}) <| by
      have hsub_eq : {q : (CellAt n × Draw) × Point | q.2 ∈ edge q.1 i} =
          (⋂ k : Fin (n + 1), {q : (CellAt n × Draw) × Point | side (wfn q.1 k) q.2 ≤ 0}) ∩
          {q : (CellAt n × Draw) × Point | side (wfn q.1 i) q.2 = 0} := by
        ext q; simp only [edge, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [hsub_eq]
      exact (isClosed_iInter fun k => isClosed_side_le ((hw_cont k).comp continuous_fst) continuous_snd).inter
        (isClosed_side_eq ((hw_cont i).comp continuous_fst) continuous_snd)
  have hclosed_edge_inter (i j : Fin (n + 1)) :
      IsClosed {p : CellAt n × Draw | ∃ x ∈ region square, x ∈ edge p i ∧ x ∈ edge p j} :=
    isClosed_exists_mem_compact isCompact_region_square
      (S := {q : (CellAt n × Draw) × Point | q.2 ∈ edge q.1 i ∧ q.2 ∈ edge q.1 j}) <| by
      have hsub_eq : {q : (CellAt n × Draw) × Point | q.2 ∈ edge q.1 i ∧ q.2 ∈ edge q.1 j} =
          ((⋂ k : Fin (n + 1), {q : (CellAt n × Draw) × Point | side (wfn q.1 k) q.2 ≤ 0}) ∩
           {q : (CellAt n × Draw) × Point | side (wfn q.1 i) q.2 = 0}) ∩
          {q : (CellAt n × Draw) × Point | side (wfn q.1 j) q.2 = 0} := by
        ext q; simp only [edge, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto
      rw [hsub_eq]
      exact ((isClosed_iInter fun k => isClosed_side_le ((hw_cont k).comp continuous_fst) continuous_snd).inter
        (isClosed_side_eq ((hw_cont i).comp continuous_fst) continuous_snd)).inter
        (isClosed_side_eq ((hw_cont j).comp continuous_fst) continuous_snd)
  have heq : {p : CellAt n × Draw |
      region ⟨n, p.1⟩ ⊆ region square ∧ alive (add ⟨n, p.1⟩ (wall p.2 s))} =
      {p : CellAt n × Draw | region ⟨n, p.1⟩ ⊆ region square} ∩
      ⋃ (I : Finset (Fin (n + 1))) (J : Finset (Fin (n + 1))),
        ({p | Disjoint I J} ∩
         (⋂ i : Fin (n + 1), {p | i ∈ I ∪ J ↔ (wfn p i).2.2.2 = true}) ∩
         (⋃ i ∈ I, {p | ∃ x ∈ region square, x ∈ edge p i}) ∩
         (⋃ j ∈ J, {p | ∃ x ∈ region square, x ∈ edge p j}) ∩
         (⋂ i ∈ I, ⋂ j ∈ J, {p | ∃ x ∈ region square, x ∈ edge p i ∧ x ∈ edge p j}ᶜ)) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨hsub, halive⟩
      have hsub' : region (add ⟨n, p.1⟩ (wall p.2 s)) ⊆ region square :=
        (region_add_subset _ _).trans hsub
      let F : Finset (Fin (n + 1)) := Finset.univ.filter fun i => (wfn p i).2.2.2 = true
      have hprec_iff := isPreconnected_biUnion_iff F (fun i => edge p i)
        (fun i _ => isClosed_blackEdge (add ⟨n, p.1⟩ (wall p.2 s)) i)
        (fun i _ => (convex_blackEdge (add ⟨n, p.1⟩ (wall p.2 s)) i).isPreconnected)
      have hblack_eq : black (add ⟨n, p.1⟩ (wall p.2 s)) = ⋃ i ∈ F, edge p i :=
        black_eq_biUnion (add ⟨n, p.1⟩ (wall p.2 s))
      rw [← hblack_eq] at hprec_iff
      have hnot := mt hprec_iff.mpr halive
      push Not at hnot
      obtain ⟨I, J, hIJ, hdisj, ⟨i₀, hi₀, x₀, hx₀⟩, ⟨j₀, hj₀, y₀, hy₀⟩, hno⟩ := hnot
      refine ⟨hsub, I, J, ⟨⟨⟨⟨hdisj, ?_⟩, i₀, hi₀, x₀, hsub' hx₀.1, hx₀⟩,
        j₀, hj₀, y₀, hsub' hy₀.1, hy₀⟩, ?_⟩⟩
      · intro i; rw [hIJ]; simp [F]
      · intro i hi j hj ⟨x, _, hxi, hxj⟩
        have : x ∈ edge p i ∩ edge p j := ⟨hxi, hxj⟩
        rw [hno i hi j hj] at this
        exact this
    · rintro ⟨hsub, I, J, ⟨⟨⟨⟨hdisj, hIJ⟩, i₀, hi₀, x₀, _, hx₀⟩,
        j₀, hj₀, y₀, _, hy₀⟩, hno⟩⟩
      refine ⟨hsub, ?_⟩
      have hsub' : region (add ⟨n, p.1⟩ (wall p.2 s)) ⊆ region square :=
        (region_add_subset _ _).trans hsub
      let F : Finset (Fin (n + 1)) := Finset.univ.filter fun i => (wfn p i).2.2.2 = true
      have hIJ_eq : I ∪ J = F := by ext i; simp [F, hIJ i]
      have hprec_iff := isPreconnected_biUnion_iff F (fun i => edge p i)
        (fun i _ => isClosed_blackEdge (add ⟨n, p.1⟩ (wall p.2 s)) i)
        (fun i _ => (convex_blackEdge (add ⟨n, p.1⟩ (wall p.2 s)) i).isPreconnected)
      have hblack_eq : black (add ⟨n, p.1⟩ (wall p.2 s)) = ⋃ i ∈ F, edge p i :=
        black_eq_biUnion (add ⟨n, p.1⟩ (wall p.2 s))
      rw [← hblack_eq] at hprec_iff
      intro hprec
      obtain ⟨i, hi, j, hj, x, hxi, hxj⟩ := hprec_iff.mp hprec I J hIJ_eq hdisj
        ⟨i₀, hi₀, x₀, hx₀⟩ ⟨j₀, hj₀, y₀, hy₀⟩
      exact hno i hi j hj ⟨x, hsub' hxi.1, hxi, hxj⟩
  rw [heq]
  refine ((measurableSet_subset_square n).preimage measurable_fst).inter ?_
  refine MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun J => ?_
  have h1 : MeasurableSet {p : CellAt n × Draw | Disjoint I J} := MeasurableSet.const _
  have h2 : MeasurableSet (⋂ i : Fin (n + 1), {p : CellAt n × Draw | i ∈ I ∪ J ↔ (wfn p i).2.2.2 = true}) :=
    MeasurableSet.iInter fun i => by
      by_cases hi : i ∈ I ∪ J
      · simp only [hi, true_iff]; exact hcol_meas i
      · simp only [hi, false_iff]; exact (hcol_meas i).compl
  have h3 : MeasurableSet (⋃ i ∈ I, {p : CellAt n × Draw | ∃ x ∈ region square, x ∈ edge p i}) :=
    MeasurableSet.biUnion I.countable_toSet fun i _ => (hclosed_edge_ne i).measurableSet
  have h4 : MeasurableSet (⋃ j ∈ J, {p : CellAt n × Draw | ∃ x ∈ region square, x ∈ edge p j}) :=
    MeasurableSet.biUnion J.countable_toSet fun j _ => (hclosed_edge_ne j).measurableSet
  have h5 : MeasurableSet (⋂ i ∈ I, ⋂ j ∈ J, {p : CellAt n × Draw | ∃ x ∈ region square, x ∈ edge p i ∧ x ∈ edge p j}ᶜ) :=
    MeasurableSet.biInter I.countable_toSet fun i _ =>
      MeasurableSet.biInter J.countable_toSet fun j _ => (hclosed_edge_inter i j).isOpen_compl.measurableSet
  exact (((h1.inter h2).inter h3).inter h4).inter h5

lemma measurableSet_diam_le_const (n : ℕ) (r : ℝ) :
    MeasurableSet {R : CellAt n | region ⟨n, R⟩ ⊆ region square ∧ Metric.diam (region ⟨n, R⟩) ≤ r} := by
  by_cases hr : r < 0
  · have : {R : CellAt n | region ⟨n, R⟩ ⊆ region square ∧ Metric.diam (region ⟨n, R⟩) ≤ r} = ∅ := by
      ext R; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [Metric.diam_nonneg (s := region ⟨n, R⟩), h.2]
    rw [this]; exact MeasurableSet.empty
  push_neg at hr
  have heq : {R : CellAt n | region ⟨n, R⟩ ⊆ region square ∧ Metric.diam (region ⟨n, R⟩) ≤ r} =
      {R : CellAt n | region ⟨n, R⟩ ⊆ region square} ∩
      ⋂ m : ℕ, {R : CellAt n | ∃ p ∈ region square ×ˢ region square,
        (∀ i : Fin n, side (R i) p.1 ≤ 0) ∧ (∀ i : Fin n, side (R i) p.2 ≤ 0) ∧
        r + 1 / ((m : ℝ) + 1) ≤ dist p.1 p.2}ᶜ := by
    ext R
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨hsub, hd⟩
      refine ⟨hsub, fun m ⟨p, _, hx, hy, hge⟩ => ?_⟩
      have hle := Metric.dist_le_diam_of_mem (isCompact_region_square.isBounded.subset hsub) hx hy
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨hsub, hall⟩
      refine ⟨hsub, Metric.diam_le_of_forall_dist_le hr fun x hx y hy => ?_⟩
      by_contra hgt
      push_neg at hgt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact hall m ⟨(x, y), ⟨hsub hx, hsub hy⟩, hx, hy, by linarith⟩
  rw [heq]
  refine (measurableSet_subset_square n).inter (MeasurableSet.iInter fun m => ?_)
  refine (isClosed_exists_mem_compact (isCompact_region_square.prod isCompact_region_square)
    (S := {q : CellAt n × (Point × Point) |
      (∀ i : Fin n, side (q.1 i) q.2.1 ≤ 0) ∧ (∀ i : Fin n, side (q.1 i) q.2.2 ≤ 0) ∧
      r + 1 / ((m : ℝ) + 1) ≤ dist q.2.1 q.2.2}) ?_).isOpen_compl.measurableSet
  have h1 : IsClosed {q : CellAt n × (Point × Point) | ∀ i : Fin n, side (q.1 i) q.2.1 ≤ 0} := by
    have : {q : CellAt n × (Point × Point) | ∀ i : Fin n, side (q.1 i) q.2.1 ≤ 0} =
        ⋂ i : Fin n, {q | side (q.1 i) q.2.1 ≤ 0} := by ext q; simp
    rw [this]
    exact isClosed_iInter fun i : Fin n =>
      isClosed_side_le ((continuous_apply i).comp continuous_fst) (continuous_fst.comp continuous_snd)
  have h2 : IsClosed {q : CellAt n × (Point × Point) | ∀ i : Fin n, side (q.1 i) q.2.2 ≤ 0} := by
    have : {q : CellAt n × (Point × Point) | ∀ i : Fin n, side (q.1 i) q.2.2 ≤ 0} =
        ⋂ i : Fin n, {q | side (q.1 i) q.2.2 ≤ 0} := by ext q; simp
    rw [this]
    exact isClosed_iInter fun i : Fin n =>
      isClosed_side_le ((continuous_apply i).comp continuous_fst) (continuous_snd.comp continuous_snd)
  have h3 : IsClosed {q : CellAt n × (Point × Point) | r + 1 / ((m : ℝ) + 1) ≤ dist q.2.1 q.2.2} :=
    isClosed_le continuous_const (continuous_dist.comp continuous_snd)
  exact h1.inter (h2.inter h3)

lemma measurableSet_two_diam_le (nP nA : ℕ) :
    MeasurableSet {p : CellAt nP × CellAt nA |
      region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nA, p.2⟩ ⊆ region square ∧
      2 * Metric.diam (region ⟨nA, p.2⟩) ≤ Metric.diam (region ⟨nP, p.1⟩)} := by
  have heq : {p : CellAt nP × CellAt nA |
      region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nA, p.2⟩ ⊆ region square ∧
      2 * Metric.diam (region ⟨nA, p.2⟩) ≤ Metric.diam (region ⟨nP, p.1⟩)} =
      {p : CellAt nP × CellAt nA | region ⟨nP, p.1⟩ ⊆ region square} ∩
      {p : CellAt nP × CellAt nA | region ⟨nA, p.2⟩ ⊆ region square} ∩
      ⋂ q : ℚ, ({p | region ⟨nP, p.1⟩ ⊆ region square ∧ Metric.diam (region ⟨nP, p.1⟩) ≤ (q : ℝ)}ᶜ ∪
                {p | region ⟨nA, p.2⟩ ⊆ region square ∧ Metric.diam (region ⟨nA, p.2⟩) ≤ (q : ℝ) / 2}) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · rintro ⟨hP, hA, hle⟩
      refine ⟨⟨hP, hA⟩, fun q => ?_⟩
      by_cases hq : Metric.diam (region ⟨nP, p.1⟩) ≤ (q : ℝ)
      · exact Or.inr ⟨hA, by linarith⟩
      · exact Or.inl fun h => hq h.2
    · rintro ⟨⟨hP, hA⟩, hall⟩
      refine ⟨hP, hA, ?_⟩
      by_contra hgt
      push_neg at hgt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      rcases hall q with h | h
      · exact h ⟨hP, hq1.le⟩
      · linarith [h.2]
  rw [heq]
  refine (((measurableSet_subset_square nP).preimage measurable_fst).inter
    ((measurableSet_subset_square nA).preimage measurable_snd)).inter
    (MeasurableSet.iInter fun q =>
      ((measurableSet_diam_le_const nP q).preimage measurable_fst).compl.union
      ((measurableSet_diam_le_const nA ((q : ℝ) / 2)).preimage measurable_snd))

lemma measurableSet_clearance (nP n0 nA : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nA |
      region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨n0, p.2.1⟩ ⊆ region square ∧
      region ⟨nA, p.2.2⟩ ⊆ region square ∧
      ∀ x ∈ region ⟨nA, p.2.2⟩, ∀ y ∉ region ⟨n0, p.2.1⟩,
        δ * Metric.diam (region ⟨nP, p.1⟩) ≤ dist x y} := by
  let S_box (M : ℕ) : Set (Point × Point × Point × Point) :=
    region square ×ˢ (Set.Icc (-(M : ℝ)) M ×ˢ Set.Icc (-(M : ℝ)) M) ×ˢ region square ×ˢ region square
  have hcomp_box (M : ℕ) : IsCompact (S_box M) :=
    isCompact_region_square.prod ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_region_square.prod isCompact_region_square))
  have hdiam_iff (P R0 A : Cell) (hP : region P ⊆ region square) :
      (∀ x ∈ region A, ∀ y ∉ region R0, δ * Metric.diam (region P) ≤ dist x y) ↔
      (∀ x ∈ region A, ∀ y ∉ region R0, ∀ x0 ∈ region P, ∀ y0 ∈ region P,
        δ * dist x0 y0 ≤ dist x y) := by
    constructor
    · intro h x hx y hy x0 hx0 y0 hy0
      exact (mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem (isCompact_region_square.isBounded.subset hP) hx0 hy0) hδ.le).trans
        (h x hx y hy)
    · intro h x hx y hy
      have hdiam_le : Metric.diam (region P) ≤ dist x y / δ := by
        apply Metric.diam_le_of_forall_dist_le (div_nonneg dist_nonneg hδ.le)
        intro x0 hx0 y0 hy0
        exact (le_div_iff₀' hδ).mpr (h x hx y hy x0 hx0 y0 hy0)
      exact (le_div_iff₀' hδ).mp hdiam_le
  have heq : {p : CellAt nP × CellAt n0 × CellAt nA |
      region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨n0, p.2.1⟩ ⊆ region square ∧
      region ⟨nA, p.2.2⟩ ⊆ region square ∧
      ∀ x ∈ region ⟨nA, p.2.2⟩, ∀ y ∉ region ⟨n0, p.2.1⟩,
        δ * Metric.diam (region ⟨nP, p.1⟩) ≤ dist x y} =
      {p | region ⟨nP, p.1⟩ ⊆ region square} ∩
      {p | region ⟨n0, p.2.1⟩ ⊆ region square} ∩
      {p | region ⟨nA, p.2.2⟩ ⊆ region square} ∩
      ⋂ (M : ℕ) (i0 : Fin n0) (m : ℕ) (q : ℕ),
        {p : CellAt nP × CellAt n0 × CellAt nA |
          ∃ z ∈ S_box M,
            (∀ i : Fin nA, side (p.2.2 i) z.1 ≤ 0) ∧
            1 / ((m : ℝ) + 1) ≤ side (p.2.1 i0) z.2.1 ∧
            (∀ i : Fin nP, side (p.1 i) z.2.2.1 ≤ 0) ∧
            (∀ i : Fin nP, side (p.1 i) z.2.2.2 ≤ 0) ∧
            dist z.1 z.2.1 ≤ δ * dist z.2.2.1 z.2.2.2 - 1 / ((q : ℝ) + 1)}ᶜ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨hP, h0, hA, hclr⟩
      have hclr' := (hdiam_iff _ _ _ hP).mp hclr
      refine ⟨⟨⟨hP, h0⟩, hA⟩, fun M i0 m q ⟨z, _, hxA, hsy, hx0, hy0, hdist⟩ => ?_⟩
      have hnotR0 : z.2.1 ∉ region ⟨n0, p.2.1⟩ := by
        intro hmem
        have := hmem i0
        have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      have := hclr' z.1 hxA z.2.1 hnotR0 z.2.2.1 hx0 z.2.2.2 hy0
      have hq : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
    · rintro ⟨⟨⟨hP, h0⟩, hA⟩, hall⟩
      refine ⟨hP, h0, hA, (hdiam_iff _ _ _ hP).mpr ?_⟩
      intro x hx y hy x0 hx0 y0 hy0
      by_contra hlt
      push_neg at hlt
      have hnot : ∃ i0 : Fin n0, 0 < side (p.2.1 i0) y := by
        by_contra h; push_neg at h; exact hy h
      obtain ⟨i0, hi0⟩ := hnot
      obtain ⟨M, hM⟩ := exists_nat_ge (max |y.1| |y.2|)
      have hyM : y ∈ Set.Icc (-(M : ℝ)) M ×ˢ Set.Icc (-(M : ℝ)) M :=
        ⟨abs_le.mp ((le_max_left _ _).trans hM), abs_le.mp ((le_max_right _ _).trans hM)⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hi0
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact hall M i0 m q ⟨(x, y, x0, y0), ⟨hA hx, hyM, hP hx0, hP hy0⟩,
        hx, hm.le, hx0, hy0, by linarith⟩
  rw [heq]
  refine ((((measurableSet_subset_square nP).preimage measurable_fst).inter
    ((measurableSet_subset_square n0).preimage (measurable_fst.comp measurable_snd))).inter
    ((measurableSet_subset_square nA).preimage (measurable_snd.comp measurable_snd))).inter ?_
  refine MeasurableSet.iInter fun M => MeasurableSet.iInter fun i0 =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun q => ?_
  haveI : OpensMeasurableSpace (CellAt nP) := opensMeasurableSpace_cellAt nP
  haveI : OpensMeasurableSpace (CellAt n0) := opensMeasurableSpace_cellAt n0
  haveI : OpensMeasurableSpace (CellAt nA) := opensMeasurableSpace_cellAt nA
  refine (isClosed_exists_mem_compact (hcomp_box M)
    (S := {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
      (∀ i : Fin nA, side (w.1.2.2 i) w.2.1 ≤ 0) ∧
      1 / ((m : ℝ) + 1) ≤ side (w.1.2.1 i0) w.2.2.1 ∧
      (∀ i : Fin nP, side (w.1.1 i) w.2.2.2.1 ≤ 0) ∧
      (∀ i : Fin nP, side (w.1.1 i) w.2.2.2.2 ≤ 0) ∧
      dist w.2.1 w.2.2.1 ≤ δ * dist w.2.2.2.1 w.2.2.2.2 - 1 / ((q : ℝ) + 1)}) ?_).isOpen_compl.measurableSet
  have hA_c : IsClosed {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
      ∀ i : Fin nA, side (w.1.2.2 i) w.2.1 ≤ 0} := by
    have : {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
        ∀ i : Fin nA, side (w.1.2.2 i) w.2.1 ≤ 0} =
        ⋂ i : Fin nA, {w | side (w.1.2.2 i) w.2.1 ≤ 0} := by ext w; simp
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_side_le ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
        (continuous_fst.comp continuous_snd)
  have h0_c : IsClosed {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
      1 / ((m : ℝ) + 1) ≤ side (w.1.2.1 i0) w.2.2.1} :=
    isClosed_const_le_side _
      ((continuous_apply i0).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hx0_c : IsClosed {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
      ∀ i : Fin nP, side (w.1.1 i) w.2.2.2.1 ≤ 0} := by
    have : {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
        ∀ i : Fin nP, side (w.1.1 i) w.2.2.2.1 ≤ 0} =
        ⋂ i : Fin nP, {w | side (w.1.1 i) w.2.2.2.1 ≤ 0} := by ext w; simp
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_side_le ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hy0_c : IsClosed {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
      ∀ i : Fin nP, side (w.1.1 i) w.2.2.2.2 ≤ 0} := by
    have : {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
        ∀ i : Fin nP, side (w.1.1 i) w.2.2.2.2 ≤ 0} =
        ⋂ i : Fin nP, {w | side (w.1.1 i) w.2.2.2.2 ≤ 0} := by ext w; simp
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_side_le ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hd_c : IsClosed {w : (CellAt nP × CellAt n0 × CellAt nA) × (Point × Point × Point × Point) |
      dist w.2.1 w.2.2.1 ≤ δ * dist w.2.2.2.1 w.2.2.2.2 - 1 / ((q : ℝ) + 1)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact hA_c.inter (h0_c.inter (hx0_c.inter (hy0_c.inter hd_c)))

end Geometry

/-! ### Section 2: `Measure.infinitePi` Head-Tail Integral Lemma -/

section InfinitePi

def tailStream (ω : Stream) : Stream := fun k => ω (k + 1)

def consStream (z : Draw) (ω : Stream) : Stream
  | 0 => z
  | k + 1 => ω k

lemma measurable_tailStream : Measurable tailStream :=
  measurable_pi_lambda _ fun k => measurable_pi_apply (k + 1)

lemma measurable_consStream : Measurable (fun p : Draw × Stream => consStream p.1 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma consStream_zero (z : Draw) (ω : Stream) : consStream z ω 0 = z := rfl

lemma tailStream_consStream (z : Draw) (ω : Stream) : tailStream (consStream z ω) = ω :=
  funext fun _ => rfl

lemma measurePreserving_consStream (ν : Measure Draw) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Draw × Stream => consStream p.1 p.2)
      (ν.prod (process ν)) (process ν) := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  refine ⟨measurable_consStream, ?_⟩
  unfold process
  refine Measure.eq_infinitePi (fun _ : ℕ => ν) fun s t ht => ?_
  have hpi_meas : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply measurable_consStream hpi_meas]
  let s' : Finset ℕ := (s.erase 0).image Nat.pred
  have hpre_eq : (fun p : Draw × Stream => consStream p.1 p.2) ⁻¹' ((s : Set ℕ).pi t) =
      (if (0 : ℕ) ∈ s then t 0 else Set.univ) ×ˢ ((s' : Set ℕ).pi (fun k => t (k + 1))) := by
    ext ⟨z, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s', Finset.mem_image,
      Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro k ⟨j, ⟨hj0, hjs⟩, rfl⟩
        have := h j hjs
        cases j with
        | zero => exact absurd rfl hj0
        | succ k' => exact this
    · rintro ⟨hz, hω⟩ i hi
      cases i with
      | zero => simpa [consStream, hi] using hz
      | succ k => exact hω k ⟨k + 1, ⟨Nat.succ_ne_zero k, hi⟩, rfl⟩
  rw [hpre_eq, Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (fun k _ => ht (k + 1))]
  have hprod_eq : ∏ k ∈ s', ν (t (k + 1)) = ∏ i ∈ s.erase 0, ν (t i) := by
    have hinj : Set.InjOn Nat.pred (s.erase 0 : Set ℕ) := by
      intro a ha b hb hab
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      cases a with
      | zero => exact absurd rfl ha0
      | succ a' => cases b with
        | zero => exact absurd rfl hb0
        | succ b' => simp only [Nat.pred_succ] at hab; rw [hab]
    rw [show s' = (s.erase 0).image Nat.pred from rfl,
      Finset.prod_image (f := fun k => ν (t (k + 1))) hinj]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    cases i with
    | zero => exact absurd rfl hi0
    | succ i' => rfl
  rw [hprod_eq]
  by_cases h0 : (0 : ℕ) ∈ s
  · rw [if_pos h0, ← Finset.mul_prod_erase s (fun i => ν (t i)) h0]
  · rw [if_neg h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

lemma integral_head_tail (ν : Measure Draw) [IsProbabilityMeasure ν]
    (f : Stream → ℝ) (hf_meas : Measurable f) (C : ℝ) (hf_bd : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω ∂(process ν) = ∫ z, (∫ ω', f (consStream z ω') ∂(process ν)) ∂ν := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  have hmp := measurePreserving_consStream ν
  have hint_prod : Integrable (fun p : Draw × Stream => f (consStream p.1 p.2)) (ν.prod (process ν)) :=
    Integrable.of_bound (hf_meas.comp measurable_consStream).aestronglyMeasurable C
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hf_bd _)
  conv_lhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  exact integral_prod _ hint_prod

lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hbd : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbd x)

end InfinitePi

/-! ### Section 3: Pruned `carve`/`grow` Operators, Bounds, and Joint Measurability -/

section PrunedOps

def eps (m : ℕ) : ℝ := 1 / (12 * (2 : ℝ) ^ m)
def Lam (m : ℕ) : ℝ := (2 : ℝ) ^ m
def epsHat (m : ℕ) : ℝ := eps m / Lam m

lemma eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity
lemma Lam_pos (m : ℕ) : 0 < Lam m := by unfold Lam; positivity
lemma one_le_Lam (m : ℕ) : (1 : ℝ) ≤ Lam m := by
  unfold Lam; exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
def prune (m : ℕ) (u : Cell → ℝ) (A : Cell) : ℝ := if eps m ≤ u A then u A else 0

lemma prune_nonneg (m : ℕ) {u : Cell → ℝ} (hu : ∀ A, 0 ≤ u A) (A : Cell) : 0 ≤ prune m u A := by
  unfold prune; split_ifs; exact hu A; exact le_rfl

lemma prune_le (m : ℕ) {u : Cell → ℝ} (hu : ∀ A, 0 ≤ u A) (A : Cell) : prune m u A ≤ u A := by
  unfold prune; split_ifs; exact le_rfl; exact hu A

lemma sub_prune_le (m : ℕ) {u : Cell → ℝ} (A : Cell) : u A - prune m u A ≤ eps m := by
  unfold prune; split_ifs with h
  · simp [(eps_pos m).le]
  · linarith

lemma eps_le_one (m : ℕ) : eps m ≤ 1 := by
  unfold eps; have : (1 : ℝ) ≤ 12 * (2 : ℝ) ^ m := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2); linarith
  exact div_le_one_of_le₀ this (by positivity)

def eOp (ν : Measure Draw) (R : Cell) (f : List Cell → ℝ) : ℝ :=
  ∫ z, f (split R z) ∂ProbabilityTheory.cond ν {z | hit R z}

def pickRaw (ν : Measure Draw) (u : Cell → ℝ) (R : Cell) : ℝ :=
  eOp ν R fun l => l.foldr (fun A b => max (u A) b) 0

def pickPr (ν : Measure Draw) (m : ℕ) (u : Cell → ℝ) (R : Cell) : ℝ :=
  eOp ν R fun l => l.foldr (fun A b => max (prune m u A) b) 0

def goodChild (K : Set Cell) (δ : ℝ) (P R0 A : Cell) : Prop :=
  A ∈ K ∧ 2 * Metric.diam (region A) ≤ Metric.diam (region P) ∧
    ∀ x ∈ region A, ∀ y ∉ region R0, δ * Metric.diam (region P) ≤ dist x y

open scoped Classical in
def baseCarve (K : Set Cell) (δ : ℝ) (P R0 A : Cell) : ℝ :=
  if goodChild K δ P R0 A then 1 else 0

def uRaw (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P R0 : Cell) : ℕ → Cell → ℝ
  | 0 => baseCarve K δ P R0
  | j + 1 => pickRaw ν (uRaw ν K δ P R0 j)

def uPr (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P R0 : Cell) : ℕ → Cell → ℝ
  | 0 => baseCarve K δ P R0
  | j + 1 => pickPr ν m (uPr ν K δ m P R0 j)

def carveRaw (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P R : Cell) : ℝ :=
  uRaw ν K δ P R 4 R

def carvePr (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P R : Cell) : ℝ :=
  uPr ν K δ m P R 4 R

def vRaw (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P : Cell) : ℕ → Cell → ℝ
  | 0 => carveRaw ν K δ P
  | k + 1 => fun R => max (carveRaw ν K δ P R) (eOp ν R fun l => (l.map (vRaw ν K δ P k)).sum)

def vPr (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P : Cell) : ℕ → Cell → ℝ
  | 0 => carvePr ν K δ m P
  | k + 1 => fun R => max (carvePr ν K δ m P R) (eOp ν R fun l => (l.map (prune m (vPr ν K δ m P k))).sum)

def eGrowPr (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P : Cell) (k : ℕ) (R : Cell) : ℝ :=
  eOp ν R fun l => (l.map (prune m (vPr ν K δ m P k))).sum

/-- The best child in `split R z` for `pickPr`, if its value is at least `eps`. -/
def bestChild (m : ℕ) (u : Cell → ℝ) (R : Cell) (z : Draw) : Option Cell :=
  match split R z with
  | [] => none
  | [A] => if eps m ≤ u A then some A else none
  | A₁ :: A₂ :: _ =>
    if prune m u A₂ ≤ prune m u A₁ then
      if eps m ≤ u A₁ then some A₁ else none
    else
      if eps m ≤ u A₂ then some A₂ else none

lemma foldr_max_eq_bestChild (m : ℕ) (u : Cell → ℝ) (hu : ∀ A, 0 ≤ u A) (R : Cell) (z : Draw) :
    (split R z).foldr (fun A b => max (prune m u A) b) 0 =
      match bestChild m u R z with
      | none => 0
      | some A => u A := by
  unfold bestChild
  have hl := split_length_le_two R z
  match hsp : split R z with
  | [] => simp
  | [A] =>
    simp only [List.foldr_cons, List.foldr_nil, max_eq_left (prune_nonneg m hu A)]
    unfold prune; split_ifs <;> rfl
  | [A₁, A₂] =>
    simp only [List.foldr_cons, List.foldr_nil, max_eq_left (prune_nonneg m hu A₂)]
    by_cases hle : prune m u A₂ ≤ prune m u A₁
    · simp only [hle, if_true, max_eq_left hle]
      unfold prune; split_ifs <;> rfl
    · simp only [hle, if_false, max_eq_right (le_of_not_ge hle)]
      unfold prune; split_ifs <;> rfl
  | A₁ :: A₂ :: A₃ :: rest =>
    rw [hsp] at hl; simp at hl

lemma bestChild_mem_split {m : ℕ} {u : Cell → ℝ} {R : Cell} {z : Draw} {A : Cell}
    (h : bestChild m u R z = some A) : A ∈ split R z ∧ eps m ≤ u A := by
  unfold bestChild at h
  have hl := split_length_le_two R z
  match hsp : split R z with
  | [] => rw [hsp] at h; simp at h
  | [B] =>
    rw [hsp] at h; simp only at h
    split_ifs at h with hge
    · cases h; exact ⟨by simp, hge⟩
  | [B₁, B₂] =>
    rw [hsp] at h; simp only at h
    split_ifs at h with hcmp h1 h2
    · cases h; exact ⟨by simp, h1⟩
    · cases h; exact ⟨by simp, h2⟩
  | B₁ :: B₂ :: B₃ :: rest =>
    rw [hsp] at hl; simp at hl

lemma cond_eq_zero_of_measure_zero (ν : Measure Draw) {R : Cell} (h : ν {z | hit R z} = 0) :
    ProbabilityTheory.cond ν {z | hit R z} = 0 := by
  unfold ProbabilityTheory.cond
  simp [h]

lemma hit_pos_of_eOp_ne_zero (ν : Measure Draw) [IsProbabilityMeasure ν]
    {R : Cell} {f : List Cell → ℝ} (h : eOp ν R f ≠ 0) :
    0 < ν.real {z | hit R z} := by
  unfold eOp at h
  by_contra hnp
  push Not at hnp
  have hz : ν {z | hit R z} = 0 := by
    have h1 : ν.real {z | hit R z} = 0 := le_antisymm hnp measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
    exact h1.resolve_right (measure_ne_top ν _)
  rw [cond_eq_zero_of_measure_zero ν hz, integral_zero_measure] at h
  exact h rfl

lemma cond_apply_eq_inv_mul_setIntegral (ν : Measure Draw) [IsProbabilityMeasure ν]
    {R : Cell} (g : Draw → ℝ) :
    ∫ z, g z ∂ProbabilityTheory.cond ν {z | hit R z} =
      (ν.real {z | hit R z})⁻¹ * ∫ z in {z | hit R z}, g z ∂ν := by
  by_cases hz : ν {z | hit R z} = 0
  · rw [cond_eq_zero_of_measure_zero ν hz, integral_zero_measure,
      Measure.restrict_eq_zero.mpr hz, integral_zero_measure, mul_zero]
  · rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def, smul_eq_mul]

lemma cond_isProb_of_hit_pos (ν : Measure Draw) [IsProbabilityMeasure ν]
    {R : Cell} (hp : 0 < ν.real {z | hit R z}) :
    IsProbabilityMeasure (ProbabilityTheory.cond ν {z | hit R z}) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ (measure_ne_top ν _)
  intro h; simp [measureReal_def, h] at hp

lemma eOp_le_const (ν : Measure Draw) [IsProbabilityMeasure ν] {R : Cell} {f : List Cell → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ z, f (split R z) ≤ C) : eOp ν R f ≤ C := by
  by_cases hp : 0 < ν.real {z | hit R z}
  · have : IsProbabilityMeasure (ProbabilityTheory.cond ν {z | hit R z}) :=
      cond_isProb_of_hit_pos ν hp
    unfold eOp
    by_cases hint : Integrable (fun z => f (split R z)) (ProbabilityTheory.cond ν {z | hit R z})
    · calc ∫ z, f (split R z) ∂_ ≤ ∫ _, C ∂_ := integral_mono hint (integrable_const C) hf
        _ = C := by simp
    · rw [integral_undef hint]; exact hC
  · have hz : ν {z | hit R z} = 0 := by
      have h1 : ν.real {z | hit R z} = 0 := le_antisymm (le_of_not_gt hp) measureReal_nonneg
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
      exact h1.resolve_right (measure_ne_top ν _)
    unfold eOp; rw [cond_eq_zero_of_measure_zero ν hz, integral_zero_measure]; exact hC

lemma uRaw_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P R0 : Cell) (j : ℕ) (A : Cell) :
    0 ≤ uRaw ν K δ P R0 j A := by
  induction j generalizing A with
  | zero => unfold uRaw baseCarve; split_ifs <;> norm_num
  | succ j ih =>
    unfold uRaw pickRaw eOp
    refine integral_nonneg fun z => ?_
    induction split A z with
    | nil => simp
    | cons B l ihl => exact le_max_of_le_right ihl

lemma uPr_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P R0 : Cell) (j : ℕ) (A : Cell) :
    0 ≤ uPr ν K δ m P R0 j A := by
  induction j generalizing A with
  | zero => unfold uPr baseCarve; split_ifs <;> norm_num
  | succ j ih =>
    unfold uPr pickPr eOp
    refine integral_nonneg fun z => ?_
    induction split A z with
    | nil => simp
    | cons B l ihl => exact le_max_of_le_right ihl

lemma uPr_le_one (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ) (m : ℕ)
    (P R0 : Cell) (j : ℕ) (A : Cell) : uPr ν K δ m P R0 j A ≤ 1 := by
  induction j generalizing A with
  | zero => unfold uPr baseCarve; split_ifs <;> norm_num
  | succ j ih =>
    refine eOp_le_const ν zero_le_one fun z => ?_
    induction split A z with
    | nil => simp
    | cons B l ihl =>
      simp only [List.foldr_cons]
      exact max_le ((prune_le m (uPr_nonneg ν K δ m P R0 j) B).trans (ih B)) ihl

lemma uRaw_le_one (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ)
    (P R0 : Cell) (j : ℕ) (A : Cell) : uRaw ν K δ P R0 j A ≤ 1 := by
  induction j generalizing A with
  | zero => unfold uRaw baseCarve; split_ifs <;> norm_num
  | succ j ih =>
    refine eOp_le_const ν zero_le_one fun z => ?_
    induction split A z with
    | nil => simp
    | cons B l ihl => simp only [List.foldr_cons]; exact max_le (ih B) ihl

lemma carvePr_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P R : Cell) :
    0 ≤ carvePr ν K δ m P R := uPr_nonneg ν K δ m P R 4 R
lemma carvePr_le_one (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ) (m : ℕ)
    (P R : Cell) : carvePr ν K δ m P R ≤ 1 := uPr_le_one ν K δ m P R 4 R
lemma carveRaw_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P R : Cell) :
    0 ≤ carveRaw ν K δ P R := uRaw_nonneg ν K δ P R 4 R
lemma carveRaw_le_one (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ)
    (P R : Cell) : carveRaw ν K δ P R ≤ 1 := uRaw_le_one ν K δ P R 4 R

lemma vPr_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (P : Cell) (k : ℕ) (R : Cell) :
    0 ≤ vPr ν K δ m P k R := by
  induction k generalizing R with
  | zero => exact carvePr_nonneg ν K δ m P R
  | succ k ih => exact le_max_of_le_left (carvePr_nonneg ν K δ m P R)

lemma vPr_le_pow (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ) (m : ℕ)
    (P : Cell) (k : ℕ) (R : Cell) : vPr ν K δ m P k R ≤ (2 : ℝ) ^ k := by
  induction k generalizing R with
  | zero => change carvePr ν K δ m P R ≤ 1; exact carvePr_le_one ν K δ m P R
  | succ k ih =>
    refine max_le ((carvePr_le_one ν K δ m P R).trans
      (by exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num))) ?_
    refine eOp_le_const ν (by positivity) fun z => ?_
    have hlen : (split R z).length ≤ 2 := split_length_le_two R z
    have hsum : ∀ l : List Cell, (l.map (prune m (vPr ν K δ m P k))).sum ≤ (l.length : ℝ) * (2 : ℝ) ^ k := fun l => by
      induction l with
      | nil => simp
      | cons B l ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [(prune_le m (vPr_nonneg ν K δ m P k) B).trans (ih B), ihl]
    calc _ ≤ ((split R z).length : ℝ) * (2 : ℝ) ^ k := hsum (split R z)
      _ ≤ (2 : ℝ) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) := by ring

lemma measurable_cons_wall (R : Cell) (s : ℝ) :
    Measurable (fun z : Draw => (Fin.cons (wall z s) R.2 : CellAt (R.1 + 1))) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.cases ?_ ?_ i
  · exact (wall_continuous s).measurable
  · intro j; exact measurable_const

lemma measurable_cons_wall_pair {α : Type*} [MeasurableSpace α] (nR : ℕ)
    (cellOf : α → CellAt nR) (hcell : Measurable cellOf) (s : ℝ) :
    Measurable (fun p : α × Draw => (p.1, (Fin.cons (wall p.2 s) (cellOf p.1) : CellAt (nR + 1)))) := by
  refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · exact (wall_continuous s).measurable.comp measurable_snd
  · intro j; exact (measurable_pi_apply j).comp (hcell.comp measurable_fst)

lemma measurable_prune_comp {α : Type*} [MeasurableSpace α] (m : ℕ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun a => if eps m ≤ f a then f a else 0) :=
  hf.ite (measurableSet_le measurable_const hf) measurable_const

lemma split_eq_self {R : Cell} {z : Draw} (hh : ¬ hit R z) : split R z = [R] := by
  classical simp [split, hh]

lemma split_eq_two {R : Cell} {z : Draw} (hh : hit R z)
    (h1 : alive (add R (wall z 1))) (h2 : alive (add R (wall z (-1)))) :
    split R z = [add R (wall z 1), add R (wall z (-1))] := by
  classical simp [split, hh, h1, h2]

lemma split_eq_left {R : Cell} {z : Draw} (hh : hit R z)
    (h1 : alive (add R (wall z 1))) (h2 : ¬ alive (add R (wall z (-1)))) :
    split R z = [add R (wall z 1)] := by
  classical simp [split, hh, h1, h2]

lemma split_eq_right {R : Cell} {z : Draw} (hh : hit R z)
    (h1 : ¬ alive (add R (wall z 1))) (h2 : alive (add R (wall z (-1)))) :
    split R z = [add R (wall z (-1))] := by
  classical simp [split, hh, h1, h2]

lemma split_eq_nil {R : Cell} {z : Draw} (hh : hit R z)
    (h1 : ¬ alive (add R (wall z 1))) (h2 : ¬ alive (add R (wall z (-1)))) :
    split R z = [] := by
  classical simp [split, hh, h1, h2]

lemma measurable_ite_prop {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p : α → Prop} (hp : MeasurableSet {a | p a}) {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => if p a then f a else g a) :=
  Measurable.ite hp hf hg

lemma measurable_indicator_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S : Set β} {f : β → ℝ} (hf : Measurable (S.indicator f))
    {g : α → β} (hg : Measurable g) :
    Measurable ((g ⁻¹' S).indicator (fun a => f (g a))) := by
  have heq : (g ⁻¹' S).indicator (fun a => f (g a)) = fun a => S.indicator f (g a) := by
    funext a; by_cases h : g a ∈ S <;> simp [h]
  rw [heq]; exact hf.comp hg

lemma measurable_integral_right {α : Type*} [MeasurableSpace α] (ν : Measure Draw)
    [IsProbabilityMeasure ν] {F : α × Draw → ℝ} (hF : Measurable F) :
    Measurable (fun a : α => ∫ z : Draw, F (a, z) ∂ν) :=
  (hF.stronglyMeasurable.integral_prod_right (f := fun a z => F (a, z))).measurable

lemma measurable_eOp_general {α : Type*} [MeasurableSpace α] (ν : Measure Draw) [IsProbabilityMeasure ν]
    (nR : ℕ) (cellOf : α → CellAt nR) (hcell : Measurable cellOf)
    (extra : Set α) (hextra : MeasurableSet extra)
    (g : α × CellAt (nR + 1) → ℝ) (hg : Measurable g)
    (op : ℝ → ℝ → ℝ) (hop : Measurable (Function.uncurry op))
    (F_eval : α → List Cell → ℝ)
    (hF0 : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → F_eval a [] = 0)
    (hF1 : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ A : CellAt (nR + 1),
      region ⟨nR + 1, A⟩ ⊆ region square → F_eval a [⟨nR + 1, A⟩] = g (a, A))
    (hF2 : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ A₁ A₂ : CellAt (nR + 1),
      region ⟨nR + 1, A₁⟩ ⊆ region square → region ⟨nR + 1, A₂⟩ ⊆ region square →
      F_eval a [⟨nR + 1, A₁⟩, ⟨nR + 1, A₂⟩] = op (g (a, A₁)) (g (a, A₂))) :
    Measurable ((extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square}).indicator
      (fun a => eOp ν ⟨nR, cellOf a⟩ (F_eval a))) := by
  let hitS : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ hit ⟨nR, cellOf p.1⟩ p.2}
  let al1S : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ alive (add ⟨nR, cellOf p.1⟩ (wall p.2 1))}
  let al2S : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ alive (add ⟨nR, cellOf p.1⟩ (wall p.2 (-1)))}
  have hpair : Measurable (fun p : α × Draw => (cellOf p.1, p.2)) :=
    (hcell.comp measurable_fst).prodMk measurable_snd
  have hhit_m : MeasurableSet hitS := hpair (measurableSet_hit_joint nR)
  have hal1_m : MeasurableSet al1S := hpair (measurableSet_alive_add_joint nR 1)
  have hal2_m : MeasurableSet al2S := hpair (measurableSet_alive_add_joint nR (-1))
  have hgm1 : Measurable (fun p : α × Draw => g (p.1, Fin.cons (wall p.2 1) (cellOf p.1))) :=
    hg.comp (measurable_cons_wall_pair nR cellOf hcell 1)
  have hgm2 : Measurable (fun p : α × Draw => g (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))) :=
    hg.comp (measurable_cons_wall_pair nR cellOf hcell (-1))
  let F1 : α × Draw → ℝ := al2S.indicator (fun p => op (g (p.1, Fin.cons (wall p.2 1) (cellOf p.1)))
                                                        (g (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))))
                         + al2Sᶜ.indicator (fun p => g (p.1, Fin.cons (wall p.2 1) (cellOf p.1)))
  let F2 : α × Draw → ℝ := al2S.indicator (fun p => g (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1)))
  let F : α × Draw → ℝ := hitS.indicator (al1S.indicator F1 + al1Sᶜ.indicator F2)
  have hF1_m : Measurable F1 :=
    ((hop.comp (hgm1.prodMk hgm2)).indicator hal2_m).add (hgm1.indicator hal2_m.compl)
  have hF2_m : Measurable F2 := hgm2.indicator hal2_m
  have hF_m : Measurable F :=
    ((hF1_m.indicator hal1_m).add (hF2_m.indicator hal1_m.compl)).indicator hhit_m
  have hnum : Measurable (fun a : α => ∫ z : Draw, F (a, z) ∂ν) := measurable_integral_right ν hF_m
  have hden : Measurable (fun a : α => ∫ z : Draw, hitS.indicator (fun _ => (1 : ℝ)) (a, z) ∂ν) :=
    measurable_integral_right ν (measurable_const.indicator hhit_m)
  have hsubR : MeasurableSet {a : α | region ⟨nR, cellOf a⟩ ⊆ region square} :=
    (measurableSet_subset_square nR).preimage hcell
  have heq : (extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square}).indicator
        (fun a => eOp ν ⟨nR, cellOf a⟩ (F_eval a)) =
      (extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square}).indicator
        (fun a => (∫ z : Draw, hitS.indicator (fun _ => (1 : ℝ)) (a, z) ∂ν)⁻¹ *
          ∫ z : Draw, F (a, z) ∂ν) := by
    funext a
    by_cases ha : a ∈ extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square}
    · rcases ha with ⟨he, hR⟩
      have ham : a ∈ extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square} := ⟨he, hR⟩
      rw [Set.indicator_of_mem ham, Set.indicator_of_mem ham]
      unfold eOp
      rw [cond_apply_eq_inv_mul_setIntegral ν]
      have hsec_m : MeasurableSet {z : Draw | hit ⟨nR, cellOf a⟩ z} := by
        have h := hhit_m.preimage (measurable_const.prodMk measurable_id : Measurable fun z : Draw => (a, z))
        have hs : (fun z : Draw => (a, z)) ⁻¹' hitS = {z : Draw | hit ⟨nR, cellOf a⟩ z} := by
          ext z; simp [hitS, show region ⟨nR, cellOf a⟩ ⊆ region square from hR]
        rwa [hs] at h
      have hden_eq : (∫ z : Draw, hitS.indicator (fun _ => (1 : ℝ)) (a, z) ∂ν) =
          ν.real {z : Draw | hit ⟨nR, cellOf a⟩ z} := by
        have hfn : (fun z : Draw => hitS.indicator (fun _ => (1 : ℝ)) (a, z)) =
            {z : Draw | hit ⟨nR, cellOf a⟩ z}.indicator (fun _ => (1 : ℝ)) := by
          funext z; by_cases hz : hit ⟨nR, cellOf a⟩ z <;>
            simp [hitS, show region ⟨nR, cellOf a⟩ ⊆ region square from hR, hz]
        rw [hfn, integral_indicator_const _ hsec_m, smul_eq_mul, mul_one]
      have hnum_eq : ∫ z in {z : Draw | hit ⟨nR, cellOf a⟩ z}, F_eval a (split ⟨nR, cellOf a⟩ z) ∂ν =
          ∫ z : Draw, F (a, z) ∂ν := by
        rw [← integral_indicator hsec_m]; congr 1; funext z
        by_cases hh : hit ⟨nR, cellOf a⟩ z
        · have h1sub : region ⟨nR + 1, Fin.cons (wall z 1) (cellOf a)⟩ ⊆ region square :=
            (region_add_subset ⟨nR, cellOf a⟩ (wall z 1)).trans hR
          have h2sub : region ⟨nR + 1, Fin.cons (wall z (-1)) (cellOf a)⟩ ⊆ region square :=
            (region_add_subset ⟨nR, cellOf a⟩ (wall z (-1))).trans hR
          have hmh : (a, z) ∈ hitS := ⟨hR, hh⟩
          rw [Set.indicator_of_mem (show z ∈ {z : Draw | hit ⟨nR, cellOf a⟩ z} from hh)]
          change F_eval a (split ⟨nR, cellOf a⟩ z) =
            hitS.indicator (al1S.indicator F1 + al1Sᶜ.indicator F2) (a, z)
          rw [Set.indicator_of_mem hmh, Pi.add_apply]
          by_cases ha1 : alive (add ⟨nR, cellOf a⟩ (wall z 1)) <;>
          by_cases ha2 : alive (add ⟨nR, cellOf a⟩ (wall z (-1)))
          · have hm1 : (a, z) ∈ al1S := ⟨hR, ha1⟩
            have hm2 : (a, z) ∈ al2S := ⟨hR, ha2⟩
            rw [split_eq_two hh ha1 ha2, Set.indicator_of_mem hm1, Set.indicator_of_notMem (by simpa using hm1),
              add_zero]
            change F_eval a [⟨nR + 1, Fin.cons (wall z 1) (cellOf a)⟩,
                             ⟨nR + 1, Fin.cons (wall z (-1)) (cellOf a)⟩] = F1 (a, z)
            rw [hF2 a he hR _ _ h1sub h2sub]
            simp only [F1, Pi.add_apply, Set.indicator_of_mem hm2,
              Set.indicator_of_notMem (show (a, z) ∉ al2Sᶜ from not_not.mpr hm2), add_zero]
          · have hm1 : (a, z) ∈ al1S := ⟨hR, ha1⟩
            have hm2 : (a, z) ∉ al2S := fun h => ha2 h.2
            rw [split_eq_left hh ha1 ha2, Set.indicator_of_mem hm1, Set.indicator_of_notMem (by simpa using hm1),
              add_zero]
            change F_eval a [⟨nR + 1, Fin.cons (wall z 1) (cellOf a)⟩] = F1 (a, z)
            rw [hF1 a he hR _ h1sub]
            simp only [F1, Pi.add_apply, Set.indicator_of_notMem hm2,
              Set.indicator_of_mem (show (a, z) ∈ al2Sᶜ from hm2), zero_add]
          · have hm1 : (a, z) ∉ al1S := fun h => ha1 h.2
            have hm2 : (a, z) ∈ al2S := ⟨hR, ha2⟩
            rw [split_eq_right hh ha1 ha2, Set.indicator_of_notMem hm1,
              Set.indicator_of_mem (show (a, z) ∈ al1Sᶜ from hm1), zero_add]
            change F_eval a [⟨nR + 1, Fin.cons (wall z (-1)) (cellOf a)⟩] = F2 (a, z)
            rw [hF1 a he hR _ h2sub]
            simp only [F2, Set.indicator_of_mem hm2]
          · have hm1 : (a, z) ∉ al1S := fun h => ha1 h.2
            have hm2 : (a, z) ∉ al2S := fun h => ha2 h.2
            rw [split_eq_nil hh ha1 ha2, Set.indicator_of_notMem hm1,
              Set.indicator_of_mem (show (a, z) ∈ al1Sᶜ from hm1), zero_add, hF0 a he hR]
            simp only [F2, Set.indicator_of_notMem hm2]
        · have hmh : (a, z) ∉ hitS := fun h => hh h.2
          rw [Set.indicator_of_notMem (show z ∉ {z : Draw | hit ⟨nR, cellOf a⟩ z} from hh)]
          exact (Set.indicator_of_notMem hmh _).symm
      rw [hden_eq, hnum_eq]
    · simp [Set.indicator_of_notMem ha]
  rw [heq]; exact (hden.inv.mul hnum).indicator (hextra.inter hsubR)

lemma measurable_eOp_max {α : Type*} [MeasurableSpace α] (ν : Measure Draw) [IsProbabilityMeasure ν]
    (nR : ℕ) (cellOf : α → CellAt nR) (hcell : Measurable cellOf)
    (extra : Set α) (hextra : MeasurableSet extra)
    (u : α → Cell → ℝ) (hu_nn : ∀ a A, 0 ≤ u a A)
    (g : α × CellAt (nR + 1) → ℝ) (hg : Measurable g)
    (hgu : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ A : CellAt (nR + 1),
      region ⟨nR + 1, A⟩ ⊆ region square → g (a, A) = u a ⟨nR + 1, A⟩) :
    Measurable ((extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square}).indicator
      (fun a => pickRaw ν (u a) ⟨nR, cellOf a⟩)) :=
  measurable_eOp_general ν nR cellOf hcell extra hextra g hg max (measurable_fst.max measurable_snd)
    (fun a l => l.foldr (fun A b => max (u a A) b) 0)
    (fun _ _ _ => rfl)
    (fun a he hR A hA => by simp [max_eq_left (hu_nn a _), hgu a he hR A hA])
    (fun a he hR A₁ A₂ h1 h2 => by simp [max_eq_left (hu_nn a _), hgu a he hR A₁ h1, hgu a he hR A₂ h2])

lemma measurable_eOp_sum {α : Type*} [MeasurableSpace α] (ν : Measure Draw) [IsProbabilityMeasure ν]
    (nR : ℕ) (cellOf : α → CellAt nR) (hcell : Measurable cellOf)
    (extra : Set α) (hextra : MeasurableSet extra)
    (u : α → Cell → ℝ)
    (g : α × CellAt (nR + 1) → ℝ) (hg : Measurable g)
    (hgu : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ A : CellAt (nR + 1),
      region ⟨nR + 1, A⟩ ⊆ region square → g (a, A) = u a ⟨nR + 1, A⟩) :
    Measurable ((extra ∩ {a | region ⟨nR, cellOf a⟩ ⊆ region square}).indicator
      (fun a => eOp ν ⟨nR, cellOf a⟩ (fun l => (l.map (u a)).sum))) :=
  measurable_eOp_general ν nR cellOf hcell extra hextra g hg (· + ·) (measurable_fst.add measurable_snd)
    (fun a l => (l.map (u a)).sum)
    (fun _ _ _ => rfl)
    (fun a he hR A hA => by simp [hgu a he hR A hA])
    (fun a he hR A₁ A₂ h1 h2 => by simp [hgu a he hR A₁ h1, hgu a he hR A₂ h2])

lemma measurable_sigmaMk_cellAt (n : ℕ) : Measurable (Sigma.mk n : CellAt n → Cell) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs n

def sqSet3 (nP n0 nR : ℕ) : Set (CellAt nP × CellAt n0 × CellAt nR) :=
  {p | region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨n0, p.2.1⟩ ⊆ region square ∧
       region ⟨nR, p.2.2⟩ ⊆ region square}

def sqSet2 (nP nR : ℕ) : Set (CellAt nP × CellAt nR) :=
  {p | region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nR, p.2⟩ ⊆ region square}

lemma measurableSet_sqSet3 (nP n0 nR : ℕ) : MeasurableSet (sqSet3 nP n0 nR) := by
  have h1 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR | region ⟨nP, p.1⟩ ⊆ region square} :=
    measurable_fst (measurableSet_subset_square nP)
  have h2 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR | region ⟨n0, p.2.1⟩ ⊆ region square} :=
    (measurable_fst.comp measurable_snd) (measurableSet_subset_square n0)
  have h3 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR | region ⟨nR, p.2.2⟩ ⊆ region square} :=
    (measurable_snd.comp measurable_snd) (measurableSet_subset_square nR)
  exact h1.inter (h2.inter h3)

lemma measurableSet_sqSet2 (nP nR : ℕ) : MeasurableSet (sqSet2 nP nR) :=
  (measurable_fst (measurableSet_subset_square nP)).inter
  (measurable_snd (measurableSet_subset_square nR))

lemma measurable_uRaw_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (j nP n0 nR : ℕ) :
    Measurable ((sqSet3 nP n0 nR).indicator
      (fun p => uRaw ν K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ j ⟨nR, p.2.2⟩)) := by
  induction j generalizing nR with
  | zero =>
    let G := sqSet3 nP n0 nR ∩ {p | goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩}
    have hGm : MeasurableSet G := by
      have h1 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR | ⟨nR, p.2.2⟩ ∈ K} :=
        ((measurable_sigmaMk_cellAt nR).comp (measurable_snd.comp measurable_snd)) hK
      have hmap : Measurable (fun p : CellAt nP × CellAt n0 × CellAt nR => (p.1, p.2.2)) :=
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)
      have h2 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR |
          region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nR, p.2.2⟩ ⊆ region square ∧
          2 * Metric.diam (region ⟨nR, p.2.2⟩) ≤ Metric.diam (region ⟨nP, p.1⟩)} :=
        hmap (measurableSet_two_diam_le nP nR)
      have h3 := measurableSet_clearance nP n0 nR δ hδ
      have heqG : G = (sqSet3 nP n0 nR ∩ {p | ⟨nR, p.2.2⟩ ∈ K}) ∩
          ({p : CellAt nP × CellAt n0 × CellAt nR |
              region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nR, p.2.2⟩ ⊆ region square ∧
              2 * Metric.diam (region ⟨nR, p.2.2⟩) ≤ Metric.diam (region ⟨nP, p.1⟩)} ∩
           {p : CellAt nP × CellAt n0 × CellAt nR |
              region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨n0, p.2.1⟩ ⊆ region square ∧
              region ⟨nR, p.2.2⟩ ⊆ region square ∧
              ∀ x ∈ region ⟨nR, p.2.2⟩, ∀ y ∉ region ⟨n0, p.2.1⟩,
                δ * Metric.diam (region ⟨nP, p.1⟩) ≤ dist x y}) := by
        ext p; simp only [G, sqSet3, Set.mem_inter_iff, Set.mem_ofPred_eq, goodChild]; tauto
      rw [heqG]; exact ((measurableSet_sqSet3 nP n0 nR).inter h1).inter (h2.inter h3)
    have heq : (sqSet3 nP n0 nR).indicator (fun p => uRaw ν K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ 0 ⟨nR, p.2.2⟩) =
        G.indicator (fun _ => (1 : ℝ)) := by
      funext p
      by_cases hp : p ∈ G
      · have hg : goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩ := hp.2
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp.1]
        change (if goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩ then (1 : ℝ) else 0) = 1
        exact if_pos hg
      · rw [Set.indicator_of_notMem hp]
        by_cases hsq : p ∈ sqSet3 nP n0 nR
        · have hng : ¬ goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩ := fun h => hp ⟨hsq, h⟩
          rw [Set.indicator_of_mem hsq]
          change (if goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩ then (1 : ℝ) else 0) = 0
          exact if_neg hng
        · exact Set.indicator_of_notMem hsq _
    rw [heq]; exact measurable_const.indicator hGm
  | succ j ih =>
    have hmap : Measurable (fun q : (CellAt nP × CellAt n0 × CellAt nR) × CellAt (nR + 1) =>
        (q.1.1, q.1.2.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
    have hg := measurable_indicator_comp (ih (nR + 1)) hmap
    have hextra : MeasurableSet {a : CellAt nP × CellAt n0 × CellAt nR |
        region ⟨nP, a.1⟩ ⊆ region square ∧ region ⟨n0, a.2.1⟩ ⊆ region square} :=
      (measurable_fst (measurableSet_subset_square nP)).inter
      ((measurable_fst.comp measurable_snd) (measurableSet_subset_square n0))
    have hm := measurable_eOp_max ν nR
      (fun a : CellAt nP × CellAt n0 × CellAt nR => a.2.2) (measurable_snd.comp measurable_snd)
      _ hextra (fun a => uRaw ν K δ ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ j)
      (fun a A => uRaw_nonneg ν K δ _ _ j A) _ hg
      (fun a he _ A hA => by
        have hmem : (a, A) ∈ (fun q : (CellAt nP × CellAt n0 × CellAt nR) × CellAt (nR + 1) =>
            (q.1.1, q.1.2.1, q.2)) ⁻¹' sqSet3 nP n0 (nR + 1) := ⟨he.1, he.2, hA⟩
        exact Set.indicator_of_mem hmem _)
    have heqS : {a : CellAt nP × CellAt n0 × CellAt nR |
        region ⟨nP, a.1⟩ ⊆ region square ∧ region ⟨n0, a.2.1⟩ ⊆ region square} ∩
        {a : CellAt nP × CellAt n0 × CellAt nR | region ⟨nR, a.2.2⟩ ⊆ region square} =
        sqSet3 nP n0 nR := by
      ext a; simp only [sqSet3, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rwa [heqS] at hm

lemma measurable_uPr_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m j nP n0 nR : ℕ) :
    Measurable ((sqSet3 nP n0 nR).indicator
      (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ j ⟨nR, p.2.2⟩)) := by
  induction j generalizing nR with
  | zero => exact measurable_uRaw_on ν K hK δ hδ 0 nP n0 nR
  | succ j ih =>
    have hmap : Measurable (fun q : (CellAt nP × CellAt n0 × CellAt nR) × CellAt (nR + 1) =>
        (q.1.1, q.1.2.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
    have hg0 := measurable_indicator_comp (ih (nR + 1)) hmap
    have hg := measurable_prune_comp m hg0
    have hextra : MeasurableSet {a : CellAt nP × CellAt n0 × CellAt nR |
        region ⟨nP, a.1⟩ ⊆ region square ∧ region ⟨n0, a.2.1⟩ ⊆ region square} :=
      (measurable_fst (measurableSet_subset_square nP)).inter
      ((measurable_fst.comp measurable_snd) (measurableSet_subset_square n0))
    have hm := measurable_eOp_max ν nR
      (fun a : CellAt nP × CellAt n0 × CellAt nR => a.2.2) (measurable_snd.comp measurable_snd)
      _ hextra (fun a => prune m (uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ j))
      (fun a A => prune_nonneg m (uPr_nonneg ν K δ m _ _ j) A) _ hg
      (fun a he _ A hA => by
        have hmem : (a, A) ∈ (fun q : (CellAt nP × CellAt n0 × CellAt nR) × CellAt (nR + 1) =>
            (q.1.1, q.1.2.1, q.2)) ⁻¹' sqSet3 nP n0 (nR + 1) := ⟨he.1, he.2, hA⟩
        rw [Set.indicator_of_mem hmem]; rfl)
    have heqS : {a : CellAt nP × CellAt n0 × CellAt nR |
        region ⟨nP, a.1⟩ ⊆ region square ∧ region ⟨n0, a.2.1⟩ ⊆ region square} ∩
        {a : CellAt nP × CellAt n0 × CellAt nR | region ⟨nR, a.2.2⟩ ⊆ region square} =
        sqSet3 nP n0 nR := by
      ext a; simp only [sqSet3, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rwa [heqS] at hm

lemma measurable_carveRaw_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (nP nR : ℕ) :
    Measurable ((sqSet2 nP nR).indicator (fun p => carveRaw ν K δ ⟨nP, p.1⟩ ⟨nR, p.2⟩)) := by
  have h := measurable_indicator_comp (measurable_uRaw_on ν K hK δ hδ 4 nP nR nR)
    (g := fun p : CellAt nP × CellAt nR => (p.1, p.2, p.2))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
  have heqS : (fun p : CellAt nP × CellAt nR => (p.1, p.2, p.2)) ⁻¹' sqSet3 nP nR nR = sqSet2 nP nR := by
    ext p; simp [sqSet3, sqSet2]
  rwa [heqS] at h

lemma measurable_carvePr_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m nP nR : ℕ) :
    Measurable ((sqSet2 nP nR).indicator (fun p => carvePr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2⟩)) := by
  have h := measurable_indicator_comp (measurable_uPr_on ν K hK δ hδ m 4 nP nR nR)
    (g := fun p : CellAt nP × CellAt nR => (p.1, p.2, p.2))
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
  have heqS : (fun p : CellAt nP × CellAt nR => (p.1, p.2, p.2)) ⁻¹' sqSet3 nP nR nR = sqSet2 nP nR := by
    ext p; simp [sqSet3, sqSet2]
  rwa [heqS] at h

lemma measurable_vRaw_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (k nP nR : ℕ) :
    Measurable ((sqSet2 nP nR).indicator (fun p => vRaw ν K δ ⟨nP, p.1⟩ k ⟨nR, p.2⟩)) := by
  induction k generalizing nR with
  | zero => exact measurable_carveRaw_on ν K hK δ hδ nP nR
  | succ k ih =>
    have hmap : Measurable (fun q : (CellAt nP × CellAt nR) × CellAt (nR + 1) => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hg := measurable_indicator_comp (ih (nR + 1)) hmap
    have hextra : MeasurableSet {a : CellAt nP × CellAt nR | region ⟨nP, a.1⟩ ⊆ region square} :=
      measurable_fst (measurableSet_subset_square nP)
    have hsum := measurable_eOp_sum ν nR (fun a : CellAt nP × CellAt nR => a.2) measurable_snd
      _ hextra (fun a => vRaw ν K δ ⟨nP, a.1⟩ k) _ hg
      (fun a he _ A hA => by
        have hmem : (a, A) ∈ (fun q : (CellAt nP × CellAt nR) × CellAt (nR + 1) => (q.1.1, q.2)) ⁻¹'
            sqSet2 nP (nR + 1) := ⟨he, hA⟩
        exact Set.indicator_of_mem hmem _)
    have heqS : {a : CellAt nP × CellAt nR | region ⟨nP, a.1⟩ ⊆ region square} ∩
        {a : CellAt nP × CellAt nR | region ⟨nR, a.2⟩ ⊆ region square} = sqSet2 nP nR := rfl
    rw [heqS] at hsum
    have hc := measurable_carveRaw_on ν K hK δ hδ nP nR
    have heq : (sqSet2 nP nR).indicator (fun p => vRaw ν K δ ⟨nP, p.1⟩ (k + 1) ⟨nR, p.2⟩) =
        fun p => max ((sqSet2 nP nR).indicator (fun p => carveRaw ν K δ ⟨nP, p.1⟩ ⟨nR, p.2⟩) p)
                     ((sqSet2 nP nR).indicator (fun p => eOp ν ⟨nR, p.2⟩ (fun l => (l.map (vRaw ν K δ ⟨nP, p.1⟩ k)).sum)) p) := by
      funext p
      by_cases hp : p ∈ sqSet2 nP nR
      · simp [Set.indicator_of_mem hp, vRaw]
      · simp [Set.indicator_of_notMem hp]
    rw [heq]; exact hc.max hsum

lemma measurable_vPr_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m k nP nR : ℕ) :
    Measurable ((sqSet2 nP nR).indicator (fun p => vPr ν K δ m ⟨nP, p.1⟩ k ⟨nR, p.2⟩)) := by
  induction k generalizing nR with
  | zero => exact measurable_carvePr_on ν K hK δ hδ m nP nR
  | succ k ih =>
    have hmap : Measurable (fun q : (CellAt nP × CellAt nR) × CellAt (nR + 1) => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hg0 := measurable_indicator_comp (ih (nR + 1)) hmap
    have hg := measurable_prune_comp m hg0
    have hextra : MeasurableSet {a : CellAt nP × CellAt nR | region ⟨nP, a.1⟩ ⊆ region square} :=
      (measurableSet_subset_square nP).preimage (f := fun a : CellAt nP × CellAt nR => a.1) measurable_fst
    have hsum := measurable_eOp_sum ν nR (fun a : CellAt nP × CellAt nR => a.2) measurable_snd
      _ hextra (fun a => prune m (vPr ν K δ m ⟨nP, a.1⟩ k)) _ hg
      (fun a he _ A hA => by
        have hmem : (a, A) ∈ (fun q : (CellAt nP × CellAt nR) × CellAt (nR + 1) => (q.1.1, q.2)) ⁻¹'
            sqSet2 nP (nR + 1) := ⟨he, hA⟩
        rw [Set.indicator_of_mem hmem]; rfl)
    have heqS : {a : CellAt nP × CellAt nR | region ⟨nP, a.1⟩ ⊆ region square} ∩
        {a : CellAt nP × CellAt nR | region ⟨nR, a.2⟩ ⊆ region square} = sqSet2 nP nR := rfl
    rw [heqS] at hsum
    have hc := measurable_carvePr_on ν K hK δ hδ m nP nR
    have heq : (sqSet2 nP nR).indicator (fun p => vPr ν K δ m ⟨nP, p.1⟩ (k + 1) ⟨nR, p.2⟩) =
        fun p => max ((sqSet2 nP nR).indicator (fun p => carvePr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2⟩) p)
                     ((sqSet2 nP nR).indicator (fun p => eOp ν ⟨nR, p.2⟩ (fun l => (l.map (prune m (vPr ν K δ m ⟨nP, p.1⟩ k))).sum)) p) := by
      funext p
      by_cases hp : p ∈ sqSet2 nP nR
      · simp [Set.indicator_of_mem hp, vPr]
      · simp [Set.indicator_of_notMem hp]
    rw [heq]; exact hc.max hsum

lemma measurable_eGrowPr_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m k nP nR : ℕ) :
    Measurable ((sqSet2 nP nR).indicator (fun p => eGrowPr ν K δ m ⟨nP, p.1⟩ k ⟨nR, p.2⟩)) := by
  have hmap : Measurable (fun q : (CellAt nP × CellAt nR) × CellAt (nR + 1) => (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hg0 := measurable_indicator_comp (measurable_vPr_on ν K hK δ hδ m k nP (nR + 1)) hmap
  have hg := measurable_prune_comp m hg0
  have hextra : MeasurableSet {a : CellAt nP × CellAt nR | region ⟨nP, a.1⟩ ⊆ region square} :=
    (measurableSet_subset_square nP).preimage (f := fun a : CellAt nP × CellAt nR => a.1) measurable_fst
  have hsum := measurable_eOp_sum ν nR (fun a : CellAt nP × CellAt nR => a.2) measurable_snd
    _ hextra (fun a => prune m (vPr ν K δ m ⟨nP, a.1⟩ k)) _ hg
    (fun a he _ A hA => by
      have hmem : (a, A) ∈ (fun q : (CellAt nP × CellAt nR) × CellAt (nR + 1) => (q.1.1, q.2)) ⁻¹'
          sqSet2 nP (nR + 1) := ⟨he, hA⟩
      rw [Set.indicator_of_mem hmem]; rfl)
  have heqS : {a : CellAt nP × CellAt nR | region ⟨nP, a.1⟩ ⊆ region square} ∩
      {a : CellAt nP × CellAt nR | region ⟨nR, a.2⟩ ⊆ region square} = sqSet2 nP nR := rfl
  rwa [heqS] at hsum

/-- Helper: measurability of `f (split R z)` as a function of `z` for fixed `R` in `square`. -/
lemma measurable_split_eval (R : Cell) (hR : region R ⊆ region square)
    (f : List Cell → ℝ) (g : CellAt (R.1 + 1) → ℝ) (hg : Measurable g)
    (h0 : f [] = 0)
    (op : ℝ → ℝ → ℝ) (hop : Measurable (Function.uncurry op))
    (h1 : ∀ A : CellAt (R.1 + 1), region ⟨R.1 + 1, A⟩ ⊆ region square → f [⟨R.1 + 1, A⟩] = g A)
    (h2 : ∀ A₁ A₂ : CellAt (R.1 + 1), region ⟨R.1 + 1, A₁⟩ ⊆ region square →
      region ⟨R.1 + 1, A₂⟩ ⊆ region square → f [⟨R.1 + 1, A₁⟩, ⟨R.1 + 1, A₂⟩] = op (g A₁) (g A₂))
    (hself : ℝ) (hs : f [R] = hself) :
    Measurable (fun z : Draw => f (split R z)) := by
  have hpair : Measurable (fun z : Draw => (R.2, z)) := measurable_const.prodMk measurable_id
  have hhit_m : MeasurableSet {z : Draw | hit R z} := by
    have h : MeasurableSet ((fun z : Draw => (R.2, z)) ⁻¹'
        {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ hit ⟨R.1, p.1⟩ p.2}) :=
      hpair (measurableSet_hit_joint R.1)
    have heq : (fun z : Draw => (R.2, z)) ⁻¹'
        {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ hit ⟨R.1, p.1⟩ p.2} =
        {z : Draw | hit R z} := by ext z; simp [hR]
    rwa [heq] at h
  have hal1_m : MeasurableSet {z : Draw | alive (add R (wall z 1))} := by
    have h : MeasurableSet ((fun z : Draw => (R.2, z)) ⁻¹'
        {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ alive (add ⟨R.1, p.1⟩ (wall p.2 1))}) :=
      hpair (measurableSet_alive_add_joint R.1 1)
    have heq : (fun z : Draw => (R.2, z)) ⁻¹'
        {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ alive (add ⟨R.1, p.1⟩ (wall p.2 1))} =
        {z : Draw | alive (add R (wall z 1))} := by ext z; simp [hR]
    rwa [heq] at h
  have hal2_m : MeasurableSet {z : Draw | alive (add R (wall z (-1)))} := by
    have h : MeasurableSet ((fun z : Draw => (R.2, z)) ⁻¹'
        {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ alive (add ⟨R.1, p.1⟩ (wall p.2 (-1)))}) :=
      hpair (measurableSet_alive_add_joint R.1 (-1))
    have heq : (fun z : Draw => (R.2, z)) ⁻¹'
        {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ alive (add ⟨R.1, p.1⟩ (wall p.2 (-1)))} =
        {z : Draw | alive (add R (wall z (-1)))} := by ext z; simp [hR]
    rwa [heq] at h
  have hg1 : Measurable (fun z : Draw => g (Fin.cons (wall z 1) R.2)) :=
    hg.comp (measurable_cons_wall R 1)
  have hg2 : Measurable (fun z : Draw => g (Fin.cons (wall z (-1)) R.2)) :=
    hg.comp (measurable_cons_wall R (-1))
  have hm : Measurable (fun z : Draw =>
      if hit R z then
        if alive (add R (wall z 1)) then
          if alive (add R (wall z (-1))) then op (g (Fin.cons (wall z 1) R.2)) (g (Fin.cons (wall z (-1)) R.2))
          else g (Fin.cons (wall z 1) R.2)
        else
          if alive (add R (wall z (-1))) then g (Fin.cons (wall z (-1)) R.2)
          else 0
      else hself) :=
    measurable_ite_prop hhit_m
      (measurable_ite_prop hal1_m
        (measurable_ite_prop hal2_m (hop.comp (hg1.prodMk hg2)) hg1)
        (measurable_ite_prop hal2_m hg2 measurable_const))
      measurable_const
  have heq : (fun z : Draw => f (split R z)) = (fun z : Draw =>
      if hit R z then
        if alive (add R (wall z 1)) then
          if alive (add R (wall z (-1))) then op (g (Fin.cons (wall z 1) R.2)) (g (Fin.cons (wall z (-1)) R.2))
          else g (Fin.cons (wall z 1) R.2)
        else
          if alive (add R (wall z (-1))) then g (Fin.cons (wall z (-1)) R.2)
          else 0
      else hself) := by
    funext z
    by_cases hh : hit R z
    · have h1s : region ⟨R.1 + 1, Fin.cons (wall z 1) R.2⟩ ⊆ region square := (region_add_subset R _).trans hR
      have h2s : region ⟨R.1 + 1, Fin.cons (wall z (-1)) R.2⟩ ⊆ region square := (region_add_subset R _).trans hR
      rw [if_pos hh]
      by_cases ha1 : alive (add R (wall z 1)) <;> by_cases ha2 : alive (add R (wall z (-1)))
      · rw [split_eq_two hh ha1 ha2, if_pos ha1, if_pos ha2]; exact h2 _ _ h1s h2s
      · rw [split_eq_left hh ha1 ha2, if_pos ha1, if_neg ha2]; exact h1 _ h1s
      · rw [split_eq_right hh ha1 ha2, if_neg ha1, if_pos ha2]; exact h1 _ h2s
      · rw [split_eq_nil hh ha1 ha2, if_neg ha1, if_neg ha2]; exact h0
    · rw [split_eq_self hh, if_neg hh]; exact hs
  rw [heq]; exact hm

/-! ### Pruning loss bounds -/

lemma uRaw_sub_uPr_le (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (P R0 : Cell)
    (hP : region P ⊆ region square) (h0 : region R0 ⊆ region square)
    (j : ℕ) (A : Cell) (hA : region A ⊆ region square) :
    uRaw ν K δ P R0 j A - uPr ν K δ m P R0 j A ≤ (j : ℝ) * eps m := by
  induction j generalizing A with
  | zero => simp [uRaw, uPr]
  | succ j ih =>
    by_cases hp : 0 < ν.real {z | hit A z}
    · have : IsProbabilityMeasure (ProbabilityTheory.cond ν {z | hit A z}) :=
        cond_isProb_of_hit_pos ν hp
      let f1 := fun z : Draw => (split A z).foldr (fun B b => max (uRaw ν K δ P R0 j B) b) 0
      let f2 := fun z : Draw => (split A z).foldr (fun B b => max (prune m (uPr ν K δ m P R0 j) B) b) 0
      have hm1 : Measurable f1 := by
        have hg := measurable_indicator_comp (measurable_uRaw_on ν K hK δ hδ j P.1 R0.1 (A.1 + 1))
          (g := fun B : CellAt (A.1 + 1) => (P.2, R0.2, B))
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        exact measurable_split_eval A hA (fun l => l.foldr (fun B b => max (uRaw ν K δ P R0 j B) b) 0) _ hg rfl
          max (measurable_fst.max measurable_snd)
          (fun B hB => by
            have hmem : B ∈ (fun B : CellAt (A.1 + 1) => (P.2, R0.2, B)) ⁻¹' sqSet3 P.1 R0.1 (A.1 + 1) :=
              ⟨hP, h0, hB⟩
            simp only [List.foldr_cons, List.foldr_nil, Set.indicator_of_mem hmem,
              max_eq_left (uRaw_nonneg ν K δ P R0 j _)])
          (fun B₁ B₂ h1 h2 => by
            have hmem1 : B₁ ∈ (fun B : CellAt (A.1 + 1) => (P.2, R0.2, B)) ⁻¹' sqSet3 P.1 R0.1 (A.1 + 1) :=
              ⟨hP, h0, h1⟩
            have hmem2 : B₂ ∈ (fun B : CellAt (A.1 + 1) => (P.2, R0.2, B)) ⁻¹' sqSet3 P.1 R0.1 (A.1 + 1) :=
              ⟨hP, h0, h2⟩
            simp only [List.foldr_cons, List.foldr_nil, Set.indicator_of_mem hmem1,
              Set.indicator_of_mem hmem2, max_eq_left (uRaw_nonneg ν K δ P R0 j _)])
          (uRaw ν K δ P R0 j A) (by simp [max_eq_left (uRaw_nonneg ν K δ P R0 j A)])
      have hm2 : Measurable f2 := by
        have hg0 := measurable_indicator_comp (measurable_uPr_on ν K hK δ hδ m j P.1 R0.1 (A.1 + 1))
          (g := fun B : CellAt (A.1 + 1) => (P.2, R0.2, B))
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hg := measurable_prune_comp m hg0
        exact measurable_split_eval A hA (fun l => l.foldr (fun B b => max (prune m (uPr ν K δ m P R0 j) B) b) 0) _ hg rfl
          max (measurable_fst.max measurable_snd)
          (fun B hB => by
            have hmem : B ∈ (fun B : CellAt (A.1 + 1) => (P.2, R0.2, B)) ⁻¹' sqSet3 P.1 R0.1 (A.1 + 1) :=
              ⟨hP, h0, hB⟩
            simp only [List.foldr_cons, List.foldr_nil, Set.indicator_of_mem hmem,
              max_eq_left (prune_nonneg m (uPr_nonneg ν K δ m P R0 j) _)]; rfl)
          (fun B₁ B₂ h1 h2 => by
            have hmem1 : B₁ ∈ (fun B : CellAt (A.1 + 1) => (P.2, R0.2, B)) ⁻¹' sqSet3 P.1 R0.1 (A.1 + 1) :=
              ⟨hP, h0, h1⟩
            have hmem2 : B₂ ∈ (fun B : CellAt (A.1 + 1) => (P.2, R0.2, B)) ⁻¹' sqSet3 P.1 R0.1 (A.1 + 1) :=
              ⟨hP, h0, h2⟩
            simp only [List.foldr_cons, List.foldr_nil, Set.indicator_of_mem hmem1,
              Set.indicator_of_mem hmem2, max_eq_left (prune_nonneg m (uPr_nonneg ν K δ m P R0 j) _)]; rfl)
          (prune m (uPr ν K δ m P R0 j) A) (by simp [max_eq_left (prune_nonneg m (uPr_nonneg ν K δ m P R0 j) A)])
      have hbd1 : ∀ z, |f1 z| ≤ 1 := fun z => abs_le.mpr ⟨by
        have : 0 ≤ f1 z := by
          dsimp [f1]; induction split A z with
          | nil => simp
          | cons B l ihl => simp [le_max_of_le_right ihl]
        linarith, by
        dsimp [f1]; induction split A z with
        | nil => simp
        | cons B l ihl => exact max_le (uRaw_le_one ν K δ P R0 j B) ihl⟩
      have hbd2 : ∀ z, |f2 z| ≤ 1 := fun z => abs_le.mpr ⟨by
        have : 0 ≤ f2 z := by
          dsimp [f2]; induction split A z with
          | nil => simp
          | cons B l ihl => simp [le_max_of_le_right ihl]
        linarith, by
        dsimp [f2]; induction split A z with
        | nil => simp
        | cons B l ihl =>
          exact max_le ((prune_le m (uPr_nonneg ν K δ m P R0 j) B).trans (uPr_le_one ν K δ m P R0 j B)) ihl⟩
      have hi1 := integrable_of_bounded (ProbabilityTheory.cond ν {z | hit A z}) hm1 hbd1
      have hi2 := integrable_of_bounded (ProbabilityTheory.cond ν {z | hit A z}) hm2 hbd2
      have hstep : ∫ z, f1 z ∂ProbabilityTheory.cond ν {z | hit A z} -
          ∫ z, f2 z ∂ProbabilityTheory.cond ν {z | hit A z} ≤ ((j + 1 : ℕ) : ℝ) * eps m := by
        rw [← integral_sub hi1 hi2]
        calc ∫ z, (f1 z - f2 z) ∂_ ≤ ∫ _, ((j + 1 : ℕ) : ℝ) * eps m ∂_ :=
              integral_mono (hi1.sub hi2) (integrable_const _) fun z => by
                have hdiff : ∀ B ∈ split A z, uRaw ν K δ P R0 j B - prune m (uPr ν K δ m P R0 j) B ≤
                    ((j + 1 : ℕ) : ℝ) * eps m := fun B hB => by
                  have h1 := ih B ((region_split_subset A z B hB).trans hA)
                  have h2 := sub_prune_le m (u := uPr ν K δ m P R0 j) B
                  push_cast; linarith
                have hfold : ∀ l : List Cell,
                    (∀ B ∈ l, uRaw ν K δ P R0 j B - prune m (uPr ν K δ m P R0 j) B ≤ ((j + 1 : ℕ) : ℝ) * eps m) →
                    l.foldr (fun B b => max (uRaw ν K δ P R0 j B) b) 0 -
                      l.foldr (fun B b => max (prune m (uPr ν K δ m P R0 j) B) b) 0 ≤
                      ((j + 1 : ℕ) : ℝ) * eps m := fun l hl => by
                  induction l with
                  | nil => simp only [List.foldr_nil, sub_self]; exact mul_nonneg (Nat.cast_nonneg _) (eps_pos m).le
                  | cons B l ihl =>
                    simp only [List.foldr_cons]
                    have h1 := hl B (by simp)
                    have h2 := ihl (fun C hC => hl C (by simp [hC]))
                    rcases le_total (uRaw ν K δ P R0 j B) (l.foldr (fun B b => max (uRaw ν K δ P R0 j B) b) 0) with hm | hm
                    · rw [max_eq_right hm]
                      linarith [le_max_right (prune m (uPr ν K δ m P R0 j) B) (l.foldr (fun B b => max (prune m (uPr ν K δ m P R0 j) B) b) 0)]
                    · rw [max_eq_left hm]
                      linarith [le_max_left (prune m (uPr ν K δ m P R0 j) B) (l.foldr (fun B b => max (prune m (uPr ν K δ m P R0 j) B) b) 0)]
                exact hfold (split A z) hdiff
          _ = ((j + 1 : ℕ) : ℝ) * eps m := by simp
      exact hstep
    · have hz : ν {z | hit A z} = 0 := by
        have h1 : ν.real {z | hit A z} = 0 := le_antisymm (le_of_not_gt hp) measureReal_nonneg
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
        exact h1.resolve_right (measure_ne_top ν _)
      change eOp ν A _ - eOp ν A _ ≤ _
      unfold eOp
      rw [cond_eq_zero_of_measure_zero ν hz, integral_zero_measure, integral_zero_measure, sub_self]
      exact mul_nonneg (Nat.cast_nonneg _) (eps_pos m).le

lemma carveRaw_sub_carvePr_le (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (P R : Cell)
    (hP : region P ⊆ region square) (hR : region R ⊆ region square) :
    carveRaw ν K δ P R - carvePr ν K δ m P R ≤ 4 * eps m := by
  simpa [carveRaw, carvePr] using uRaw_sub_uPr_le ν K hK δ hδ m P R hP hR 4 R hR

lemma vRaw_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P : Cell) (k : ℕ) (R : Cell) :
    0 ≤ vRaw ν K δ P k R := by
  induction k generalizing R with
  | zero => exact carveRaw_nonneg ν K δ P R
  | succ k _ => exact le_max_of_le_left (carveRaw_nonneg ν K δ P R)

lemma vRaw_le_pow (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ)
    (P : Cell) (k : ℕ) (R : Cell) : vRaw ν K δ P k R ≤ (2 : ℝ) ^ k := by
  induction k generalizing R with
  | zero => change carveRaw ν K δ P R ≤ 1; exact carveRaw_le_one ν K δ P R
  | succ k ih =>
    refine max_le ((carveRaw_le_one ν K δ P R).trans
      (by exact_mod_cast Nat.one_le_pow (k + 1) 2 (by norm_num))) ?_
    refine eOp_le_const ν (by positivity) fun z => ?_
    have hlen : (split R z).length ≤ 2 := split_length_le_two R z
    have hsum : ∀ l : List Cell, (l.map (vRaw ν K δ P k)).sum ≤ (l.length : ℝ) * (2 : ℝ) ^ k := fun l => by
      induction l with
      | nil => simp
      | cons B l ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [ih B, ihl]
    calc _ ≤ ((split R z).length : ℝ) * (2 : ℝ) ^ k := hsum (split R z)
      _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) := by ring

lemma vRaw_sub_vPr_le (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (hK : MeasurableSet K)
    (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (P : Cell) (hP : region P ⊆ region square)
    (k : ℕ) (R : Cell) (hR : region R ⊆ region square) :
    vRaw ν K δ P k R - vPr ν K δ m P k R ≤ (6 * (2 : ℝ) ^ k - 2) * eps m := by
  induction k generalizing R with
  | zero =>
    have := carveRaw_sub_carvePr_le ν K hK δ hδ m P R hP hR
    change carveRaw ν K δ P R - carvePr ν K δ m P R ≤ (6 * (2 : ℝ) ^ 0 - 2) * eps m
    linarith
  | succ k ih =>
    have hc := carveRaw_sub_carvePr_le ν K hK δ hδ m P R hP hR
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    have hbound : 4 * eps m ≤ (6 * (2 : ℝ) ^ (k + 1) - 2) * eps m := by
      have : (4 : ℝ) ≤ 6 * (2 : ℝ) ^ (k + 1) - 2 := by
        have : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        linarith
      exact mul_le_mul_of_nonneg_right this (eps_pos m).le
    have hgrow : eOp ν R (fun l => (l.map (vRaw ν K δ P k)).sum) -
        eOp ν R (fun l => (l.map (prune m (vPr ν K δ m P k))).sum) ≤
        (6 * (2 : ℝ) ^ (k + 1) - 2) * eps m := by
      by_cases hp : 0 < ν.real {z | hit R z}
      · have : IsProbabilityMeasure (ProbabilityTheory.cond ν {z | hit R z}) :=
          cond_isProb_of_hit_pos ν hp
        let f1 := fun z : Draw => ((split R z).map (vRaw ν K δ P k)).sum
        let f2 := fun z : Draw => ((split R z).map (prune m (vPr ν K δ m P k))).sum
        have hm1 : Measurable f1 := by
          have hg := measurable_indicator_comp (measurable_vRaw_on ν K hK δ hδ k P.1 (R.1 + 1))
            (g := fun B : CellAt (R.1 + 1) => (P.2, B))
            (measurable_const.prodMk measurable_id)
          exact measurable_split_eval R hR (fun l => (l.map (vRaw ν K δ P k)).sum) _ hg rfl
            (· + ·) (measurable_fst.add measurable_snd)
            (fun B hB => by
              have hmem : B ∈ (fun B : CellAt (R.1 + 1) => (P.2, B)) ⁻¹' sqSet2 P.1 (R.1 + 1) := ⟨hP, hB⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                Set.indicator_of_mem hmem])
            (fun B₁ B₂ h1 h2 => by
              have hmem1 : B₁ ∈ (fun B : CellAt (R.1 + 1) => (P.2, B)) ⁻¹' sqSet2 P.1 (R.1 + 1) := ⟨hP, h1⟩
              have hmem2 : B₂ ∈ (fun B : CellAt (R.1 + 1) => (P.2, B)) ⁻¹' sqSet2 P.1 (R.1 + 1) := ⟨hP, h2⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2])
            (vRaw ν K δ P k R) (by simp)
        have hm2 : Measurable f2 := by
          have hg0 := measurable_indicator_comp (measurable_vPr_on ν K hK δ hδ m k P.1 (R.1 + 1))
            (g := fun B : CellAt (R.1 + 1) => (P.2, B))
            (measurable_const.prodMk measurable_id)
          have hg := measurable_prune_comp m hg0
          exact measurable_split_eval R hR (fun l => (l.map (prune m (vPr ν K δ m P k))).sum) _ hg rfl
            (· + ·) (measurable_fst.add measurable_snd)
            (fun B hB => by
              have hmem : B ∈ (fun B : CellAt (R.1 + 1) => (P.2, B)) ⁻¹' sqSet2 P.1 (R.1 + 1) := ⟨hP, hB⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                Set.indicator_of_mem hmem]; rfl)
            (fun B₁ B₂ h1 h2 => by
              have hmem1 : B₁ ∈ (fun B : CellAt (R.1 + 1) => (P.2, B)) ⁻¹' sqSet2 P.1 (R.1 + 1) := ⟨hP, h1⟩
              have hmem2 : B₂ ∈ (fun B : CellAt (R.1 + 1) => (P.2, B)) ⁻¹' sqSet2 P.1 (R.1 + 1) := ⟨hP, h2⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]; rfl)
            (prune m (vPr ν K δ m P k) R) (by simp)
        have hbd1 : ∀ z, |f1 z| ≤ (2 : ℝ) ^ (k + 1) := fun z => by
          have hnn : 0 ≤ f1 z := List.sum_nonneg (by intro y hy; rw [List.mem_map] at hy; obtain ⟨B, _, rfl⟩ := hy; exact vRaw_nonneg ν K δ P k B)
          rw [abs_of_nonneg hnn]
          have hlen := split_length_le_two R z
          dsimp [f1]
          have hsum : ∀ l : List Cell, (∀ B ∈ l, vRaw ν K δ P k B ≤ (2 : ℝ) ^ k) →
              (l.map (vRaw ν K δ P k)).sum ≤ (l.length : ℝ) * (2 : ℝ) ^ k := fun l hl => by
            induction l with
            | nil => simp
            | cons B l ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith [hl B (by simp), ihl (fun C hC => hl C (by simp [hC]))]
          have := hsum (split R z) fun B _ => vRaw_le_pow ν K δ P k B
          calc _ ≤ ((split R z).length : ℝ) * (2 : ℝ) ^ k := this
            _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
            _ = (2 : ℝ) ^ (k + 1) := by ring
        have hbd2 : ∀ z, |f2 z| ≤ (2 : ℝ) ^ (k + 1) := fun z => by
          have hnn : 0 ≤ f2 z := List.sum_nonneg (by intro y hy; rw [List.mem_map] at hy; obtain ⟨B, _, rfl⟩ := hy; exact prune_nonneg m (vPr_nonneg ν K δ m P k) B)
          rw [abs_of_nonneg hnn]
          have hlen := split_length_le_two R z
          dsimp [f2]
          have hsum : ∀ l : List Cell, (∀ B ∈ l, prune m (vPr ν K δ m P k) B ≤ (2 : ℝ) ^ k) →
              (l.map (prune m (vPr ν K δ m P k))).sum ≤ (l.length : ℝ) * (2 : ℝ) ^ k := fun l hl => by
            induction l with
            | nil => simp
            | cons B l ihl =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith [hl B (by simp), ihl (fun C hC => hl C (by simp [hC]))]
          have := hsum (split R z) fun B _ => (prune_le m (vPr_nonneg ν K δ m P k) B).trans (vPr_le_pow ν K δ m P k B)
          calc _ ≤ ((split R z).length : ℝ) * (2 : ℝ) ^ k := this
            _ ≤ 2 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
            _ = (2 : ℝ) ^ (k + 1) := by ring
        have hi1 := integrable_of_bounded (ProbabilityTheory.cond ν {z | hit R z}) hm1 hbd1
        have hi2 := integrable_of_bounded (ProbabilityTheory.cond ν {z | hit R z}) hm2 hbd2
        unfold eOp
        rw [← integral_sub hi1 hi2]
        calc ∫ z, (f1 z - f2 z) ∂_ ≤ ∫ _, (6 * (2 : ℝ) ^ (k + 1) - 2) * eps m ∂_ :=
              integral_mono (hi1.sub hi2) (integrable_const _) fun z => by
                have hdiff : ∀ B ∈ split R z, vRaw ν K δ P k B - prune m (vPr ν K δ m P k) B ≤
                    (6 * (2 : ℝ) ^ k - 1) * eps m := fun B hB => by
                  have h1 := ih B ((region_split_subset R z B hB).trans hR)
                  have h2 := sub_prune_le m (u := vPr ν K δ m P k) B
                  linarith
                have hsum : ∀ l : List Cell, l.length ≤ 2 →
                    (∀ B ∈ l, vRaw ν K δ P k B - prune m (vPr ν K δ m P k) B ≤ (6 * (2 : ℝ) ^ k - 1) * eps m) →
                    (l.map (vRaw ν K δ P k)).sum - (l.map (prune m (vPr ν K δ m P k))).sum ≤
                      (l.length : ℝ) * ((6 * (2 : ℝ) ^ k - 1) * eps m) := fun l _ hl => by
                  induction l with
                  | nil => simp
                  | cons B l ihl =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                    linarith [hl B (by simp), ihl (by simp at *; omega) (fun C hC => hl C (by simp [hC]))]
                have hpos : 0 ≤ (6 * (2 : ℝ) ^ k - 1) * eps m := mul_nonneg (by linarith) (eps_pos m).le
                calc f1 z - f2 z
                    ≤ ((split R z).length : ℝ) * ((6 * (2 : ℝ) ^ k - 1) * eps m) :=
                      hsum (split R z) (split_length_le_two R z) hdiff
                  _ ≤ 2 * ((6 * (2 : ℝ) ^ k - 1) * eps m) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast split_length_le_two R z) hpos
                  _ = (6 * (2 : ℝ) ^ (k + 1) - 2) * eps m := by ring
          _ = (6 * (2 : ℝ) ^ (k + 1) - 2) * eps m := by simp
      · have hz : ν {z | hit R z} = 0 := by
          have h1 : ν.real {z | hit R z} = 0 := le_antisymm (le_of_not_gt hp) measureReal_nonneg
          rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h1
          exact h1.resolve_right (measure_ne_top ν _)
        unfold eOp
        rw [cond_eq_zero_of_measure_zero ν hz, integral_zero_measure, integral_zero_measure, sub_self]
        exact (mul_nonneg (by norm_num) (eps_pos m).le).trans hbound
    show max (carveRaw ν K δ P R) _ - max (carvePr ν K δ m P R) _ ≤ _
    rcases le_total (carveRaw ν K δ P R) (eOp ν R fun l => (l.map (vRaw ν K δ P k)).sum) with hm | hm
    · rw [max_eq_right hm]
      linarith [le_max_right (carvePr ν K δ m P R) (eOp ν R fun l => (l.map (prune m (vPr ν K δ m P k))).sum)]
    · rw [max_eq_left hm]
      linarith [le_max_left (carvePr ν K δ m P R) (eOp ν R fun l => (l.map (prune m (vPr ν K δ m P k))).sum)]

lemma vRaw_eq_grow_iter (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (P : Cell) (k : ℕ) :
    vRaw ν K δ P k =
      (fun (v : Cell → ℝ) R => max (carveRaw ν K δ P R) (eOp ν R fun l => (l.map v).sum))^[k]
        (carveRaw ν K δ P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

lemma five_half_le_vPr_self (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    {P : Cell} (hPK : P ∈ K) (hPsq : region P ⊆ region square) :
    (5 : ℝ) / 2 ≤ vPr ν K δ m P m P := by
  have h1 : (3 : ℝ) ≤ vRaw ν K δ P m P := hgrow P hPK
  have h2 := vRaw_sub_vPr_le ν K hK δ hδ m P hPsq m P hPsq
  have h3 : (6 * (2 : ℝ) ^ m - 2) * eps m ≤ 1 / 2 := by
    unfold eps
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc (6 * (2 : ℝ) ^ m - 2) * (1 / (12 * (2 : ℝ) ^ m))
        ≤ (6 * (2 : ℝ) ^ m) * (1 / (12 * (2 : ℝ) ^ m)) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp; ring
  linarith

lemma hit_pos_of_eOp_ge_eps (ν : Measure Draw) [IsProbabilityMeasure ν] {m : ℕ}
    {R : Cell} {f : List Cell → ℝ} (h : eps m ≤ eOp ν R f) :
    0 < ν.real {z | hit R z} :=
  hit_pos_of_eOp_ne_zero ν (ne_of_gt ((eps_pos m).trans_le h))

lemma hit_pos_of_uPr_ge_eps (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ)
    (m : ℕ) (P R0 R : Cell) (j : ℕ) (h : eps m ≤ uPr ν K δ m P R0 (j + 1) R) :
    0 < ν.real {z | hit R z} :=
  hit_pos_of_eOp_ge_eps ν h

lemma hit_pos_of_vPr_ge_eps (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ)
    (m : ℕ) (P R : Cell) (k : ℕ) (h : eps m ≤ vPr ν K δ m P k R) :
    0 < ν.real {z | hit R z} := by
  cases k with
  | zero => exact hit_pos_of_uPr_ge_eps ν K δ m P R R 3 h
  | succ k =>
    rcases le_max_iff.mp h with hc | hg
    · exact hit_pos_of_uPr_ge_eps ν K δ m P R R 3 hc
    · exact hit_pos_of_eOp_ge_eps ν hg

lemma diam_pos_of_hit_pos (ν : Measure Draw) [IsProbabilityMeasure ν] {R : Cell}
    (hR : region R ⊆ region square) (hp : 0 < ν.real {z | hit R z}) :
    0 < Metric.diam (region R) := by
  have hne : {z : Draw | hit R z}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    simp [he] at hp
  obtain ⟨z, hz⟩ := hne
  exact diam_pos_of_hit hR hz

lemma nonempty_of_hit_pos (ν : Measure Draw) [IsProbabilityMeasure ν] {R : Cell}
    (hp : 0 < ν.real {z | hit R z}) : (region R).Nonempty := by
  have hne : {z : Draw | hit R z}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    simp [he] at hp
  obtain ⟨z, hz⟩ := hne
  exact nonempty_of_hit hz

end PrunedOps

/-! ### Section 4: Direct Finite-Horizon Branching Mass (`WFin`, `XFin`) -/

section FiniteHorizon

def carveMassWith (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) (P R0 : Cell) : ℕ → Cell → ℕ → Stream → ℝ
  | 0, R, T, ω => if goodChild K δ P R0 R then cont R T ω else 0
  | j + 1, R, 0, _ => 0
  | j + 1, R, T + 1, ω =>
    if uPr ν K δ m P R0 (j + 1) R < eps m then 0
    else if ¬ hit R (ω 0) then carveMassWith ν K δ m cont P R0 (j + 1) R T (tailStream ω)
    else match bestChild m (uPr ν K δ m P R0 j) R (ω 0) with
      | none => 0
      | some A => carveMassWith ν K δ m cont P R0 j A T (tailStream ω)

def growMassWith (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) (P : Cell) : ℕ → Cell → ℕ → Stream → ℝ
  | _, _, 0, _ => 0
  | k, R, T + 1, ω =>
    if vPr ν K δ m P k R < eps m then 0
    else if ¬ hit R (ω 0) then growMassWith ν K δ m cont P k R T (tailStream ω)
    else match k with
      | 0 => match bestChild m (uPr ν K δ m P R 3) R (ω 0) with
        | none => 0
        | some A => carveMassWith ν K δ m cont P R 3 A T (tailStream ω)
      | k' + 1 =>
        if eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R then
          match bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => 0
          | some A => carveMassWith ν K δ m cont P R 3 A T (tailStream ω)
        else
          let l := split R (ω 0)
          (if h0 : 0 < l.length then
            if eps m ≤ vPr ν K δ m P k' l[0] then growMassWith ν K δ m cont P k' l[0] T (tailStream ω) else 0
           else 0) +
          (if h1 : 1 < l.length then
            if eps m ≤ vPr ν K δ m P k' l[1] then growMassWith ν K δ m cont P k' l[1] T (tailStream ω) else 0
           else 0)

def slotGrowMassWith (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) (P : Cell) (i : ℕ) : ℕ → Cell → ℕ → ℕ → Stream → ℝ
  | _, _, _, 0, _ => 0
  | k, R, slot, T + 1, ω =>
    if vPr ν K δ m P k R < eps m then 0
    else if ¬ hit R (ω 0) then slotGrowMassWith ν K δ m cont P i k R slot T (tailStream ω)
    else match k with
      | 0 => if i = slot then
          match bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => 0
          | some A => carveMassWith ν K δ m cont P R 3 A T (tailStream ω)
        else 0
      | k' + 1 =>
        if eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R then
          if i = slot * 2 ^ (k' + 1) then
            match bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => 0
            | some A => carveMassWith ν K δ m cont P R 3 A T (tailStream ω)
          else 0
        else
          let l := split R (ω 0)
          (if h0 : 0 < l.length then
            if eps m ≤ vPr ν K δ m P k' l[0] then
              slotGrowMassWith ν K δ m cont P i k' l[0] (2 * slot) T (tailStream ω)
            else 0
           else 0) +
          (if h1 : 1 < l.length then
            if eps m ≤ vPr ν K δ m P k' l[1] then
              slotGrowMassWith ν K δ m cont P i k' l[1] (2 * slot + 1) T (tailStream ω)
            else 0
           else 0)

def WFin (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) : ℕ → Cell → ℕ → Stream → ℝ
  | 0, _, _, _ => 1
  | n + 1, P, T, ω =>
    if 2 ≤ vPr ν K δ m P m P then
      (vPr ν K δ m P m P)⁻¹ * growMassWith ν K δ m (WFin ν K δ m n) P m P T ω
    else 0

def XFin (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (n : ℕ) (P : Cell) (i : ℕ)
    (T : ℕ) (ω : Stream) : ℝ :=
  if 2 ≤ vPr ν K δ m P m P then
    (vPr ν K δ m P m P)⁻¹ * slotGrowMassWith ν K δ m (WFin ν K δ m n) P i m P 0 T ω
  else 0

lemma carveMassWith_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} (hc : ∀ R T ω, 0 ≤ cont R T ω)
    (P R0 : Cell) (j : ℕ) (R : Cell) (T : ℕ) (ω : Stream) :
    0 ≤ carveMassWith ν K δ m cont P R0 j R T ω := by
  induction T generalizing j R ω with
  | zero =>
    cases j with
    | zero => unfold carveMassWith; split_ifs; exact hc R 0 ω; exact le_rfl
    | succ j => exact le_rfl
  | succ T ih =>
    cases j with
    | zero => unfold carveMassWith; split_ifs; exact hc R (T + 1) ω; exact le_rfl
    | succ j =>
      unfold carveMassWith
      by_cases h1 : uPr ν K δ m P R0 (j + 1) R < eps m
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : ¬ hit R (ω 0)
        · rw [if_pos h2]; exact ih (j + 1) R (tailStream ω)
        · rw [if_neg h2]
          cases bestChild m (uPr ν K δ m P R0 j) R (ω 0) with
          | none => exact le_rfl
          | some A => exact ih j A (tailStream ω)

lemma growMassWith_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} (hc : ∀ R T ω, 0 ≤ cont R T ω)
    (P : Cell) (k : ℕ) (R : Cell) (T : ℕ) (ω : Stream) :
    0 ≤ growMassWith ν K δ m cont P k R T ω := by
  induction T generalizing k R ω with
  | zero => exact le_rfl
  | succ T ih =>
    unfold growMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2]; exact ih k R (tailStream ω)
      · rw [if_neg h2]
        cases k with
        | zero =>
          cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => exact le_rfl
          | some A => exact carveMassWith_nonneg ν K δ m hc P R 3 A T (tailStream ω)
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg]
            cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => exact le_rfl
            | some A => exact carveMassWith_nonneg ν K δ m hc P R 3 A T (tailStream ω)
          · rw [if_neg hcg]
            refine add_nonneg ?_ ?_
            · split_ifs
              · exact ih k' _ (tailStream ω)
              · exact le_rfl
              · exact le_rfl
            · split_ifs
              · exact ih k' _ (tailStream ω)
              · exact le_rfl
              · exact le_rfl

lemma slotGrowMassWith_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} (hc : ∀ R T ω, 0 ≤ cont R T ω)
    (P : Cell) (i k : ℕ) (R : Cell) (slot T : ℕ) (ω : Stream) :
    0 ≤ slotGrowMassWith ν K δ m cont P i k R slot T ω := by
  induction T generalizing k R slot ω with
  | zero => exact le_rfl
  | succ T ih =>
    unfold slotGrowMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2]; exact ih k R slot (tailStream ω)
      · rw [if_neg h2]
        cases k with
        | zero =>
          by_cases hi : i = slot
          · rw [if_pos hi]
            cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => exact le_rfl
            | some A => exact carveMassWith_nonneg ν K δ m hc P R 3 A T (tailStream ω)
          · rw [if_neg hi]
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg]
            by_cases hi : i = slot * 2 ^ (k' + 1)
            · rw [if_pos hi]
              cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
              | none => exact le_rfl
              | some A => exact carveMassWith_nonneg ν K δ m hc P R 3 A T (tailStream ω)
            · rw [if_neg hi]
          · rw [if_neg hcg]
            refine add_nonneg ?_ ?_
            · split_ifs
              · exact ih k' _ (2 * slot) (tailStream ω)
              · exact le_rfl
              · exact le_rfl
            · split_ifs
              · exact ih k' _ (2 * slot + 1) (tailStream ω)
              · exact le_rfl
              · exact le_rfl

lemma WFin_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (T : ℕ) (ω : Stream) :
    0 ≤ WFin ν K δ m n P T ω := by
  induction n generalizing P T ω with
  | zero => exact zero_le_one
  | succ n ih =>
    unfold WFin
    split_ifs with h
    · exact mul_nonneg (inv_nonneg.mpr (by linarith))
        (growMassWith_nonneg ν K δ m (fun R T ω => ih R T ω) P m P T ω)
    · exact le_rfl

lemma XFin_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i T : ℕ) (ω : Stream) :
    0 ≤ XFin ν K δ m n P i T ω := by
  unfold XFin
  split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) P i m P 0 T ω)
  · exact le_rfl

/-! ### Monotonicity in `T` -/

lemma carveMassWith_mono (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ}
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω)
    (hc_mono : ∀ R T ω, cont R T ω ≤ cont R (T + 1) ω)
    (P R0 : Cell) (j : ℕ) (R : Cell) (T : ℕ) (ω : Stream) :
    carveMassWith ν K δ m cont P R0 j R T ω ≤ carveMassWith ν K δ m cont P R0 j R (T + 1) ω := by
  induction T generalizing j R ω with
  | zero =>
    cases j with
    | zero => unfold carveMassWith; split_ifs; exact hc_mono R 0 ω; exact le_rfl
    | succ j => exact carveMassWith_nonneg ν K δ m hc_nn P R0 (j + 1) R 1 ω
  | succ T ih =>
    cases j with
    | zero => unfold carveMassWith; split_ifs; exact hc_mono R (T + 1) ω; exact le_rfl
    | succ j =>
      unfold carveMassWith
      by_cases h1 : uPr ν K δ m P R0 (j + 1) R < eps m
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : ¬ hit R (ω 0)
        · rw [if_pos h2, if_pos h2]; exact ih (j + 1) R (tailStream ω)
        · rw [if_neg h2, if_neg h2]
          cases bestChild m (uPr ν K δ m P R0 j) R (ω 0) with
          | none => exact le_rfl
          | some A => exact ih j A (tailStream ω)

lemma growMassWith_mono (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ}
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω)
    (hc_mono : ∀ R T ω, cont R T ω ≤ cont R (T + 1) ω)
    (P : Cell) (k : ℕ) (R : Cell) (T : ℕ) (ω : Stream) :
    growMassWith ν K δ m cont P k R T ω ≤ growMassWith ν K δ m cont P k R (T + 1) ω := by
  induction T generalizing k R ω with
  | zero => exact growMassWith_nonneg ν K δ m hc_nn P k R 1 ω
  | succ T ih =>
    unfold growMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2, if_pos h2]; exact ih k R (tailStream ω)
      · rw [if_neg h2, if_neg h2]
        cases k with
        | zero =>
          cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => exact le_rfl
          | some A => exact carveMassWith_mono ν K δ m hc_nn hc_mono P R 3 A T (tailStream ω)
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg, if_pos hcg]
            cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => exact le_rfl
            | some A => exact carveMassWith_mono ν K δ m hc_nn hc_mono P R 3 A T (tailStream ω)
          · rw [if_neg hcg, if_neg hcg]
            refine add_le_add ?_ ?_
            · split_ifs
              · exact ih k' _ (tailStream ω)
              · exact le_rfl
              · exact le_rfl
            · split_ifs
              · exact ih k' _ (tailStream ω)
              · exact le_rfl
              · exact le_rfl

lemma slotGrowMassWith_mono (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ}
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω)
    (hc_mono : ∀ R T ω, cont R T ω ≤ cont R (T + 1) ω)
    (P : Cell) (i k : ℕ) (R : Cell) (slot T : ℕ) (ω : Stream) :
    slotGrowMassWith ν K δ m cont P i k R slot T ω ≤
      slotGrowMassWith ν K δ m cont P i k R slot (T + 1) ω := by
  induction T generalizing k R slot ω with
  | zero => exact slotGrowMassWith_nonneg ν K δ m hc_nn P i k R slot 1 ω
  | succ T ih =>
    unfold slotGrowMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2, if_pos h2]; exact ih k R slot (tailStream ω)
      · rw [if_neg h2, if_neg h2]
        cases k with
        | zero =>
          by_cases hi : i = slot
          · rw [if_pos hi, if_pos hi]
            cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => exact le_rfl
            | some A => exact carveMassWith_mono ν K δ m hc_nn hc_mono P R 3 A T (tailStream ω)
          · rw [if_neg hi, if_neg hi]
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg, if_pos hcg]
            by_cases hi : i = slot * 2 ^ (k' + 1)
            · rw [if_pos hi, if_pos hi]
              cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
              | none => exact le_rfl
              | some A => exact carveMassWith_mono ν K δ m hc_nn hc_mono P R 3 A T (tailStream ω)
            · rw [if_neg hi, if_neg hi]
          · rw [if_neg hcg, if_neg hcg]
            refine add_le_add ?_ ?_
            · split_ifs
              · exact ih k' _ (2 * slot) (tailStream ω)
              · exact le_rfl
              · exact le_rfl
            · split_ifs
              · exact ih k' _ (2 * slot + 1) (tailStream ω)
              · exact le_rfl
              · exact le_rfl

lemma WFin_mono (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) :
    Monotone (fun T => WFin ν K δ m n P T) := by
  apply monotone_nat_of_le_succ
  intro T ω
  induction n generalizing P T ω with
  | zero => exact le_rfl
  | succ n ih =>
    unfold WFin
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left
        (growMassWith_mono ν K δ m (WFin_nonneg ν K δ m n)
          (fun R T' ω' => ih R T' ω') P m P T ω)
        (inv_nonneg.mpr (by linarith))
    · exact le_rfl

lemma XFin_mono (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i : ℕ) :
    Monotone (fun T => XFin ν K δ m n P i T) := by
  apply monotone_nat_of_le_succ
  intro T ω
  unfold XFin
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left
      (slotGrowMassWith_mono ν K δ m (WFin_nonneg ν K δ m n)
        (fun R T' ω' => WFin_mono ν K δ m n R (Nat.le_succ T') ω') P i m P 0 T ω)
      (inv_nonneg.mpr (by linarith))
  · exact le_rfl

/-! ### Uniform upper bounds -/

lemma carveMassWith_le (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ R T ω, cont R T ω ≤ M)
    (P R0 : Cell) (j : ℕ) (R : Cell) (T : ℕ) (ω : Stream) :
    carveMassWith ν K δ m cont P R0 j R T ω ≤ M := by
  induction T generalizing j R ω with
  | zero =>
    cases j with
    | zero => unfold carveMassWith; split_ifs; exact hc R 0 ω; exact hM
    | succ j => exact hM
  | succ T ih =>
    cases j with
    | zero => unfold carveMassWith; split_ifs; exact hc R (T + 1) ω; exact hM
    | succ j =>
      unfold carveMassWith
      by_cases h1 : uPr ν K δ m P R0 (j + 1) R < eps m
      · rw [if_pos h1]; exact hM
      · rw [if_neg h1]
        by_cases h2 : ¬ hit R (ω 0)
        · rw [if_pos h2]; exact ih (j + 1) R (tailStream ω)
        · rw [if_neg h2]
          cases bestChild m (uPr ν K δ m P R0 j) R (ω 0) with
          | none => exact hM
          | some A => exact ih j A (tailStream ω)

lemma growMassWith_le (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ R T ω, cont R T ω ≤ M)
    (P : Cell) (k : ℕ) (R : Cell) (T : ℕ) (ω : Stream) :
    growMassWith ν K δ m cont P k R T ω ≤ (2 : ℝ) ^ k * M := by
  induction T generalizing k R ω with
  | zero => exact mul_nonneg (by positivity) hM
  | succ T ih =>
    unfold growMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1]; exact mul_nonneg (by positivity) hM
    · rw [if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2]; exact ih k R (tailStream ω)
      · rw [if_neg h2]
        cases k with
        | zero =>
          simp only [pow_zero, one_mul]
          cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => exact hM
          | some A => exact carveMassWith_le ν K δ m hM hc P R 3 A T (tailStream ω)
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg]
            calc _ ≤ M := by
                  cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
                  | none => exact hM
                  | some A => exact carveMassWith_le ν K δ m hM hc P R 3 A T (tailStream ω)
              _ ≤ (2 : ℝ) ^ (k' + 1) * M := le_mul_of_one_le_left hM
                  (by exact_mod_cast Nat.one_le_pow (k' + 1) 2 (by norm_num))
          · rw [if_neg hcg]
            have hl : (if h0 : 0 < (split R (ω 0)).length then
                if eps m ≤ vPr ν K δ m P k' (split R (ω 0))[0] then
                  growMassWith ν K δ m cont P k' (split R (ω 0))[0] T (tailStream ω)
                else 0 else 0) ≤ (2 : ℝ) ^ k' * M := by
              split_ifs
              · exact ih k' _ (tailStream ω)
              · exact mul_nonneg (by positivity) hM
              · exact mul_nonneg (by positivity) hM
            have hr : (if h1 : 1 < (split R (ω 0)).length then
                if eps m ≤ vPr ν K δ m P k' (split R (ω 0))[1] then
                  growMassWith ν K δ m cont P k' (split R (ω 0))[1] T (tailStream ω)
                else 0 else 0) ≤ (2 : ℝ) ^ k' * M := by
              split_ifs
              · exact ih k' _ (tailStream ω)
              · exact mul_nonneg (by positivity) hM
              · exact mul_nonneg (by positivity) hM
            calc _ ≤ (2 : ℝ) ^ k' * M + (2 : ℝ) ^ k' * M := add_le_add hl hr
              _ = (2 : ℝ) ^ (k' + 1) * M := by ring

lemma WFin_le (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (T : ℕ) (ω : Stream) :
    WFin ν K δ m n P T ω ≤ ((2 : ℝ) ^ m) ^ n := by
  induction n generalizing P T ω with
  | zero => simp [WFin]
  | succ n ih =>
    unfold WFin
    split_ifs with h
    · have hinv : (vPr ν K δ m P m P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hg := growMassWith_le ν K δ m (by positivity) (fun R T' ω' => ih R T' ω') P m P T ω
      calc (vPr ν K δ m P m P)⁻¹ * growMassWith ν K δ m (WFin ν K δ m n) P m P T ω
          ≤ 1 * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ n) :=
            mul_le_mul hinv hg (growMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) P m P T ω) zero_le_one
        _ = ((2 : ℝ) ^ m) ^ (n + 1) := by ring
    · positivity

/-! ### Slot decomposition and `slotGrowMassWith ≤ growMassWith` -/

lemma slotGrowMassWith_zero_of_not_mem (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) (P : Cell) (i k : ℕ) (R : Cell) (slot T : ℕ) (ω : Stream)
    (h : ¬ (slot * 2 ^ k ≤ i ∧ i < (slot + 1) * 2 ^ k)) :
    slotGrowMassWith ν K δ m cont P i k R slot T ω = 0 := by
  induction T generalizing k R slot ω with
  | zero => rfl
  | succ T ih =>
    unfold slotGrowMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2]; exact ih k R slot (tailStream ω) h
      · rw [if_neg h2]
        cases k with
        | zero =>
          have hne : i ≠ slot := by simp at h; omega
          simp [hne]
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg]
            have hne : i ≠ slot * 2 ^ (k' + 1) := by
              intro heq; apply h; subst heq; constructor
              · exact le_rfl
              · have : 0 < 2 ^ (k' + 1) := by positivity
                nlinarith
            simp [hne]
          · rw [if_neg hcg]
            have hl : ¬ (2 * slot * 2 ^ k' ≤ i ∧ i < (2 * slot + 1) * 2 ^ k') := by
              intro ⟨a, b⟩; apply h; rw [Nat.pow_succ]; constructor <;> nlinarith
            have hr : ¬ ((2 * slot + 1) * 2 ^ k' ≤ i ∧ i < (2 * slot + 1 + 1) * 2 ^ k') := by
              intro ⟨a, b⟩; apply h; rw [Nat.pow_succ]; constructor <;> nlinarith
            have h0_eq : (if h0 : 0 < (split R (ω 0)).length then
                if eps m ≤ vPr ν K δ m P k' (split R (ω 0))[0] then
                  slotGrowMassWith ν K δ m cont P i k' (split R (ω 0))[0] (2 * slot) T (tailStream ω)
                else 0 else 0) = 0 := by
              split_ifs
              · exact ih k' _ (2 * slot) (tailStream ω) hl
              · rfl
              · rfl
            have h1_eq : (if h1 : 1 < (split R (ω 0)).length then
                if eps m ≤ vPr ν K δ m P k' (split R (ω 0))[1] then
                  slotGrowMassWith ν K δ m cont P i k' (split R (ω 0))[1] (2 * slot + 1) T (tailStream ω)
                else 0 else 0) = 0 := by
              split_ifs
              · exact ih k' _ (2 * slot + 1) (tailStream ω) hr
              · rfl
              · rfl
            rw [h0_eq, h1_eq, add_zero]

lemma sum_slotGrowMassWith (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) (P : Cell) (k : ℕ) (R : Cell) (slot T : ℕ) (ω : Stream)
    (S : Finset ℕ) (hS : ∀ i, slot * 2 ^ k ≤ i ∧ i < (slot + 1) * 2 ^ k → i ∈ S) :
    ∑ i ∈ S, slotGrowMassWith ν K δ m cont P i k R slot T ω =
      growMassWith ν K δ m cont P k R T ω := by
  induction T generalizing k R slot ω with
  | zero => simp [slotGrowMassWith, growMassWith]
  | succ T ih =>
    unfold slotGrowMassWith growMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · simp [h1]
    · simp only [h1, if_false]
      by_cases h2 : ¬ hit R (ω 0)
      · simp only [h2] ; exact ih k R slot (tailStream ω) hS
      · simp only [h2, if_false]
        cases k with
        | zero =>
          have hmem : slot ∈ S := hS slot (by simp)
          rw [Finset.sum_eq_single slot]
          · simp
          · intro i _ hne; simp [hne]
          · intro hn; exact absurd hmem hn
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · simp only [hcg, if_true]
            have hmem : slot * 2 ^ (k' + 1) ∈ S :=
              hS _ ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self slot) (by positivity)⟩
            rw [Finset.sum_eq_single (slot * 2 ^ (k' + 1))]
            · simp
            · intro i _ hne; simp [hne]
            · intro hn; exact absurd hmem hn
          · simp only [hcg, if_false, Finset.sum_add_distrib]
            have hS0 : ∀ i, 2 * slot * 2 ^ k' ≤ i ∧ i < (2 * slot + 1) * 2 ^ k' → i ∈ S := fun i ⟨a, b⟩ =>
              hS i ⟨by rw [Nat.pow_succ]; nlinarith, by rw [Nat.pow_succ]; nlinarith⟩
            have hS1 : ∀ i, (2 * slot + 1) * 2 ^ k' ≤ i ∧ i < (2 * slot + 1 + 1) * 2 ^ k' → i ∈ S := fun i ⟨a, b⟩ =>
              hS i ⟨by rw [Nat.pow_succ]; nlinarith, by rw [Nat.pow_succ]; nlinarith⟩
            congr 1
            · split_ifs
              · exact ih k' _ (2 * slot) (tailStream ω) hS0
              · simp
              · simp
            · split_ifs
              · exact ih k' _ (2 * slot + 1) (tailStream ω) hS1
              · simp
              · simp

lemma sum_XFin_eq_WFin (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell)
    (T : ℕ) (ω : Stream) :
    ∑ i ∈ Finset.range (2 ^ m), XFin ν K δ m n P i T ω = WFin ν K δ m (n + 1) P T ω := by
  unfold XFin WFin
  split_ifs with h
  · rw [← Finset.mul_sum]
    congr 1
    exact sum_slotGrowMassWith ν K δ m (WFin ν K δ m n) P m P 0 T ω (Finset.range (2 ^ m))
      fun i ⟨_, hi⟩ => Finset.mem_range.mpr (by simpa using hi)
  · simp

lemma slotGrowMassWith_le_growMassWith (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} (hc : ∀ R T ω, 0 ≤ cont R T ω)
    (P : Cell) (i k : ℕ) (R : Cell) (slot T : ℕ) (ω : Stream) :
    slotGrowMassWith ν K δ m cont P i k R slot T ω ≤ growMassWith ν K δ m cont P k R T ω := by
  induction T generalizing k R slot ω with
  | zero => exact le_rfl
  | succ T ih =>
    unfold slotGrowMassWith growMassWith
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2, if_pos h2]; exact ih k R slot (tailStream ω)
      · rw [if_neg h2, if_neg h2]
        cases k with
        | zero =>
          by_cases hi : i = slot
          · rw [if_pos hi]
          · rw [if_neg hi]
            cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => exact le_rfl
            | some A => exact carveMassWith_nonneg ν K δ m hc P R 3 A T (tailStream ω)
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg, if_pos hcg]
            by_cases hi : i = slot * 2 ^ (k' + 1)
            · rw [if_pos hi]
            · rw [if_neg hi]
              cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
              | none => exact le_rfl
              | some A => exact carveMassWith_nonneg ν K δ m hc P R 3 A T (tailStream ω)
          · rw [if_neg hcg, if_neg hcg]
            refine add_le_add ?_ ?_
            · split_ifs
              · exact ih k' _ (2 * slot) (tailStream ω)
              · exact le_rfl
              · exact le_rfl
            · split_ifs
              · exact ih k' _ (2 * slot + 1) (tailStream ω)
              · exact le_rfl
              · exact le_rfl

lemma XFin_le (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i T : ℕ) (ω : Stream) :
    XFin ν K δ m n P i T ω ≤ ((2 : ℝ) ^ m) ^ (n + 1) := by
  have hle : XFin ν K δ m n P i T ω ≤ WFin ν K δ m (n + 1) P T ω := by
    unfold XFin WFin
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left
        (slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) P i m P 0 T ω)
        (inv_nonneg.mpr (by linarith))
    · exact le_rfl
  exact hle.trans (WFin_le ν K δ m (n + 1) P T ω)

/-! ### Support in `live n` -/

lemma cells_mem_of_split_mem {ω : Stream} {t : ℕ} {R A : Cell}
    (hR : R ∈ cells ω t) (hA : A ∈ split R (ω t)) : A ∈ cells ω (t + 1) := by
  rw [cells, List.mem_flatMap]
  exact ⟨R, hR, hA⟩

lemma cells_mem_self_of_not_hit {ω : Stream} {t : ℕ} {R : Cell}
    (hR : R ∈ cells ω t) (hh : ¬ hit R (ω t)) : R ∈ cells ω (t + 1) :=
  cells_mem_of_split_mem hR (by rw [split_eq_self hh]; simp)

lemma carveMassWith_live (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} {N : ℕ}
    (hcont : ∀ A T ω ω0 t0, (∀ t, ω t = ω0 (t0 + t)) → A ∈ cells ω0 t0 →
      0 < cont A T ω → cells ω0 (t0 + N) ≠ [])
    (P R0 : Cell) (j : ℕ) (R : Cell) (T : ℕ) (ω ω0 : Stream) (t0 : ℕ)
    (hω : ∀ t, ω t = ω0 (t0 + t)) (hR : R ∈ cells ω0 t0)
    (hpos : 0 < carveMassWith ν K δ m cont P R0 j R T ω) :
    cells ω0 (t0 + j + N) ≠ [] := by
  induction T generalizing j R ω t0 with
  | zero =>
    cases j with
    | zero =>
      unfold carveMassWith at hpos
      split_ifs at hpos with hg
      · simpa using hcont R 0 ω ω0 t0 hω hR hpos
      · exact absurd hpos (lt_irrefl 0)
    | succ j => exact absurd hpos (lt_irrefl 0)
  | succ T ih =>
    cases j with
    | zero =>
      unfold carveMassWith at hpos
      split_ifs at hpos with hg
      · simpa using hcont R (T + 1) ω ω0 t0 hω hR hpos
      · exact absurd hpos (lt_irrefl 0)
    | succ j =>
      unfold carveMassWith at hpos
      have h0eq : ω 0 = ω0 t0 := by simpa using hω 0
      by_cases h1 : uPr ν K δ m P R0 (j + 1) R < eps m
      · rw [if_pos h1] at hpos; exact absurd hpos (lt_irrefl 0)
      · rw [if_neg h1] at hpos
        by_cases h2 : ¬ hit R (ω 0)
        · rw [if_pos h2] at hpos
          have hω' : ∀ t, tailStream ω t = ω0 (t0 + 1 + t) := fun t => by
            change ω (t + 1) = _; rw [hω (t + 1)]; congr 1; omega
          have hR' : R ∈ cells ω0 (t0 + 1) :=
            cells_mem_self_of_not_hit hR (by rwa [← h0eq])
          have hres := ih (j + 1) R (tailStream ω) (t0 + 1) hω' hR' hpos
          have hle : t0 + (j + 1) + N ≤ t0 + 1 + (j + 1) + N := by omega
          exact OMA.R_mo_95052_R1.decreasing hle hres
        · rw [if_neg h2] at hpos
          cases hbc : bestChild m (uPr ν K δ m P R0 j) R (ω 0) with
          | none => rw [hbc] at hpos; exact absurd hpos (lt_irrefl 0)
          | some A =>
            rw [hbc] at hpos
            have hmem : A ∈ split R (ω0 t0) := by
              have := (bestChild_mem_split hbc).1
              rwa [h0eq] at this
            have hA : A ∈ cells ω0 (t0 + 1) := cells_mem_of_split_mem hR hmem
            have hω' : ∀ t, tailStream ω t = ω0 (t0 + 1 + t) := fun t => by
              change ω (t + 1) = _; rw [hω (t + 1)]; congr 1; omega
            have hres := ih j A (tailStream ω) (t0 + 1) hω' hA hpos
            have heq : t0 + 1 + j + N = t0 + (j + 1) + N := by omega
            rwa [heq] at hres

lemma growMassWith_live (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    {cont : Cell → ℕ → Stream → ℝ} {N : ℕ}
    (hcont : ∀ A T ω ω0 t0, (∀ t, ω t = ω0 (t0 + t)) → A ∈ cells ω0 t0 →
      0 < cont A T ω → cells ω0 (t0 + N) ≠ [])
    (P : Cell) (k : ℕ) (R : Cell) (T : ℕ) (ω ω0 : Stream) (t0 : ℕ)
    (hω : ∀ t, ω t = ω0 (t0 + t)) (hR : R ∈ cells ω0 t0)
    (hpos : 0 < growMassWith ν K δ m cont P k R T ω) :
    cells ω0 (t0 + 1 + N) ≠ [] := by
  induction T generalizing k R ω t0 with
  | zero => exact absurd hpos (lt_irrefl 0)
  | succ T ih =>
    unfold growMassWith at hpos
    have h0eq : ω 0 = ω0 t0 := by simpa using hω 0
    by_cases h1 : vPr ν K δ m P k R < eps m
    · rw [if_pos h1] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [if_neg h1] at hpos
      by_cases h2 : ¬ hit R (ω 0)
      · rw [if_pos h2] at hpos
        have hω' : ∀ t, tailStream ω t = ω0 (t0 + 1 + t) := fun t => by
          change ω (t + 1) = _; rw [hω (t + 1)]; congr 1; omega
        have hR' : R ∈ cells ω0 (t0 + 1) :=
          cells_mem_self_of_not_hit hR (by rwa [← h0eq])
        exact OMA.R_mo_95052_R1.decreasing (by omega : t0 + 1 + N ≤ t0 + 1 + 1 + N)
          (ih k R (tailStream ω) (t0 + 1) hω' hR' hpos)
      · rw [if_neg h2] at hpos
        have hω' : ∀ t, tailStream ω t = ω0 (t0 + 1 + t) := fun t => by
          change ω (t + 1) = _; rw [hω (t + 1)]; congr 1; omega
        cases k with
        | zero =>
          dsimp only at hpos
          cases hbc : bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => rw [hbc] at hpos; exact absurd hpos (lt_irrefl 0)
          | some A =>
            rw [hbc] at hpos
            have hmem : A ∈ split R (ω0 t0) := by
              have := (bestChild_mem_split hbc).1; rwa [h0eq] at this
            have hres := carveMassWith_live ν K δ m hcont P R 3 A T (tailStream ω) ω0 (t0 + 1)
              hω' (cells_mem_of_split_mem hR hmem) hpos
            exact OMA.R_mo_95052_R1.decreasing (by omega : t0 + 1 + N ≤ t0 + 1 + 3 + N) hres
        | succ k' =>
          dsimp only at hpos
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg] at hpos
            cases hbc : bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => rw [hbc] at hpos; exact absurd hpos (lt_irrefl 0)
            | some A =>
              rw [hbc] at hpos
              have hmem : A ∈ split R (ω0 t0) := by
                have := (bestChild_mem_split hbc).1; rwa [h0eq] at this
              have hres := carveMassWith_live ν K δ m hcont P R 3 A T (tailStream ω) ω0 (t0 + 1)
                hω' (cells_mem_of_split_mem hR hmem) hpos
              exact OMA.R_mo_95052_R1.decreasing (by omega : t0 + 1 + N ≤ t0 + 1 + 3 + N) hres
          · rw [if_neg hcg] at hpos
            have hne : ((0 : ℝ) < if h0 : 0 < (split R (ω 0)).length then
                  if eps m ≤ vPr ν K δ m P k' (split R (ω 0))[0] then
                    growMassWith ν K δ m cont P k' (split R (ω 0))[0] T (tailStream ω) else 0 else 0) ∨
                ((0 : ℝ) < if h1 : 1 < (split R (ω 0)).length then
                  if eps m ≤ vPr ν K δ m P k' (split R (ω 0))[1] then
                    growMassWith ν K δ m cont P k' (split R (ω 0))[1] T (tailStream ω) else 0 else 0) := by
              by_contra h; push Not at h; linarith
            rcases hne with hl | hr
            · split_ifs at hl with h0 hge
              · have hmem : (split R (ω 0))[0] ∈ split R (ω0 t0) := by
                  rw [← h0eq]; exact List.getElem_mem h0
                exact OMA.R_mo_95052_R1.decreasing (by omega : t0 + 1 + N ≤ t0 + 1 + 1 + N)
                  (ih k' _ (tailStream ω) (t0 + 1) hω' (cells_mem_of_split_mem hR hmem) hl)
              · exact absurd hl (lt_irrefl (0 : ℝ))
              · exact absurd hl (lt_irrefl (0 : ℝ))
            · split_ifs at hr with h1 hge
              · have hmem : (split R (ω 0))[1] ∈ split R (ω0 t0) := by
                  rw [← h0eq]; exact List.getElem_mem h1
                exact OMA.R_mo_95052_R1.decreasing (by omega : t0 + 1 + N ≤ t0 + 1 + 1 + N)
                  (ih k' _ (tailStream ω) (t0 + 1) hω' (cells_mem_of_split_mem hR hmem) hr)
              · exact absurd hr (lt_irrefl (0 : ℝ))
              · exact absurd hr (lt_irrefl (0 : ℝ))

lemma WFin_live (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell)
    (T : ℕ) (ω ω0 : Stream) (t0 : ℕ)
    (hω : ∀ t, ω t = ω0 (t0 + t)) (hP : P ∈ cells ω0 t0)
    (hpos : 0 < WFin ν K δ m n P T ω) : cells ω0 (t0 + n) ≠ [] := by
  induction n generalizing P T ω ω0 t0 with
  | zero =>
    intro hempty; rw [Nat.add_zero] at hempty; rw [hempty] at hP; exact List.not_mem_nil hP
  | succ n ih =>
    unfold WFin at hpos
    split_ifs at hpos with hv
    · have hgp : 0 < growMassWith ν K δ m (WFin ν K δ m n) P m P T ω := by
        by_contra hnp; push Not at hnp
        have : (vPr ν K δ m P m P)⁻¹ * growMassWith ν K δ m (WFin ν K δ m n) P m P T ω ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) hnp
        linarith
      have hres := growMassWith_live ν K δ m
        (fun A T' ω' ω0' t0' hω' hA' hp' => ih A T' ω' ω0' t0' hω' hA' hp')
        P m P T ω ω0 t0 hω hP hgp
      have heq : t0 + 1 + n = t0 + (n + 1) := by omega
      rwa [heq] at hres
    · exact absurd hpos (lt_irrefl 0)

/-! ### Joint measurability of `carveMassWith`, `growMassWith`, `slotGrowMassWith`, `WFin`, `XFin` -/

lemma measurable_eval_split_pair {α : Type*} [MeasurableSpace α]
    (nR : ℕ) (cellOf : α → CellAt nR) (hcell : Measurable cellOf)
    (extra : Set α) (hextra : MeasurableSet extra)
    (F_eval : α → Draw → ℝ)
    (h1 : α × CellAt (nR + 1) → ℝ) (hh1 : Measurable h1)
    (h2 : α × CellAt (nR + 1) → ℝ) (hh2 : Measurable h2)
    (op : ℝ → ℝ → ℝ) (hop : Measurable (Function.uncurry op))
    (h_two : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ z : Draw,
      hit ⟨nR, cellOf a⟩ z → alive (add ⟨nR, cellOf a⟩ (wall z 1)) →
      alive (add ⟨nR, cellOf a⟩ (wall z (-1))) →
      F_eval a z = op (h1 (a, Fin.cons (wall z 1) (cellOf a)))
                      (h2 (a, Fin.cons (wall z (-1)) (cellOf a))))
    (h_left : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ z : Draw,
      hit ⟨nR, cellOf a⟩ z → alive (add ⟨nR, cellOf a⟩ (wall z 1)) →
      ¬ alive (add ⟨nR, cellOf a⟩ (wall z (-1))) →
      F_eval a z = h1 (a, Fin.cons (wall z 1) (cellOf a)))
    (h_right : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ z : Draw,
      hit ⟨nR, cellOf a⟩ z → ¬ alive (add ⟨nR, cellOf a⟩ (wall z 1)) →
      alive (add ⟨nR, cellOf a⟩ (wall z (-1))) →
      F_eval a z = h2 (a, Fin.cons (wall z (-1)) (cellOf a)))
    (h_nil : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ z : Draw,
      hit ⟨nR, cellOf a⟩ z → ¬ alive (add ⟨nR, cellOf a⟩ (wall z 1)) →
      ¬ alive (add ⟨nR, cellOf a⟩ (wall z (-1))) → F_eval a z = 0)
    (h_nohit : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ z : Draw,
      ¬ hit ⟨nR, cellOf a⟩ z → F_eval a z = 0) :
    Measurable ((extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}).indicator
      (Function.uncurry F_eval)) := by
  let hitS : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ hit ⟨nR, cellOf p.1⟩ p.2}
  let al1S : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ alive (add ⟨nR, cellOf p.1⟩ (wall p.2 1))}
  let al2S : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ alive (add ⟨nR, cellOf p.1⟩ (wall p.2 (-1)))}
  have hpair : Measurable (fun p : α × Draw => (cellOf p.1, p.2)) :=
    (hcell.comp measurable_fst).prodMk measurable_snd
  have hhit_m : MeasurableSet hitS := hpair (measurableSet_hit_joint nR)
  have hal1_m : MeasurableSet al1S := hpair (measurableSet_alive_add_joint nR 1)
  have hal2_m : MeasurableSet al2S := hpair (measurableSet_alive_add_joint nR (-1))
  have hm1 : Measurable (fun p : α × Draw => h1 (p.1, Fin.cons (wall p.2 1) (cellOf p.1))) :=
    hh1.comp (measurable_cons_wall_pair nR cellOf hcell 1)
  have hm2 : Measurable (fun p : α × Draw => h2 (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))) :=
    hh2.comp (measurable_cons_wall_pair nR cellOf hcell (-1))
  let F1 : α × Draw → ℝ :=
    al2S.indicator (fun p => op (h1 (p.1, Fin.cons (wall p.2 1) (cellOf p.1)))
                                (h2 (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1)))) +
    al2Sᶜ.indicator (fun p => h1 (p.1, Fin.cons (wall p.2 1) (cellOf p.1)))
  let F2 : α × Draw → ℝ := al2S.indicator (fun p => h2 (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1)))
  let F : α × Draw → ℝ := hitS.indicator (al1S.indicator F1 + al1Sᶜ.indicator F2)
  have hF1_m : Measurable F1 :=
    ((hop.comp (hm1.prodMk hm2)).indicator hal2_m).add (hm1.indicator hal2_m.compl)
  have hF2_m : Measurable F2 := hm2.indicator hal2_m
  have hF_m : Measurable F :=
    ((hF1_m.indicator hal1_m).add (hF2_m.indicator hal1_m.compl)).indicator hhit_m
  have hdom_m : MeasurableSet (extra ×ˢ (Set.univ : Set Draw) ∩
      {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}) :=
    (hextra.prod MeasurableSet.univ).inter ((measurableSet_subset_square nR).preimage (hcell.comp measurable_fst))
  have heq : (extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}).indicator
        (Function.uncurry F_eval) =
      (extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}).indicator F := by
    funext ⟨a, z⟩
    by_cases hdom : (a, z) ∈ extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}
    · rw [Set.indicator_of_mem hdom, Set.indicator_of_mem hdom]
      have he : a ∈ extra := hdom.1.1
      have hR : region ⟨nR, cellOf a⟩ ⊆ region square := hdom.2
      by_cases hh : hit ⟨nR, cellOf a⟩ z
      · have hmh : (a, z) ∈ hitS := ⟨hR, hh⟩
        change F_eval a z = hitS.indicator (al1S.indicator F1 + al1Sᶜ.indicator F2) (a, z)
        rw [Set.indicator_of_mem hmh, Pi.add_apply]
        by_cases ha1 : alive (add ⟨nR, cellOf a⟩ (wall z 1)) <;>
        by_cases ha2 : alive (add ⟨nR, cellOf a⟩ (wall z (-1)))
        · have hm1' : (a, z) ∈ al1S := ⟨hR, ha1⟩
          have hm2' : (a, z) ∈ al2S := ⟨hR, ha2⟩
          rw [Set.indicator_of_mem hm1', Set.indicator_of_notMem (show (a, z) ∉ al1Sᶜ from not_not.mpr hm1'), add_zero]
          simp only [F1, Pi.add_apply, Set.indicator_of_mem hm2',
            Set.indicator_of_notMem (show (a, z) ∉ al2Sᶜ from not_not.mpr hm2'), add_zero]
          exact h_two a he hR z hh ha1 ha2
        · have hm1' : (a, z) ∈ al1S := ⟨hR, ha1⟩
          have hm2' : (a, z) ∉ al2S := fun h => ha2 h.2
          rw [Set.indicator_of_mem hm1', Set.indicator_of_notMem (show (a, z) ∉ al1Sᶜ from not_not.mpr hm1'), add_zero]
          simp only [F1, Pi.add_apply, Set.indicator_of_notMem hm2',
            Set.indicator_of_mem (show (a, z) ∈ al2Sᶜ from hm2'), zero_add]
          exact h_left a he hR z hh ha1 ha2
        · have hm1' : (a, z) ∉ al1S := fun h => ha1 h.2
          have hm2' : (a, z) ∈ al2S := ⟨hR, ha2⟩
          rw [Set.indicator_of_notMem hm1', Set.indicator_of_mem (show (a, z) ∈ al1Sᶜ from hm1'), zero_add]
          simp only [F2, Set.indicator_of_mem hm2']
          exact h_right a he hR z hh ha1 ha2
        · have hm1' : (a, z) ∉ al1S := fun h => ha1 h.2
          have hm2' : (a, z) ∉ al2S := fun h => ha2 h.2
          rw [Set.indicator_of_notMem hm1', Set.indicator_of_mem (show (a, z) ∈ al1Sᶜ from hm1'), zero_add]
          simp only [F2, Set.indicator_of_notMem hm2']
          exact h_nil a he hR z hh ha1 ha2
      · have hmh : (a, z) ∉ hitS := fun h => hh h.2
        change F_eval a z = hitS.indicator _ (a, z)
        rw [Set.indicator_of_notMem hmh]
        exact h_nohit a he hR z hh
    · simp [Set.indicator_of_notMem hdom]
  rw [heq]; exact hF_m.indicator hdom_m

lemma measurable_bestChild_step (m : ℕ) {α : Type*} [MeasurableSpace α]
    (nR : ℕ) (cellOf : α → CellAt nR) (hcell : Measurable cellOf)
    (extra : Set α) (hextra : MeasurableSet extra)
    (u : α → Cell → ℝ) (hu_nn : ∀ a A, 0 ≤ u a A)
    (gu : α × CellAt (nR + 1) → ℝ) (hgu_m : Measurable gu)
    (hgu_eq : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ A : CellAt (nR + 1),
      region ⟨nR + 1, A⟩ ⊆ region square → gu (a, A) = u a ⟨nR + 1, A⟩)
    (f : α → Cell → ℝ)
    (gf : α × CellAt (nR + 1) → ℝ) (hgf_m : Measurable gf)
    (hgf_eq : ∀ a ∈ extra, region ⟨nR, cellOf a⟩ ⊆ region square → ∀ A : CellAt (nR + 1),
      region ⟨nR + 1, A⟩ ⊆ region square → gf (a, A) = f a ⟨nR + 1, A⟩) :
    Measurable ((extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}).indicator
      (fun p : α × Draw =>
        if hit ⟨nR, cellOf p.1⟩ p.2 then
          match bestChild m (u p.1) ⟨nR, cellOf p.1⟩ p.2 with
          | none => 0
          | some A => f p.1 A
        else 0)) := by
  let hitS : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ hit ⟨nR, cellOf p.1⟩ p.2}
  let al1S : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ alive (add ⟨nR, cellOf p.1⟩ (wall p.2 1))}
  let al2S : Set (α × Draw) := {p | region ⟨nR, cellOf p.1⟩ ⊆ region square ∧ alive (add ⟨nR, cellOf p.1⟩ (wall p.2 (-1)))}
  have hpair : Measurable (fun p : α × Draw => (cellOf p.1, p.2)) :=
    (hcell.comp measurable_fst).prodMk measurable_snd
  have hhit_m : MeasurableSet hitS := hpair (measurableSet_hit_joint nR)
  have hal1_m : MeasurableSet al1S := hpair (measurableSet_alive_add_joint nR 1)
  have hal2_m : MeasurableSet al2S := hpair (measurableSet_alive_add_joint nR (-1))
  have hw1 := measurable_cons_wall_pair nR cellOf hcell 1
  have hw2 := measurable_cons_wall_pair nR cellOf hcell (-1)
  have gu1 : Measurable (fun p : α × Draw => gu (p.1, Fin.cons (wall p.2 1) (cellOf p.1))) := hgu_m.comp hw1
  have gu2 : Measurable (fun p : α × Draw => gu (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))) := hgu_m.comp hw2
  have pgu1 : Measurable (fun p : α × Draw => if eps m ≤ gu (p.1, Fin.cons (wall p.2 1) (cellOf p.1))
      then gu (p.1, Fin.cons (wall p.2 1) (cellOf p.1)) else 0) := measurable_prune_comp m gu1
  have pgu2 : Measurable (fun p : α × Draw => if eps m ≤ gu (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))
      then gu (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1)) else 0) := measurable_prune_comp m gu2
  have gf1 : Measurable (fun p : α × Draw => gf (p.1, Fin.cons (wall p.2 1) (cellOf p.1))) := hgf_m.comp hw1
  have gf2 : Measurable (fun p : α × Draw => gf (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))) := hgf_m.comp hw2
  let ge1 : Set (α × Draw) := {p | eps m ≤ gu (p.1, Fin.cons (wall p.2 1) (cellOf p.1))}
  let ge2 : Set (α × Draw) := {p | eps m ≤ gu (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))}
  let cmp : Set (α × Draw) := {p |
    (if eps m ≤ gu (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))
     then gu (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1)) else 0) ≤
    (if eps m ≤ gu (p.1, Fin.cons (wall p.2 1) (cellOf p.1))
     then gu (p.1, Fin.cons (wall p.2 1) (cellOf p.1)) else 0)}
  have hge1_m : MeasurableSet ge1 := measurableSet_le measurable_const gu1
  have hge2_m : MeasurableSet ge2 := measurableSet_le measurable_const gu2
  have hcmp_m : MeasurableSet cmp := measurableSet_le pgu2 pgu1
  let B1 : α × Draw → ℝ := (ge1.indicator (fun p => gf (p.1, Fin.cons (wall p.2 1) (cellOf p.1))))
  let B2 : α × Draw → ℝ := (ge2.indicator (fun p => gf (p.1, Fin.cons (wall p.2 (-1)) (cellOf p.1))))
  let F1 : α × Draw → ℝ := al2S.indicator (cmp.indicator B1 + cmpᶜ.indicator B2) + al2Sᶜ.indicator B1
  let F2 : α × Draw → ℝ := al2S.indicator B2
  let F : α × Draw → ℝ := hitS.indicator (al1S.indicator F1 + al1Sᶜ.indicator F2)
  have hB1_m : Measurable B1 := gf1.indicator hge1_m
  have hB2_m : Measurable B2 := gf2.indicator hge2_m
  have hF1_m : Measurable F1 :=
    (((hB1_m.indicator hcmp_m).add (hB2_m.indicator hcmp_m.compl)).indicator hal2_m).add
    (hB1_m.indicator hal2_m.compl)
  have hF2_m : Measurable F2 := hB2_m.indicator hal2_m
  have hF_m : Measurable F :=
    ((hF1_m.indicator hal1_m).add (hF2_m.indicator hal1_m.compl)).indicator hhit_m
  have hdom_m : MeasurableSet (extra ×ˢ (Set.univ : Set Draw) ∩
      {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}) :=
    (hextra.prod MeasurableSet.univ).inter
      ((hcell.comp measurable_fst) (measurableSet_subset_square nR))
  have heq : (extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}).indicator
        (fun p : α × Draw =>
          if hit ⟨nR, cellOf p.1⟩ p.2 then
            match bestChild m (u p.1) ⟨nR, cellOf p.1⟩ p.2 with
            | none => 0
            | some A => f p.1 A
          else 0) =
      (extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}).indicator F := by
    funext ⟨a, z⟩
    by_cases hdom : (a, z) ∈ extra ×ˢ (Set.univ : Set Draw) ∩
        {p : α × Draw | region ⟨nR, cellOf p.1⟩ ⊆ region square}
    · rw [Set.indicator_of_mem hdom, Set.indicator_of_mem hdom]
      have he : a ∈ extra := hdom.1.1
      have hR : region ⟨nR, cellOf a⟩ ⊆ region square := hdom.2
      by_cases hh : hit ⟨nR, cellOf a⟩ z
      · have h1s : region ⟨nR + 1, Fin.cons (wall z 1) (cellOf a)⟩ ⊆ region square :=
          (region_add_subset ⟨nR, cellOf a⟩ (wall z 1)).trans hR
        have h2s : region ⟨nR + 1, Fin.cons (wall z (-1)) (cellOf a)⟩ ⊆ region square :=
          (region_add_subset ⟨nR, cellOf a⟩ (wall z (-1))).trans hR
        have hu1 := hgu_eq a he hR _ h1s
        have hu2 := hgu_eq a he hR _ h2s
        have hf1' := hgf_eq a he hR _ h1s
        have hf2' := hgf_eq a he hR _ h2s
        have hmh : (a, z) ∈ hitS := ⟨hR, hh⟩
        rw [if_pos hh]
        change _ = hitS.indicator (al1S.indicator F1 + al1Sᶜ.indicator F2) (a, z)
        rw [Set.indicator_of_mem hmh, Pi.add_apply]
        by_cases ha1 : alive (add ⟨nR, cellOf a⟩ (wall z 1)) <;>
        by_cases ha2 : alive (add ⟨nR, cellOf a⟩ (wall z (-1)))
        · have hm1' : (a, z) ∈ al1S := ⟨hR, ha1⟩
          have hm2' : (a, z) ∈ al2S := ⟨hR, ha2⟩
          rw [Set.indicator_of_mem hm1', Set.indicator_of_notMem (show (a, z) ∉ al1Sᶜ from not_not.mpr hm1'), add_zero]
          simp only [F1, Pi.add_apply, Set.indicator_of_mem hm2',
            Set.indicator_of_notMem (show (a, z) ∉ al2Sᶜ from not_not.mpr hm2'), add_zero]
          unfold bestChild
          rw [split_eq_two hh ha1 ha2]
          dsimp only
          by_cases hc : prune m (u a) (add ⟨nR, cellOf a⟩ (wall z (-1))) ≤
              prune m (u a) (add ⟨nR, cellOf a⟩ (wall z 1))
          · have hcm : (a, z) ∈ cmp := by simp only [cmp, Set.mem_ofPred_eq, hu1, hu2]; exact hc
            rw [if_pos hc, Set.indicator_of_mem hcm, Set.indicator_of_notMem (show (a, z) ∉ cmpᶜ from not_not.mpr hcm), add_zero]
            by_cases hge : eps m ≤ u a (add ⟨nR, cellOf a⟩ (wall z 1))
            · have hgm : (a, z) ∈ ge1 := by simp only [ge1, Set.mem_ofPred_eq, hu1]; exact hge
              rw [if_pos hge]; simp only [B1, Set.indicator_of_mem hgm, hf1']; rfl
            · have hgm : (a, z) ∉ ge1 := by simp only [ge1, Set.mem_ofPred_eq, hu1]; exact hge
              rw [if_neg hge]; exact (Set.indicator_of_notMem hgm _).symm
          · have hcm : (a, z) ∉ cmp := by simp only [cmp, Set.mem_ofPred_eq, hu1, hu2]; exact hc
            rw [if_neg hc, Set.indicator_of_notMem hcm, Set.indicator_of_mem (show (a, z) ∈ cmpᶜ from hcm), zero_add]
            by_cases hge : eps m ≤ u a (add ⟨nR, cellOf a⟩ (wall z (-1)))
            · have hgm : (a, z) ∈ ge2 := by simp only [ge2, Set.mem_ofPred_eq, hu2]; exact hge
              rw [if_pos hge]; simp only [B2, Set.indicator_of_mem hgm, hf2']; rfl
            · have hgm : (a, z) ∉ ge2 := by simp only [ge2, Set.mem_ofPred_eq, hu2]; exact hge
              rw [if_neg hge]; exact (Set.indicator_of_notMem hgm _).symm
        · have hm1' : (a, z) ∈ al1S := ⟨hR, ha1⟩
          have hm2' : (a, z) ∉ al2S := fun h => ha2 h.2
          rw [Set.indicator_of_mem hm1', Set.indicator_of_notMem (show (a, z) ∉ al1Sᶜ from not_not.mpr hm1'), add_zero]
          simp only [F1, Pi.add_apply, Set.indicator_of_notMem hm2',
            Set.indicator_of_mem (show (a, z) ∈ al2Sᶜ from hm2'), zero_add]
          unfold bestChild; rw [split_eq_left hh ha1 ha2]; dsimp only
          by_cases hge : eps m ≤ u a (add ⟨nR, cellOf a⟩ (wall z 1))
          · have hgm : (a, z) ∈ ge1 := by simp only [ge1, Set.mem_ofPred_eq, hu1]; exact hge
            rw [if_pos hge]; simp only [B1, Set.indicator_of_mem hgm, hf1']; rfl
          · have hgm : (a, z) ∉ ge1 := by simp only [ge1, Set.mem_ofPred_eq, hu1]; exact hge
            rw [if_neg hge]; exact (Set.indicator_of_notMem hgm _).symm
        · have hm1' : (a, z) ∉ al1S := fun h => ha1 h.2
          have hm2' : (a, z) ∈ al2S := ⟨hR, ha2⟩
          rw [Set.indicator_of_notMem hm1', Set.indicator_of_mem (show (a, z) ∈ al1Sᶜ from hm1'), zero_add]
          simp only [F2, Set.indicator_of_mem hm2']
          unfold bestChild; rw [split_eq_right hh ha1 ha2]; dsimp only
          by_cases hge : eps m ≤ u a (add ⟨nR, cellOf a⟩ (wall z (-1)))
          · have hgm : (a, z) ∈ ge2 := by simp only [ge2, Set.mem_ofPred_eq, hu2]; exact hge
            rw [if_pos hge]; simp only [B2, Set.indicator_of_mem hgm, hf2']; rfl
          · have hgm : (a, z) ∉ ge2 := by simp only [ge2, Set.mem_ofPred_eq, hu2]; exact hge
            rw [if_neg hge]; exact (Set.indicator_of_notMem hgm _).symm
        · have hm1' : (a, z) ∉ al1S := fun h => ha1 h.2
          have hm2' : (a, z) ∉ al2S := fun h => ha2 h.2
          rw [Set.indicator_of_notMem hm1', Set.indicator_of_mem (show (a, z) ∈ al1Sᶜ from hm1'), zero_add]
          simp only [F2, Set.indicator_of_notMem hm2']
          unfold bestChild; rw [split_eq_nil hh ha1 ha2]
      · have hmh : (a, z) ∉ hitS := fun h => hh h.2
        rw [if_neg hh]; exact (Set.indicator_of_notMem hmh _).symm
    · simp [Set.indicator_of_notMem hdom]
  rw [heq]; exact hF_m.indicator hdom_m

lemma measurable_carveMassWith_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ)
    (hcont : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    (j T nP n0 nR : ℕ) :
    Measurable (((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
        carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ j ⟨nR, p.1.2.2⟩ T p.2)) := by
  induction T generalizing j nR with
  | zero =>
    cases j with
    | zero =>
      let G := sqSet3 nP n0 nR ∩ {p | goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩}
      have hGm : MeasurableSet G := by
        have h1 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR | ⟨nR, p.2.2⟩ ∈ K} :=
          ((measurable_sigmaMk_cellAt nR).comp (measurable_snd.comp measurable_snd)) hK
        have hmap : Measurable (fun p : CellAt nP × CellAt n0 × CellAt nR => (p.1, p.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have h2 := hmap (measurableSet_two_diam_le nP nR)
        have h3 := measurableSet_clearance nP n0 nR δ hδ
        have heqG : G = (sqSet3 nP n0 nR ∩ {p | ⟨nR, p.2.2⟩ ∈ K}) ∩
            ({p : CellAt nP × CellAt n0 × CellAt nR |
                region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nR, p.2.2⟩ ⊆ region square ∧
                2 * Metric.diam (region ⟨nR, p.2.2⟩) ≤ Metric.diam (region ⟨nP, p.1⟩)} ∩
             {p : CellAt nP × CellAt n0 × CellAt nR |
                region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨n0, p.2.1⟩ ⊆ region square ∧
                region ⟨nR, p.2.2⟩ ⊆ region square ∧
                ∀ x ∈ region ⟨nR, p.2.2⟩, ∀ y ∉ region ⟨n0, p.2.1⟩,
                  δ * Metric.diam (region ⟨nP, p.1⟩) ≤ dist x y}) := by
          ext p; simp only [G, sqSet3, Set.mem_inter_iff, Set.mem_ofPred_eq, goodChild]; tauto
        rw [heqG]; exact ((measurableSet_sqSet3 nP n0 nR).inter h1).inter (h2.inter h3)
      have hc := measurable_indicator_comp (hcont nR 0)
        (g := fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream => (p.1.2.2, p.2))
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
      have heq : ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
              carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ 0 ⟨nR, p.1.2.2⟩ 0 p.2) =
          (G ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => ((fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream => (p.1.2.2, p.2)) ⁻¹'
              ({R : CellAt nR | region ⟨nR, R⟩ ⊆ region square} ×ˢ Set.univ)).indicator
              (fun p => cont ⟨nR, p.1.2.2⟩ 0 p.2) p) := by
        funext ⟨a, ω⟩
        by_cases hsq : a ∈ sqSet3 nP n0 nR
        · by_cases hg : goodChild K δ ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ ⟨nR, a.2.2⟩
          · have hmG : (a, ω) ∈ G ×ˢ (Set.univ : Set Stream) := ⟨⟨hsq, hg⟩, trivial⟩
            have hmS : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            have hmR : (a, ω) ∈ (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream => (p.1.2.2, p.2)) ⁻¹'
                ({R : CellAt nR | region ⟨nR, R⟩ ⊆ region square} ×ˢ Set.univ) := ⟨hsq.2.2, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmG, Set.indicator_of_mem hmR]
            simp [carveMassWith, hg]
          · have hmG : (a, ω) ∉ G ×ˢ (Set.univ : Set Stream) := fun h => hg h.1.2
            have hmS : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_notMem hmG]
            simp [carveMassWith, hg]
        · have hmS : (a, ω) ∉ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
          have hmG : (a, ω) ∉ G ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1.1
          rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem hmG]
      rw [heq]; exact hc.indicator (hGm.prod MeasurableSet.univ)
    | succ j =>
      have : ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
            carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ (j + 1) ⟨nR, p.1.2.2⟩ 0 p.2) = 0 := by
        funext p; by_cases hp : p ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) <;> simp [carveMassWith, hp]
      rw [this]; exact measurable_const
  | succ T ih =>
    cases j with
    | zero =>
      let G := sqSet3 nP n0 nR ∩ {p | goodChild K δ ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ ⟨nR, p.2.2⟩}
      have hGm : MeasurableSet G := by
        have h1 : MeasurableSet {p : CellAt nP × CellAt n0 × CellAt nR | ⟨nR, p.2.2⟩ ∈ K} :=
          ((measurable_sigmaMk_cellAt nR).comp (measurable_snd.comp measurable_snd)) hK
        have hmap : Measurable (fun p : CellAt nP × CellAt n0 × CellAt nR => (p.1, p.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have h2 := hmap (measurableSet_two_diam_le nP nR)
        have h3 := measurableSet_clearance nP n0 nR δ hδ
        have heqG : G = (sqSet3 nP n0 nR ∩ {p | ⟨nR, p.2.2⟩ ∈ K}) ∩
            ({p : CellAt nP × CellAt n0 × CellAt nR |
                region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨nR, p.2.2⟩ ⊆ region square ∧
                2 * Metric.diam (region ⟨nR, p.2.2⟩) ≤ Metric.diam (region ⟨nP, p.1⟩)} ∩
             {p : CellAt nP × CellAt n0 × CellAt nR |
                region ⟨nP, p.1⟩ ⊆ region square ∧ region ⟨n0, p.2.1⟩ ⊆ region square ∧
                region ⟨nR, p.2.2⟩ ⊆ region square ∧
                ∀ x ∈ region ⟨nR, p.2.2⟩, ∀ y ∉ region ⟨n0, p.2.1⟩,
                  δ * Metric.diam (region ⟨nP, p.1⟩) ≤ dist x y}) := by
          ext p; simp only [G, sqSet3, Set.mem_inter_iff, Set.mem_ofPred_eq, goodChild]; tauto
        rw [heqG]; exact ((measurableSet_sqSet3 nP n0 nR).inter h1).inter (h2.inter h3)
      have hc := measurable_indicator_comp (hcont nR (T + 1))
        (g := fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream => (p.1.2.2, p.2))
        (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
      have heq : ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
              carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ 0 ⟨nR, p.1.2.2⟩ (T + 1) p.2) =
          (G ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => ((fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream => (p.1.2.2, p.2)) ⁻¹'
              ({R : CellAt nR | region ⟨nR, R⟩ ⊆ region square} ×ˢ Set.univ)).indicator
              (fun p => cont ⟨nR, p.1.2.2⟩ (T + 1) p.2) p) := by
        funext ⟨a, ω⟩
        by_cases hsq : a ∈ sqSet3 nP n0 nR
        · by_cases hg : goodChild K δ ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ ⟨nR, a.2.2⟩
          · have hmG : (a, ω) ∈ G ×ˢ (Set.univ : Set Stream) := ⟨⟨hsq, hg⟩, trivial⟩
            have hmS : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            have hmR : (a, ω) ∈ (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream => (p.1.2.2, p.2)) ⁻¹'
                ({R : CellAt nR | region ⟨nR, R⟩ ⊆ region square} ×ˢ Set.univ) := ⟨hsq.2.2, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmG, Set.indicator_of_mem hmR]
            simp [carveMassWith, hg]
          · have hmG : (a, ω) ∉ G ×ˢ (Set.univ : Set Stream) := fun h => hg h.1.2
            have hmS : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_notMem hmG]
            simp [carveMassWith, hg]
        · have hmS : (a, ω) ∉ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
          have hmG : (a, ω) ∉ G ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1.1
          rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem hmG]
      rw [heq]; exact hc.indicator (hGm.prod MeasurableSet.univ)
    | succ j =>
      let α := (CellAt nP × CellAt n0 × CellAt nR) × Stream
      let extraSet : Set α := {q : α | region ⟨nP, q.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.2.1⟩ ⊆ region square}
      have hα_extra : MeasurableSet extraSet :=
        ((measurable_fst.comp measurable_fst) (measurableSet_subset_square nP)).inter
        (((measurable_fst.comp measurable_snd).comp measurable_fst) (measurableSet_subset_square n0))
      have hgu_m : Measurable (fun q : α × CellAt (nR + 1) =>
          (sqSet3 nP n0 (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ j ⟨nR + 1, p.2.2⟩)
            (q.1.1.1, q.1.1.2.1, q.2)) :=
        (measurable_uPr_on ν K hK δ hδ m j nP n0 (nR + 1)).comp
          (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            ((((measurable_fst.comp measurable_snd).comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
      have hgf_m : Measurable (fun q : α × CellAt (nR + 1) =>
          ((sqSet3 nP n0 (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ j ⟨nR + 1, p.1.2.2⟩ T p.2)
            ((q.1.1.1, q.1.1.2.1, q.2), q.1.2)) :=
        (ih j (nR + 1)).comp
          ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            ((((measurable_fst.comp measurable_snd).comp measurable_fst).comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))
      have hbc := measurable_bestChild_step (α := α) m nR
        (fun q => q.1.2.2) ((measurable_snd.comp measurable_snd).comp measurable_fst)
        extraSet hα_extra
        (fun q => uPr ν K δ m ⟨nP, q.1.1⟩ ⟨n0, q.1.2.1⟩ j)
        (fun _ A => uPr_nonneg ν K δ m _ _ j A)
        (fun q : α × CellAt (nR + 1) =>
          (sqSet3 nP n0 (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ j ⟨nR + 1, p.2.2⟩)
            (q.1.1.1, q.1.1.2.1, q.2)) hgu_m
        (fun q he _ A hA => Set.indicator_of_mem (show (q.1.1, q.1.2.1, A) ∈ sqSet3 nP n0 (nR + 1) from ⟨he.1, he.2, hA⟩) _)
        (fun q A => carveMassWith ν K δ m cont ⟨nP, q.1.1⟩ ⟨n0, q.1.2.1⟩ j A T q.2)
        (fun q : α × CellAt (nR + 1) =>
          ((sqSet3 nP n0 (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ j ⟨nR + 1, p.1.2.2⟩ T p.2)
            ((q.1.1.1, q.1.1.2.1, q.2), q.1.2)) hgf_m
        (fun q he _ A hA => Set.indicator_of_mem (show ((q.1.1, q.1.2.1, A), q.2) ∈ (sqSet3 nP n0 (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he.1, he.2, hA⟩, trivial⟩) _)
      have hdec : Measurable (fun p : α => ((p.1, tailStream p.2), p.2 0)) :=
        (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd)).prodMk
          ((measurable_pi_apply 0).comp measurable_snd)
      have hbc' := hbc.comp hdec
      have hnohit_part := (ih (j + 1) nR).comp
        (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd))
      let hitSet : Set α := {p : α | region ⟨nR, p.1.2.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2.2⟩ (p.2 0)}
      have hhit_set : MeasurableSet hitSet := by
        have hmap : Measurable (fun p : α => (p.1.2.2, p.2 0)) :=
          ((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd)
        exact hmap (measurableSet_hit_joint nR)
      let geSet : Set α := {p : α | eps m ≤ (sqSet3 nP n0 nR).indicator
          (fun a => uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ (j + 1) ⟨nR, a.2.2⟩) p.1}
      have hge_set : MeasurableSet geSet :=
        measurableSet_le measurable_const ((measurable_uPr_on ν K hK δ hδ m (j + 1) nP n0 nR).comp measurable_fst)
      have hsq_set : MeasurableSet ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)) :=
        (measurableSet_sqSet3 nP n0 nR).prod MeasurableSet.univ
      let Gset : Set α := ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)) ∩ geSet
      let hnohit_fn : α → ℝ := ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : α => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ (j + 1) ⟨nR, p.1.2.2⟩ T p.2) ∘
        fun p : α => (p.1, tailStream p.2)
      let hbc_fn : α → ℝ :=
        (extraSet ×ˢ (Set.univ : Set Draw) ∩
          {p : α × Draw | region ⟨nR, p.1.1.2.2⟩ ⊆ region square}).indicator
        (fun p : α × Draw =>
          if hit ⟨nR, p.1.1.2.2⟩ p.2 then
            match bestChild m (uPr ν K δ m ⟨nP, p.1.1.1⟩ ⟨n0, p.1.1.2.1⟩ j) ⟨nR, p.1.1.2.2⟩ p.2 with
            | none => 0
            | some A => carveMassWith ν K δ m cont ⟨nP, p.1.1.1⟩ ⟨n0, p.1.1.2.1⟩ j A T p.1.2
          else 0) ∘ fun p : α => ((p.1, tailStream p.2), p.2 0)
      have hcomb_m : Measurable (Gset.indicator (hitSet.indicator hbc_fn + hitSetᶜ.indicator hnohit_fn)) :=
        ((hbc'.indicator hhit_set).add (hnohit_part.indicator hhit_set.compl)).indicator (hsq_set.inter hge_set)
      have heq_f : ((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ (j + 1) ⟨nR, p.1.2.2⟩ (T + 1) p.2) =
          Gset.indicator (hitSet.indicator hbc_fn + hitSetᶜ.indicator hnohit_fn) := by
        funext ⟨a, ω⟩
        by_cases hsq : a ∈ sqSet3 nP n0 nR
        · have hsm : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
          rw [Set.indicator_of_mem hsm]
          by_cases hlt : uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ (j + 1) ⟨nR, a.2.2⟩ < eps m
          · have hng : (a, ω) ∉ Gset := by
              intro h; have := h.2; simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq] at this; linarith
            rw [Set.indicator_of_notMem hng]; simp [carveMassWith, hlt]
          · have hge : eps m ≤ uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ (j + 1) ⟨nR, a.2.2⟩ := le_of_not_gt hlt
            have hgm : (a, ω) ∈ Gset :=
              ⟨hsm, by simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq]; exact hge⟩
            rw [Set.indicator_of_mem hgm, Pi.add_apply]
            by_cases hh : hit ⟨nR, a.2.2⟩ (ω 0)
            · have hhm : (a, ω) ∈ hitSet := ⟨hsq.2.2, hh⟩
              have hdm : ((a, tailStream ω), ω 0) ∈
                  extraSet ×ˢ (Set.univ : Set Draw) ∩
                  {p : α × Draw | region ⟨nR, p.1.1.2.2⟩ ⊆ region square} := ⟨⟨⟨hsq.1, hsq.2.1⟩, trivial⟩, hsq.2.2⟩
              rw [Set.indicator_of_mem hhm, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hhm), add_zero]
              simp only [hbc_fn, Function.comp_apply, Set.indicator_of_mem hdm, hh, if_true,
                carveMassWith, hlt, if_false, if_neg (not_not.mpr hh)]
              cases bestChild m (uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ j) ⟨nR, a.2.2⟩ (ω 0) <;> rfl
            · have hhm : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_notMem hhm, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hhm), zero_add]
              simp only [hnohit_fn, Function.comp_apply,
                Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩),
                carveMassWith, hlt, if_false, hh, not_false_eq_true, if_true]
        · have hsm : (a, ω) ∉ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
          rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem (fun h : (a, ω) ∈ Gset => hsm h.1)]
      rw [heq_f]; exact hcomb_m

lemma measurable_growMassWith_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ)
    (hcont : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    (k T nP nR : ℕ) :
    Measurable (((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : (CellAt nP × CellAt nR) × Stream =>
        growMassWith ν K δ m cont ⟨nP, p.1.1⟩ k ⟨nR, p.1.2⟩ T p.2)) := by
  induction T generalizing k nR with
  | zero =>
    have : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : (CellAt nP × CellAt nR) × Stream =>
          growMassWith ν K δ m cont ⟨nP, p.1.1⟩ k ⟨nR, p.1.2⟩ 0 p.2) = 0 := by
      funext p; by_cases hp : p ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) <;> simp [growMassWith, hp]
    rw [this]; exact measurable_const
  | succ T ih =>
    let α := (CellAt nP × CellAt nR) × Stream
    let extraSet : Set α := {q : α | region ⟨nP, q.1.1⟩ ⊆ region square}
    have hα_extra : MeasurableSet extraSet :=
      (measurable_fst.comp measurable_fst) (measurableSet_subset_square nP)
    have hdec : Measurable (fun p : α => ((p.1, tailStream p.2), p.2 0)) :=
      (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    let hitSet : Set α := {p : α | region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0)}
    have hhit_set : MeasurableSet hitSet := by
      have hmap : Measurable (fun p : α => (p.1.2, p.2 0)) :=
        (measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd)
      exact hmap (measurableSet_hit_joint nR)
    let geSet : Set α := {p : α | eps m ≤ (sqSet2 nP nR).indicator
        (fun a => vPr ν K δ m ⟨nP, a.1⟩ k ⟨nR, a.2⟩) p.1}
    have hge_set : MeasurableSet geSet :=
      measurableSet_le measurable_const ((measurable_vPr_on ν K hK δ hδ m k nP nR).comp measurable_fst)
    have hsq_set : MeasurableSet ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)) :=
      (measurableSet_sqSet2 nP nR).prod MeasurableSet.univ
    have hnohit_part := (ih k nR).comp (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd))
    -- Carve branch (used for both k = 0 and k = k' + 1 when eGrow ≤ carve)
    let carveFn : α → ℝ := fun p : α =>
        if region ⟨nP, p.1.1⟩ ⊆ region square ∧ region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0) then
          match bestChild m (uPr ν K δ m ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3) ⟨nR, p.1.2⟩ (p.2 0) with
          | none => 0
          | some A => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3 A T (tailStream p.2)
        else 0
    have hcarve_m : Measurable carveFn := by
      have hgu_m : Measurable (fun q : α × CellAt (nR + 1) =>
          (sqSet3 nP nR (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2.1⟩ 3 ⟨nR + 1, p.2.2⟩)
            (q.1.1.1, q.1.1.2, q.2)) :=
        (measurable_uPr_on ν K hK δ hδ m 3 nP nR (nR + 1)).comp
          (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
      have hgf_m : Measurable (fun q : α × CellAt (nR + 1) =>
          ((sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨nR, p.1.2.1⟩ 3 ⟨nR + 1, p.1.2.2⟩ T p.2)
            ((q.1.1.1, q.1.1.2, q.2), q.1.2)) :=
        (measurable_carveMassWith_on ν K hK δ hδ m cont hcont 3 T nP nR (nR + 1)).comp
          ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))
      have hbc := (measurable_bestChild_step (α := α) m nR
        (fun q => q.1.2) (measurable_snd.comp measurable_fst)
        extraSet hα_extra
        (fun q => uPr ν K δ m ⟨nP, q.1.1⟩ ⟨nR, q.1.2⟩ 3)
        (fun _ A => uPr_nonneg ν K δ m _ _ 3 A)
        (fun q : α × CellAt (nR + 1) =>
          (sqSet3 nP nR (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2.1⟩ 3 ⟨nR + 1, p.2.2⟩)
            (q.1.1.1, q.1.1.2, q.2)) hgu_m
        (fun q he hR A hA => Set.indicator_of_mem (show (q.1.1, q.1.2, A) ∈ sqSet3 nP nR (nR + 1) from ⟨he, hR, hA⟩) _)
        (fun q A => carveMassWith ν K δ m cont ⟨nP, q.1.1⟩ ⟨nR, q.1.2⟩ 3 A T q.2)
        (fun q : α × CellAt (nR + 1) =>
          ((sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨nR, p.1.2.1⟩ 3 ⟨nR + 1, p.1.2.2⟩ T p.2)
            ((q.1.1.1, q.1.1.2, q.2), q.1.2)) hgf_m
        (fun q he hR A hA => Set.indicator_of_mem (show ((q.1.1, q.1.2, A), q.2) ∈ (sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he, hR, hA⟩, trivial⟩) _)).comp hdec
      have heq_c : carveFn = ((extraSet ×ˢ (Set.univ : Set Draw) ∩
            {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square}).indicator
          (fun p : α × Draw =>
            if hit ⟨nR, p.1.1.2⟩ p.2 then
              match bestChild m (uPr ν K δ m ⟨nP, p.1.1.1⟩ ⟨nR, p.1.1.2⟩ 3) ⟨nR, p.1.1.2⟩ p.2 with
              | none => 0
              | some A => carveMassWith ν K δ m cont ⟨nP, p.1.1.1⟩ ⟨nR, p.1.1.2⟩ 3 A T p.1.2
            else 0)) ∘ (fun p : α => ((p.1, tailStream p.2), p.2 0)) := by
        funext ⟨⟨P, R⟩, ω⟩
        dsimp only [carveFn]
        by_cases hcond : region ⟨nP, P⟩ ⊆ region square ∧ region ⟨nR, R⟩ ⊆ region square ∧ hit ⟨nR, R⟩ (ω 0)
        · have hdm : (((P, R), tailStream ω), ω 0) ∈
              extraSet ×ˢ (Set.univ : Set Draw) ∩
              {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square} := ⟨⟨hcond.1, trivial⟩, hcond.2.1⟩
          rw [if_pos hcond]; simp only [Function.comp_apply, Set.indicator_of_mem hdm, hcond.2.2, if_true]
        · rw [if_neg hcond]
          by_cases hdm : (((P, R), tailStream ω), ω 0) ∈
              extraSet ×ˢ (Set.univ : Set Draw) ∩
              {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square}
          · have hnh : ¬ hit ⟨nR, R⟩ (ω 0) := fun hh => hcond ⟨hdm.1.1, hdm.2, hh⟩
            simp only [Function.comp_apply, Set.indicator_of_mem hdm, hnh, if_false]
          · exact (Set.indicator_of_notMem hdm _).symm
      rw [heq_c]; exact hbc
    cases k with
    | zero =>
      let Gset : Set α := ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)) ∩ geSet
      let nohitFn : α → ℝ := ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : α => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ 0 ⟨nR, p.1.2⟩ T p.2) ∘
        fun p : α => (p.1, tailStream p.2)
      have hcomb : Measurable (Gset.indicator (hitSet.indicator carveFn + hitSetᶜ.indicator nohitFn)) :=
        ((hcarve_m.indicator hhit_set).add (hnohit_part.indicator hhit_set.compl)).indicator
          (hsq_set.inter hge_set)
      have heq_f : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ 0 ⟨nR, p.1.2⟩ (T + 1) p.2) =
          Gset.indicator (hitSet.indicator carveFn + hitSetᶜ.indicator nohitFn) := by
        funext ⟨a, ω⟩
        by_cases hsq : a ∈ sqSet2 nP nR
        · have hsm : (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
          rw [Set.indicator_of_mem hsm]
          by_cases hlt : vPr ν K δ m ⟨nP, a.1⟩ 0 ⟨nR, a.2⟩ < eps m
          · have hng : (a, ω) ∉ Gset := fun h => by
              have := h.2; simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq] at this; linarith
            rw [Set.indicator_of_notMem hng]; simp [growMassWith, hlt]
          · have hge : eps m ≤ vPr ν K δ m ⟨nP, a.1⟩ 0 ⟨nR, a.2⟩ := le_of_not_gt hlt
            have hgm : (a, ω) ∈ Gset := ⟨hsm, by simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq]; exact hge⟩
            rw [Set.indicator_of_mem hgm, Pi.add_apply]
            by_cases hh : hit ⟨nR, a.2⟩ (ω 0)
            · have hhm : (a, ω) ∈ hitSet := ⟨hsq.2, hh⟩
              rw [Set.indicator_of_mem hhm, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hhm), add_zero]
              simp [carveFn, growMassWith, hlt, hh, hsq.1, hsq.2]
            · have hhm : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_notMem hhm, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hhm), zero_add]
              simp [nohitFn, Function.comp_apply,
                Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩),
                growMassWith, hlt, hh]
        · have hsm : (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
          rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem (fun h : (a, ω) ∈ Gset => hsm h.1)]
      rw [heq_f]; exact hcomb
    | succ k' =>
      -- Grow branch using measurable_eval_split_pair
      let gChild : α × CellAt (nR + 1) → ℝ := fun q =>
          if eps m ≤ (sqSet2 nP (nR + 1)).indicator
              (fun a => vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, a.2⟩) (q.1.1.1, q.2)
           then ((sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
              (fun p => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ k' ⟨nR + 1, p.1.2⟩ T p.2)
              ((q.1.1.1, q.2), q.1.2)
           else 0
      have hg_child : Measurable gChild := by
        have hp1 : Measurable (fun q : α × CellAt (nR + 1) => (q.1.1.1, q.2)) :=
          ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
        have hv : Measurable (fun q : α × CellAt (nR + 1) =>
            (sqSet2 nP (nR + 1)).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, a.2⟩) (q.1.1.1, q.2)) :=
          (measurable_vPr_on ν K hK δ hδ m k' nP (nR + 1)).comp hp1
        have hp2 : Measurable (fun q : α × CellAt (nR + 1) => ((q.1.1.1, q.2), q.1.2)) :=
          hp1.prodMk (measurable_snd.comp measurable_fst)
        have hgr : Measurable (fun q : α × CellAt (nR + 1) =>
            ((sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
              (fun p => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ k' ⟨nR + 1, p.1.2⟩ T p.2)
              ((q.1.1.1, q.2), q.1.2)) :=
          (ih k' (nR + 1)).comp hp2
        exact measurable_ite_prop (measurableSet_le measurable_const hv) hgr measurable_const
      have hsp := (measurable_eval_split_pair (α := α) nR (fun q => q.1.2) (measurable_snd.comp measurable_fst)
        extraSet hα_extra
        (fun q z =>
          if hit ⟨nR, q.1.2⟩ z then
            let l := split ⟨nR, q.1.2⟩ z
            (if h0 : 0 < l.length then
              if eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' l[0] then
                growMassWith ν K δ m cont ⟨nP, q.1.1⟩ k' l[0] T q.2 else 0 else 0) +
            (if h1 : 1 < l.length then
              if eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' l[1] then
                growMassWith ν K δ m cont ⟨nP, q.1.1⟩ k' l[1] T q.2 else 0 else 0)
          else 0)
        gChild hg_child gChild hg_child (· + ·) (measurable_fst.add measurable_snd)
        (fun q he hR z hh ha1 ha2 => by
          have h1s : region ⟨nR + 1, Fin.cons (wall z 1) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
          have h2s : region ⟨nR + 1, Fin.cons (wall z (-1)) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
          rw [if_pos hh]
          simp only [split_eq_two hh ha1 ha2, List.length_cons, List.length_nil, Nat.lt_add_one, Nat.zero_lt_succ,
            ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, gChild,
            Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z 1) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h1s⟩),
            Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z (-1)) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h2s⟩),
            Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z 1) q.1.2), q.2) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he, h1s⟩, trivial⟩),
            Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z (-1)) q.1.2), q.2) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he, h2s⟩, trivial⟩)]
          rfl)
        (fun q he hR z hh ha1 ha2 => by
          have h1s : region ⟨nR + 1, Fin.cons (wall z 1) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
          rw [if_pos hh]
          simp only [split_eq_left hh ha1 ha2, List.length_cons, List.length_nil, Nat.zero_lt_succ,
            lt_self_iff_false, ↓reduceDIte, List.getElem_cons_zero, add_zero, gChild,
            Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z 1) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h1s⟩),
            Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z 1) q.1.2), q.2) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he, h1s⟩, trivial⟩)]
          rfl)
        (fun q he hR z hh ha1 ha2 => by
          have h2s : region ⟨nR + 1, Fin.cons (wall z (-1)) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
          rw [if_pos hh]
          simp only [split_eq_right hh ha1 ha2, List.length_cons, List.length_nil, Nat.zero_lt_succ,
            lt_self_iff_false, ↓reduceDIte, List.getElem_cons_zero, add_zero, gChild,
            Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z (-1)) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h2s⟩),
            Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z (-1)) q.1.2), q.2) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he, h2s⟩, trivial⟩)]
          rfl)
        (fun q _ _ z hh ha1 ha2 => by rw [if_pos hh]; simp [split_eq_nil hh ha1 ha2])
        (fun q _ _ z hh => if_neg hh)).comp hdec
      let cgSet : Set α := {p : α |
          (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) p.1 ≤
          (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) p.1}
      have hcg_set : MeasurableSet cgSet :=
        measurableSet_le
          ((measurable_eGrowPr_on ν K hK δ hδ m k' nP nR).comp measurable_fst)
          ((measurable_carvePr_on ν K hK δ hδ m nP nR).comp measurable_fst)
      let hhit_fn : α → ℝ := cgSet.indicator carveFn + cgSetᶜ.indicator
        (((extraSet ×ˢ (Set.univ : Set Draw) ∩ {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square}).indicator
          (Function.uncurry fun q z =>
            if hit ⟨nR, q.1.2⟩ z then
              let l := split ⟨nR, q.1.2⟩ z
              (if h0 : 0 < l.length then
                if eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' l[0] then
                  growMassWith ν K δ m cont ⟨nP, q.1.1⟩ k' l[0] T q.2 else 0 else 0) +
              (if h1 : 1 < l.length then
                if eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' l[1] then
                  growMassWith ν K δ m cont ⟨nP, q.1.1⟩ k' l[1] T q.2 else 0 else 0)
            else 0)) ∘ fun p : α => ((p.1, tailStream p.2), p.2 0))
      have hhit_part : Measurable hhit_fn := (hcarve_m.indicator hcg_set).add (hsp.indicator hcg_set.compl)
      let Gset : Set α := ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)) ∩ geSet
      have hcomb : Measurable (Gset.indicator (hitSet.indicator hhit_fn + hitSetᶜ.indicator
          (((sqSet2 nP nR ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ (k' + 1) ⟨nR, p.1.2⟩ T p.2)) ∘
            fun a : α => (a.1, tailStream a.2)))) :=
        ((hhit_part.indicator hhit_set).add (hnohit_part.indicator hhit_set.compl)).indicator
          (hsq_set.inter hge_set)
      have heq_f : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ (k' + 1) ⟨nR, p.1.2⟩ (T + 1) p.2) =
          Gset.indicator (hitSet.indicator hhit_fn + hitSetᶜ.indicator
            (((sqSet2 nP nR ×ˢ (Set.univ : Set Stream)).indicator
              (fun p : α => growMassWith ν K δ m cont ⟨nP, p.1.1⟩ (k' + 1) ⟨nR, p.1.2⟩ T p.2)) ∘
              fun a : α => (a.1, tailStream a.2))) := by
        funext ⟨a, ω⟩
        dsimp only [Gset, hhit_fn, Pi.add_apply]
        by_cases hsq : a ∈ sqSet2 nP nR
        · have hsm : (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
          rw [Set.indicator_of_mem hsm]
          by_cases hlt : vPr ν K δ m ⟨nP, a.1⟩ (k' + 1) ⟨nR, a.2⟩ < eps m
          · have hng : (a, ω) ∉ Gset := fun h => by
              have := h.2; simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq] at this; linarith
            rw [Set.indicator_of_notMem hng]; simp [growMassWith, hlt]
          · have hge : eps m ≤ vPr ν K δ m ⟨nP, a.1⟩ (k' + 1) ⟨nR, a.2⟩ := le_of_not_gt hlt
            have hgm : (a, ω) ∈ Gset := ⟨hsm, by simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq]; exact hge⟩
            rw [Set.indicator_of_mem hgm, Pi.add_apply]
            by_cases hh : hit ⟨nR, a.2⟩ (ω 0)
            · have hhm : (a, ω) ∈ hitSet := ⟨hsq.2, hh⟩
              rw [Set.indicator_of_mem hhm, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hhm), add_zero, Pi.add_apply]
              by_cases hcg : eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩ ≤ carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩
              · have hcm : (a, ω) ∈ cgSet := by dsimp only [cgSet]; show (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) a ≤ (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) a; rw [Set.indicator_of_mem hsq, Set.indicator_of_mem hsq]; exact hcg
                rw [Set.indicator_of_mem hcm, Set.indicator_of_notMem (show (a, ω) ∉ cgSetᶜ from not_not.mpr hcm), add_zero]
                simp only [carveFn, Function.comp_apply, hsq.1, hsq.2, hh, and_self, if_true,
                  growMassWith, hlt, if_false, not_true_eq_false, hcg]
              · have hcm : (a, ω) ∉ cgSet := by intro h; dsimp only [cgSet] at h; change (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) a ≤ (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) a at h; rw [Set.indicator_of_mem hsq, Set.indicator_of_mem hsq] at h; exact hcg h
                have hdm : ((a, tailStream ω), ω 0) ∈
                    extraSet ×ˢ (Set.univ : Set Draw) ∩
                    {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square} := ⟨⟨hsq.1, trivial⟩, hsq.2⟩
                rw [Set.indicator_of_notMem hcm, Set.indicator_of_mem (show (a, ω) ∈ cgSetᶜ from hcm), zero_add]
                simp only [Function.comp_apply, Set.indicator_of_mem hdm, Function.uncurry, hh, if_true,
                  growMassWith, hlt, if_false, if_neg (not_not.mpr hh), hcg]
                rfl
            · have hhm : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_notMem hhm, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hhm), zero_add]
              simp [Function.comp_apply, Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩),
                growMassWith, hlt, hh]
        · have hsm : (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
          rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem (fun h : (a, ω) ∈ Gset => hsm h.1)]
      rw [heq_f]; exact hcomb

lemma measurable_slotGrowMassWith_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ)
    (hcont : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    (i k slot T nP nR : ℕ) :
    Measurable (((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : (CellAt nP × CellAt nR) × Stream =>
        slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i k ⟨nR, p.1.2⟩ slot T p.2)) := by
  induction T generalizing k slot nR with
  | zero =>
    have : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : (CellAt nP × CellAt nR) × Stream =>
          slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i k ⟨nR, p.1.2⟩ slot 0 p.2) = 0 := by
      funext p; by_cases hp : p ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) <;> simp [slotGrowMassWith, hp]
    rw [this]; exact measurable_const
  | succ T ih =>
    let α := (CellAt nP × CellAt nR) × Stream
    let extraSet : Set α := {q : α | region ⟨nP, q.1.1⟩ ⊆ region square}
    have hα_extra : MeasurableSet extraSet :=
      (measurable_fst.comp measurable_fst) (measurableSet_subset_square nP)
    have hdec : Measurable (fun p : α => ((p.1, tailStream p.2), p.2 0)) :=
      (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    let hitSet : Set α := {p : α | region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0)}
    have hhit_set : MeasurableSet hitSet := by
      have hmap : Measurable (fun p : α => (p.1.2, p.2 0)) :=
        (measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd)
      exact hmap (measurableSet_hit_joint nR)
    let geSet : Set α := {p : α | eps m ≤ (sqSet2 nP nR).indicator
        (fun a => vPr ν K δ m ⟨nP, a.1⟩ k ⟨nR, a.2⟩) p.1}
    have hge_set : MeasurableSet geSet :=
      measurableSet_le measurable_const ((measurable_vPr_on ν K hK δ hδ m k nP nR).comp measurable_fst)
    have hsq_set : MeasurableSet ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)) :=
      (measurableSet_sqSet2 nP nR).prod MeasurableSet.univ
    have hnohit_part := (ih k slot nR).comp (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd))
    let carveFn : α → ℝ := fun p : α =>
        if region ⟨nP, p.1.1⟩ ⊆ region square ∧ region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0) then
          match bestChild m (uPr ν K δ m ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3) ⟨nR, p.1.2⟩ (p.2 0) with
          | none => 0
          | some A => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3 A T (tailStream p.2)
        else 0
    have hcarve_m : Measurable carveFn := by
      have hgu_m : Measurable (fun q : α × CellAt (nR + 1) =>
          (sqSet3 nP nR (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2.1⟩ 3 ⟨nR + 1, p.2.2⟩)
            (q.1.1.1, q.1.1.2, q.2)) :=
        (measurable_uPr_on ν K hK δ hδ m 3 nP nR (nR + 1)).comp
          (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
      have hgf_m : Measurable (fun q : α × CellAt (nR + 1) =>
          ((sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨nR, p.1.2.1⟩ 3 ⟨nR + 1, p.1.2.2⟩ T p.2)
            ((q.1.1.1, q.1.1.2, q.2), q.1.2)) :=
        (measurable_carveMassWith_on ν K hK δ hδ m cont hcont 3 T nP nR (nR + 1)).comp
          ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))
      have hbc := (measurable_bestChild_step (α := α) m nR
        (fun q => q.1.2) (measurable_snd.comp measurable_fst)
        extraSet hα_extra
        (fun q => uPr ν K δ m ⟨nP, q.1.1⟩ ⟨nR, q.1.2⟩ 3)
        (fun _ A => uPr_nonneg ν K δ m _ _ 3 A)
        (fun q : α × CellAt (nR + 1) =>
          (sqSet3 nP nR (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2.1⟩ 3 ⟨nR + 1, p.2.2⟩)
            (q.1.1.1, q.1.1.2, q.2)) hgu_m
        (fun q he hR A hA => Set.indicator_of_mem (show (q.1.1, q.1.2, A) ∈ sqSet3 nP nR (nR + 1) from ⟨he, hR, hA⟩) _)
        (fun q A => carveMassWith ν K δ m cont ⟨nP, q.1.1⟩ ⟨nR, q.1.2⟩ 3 A T q.2)
        (fun q : α × CellAt (nR + 1) =>
          ((sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => carveMassWith ν K δ m cont ⟨nP, p.1.1⟩ ⟨nR, p.1.2.1⟩ 3 ⟨nR + 1, p.1.2.2⟩ T p.2)
            ((q.1.1.1, q.1.1.2, q.2), q.1.2)) hgf_m
        (fun q he hR A hA => Set.indicator_of_mem (show ((q.1.1, q.1.2, A), q.2) ∈ (sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨he, hR, hA⟩, trivial⟩) _)).comp hdec
      have heq_c : carveFn = ((extraSet ×ˢ (Set.univ : Set Draw) ∩
            {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square}).indicator
          (fun p : α × Draw =>
            if hit ⟨nR, p.1.1.2⟩ p.2 then
              match bestChild m (uPr ν K δ m ⟨nP, p.1.1.1⟩ ⟨nR, p.1.1.2⟩ 3) ⟨nR, p.1.1.2⟩ p.2 with
              | none => 0
              | some A => carveMassWith ν K δ m cont ⟨nP, p.1.1.1⟩ ⟨nR, p.1.1.2⟩ 3 A T p.1.2
            else 0)) ∘ (fun p : α => ((p.1, tailStream p.2), p.2 0)) := by
        funext ⟨⟨P, R⟩, ω⟩
        dsimp only [carveFn]
        by_cases hcond : region ⟨nP, P⟩ ⊆ region square ∧ region ⟨nR, R⟩ ⊆ region square ∧ hit ⟨nR, R⟩ (ω 0)
        · have hdm : (((P, R), tailStream ω), ω 0) ∈
              extraSet ×ˢ (Set.univ : Set Draw) ∩
              {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square} := ⟨⟨hcond.1, trivial⟩, hcond.2.1⟩
          rw [if_pos hcond]; simp only [Function.comp_apply, Set.indicator_of_mem hdm, hcond.2.2, if_true]
        · rw [if_neg hcond]
          by_cases hdm : (((P, R), tailStream ω), ω 0) ∈
              extraSet ×ˢ (Set.univ : Set Draw) ∩
              {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square}
          · have hnh : ¬ hit ⟨nR, R⟩ (ω 0) := fun hh => hcond ⟨hdm.1.1, hdm.2, hh⟩
            simp only [Function.comp_apply, Set.indicator_of_mem hdm, hnh, if_false]
          · exact (Set.indicator_of_notMem hdm _).symm
      rw [heq_c]; exact hbc
    cases k with
    | zero =>
      by_cases hi : i = slot
      · let Gset : Set α := ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)) ∩ geSet
        let nohitFn : α → ℝ := ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : α => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i 0 ⟨nR, p.1.2⟩ slot T p.2) ∘
          fun p : α => (p.1, tailStream p.2)
        have hcomb : Measurable (Gset.indicator (hitSet.indicator carveFn + hitSetᶜ.indicator nohitFn)) :=
          ((hcarve_m.indicator hhit_set).add (hnohit_part.indicator hhit_set.compl)).indicator (hsq_set.inter hge_set)
        have heq_f : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
              (fun p : α => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i 0 ⟨nR, p.1.2⟩ slot (T + 1) p.2) =
            Gset.indicator (hitSet.indicator carveFn + hitSetᶜ.indicator nohitFn) := by
          funext ⟨a, ω⟩
          dsimp only [Gset, Pi.add_apply]
          by_cases hsq : a ∈ sqSet2 nP nR
          · have hsm : (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            rw [Set.indicator_of_mem hsm]
            by_cases hlt : vPr ν K δ m ⟨nP, a.1⟩ 0 ⟨nR, a.2⟩ < eps m
            · have hng : (a, ω) ∉ Gset := fun h => by
                have := h.2; simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq] at this; linarith
              rw [Set.indicator_of_notMem hng]; simp [slotGrowMassWith, hlt]
            · have hge : eps m ≤ vPr ν K δ m ⟨nP, a.1⟩ 0 ⟨nR, a.2⟩ := le_of_not_gt hlt
              have hgm : (a, ω) ∈ Gset := ⟨hsm, by simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq]; exact hge⟩
              rw [Set.indicator_of_mem hgm, Pi.add_apply]
              by_cases hh : hit ⟨nR, a.2⟩ (ω 0)
              · have hhm : (a, ω) ∈ hitSet := ⟨hsq.2, hh⟩
                rw [Set.indicator_of_mem hhm, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hhm), add_zero]
                simp [carveFn, slotGrowMassWith, hlt, hh, hi, hsq.1, hsq.2]
              · have hhm : (a, ω) ∉ hitSet := fun h => hh h.2
                rw [Set.indicator_of_notMem hhm, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hhm), zero_add]
                simp [nohitFn, Function.comp_apply,
                  Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩),
                  slotGrowMassWith, hlt, hh]
          · have hsm : (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
            rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem (fun h : (a, ω) ∈ Gset => hsm h.1)]
        rw [heq_f]; exact hcomb
      · have hzero : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i 0 ⟨nR, p.1.2⟩ slot (T + 1) p.2) = 0 := by
          funext ⟨a, ω⟩
          by_cases hsq : a ∈ sqSet2 nP nR
          · rw [Set.indicator_of_mem (show (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩)]
            exact slotGrowMassWith_zero_of_not_mem ν K δ m cont _ i 0 _ slot (T + 1) ω (by simp; omega)
          · rw [Set.indicator_of_notMem (show (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from fun h => hsq h.1)]; rfl
        rw [hzero]; exact measurable_const
    | succ k' =>
      let gChild : ℕ → α × CellAt (nR + 1) → ℝ := fun sl q =>
          if eps m ≤ (sqSet2 nP (nR + 1)).indicator
              (fun a => vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, a.2⟩) (q.1.1.1, q.2)
           then ((sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
              (fun p => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i k' ⟨nR + 1, p.1.2⟩ sl T p.2)
              ((q.1.1.1, q.2), q.1.2)
           else 0
      have hg_child : ∀ sl, Measurable (gChild sl) := fun sl => by
        have hp1 : Measurable (fun q : α × CellAt (nR + 1) => (q.1.1.1, q.2)) :=
          ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
        have hv : Measurable (fun q : α × CellAt (nR + 1) =>
            (sqSet2 nP (nR + 1)).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, a.2⟩) (q.1.1.1, q.2)) :=
          (measurable_vPr_on ν K hK δ hδ m k' nP (nR + 1)).comp hp1
        have hp2 : Measurable (fun q : α × CellAt (nR + 1) => ((q.1.1.1, q.2), q.1.2)) :=
          hp1.prodMk (measurable_snd.comp measurable_fst)
        have hgr : Measurable (fun q : α × CellAt (nR + 1) =>
            ((sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
              (fun p => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i k' ⟨nR + 1, p.1.2⟩ sl T p.2)
              ((q.1.1.1, q.2), q.1.2)) :=
          (ih k' sl (nR + 1)).comp hp2
        exact measurable_ite_prop (measurableSet_le measurable_const hv) hgr measurable_const
      let al1Set : Set (α × Draw) := {p | region ⟨nR, p.1.1.2⟩ ⊆ region square ∧ alive (add ⟨nR, p.1.1.2⟩ (wall p.2 1))}
      let al2Set : Set (α × Draw) := {p | region ⟨nR, p.1.1.2⟩ ⊆ region square ∧ alive (add ⟨nR, p.1.1.2⟩ (wall p.2 (-1)))}
      have hpair_m : Measurable (fun p : α × Draw => (p.1.1.2, p.2)) :=
        ((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
      have hal1_m : MeasurableSet al1Set := hpair_m (measurableSet_alive_add_joint nR 1)
      have hal2_m : MeasurableSet al2Set := hpair_m (measurableSet_alive_add_joint nR (-1))
      have hw1_m : Measurable (fun p : α × Draw => (p.1, (Fin.cons (wall p.2 1) p.1.1.2 : CellAt (nR + 1)))) :=
        measurable_cons_wall_pair nR (fun q : α => q.1.2) (measurable_snd.comp measurable_fst) 1
      have hw2_m : Measurable (fun p : α × Draw => (p.1, (Fin.cons (wall p.2 (-1)) p.1.1.2 : CellAt (nR + 1)))) :=
        measurable_cons_wall_pair nR (fun q : α => q.1.2) (measurable_snd.comp measurable_fst) (-1)
      let f1_2s := (hg_child (2 * slot)).comp hw1_m
      let f2_2s1 := (hg_child (2 * slot + 1)).comp hw2_m
      let f2_2s := (hg_child (2 * slot)).comp hw2_m
      let branchF : α × Draw → ℝ :=
        al1Set.indicator (al2Set.indicator (fun p => gChild (2 * slot) (p.1, Fin.cons (wall p.2 1) p.1.1.2) +
            gChild (2 * slot + 1) (p.1, Fin.cons (wall p.2 (-1)) p.1.1.2)) +
          al2Setᶜ.indicator (fun p => gChild (2 * slot) (p.1, Fin.cons (wall p.2 1) p.1.1.2))) +
        al1Setᶜ.indicator (al2Set.indicator (fun p => gChild (2 * slot) (p.1, Fin.cons (wall p.2 (-1)) p.1.1.2)))
      have hbranch_m : Measurable branchF :=
        (((f1_2s.add f2_2s1).indicator hal2_m).add (f1_2s.indicator hal2_m.compl)).indicator hal1_m
          |>.add ((f2_2s.indicator hal2_m).indicator hal1_m.compl)
      have hsp := hbranch_m.comp hdec
      let cgSet : Set α := {p : α |
          (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) p.1 ≤
          (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) p.1}
      have hcg_set : MeasurableSet cgSet :=
        measurableSet_le
          ((measurable_eGrowPr_on ν K hK δ hδ m k' nP nR).comp measurable_fst)
          ((measurable_carvePr_on ν K hK δ hδ m nP nR).comp measurable_fst)
      let carveSlotFn : α → ℝ := if i = slot * 2 ^ (k' + 1) then carveFn else 0
      have hcarve_slot_m : Measurable carveSlotFn := by
        dsimp only [carveSlotFn]; split_ifs; exact hcarve_m; exact measurable_const
      let hhit_fn : α → ℝ := cgSet.indicator carveSlotFn + cgSetᶜ.indicator (branchF ∘ fun p : α => ((p.1, tailStream p.2), p.2 0))
      have hhit_part : Measurable hhit_fn := (hcarve_slot_m.indicator hcg_set).add (hsp.indicator hcg_set.compl)
      let Gset : Set α := ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)) ∩ geSet
      have hcomb := ((hhit_part.indicator hhit_set).add (hnohit_part.indicator hhit_set.compl)).indicator
          (hsq_set.inter hge_set)
      have heq_f : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i (k' + 1) ⟨nR, p.1.2⟩ slot (T + 1) p.2) =
          Gset.indicator (hitSet.indicator hhit_fn + hitSetᶜ.indicator
            (((sqSet2 nP nR ×ˢ (Set.univ : Set Stream)).indicator
              (fun p : α => slotGrowMassWith ν K δ m cont ⟨nP, p.1.1⟩ i (k' + 1) ⟨nR, p.1.2⟩ slot T p.2)) ∘
              fun a : α => (a.1, tailStream a.2))) := by
        funext ⟨a, ω⟩
        dsimp only [Gset, hhit_fn, Pi.add_apply]
        by_cases hsq : a ∈ sqSet2 nP nR
        · have hsm : (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
          rw [Set.indicator_of_mem hsm]
          by_cases hlt : vPr ν K δ m ⟨nP, a.1⟩ (k' + 1) ⟨nR, a.2⟩ < eps m
          · have hng : (a, ω) ∉ Gset := fun h => by
              have := h.2; simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq] at this; linarith
            rw [Set.indicator_of_notMem hng]; simp [slotGrowMassWith, hlt]
          · have hge : eps m ≤ vPr ν K δ m ⟨nP, a.1⟩ (k' + 1) ⟨nR, a.2⟩ := le_of_not_gt hlt
            have hgm : (a, ω) ∈ Gset := ⟨hsm, by simp only [geSet, Set.mem_ofPred_eq, Set.indicator_of_mem hsq]; exact hge⟩
            rw [Set.indicator_of_mem hgm, Pi.add_apply]
            by_cases hh : hit ⟨nR, a.2⟩ (ω 0)
            · have hhm : (a, ω) ∈ hitSet := ⟨hsq.2, hh⟩
              rw [Set.indicator_of_mem hhm, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hhm), add_zero, Pi.add_apply]
              by_cases hcg : eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩ ≤ carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩
              · have hcm : (a, ω) ∈ cgSet := by dsimp only [cgSet]; show (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) a ≤ (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) a; rw [Set.indicator_of_mem hsq, Set.indicator_of_mem hsq]; exact hcg
                rw [Set.indicator_of_mem hcm, Set.indicator_of_notMem (show (a, ω) ∉ cgSetᶜ from not_not.mpr hcm), add_zero]
                dsimp only [carveSlotFn]
                by_cases hi : i = slot * 2 ^ (k' + 1)
                · rw [if_pos hi]; simp [carveFn, slotGrowMassWith, hlt, hh, hcg, hi, hsq.1, hsq.2]
                · rw [if_neg hi]; simp [slotGrowMassWith, hlt, hh, hcg, hi]
              · have hcm : (a, ω) ∉ cgSet := by intro h; dsimp only [cgSet] at h; change (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) a ≤ (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) a at h; rw [Set.indicator_of_mem hsq, Set.indicator_of_mem hsq] at h; exact hcg h
                rw [Set.indicator_of_notMem hcm, Set.indicator_of_mem (show (a, ω) ∈ cgSetᶜ from hcm), zero_add]
                simp only [slotGrowMassWith, hlt, if_false, hh, if_neg (not_not.mpr hh), hcg, Function.comp_apply, branchF, Pi.add_apply]
                have h1s : region ⟨nR + 1, Fin.cons (wall (ω 0) 1) a.2⟩ ⊆ region square := (region_add_subset _ _).trans hsq.2
                have h2s : region ⟨nR + 1, Fin.cons (wall (ω 0) (-1)) a.2⟩ ⊆ region square := (region_add_subset _ _).trans hsq.2
                by_cases ha1 : alive (add ⟨nR, a.2⟩ (wall (ω 0) 1)) <;>
                by_cases ha2 : alive (add ⟨nR, a.2⟩ (wall (ω 0) (-1)))
                · have hm1 : ((a, tailStream ω), ω 0) ∈ al1Set := ⟨hsq.2, ha1⟩
                  have hm2 : ((a, tailStream ω), ω 0) ∈ al2Set := ⟨hsq.2, ha2⟩
                  simp only [Set.indicator_of_mem hm1, Set.indicator_of_notMem (show _ ∉ al1Setᶜ from not_not.mpr hm1), add_zero,
                    Set.indicator_of_mem hm2, Set.indicator_of_notMem (show _ ∉ al2Setᶜ from not_not.mpr hm2)]
                  simp only [split_eq_two hh ha1 ha2, List.length_cons, List.length_nil, Nat.lt_add_one, Nat.zero_lt_succ,
                    ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, gChild, not_true_eq_false, if_false,
                    Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) 1) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h1s⟩),
                    Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) (-1)) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h2s⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) 1) a.2), tailStream ω) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h1s⟩, trivial⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) (-1)) a.2), tailStream ω) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h2s⟩, trivial⟩)]
                  simp only [not_true_eq_false, if_false, add]
                  dsimp only [Pi.add_apply]
                  rw [Set.indicator_of_mem hm2, Set.indicator_of_notMem (show _ ∉ al2Setᶜ from not_not.mpr hm2), add_zero]
                  simp only [Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) 1) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h1s⟩),
                    Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) (-1)) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h2s⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) 1) a.2), tailStream ω) ∈ sqSet2 nP (nR + 1) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h1s⟩, trivial⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) (-1)) a.2), tailStream ω) ∈ sqSet2 nP (nR + 1) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h2s⟩, trivial⟩)]
                  congr 1 <;> (split_ifs <;> rfl)
                · have hm1 : ((a, tailStream ω), ω 0) ∈ al1Set := ⟨hsq.2, ha1⟩
                  have hm2 : ((a, tailStream ω), ω 0) ∉ al2Set := fun h => ha2 h.2
                  simp only [Set.indicator_of_mem hm1, Set.indicator_of_notMem (show _ ∉ al1Setᶜ from not_not.mpr hm1), add_zero,
                    Set.indicator_of_notMem hm2, Set.indicator_of_mem (show _ ∈ al2Setᶜ from hm2), zero_add]
                  simp only [split_eq_left hh ha1 ha2, List.length_cons, List.length_nil, Nat.zero_lt_succ,
                    lt_self_iff_false, ↓reduceDIte, List.getElem_cons_zero, add_zero, gChild, not_true_eq_false, if_false,
                    Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) 1) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h1s⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) 1) a.2), tailStream ω) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h1s⟩, trivial⟩)]
                  simp only [not_true_eq_false, if_false, add]
                  dsimp only [Pi.add_apply]
                  rw [Set.indicator_of_notMem hm2, Set.indicator_of_mem (show _ ∈ al2Setᶜ from hm2), zero_add]
                  simp only [Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) 1) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h1s⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) 1) a.2), tailStream ω) ∈ sqSet2 nP (nR + 1) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h1s⟩, trivial⟩)]
                  by_cases h : eps m ≤ vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, Fin.cons (wall (ω 0) 1) a.2⟩ <;> simp [h]
                · have hm1 : ((a, tailStream ω), ω 0) ∉ al1Set := fun h => ha1 h.2
                  have hm2 : ((a, tailStream ω), ω 0) ∈ al2Set := ⟨hsq.2, ha2⟩
                  rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem (show _ ∈ al1Setᶜ from hm1), zero_add,
                      Set.indicator_of_mem hm2]
                  simp only [split_eq_right hh ha1 ha2, List.length_cons, List.length_nil, Nat.zero_lt_succ,
                    lt_self_iff_false, ↓reduceDIte, List.getElem_cons_zero, add_zero, gChild,
                    Set.indicator_of_mem (show (a.1, Fin.cons (wall (ω 0) (-1)) a.2) ∈ sqSet2 nP (nR + 1) from ⟨hsq.1, h2s⟩),
                    Set.indicator_of_mem (show ((a.1, Fin.cons (wall (ω 0) (-1)) a.2), tailStream ω) ∈ (sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream) from ⟨⟨hsq.1, h2s⟩, trivial⟩)]
                  simp only [not_true_eq_false, if_false, add]
                  rfl
                · have hm1 : ((a, tailStream ω), ω 0) ∉ al1Set := fun h => ha1 h.2
                  have hm2 : ((a, tailStream ω), ω 0) ∉ al2Set := fun h => ha2 h.2
                  rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem (show _ ∈ al1Setᶜ from hm1), zero_add,
                      Set.indicator_of_notMem hm2]
                  simp [split_eq_nil hh ha1 ha2]
            · have hhm : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_notMem hhm, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hhm), zero_add]
              simp [Function.comp_apply, Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩),
                slotGrowMassWith, hlt, hh]
        · have hsm : (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := fun h => hsq h.1
          rw [Set.indicator_of_notMem hsm, Set.indicator_of_notMem (fun h : (a, ω) ∈ Gset => hsm h.1)]
      rw [heq_f]; exact hcomb

lemma measurable_WFin_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n nP T : ℕ) :
    Measurable ((({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nP × Stream => WFin ν K δ m n ⟨nP, p.1⟩ T p.2)) := by
  induction n generalizing nP T with
  | zero =>
    have : (({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : CellAt nP × Stream => WFin ν K δ m 0 ⟨nP, p.1⟩ T p.2) =
        (({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator 1 := by
      funext p; by_cases hp : p ∈ ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream) <;> simp [WFin, hp]
    rw [this]; exact measurable_const.indicator ((measurableSet_subset_square nP).prod MeasurableSet.univ)
  | succ n ih =>
    have hinv_m : Measurable (((sqSet2 nP nP).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ m ⟨nP, a.2⟩))⁻¹) :=
      (measurable_vPr_on ν K hK δ hδ m m nP nP).inv
    have hg_m := measurable_growMassWith_on ν K hK δ hδ m (WFin ν K δ m n) (fun nA T' => ih nA T') m T nP nP
    have hdiag : Measurable (fun p : CellAt nP × Stream => ((p.1, p.1), p.2)) :=
      (measurable_fst.prodMk measurable_fst).prodMk measurable_snd
    let prodFn : CellAt nP × Stream → ℝ :=
      (((sqSet2 nP nP).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ m ⟨nP, a.2⟩))⁻¹ ∘ fun p => (p.1, p.1)) *
      (((sqSet2 nP nP) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p => growMassWith ν K δ m (WFin ν K δ m n) ⟨nP, p.1.1⟩ m ⟨nP, p.1.2⟩ T p.2) ∘ fun p => ((p.1, p.1), p.2))
    have hprod_m : Measurable prodFn := (hinv_m.comp (measurable_fst.prodMk measurable_fst)).mul (hg_m.comp hdiag)
    let Gset : Set (CellAt nP × Stream) :=
      ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)) ∩
      {p | 2 ≤ (sqSet2 nP nP).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ m ⟨nP, a.2⟩) (p.1, p.1)}
    have hG_m : MeasurableSet Gset :=
      ((measurableSet_subset_square nP).prod MeasurableSet.univ).inter
        (measurableSet_le measurable_const ((measurable_vPr_on ν K hK δ hδ m m nP nP).comp (measurable_fst.prodMk measurable_fst)))
    have heq_f : (({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : CellAt nP × Stream => WFin ν K δ m (n + 1) ⟨nP, p.1⟩ T p.2) = Gset.indicator prodFn := by
      funext ⟨P, ω⟩
      by_cases hP : region ⟨nP, P⟩ ⊆ region square
      · have hmS : (P, ω) ∈ ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)) := ⟨hP, trivial⟩
        have hm2 : (P, P) ∈ sqSet2 nP nP := ⟨hP, hP⟩
        rw [Set.indicator_of_mem hmS]
        by_cases hv : 2 ≤ vPr ν K δ m ⟨nP, P⟩ m ⟨nP, P⟩
        · have hmG : (P, ω) ∈ Gset := ⟨hmS, by simp [Set.indicator_of_mem hm2, hv]⟩
          rw [Set.indicator_of_mem hmG]
          simp [prodFn, WFin, hv, Set.indicator_of_mem hm2, Set.indicator_of_mem (show ((P, P), ω) ∈ sqSet2 nP nP ×ˢ (Set.univ : Set Stream) from ⟨hm2, trivial⟩)]
        · have hmG : (P, ω) ∉ Gset := fun h => by
            have := h.2; simp [Set.indicator_of_mem hm2] at this; exact hv this
          rw [Set.indicator_of_notMem hmG]; simp [WFin, hv]
      · have hmS : (P, ω) ∉ ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)) := fun h => hP h.1
        rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem (fun h : (P, ω) ∈ Gset => hmS h.1)]
    rw [heq_f]; exact hprod_m.indicator hG_m

lemma measurable_XFin_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n i nP T : ℕ) :
    Measurable ((({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nP × Stream => XFin ν K δ m n ⟨nP, p.1⟩ i T p.2)) := by
  have hinv_m : Measurable (((sqSet2 nP nP).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ m ⟨nP, a.2⟩))⁻¹) :=
    (measurable_vPr_on ν K hK δ hδ m m nP nP).inv
  have hg_m := measurable_slotGrowMassWith_on ν K hK δ hδ m (WFin ν K δ m n)
    (fun nA T' => measurable_WFin_on ν K hK δ hδ m n nA T') i m 0 T nP nP
  have hdiag : Measurable (fun p : CellAt nP × Stream => ((p.1, p.1), p.2)) :=
    (measurable_fst.prodMk measurable_fst).prodMk measurable_snd
  let prodFn : CellAt nP × Stream → ℝ :=
    (((sqSet2 nP nP).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ m ⟨nP, a.2⟩))⁻¹ ∘ fun p => (p.1, p.1)) *
    (((sqSet2 nP nP) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p => slotGrowMassWith ν K δ m (WFin ν K δ m n) ⟨nP, p.1.1⟩ i m ⟨nP, p.1.2⟩ 0 T p.2) ∘ fun p => ((p.1, p.1), p.2))
  have hprod_m : Measurable prodFn := (hinv_m.comp (measurable_fst.prodMk measurable_fst)).mul (hg_m.comp hdiag)
  let Gset : Set (CellAt nP × Stream) :=
    ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)) ∩
    {p | 2 ≤ (sqSet2 nP nP).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ m ⟨nP, a.2⟩) (p.1, p.1)}
  have hG_m : MeasurableSet Gset :=
    ((measurableSet_subset_square nP).prod MeasurableSet.univ).inter
      (measurableSet_le measurable_const ((measurable_vPr_on ν K hK δ hδ m m nP nP).comp (measurable_fst.prodMk measurable_fst)))
  have heq_f : (({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : CellAt nP × Stream => XFin ν K δ m n ⟨nP, p.1⟩ i T p.2) = Gset.indicator prodFn := by
    funext ⟨P, ω⟩
    by_cases hP : region ⟨nP, P⟩ ⊆ region square
    · have hmS : (P, ω) ∈ ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)) := ⟨hP, trivial⟩
      have hm2 : (P, P) ∈ sqSet2 nP nP := ⟨hP, hP⟩
      rw [Set.indicator_of_mem hmS]
      by_cases hv : 2 ≤ vPr ν K δ m ⟨nP, P⟩ m ⟨nP, P⟩
      · have hmG : (P, ω) ∈ Gset := ⟨hmS, by simp [Set.indicator_of_mem hm2, hv]⟩
        rw [Set.indicator_of_mem hmG]
        simp [prodFn, XFin, hv, Set.indicator_of_mem hm2, Set.indicator_of_mem (show ((P, P), ω) ∈ sqSet2 nP nP ×ˢ (Set.univ : Set Stream) from ⟨hm2, trivial⟩)]
      · have hmG : (P, ω) ∉ Gset := fun h => by
          have := h.2; simp [Set.indicator_of_mem hm2] at this; exact hv this
        rw [Set.indicator_of_notMem hmG]; simp [XFin, hv]
    · have hmS : (P, ω) ∉ ({P : CellAt nP | region ⟨nP, P⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)) := fun h => hP h.1
      rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem (fun h : (P, ω) ∈ Gset => hmS h.1)]
  rw [heq_f]; exact hprod_m.indicator hG_m

lemma measurable_WFin (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ) {P : Cell}
    (hP : region P ⊆ region square) (T : ℕ) :
    Measurable (WFin ν K δ m n P T) := by
  have hm := (measurable_WFin_on ν K hK δ hδ m n P.1 T).comp ((measurable_const (a := P.2)).prodMk measurable_id)
  have heq : WFin ν K δ m n P T =
      (({Q : CellAt P.1 | region ⟨P.1, Q⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : CellAt P.1 × Stream => WFin ν K δ m n ⟨P.1, p.1⟩ T p.2)) ∘ (fun ω => (P.2, ω)) := by
    funext ω; simp only [Function.comp_apply]
    rw [Set.indicator_of_mem (show (P.2, ω) ∈ {Q : CellAt P.1 | region ⟨P.1, Q⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream) from ⟨hP, trivial⟩)]
  rw [heq]; exact hm

lemma measurable_XFin (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ) {P : Cell}
    (hP : region P ⊆ region square) (i T : ℕ) :
    Measurable (XFin ν K δ m n P i T) := by
  have hm := (measurable_XFin_on ν K hK δ hδ m n i P.1 T).comp ((measurable_const (a := P.2)).prodMk measurable_id)
  have heq : XFin ν K δ m n P i T =
      (({Q : CellAt P.1 | region ⟨P.1, Q⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : CellAt P.1 × Stream => XFin ν K δ m n ⟨P.1, p.1⟩ i T p.2)) ∘ (fun ω => (P.2, ω)) := by
    funext ω; simp only [Function.comp_apply]
    rw [Set.indicator_of_mem (show (P.2, ω) ∈ {Q : CellAt P.1 | region ⟨P.1, Q⟩ ⊆ region square} ×ˢ (Set.univ : Set Stream) from ⟨hP, trivial⟩)]
  rw [heq]; exact hm

lemma measurable_carveMassWith (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ)
    (hcont : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    {P R0 R : Cell} (hP : region P ⊆ region square) (hR0 : region R0 ⊆ region square) (hR : region R ⊆ region square)
    (j T : ℕ) :
    Measurable (carveMassWith ν K δ m cont P R0 j R T) := by
  have hm := (measurable_carveMassWith_on ν K hK δ hδ m cont hcont j T P.1 R0.1 R.1).comp
    ((measurable_const (a := (P.2, R0.2, R.2))).prodMk measurable_id)
  have heq : carveMassWith ν K δ m cont P R0 j R T =
      (((sqSet3 P.1 R0.1 R.1) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : (CellAt P.1 × CellAt R0.1 × CellAt R.1) × Stream =>
          carveMassWith ν K δ m cont ⟨P.1, p.1.1⟩ ⟨R0.1, p.1.2.1⟩ j ⟨R.1, p.1.2.2⟩ T p.2)) ∘
        (fun ω => ((P.2, R0.2, R.2), ω)) := by
    funext ω; simp only [Function.comp_apply]
    rw [Set.indicator_of_mem (show ((P.2, R0.2, R.2), ω) ∈ sqSet3 P.1 R0.1 R.1 ×ˢ (Set.univ : Set Stream) from ⟨⟨hP, hR0, hR⟩, trivial⟩)]
  rw [heq]; exact hm

lemma measurable_growMassWith (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ)
    (hcont : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    {P R : Cell} (hP : region P ⊆ region square) (hR : region R ⊆ region square)
    (k T : ℕ) :
    Measurable (growMassWith ν K δ m cont P k R T) := by
  have hm := (measurable_growMassWith_on ν K hK δ hδ m cont hcont k T P.1 R.1).comp
    ((measurable_const (a := (P.2, R.2))).prodMk measurable_id)
  have heq : growMassWith ν K δ m cont P k R T =
      (((sqSet2 P.1 R.1) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : (CellAt P.1 × CellAt R.1) × Stream =>
          growMassWith ν K δ m cont ⟨P.1, p.1.1⟩ k ⟨R.1, p.1.2⟩ T p.2)) ∘
        (fun ω => ((P.2, R.2), ω)) := by
    funext ω; simp only [Function.comp_apply]
    rw [Set.indicator_of_mem (show ((P.2, R.2), ω) ∈ sqSet2 P.1 R.1 ×ˢ (Set.univ : Set Stream) from ⟨⟨hP, hR⟩, trivial⟩)]
  rw [heq]; exact hm

lemma measurable_slotGrowMassWith (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ)
    (hcont : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    {P R : Cell} (hP : region P ⊆ region square) (hR : region R ⊆ region square)
    (i k slot T : ℕ) :
    Measurable (slotGrowMassWith ν K δ m cont P i k R slot T) := by
  have hm := (measurable_slotGrowMassWith_on ν K hK δ hδ m cont hcont i k slot T P.1 R.1).comp
    ((measurable_const (a := (P.2, R.2))).prodMk measurable_id)
  have heq : slotGrowMassWith ν K δ m cont P i k R slot T =
      (((sqSet2 P.1 R.1) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : (CellAt P.1 × CellAt R.1) × Stream =>
          slotGrowMassWith ν K δ m cont ⟨P.1, p.1.1⟩ i k ⟨R.1, p.1.2⟩ slot T p.2)) ∘
        (fun ω => ((P.2, R.2), ω)) := by
    funext ω; simp only [Function.comp_apply]
    rw [Set.indicator_of_mem (show ((P.2, R.2), ω) ∈ sqSet2 P.1 R.1 ×ˢ (Set.univ : Set Stream) from ⟨⟨hP, hR⟩, trivial⟩)]
  rw [heq]; exact hm

end FiniteHorizon

section MomentAndDiag

lemma measurableSet_hit_cell {R : Cell} (hR : region R ⊆ region square) :
    MeasurableSet {z : Draw | hit R z} := by
  have hm := ((measurable_const (a := R.2)).prodMk measurable_id) (measurableSet_hit_joint R.1)
  have heq : {z : Draw | hit R z} = (fun z : Draw => (R.2, z)) ⁻¹'
      {p : CellAt R.1 × Draw | region ⟨R.1, p.1⟩ ⊆ region square ∧ hit ⟨R.1, p.1⟩ p.2} := by
    ext z; simp [hR]
  rw [heq]; exact hm

lemma integral_hit_split (ν : Measure Draw) [IsProbabilityMeasure ν]
    {R : Cell} (hR : region R ⊆ region square)
    {g : Draw → ℝ} {C : ℝ} (hg : Integrable g ν) (h0 : ∀ z, ¬ hit R z → g z = C) :
    ∫ z, g z ∂ν = (1 - ν.real {z | hit R z}) * C + ∫ z in {z | hit R z}, g z ∂ν := by
  have hhm : MeasurableSet {z : Draw | hit R z} := measurableSet_hit_cell hR
  rw [← integral_add_compl hhm hg, add_comm]
  congr 1
  rw [setIntegral_congr_fun hhm.compl (fun z hz => h0 z hz), setIntegral_const, smul_eq_mul]
  congr 1
  rw [measureReal_compl hhm, probReal_univ]

lemma integrable_consStream_inner (ν : Measure Draw) [IsProbabilityMeasure ν]
    {f : Stream → ℝ} (hf : Measurable f) {M : ℝ} (hbd : ∀ ω, |f ω| ≤ M) :
    Integrable (fun z => ∫ ω', f (consStream z ω') ∂(process ν)) ν := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  have hint_prod : Integrable (fun p : Draw × Stream => f (consStream p.1 p.2)) (ν.prod (process ν)) :=
    integrable_of_bounded (ν.prod (process ν)) (hf.comp measurable_consStream) (fun p => hbd _)
  exact hint_prod.integral_prod_left

lemma integral_carveMassWith_succ_eq (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω) (hc_le : ∀ R T ω, cont R T ω ≤ M)
    (hc_m : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    {P R0 R : Cell} (hP : region P ⊆ region square) (hR0 : region R0 ⊆ region square) (hR : region R ⊆ region square)
    (j T : ℕ) (hge : eps m ≤ uPr ν K δ m P R0 (j + 1) R) :
    ∫ ω, carveMassWith ν K δ m cont P R0 (j + 1) R (T + 1) ω ∂(process ν) =
      (1 - ν.real {z | hit R z}) * (∫ ω, carveMassWith ν K δ m cont P R0 (j + 1) R T ω ∂(process ν)) +
      ∫ z in {z | hit R z}, (match bestChild m (uPr ν K δ m P R0 j) R z with
        | none => 0
        | some A => ∫ ω', carveMassWith ν K δ m cont P R0 j A T ω' ∂(process ν)) ∂ν := by
  have hfm := measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR0 hR (j + 1) (T + 1)
  have hbd : ∀ ω, |carveMassWith ν K δ m cont P R0 (j + 1) R (T + 1) ω| ≤ M := fun ω => by
    rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R0 (j + 1) R (T + 1) ω)]
    exact carveMassWith_le ν K δ m hM hc_le P R0 (j + 1) R (T + 1) ω
  rw [integral_head_tail ν _ hfm M hbd]
  have hlt : ¬ uPr ν K δ m P R0 (j + 1) R < eps m := not_lt.mpr hge
  rw [integral_hit_split ν hR (integrable_consStream_inner ν hfm hbd)
    (C := ∫ ω', carveMassWith ν K δ m cont P R0 (j + 1) R T ω' ∂(process ν))
    (fun z hz => by congr 1; funext ω'; simp [carveMassWith, hlt, hz, consStream_zero, tailStream_consStream])]
  congr 1
  refine setIntegral_congr_fun (measurableSet_hit_cell hR) fun z hz => ?_
  have hrew : (fun ω' => carveMassWith ν K δ m cont P R0 (j + 1) R (T + 1) (consStream z ω')) =
      (match bestChild m (uPr ν K δ m P R0 j) R z with
       | none => fun _ => (0 : ℝ)
       | some A => fun ω' => carveMassWith ν K δ m cont P R0 j A T ω') := by
    funext ω'
    simp only [carveMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, tailStream_consStream]
    cases bestChild m (uPr ν K δ m P R0 j) R z <;> rfl
  rw [hrew]
  cases bestChild m (uPr ν K δ m P R0 j) R z <;> simp

lemma integral_growMassWith_succ_eq (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω) (hc_le : ∀ R T ω, cont R T ω ≤ M)
    (hc_m : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    {P R : Cell} (hP : region P ⊆ region square) (hR : region R ⊆ region square)
    (k T : ℕ) (hge : eps m ≤ vPr ν K δ m P k R) :
    ∫ ω, growMassWith ν K δ m cont P k R (T + 1) ω ∂(process ν) =
      (1 - ν.real {z | hit R z}) * (∫ ω, growMassWith ν K δ m cont P k R T ω ∂(process ν)) +
      ∫ z in {z | hit R z}, (match k with
        | 0 => match bestChild m (uPr ν K δ m P R 3) R z with
          | none => 0
          | some A => ∫ ω', carveMassWith ν K δ m cont P R 3 A T ω' ∂(process ν)
        | k' + 1 =>
          if eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R then
            match bestChild m (uPr ν K δ m P R 3) R z with
            | none => 0
            | some A => ∫ ω', carveMassWith ν K δ m cont P R 3 A T ω' ∂(process ν)
          else
            (if h0 : 0 < (split R z).length then
              if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                ∫ ω', growMassWith ν K δ m cont P k' (split R z)[0] T ω' ∂(process ν) else 0 else 0) +
            (if h1 : 1 < (split R z).length then
              if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                ∫ ω', growMassWith ν K δ m cont P k' (split R z)[1] T ω' ∂(process ν) else 0 else 0)) ∂ν := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  have hfm := measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR k (T + 1)
  have hM' : 0 ≤ (2 : ℝ) ^ k * M := by positivity
  have hbd : ∀ ω, |growMassWith ν K δ m cont P k R (T + 1) ω| ≤ (2 : ℝ) ^ k * M := fun ω => by
    rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k R (T + 1) ω)]
    exact growMassWith_le ν K δ m hM hc_le P k R (T + 1) ω
  rw [integral_head_tail ν _ hfm ((2 : ℝ) ^ k * M) hbd]
  have hlt : ¬ vPr ν K δ m P k R < eps m := not_lt.mpr hge
  rw [integral_hit_split ν hR (integrable_consStream_inner ν hfm hbd)
    (C := ∫ ω', growMassWith ν K δ m cont P k R T ω' ∂(process ν))
    (fun z hz => by congr 1; funext ω'; simp [growMassWith, hlt, hz, consStream_zero, tailStream_consStream])]
  congr 1
  refine setIntegral_congr_fun (measurableSet_hit_cell hR) fun z hz => ?_
  cases k with
  | zero =>
    have hrew : (fun ω' => growMassWith ν K δ m cont P 0 R (T + 1) (consStream z ω')) =
        (match bestChild m (uPr ν K δ m P R 3) R z with
         | none => fun _ => (0 : ℝ)
         | some A => fun ω' => carveMassWith ν K δ m cont P R 3 A T ω') := by
      funext ω'
      simp only [growMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, tailStream_consStream]
      cases bestChild m (uPr ν K δ m P R 3) R z <;> rfl
    rw [hrew]; cases bestChild m (uPr ν K δ m P R 3) R z <;> simp
  | succ k' =>
    dsimp only
    by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
    · rw [if_pos hcg]
      have hrew : (fun ω' => growMassWith ν K δ m cont P (k' + 1) R (T + 1) (consStream z ω')) =
          (match bestChild m (uPr ν K δ m P R 3) R z with
           | none => fun _ => (0 : ℝ)
           | some A => fun ω' => carveMassWith ν K δ m cont P R 3 A T ω') := by
        funext ω'
        simp only [growMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, if_true, tailStream_consStream]
        cases bestChild m (uPr ν K δ m P R 3) R z <;> rfl
      rw [hrew]; cases bestChild m (uPr ν K δ m P R 3) R z <;> simp
    · rw [if_neg hcg]
      have hrew : (fun ω' => growMassWith ν K δ m cont P (k' + 1) R (T + 1) (consStream z ω')) =
          fun ω' =>
            (if h0 : 0 < (split R z).length then
              if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                growMassWith ν K δ m cont P k' (split R z)[0] T ω' else 0 else 0) +
            (if h1 : 1 < (split R z).length then
              if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                growMassWith ν K δ m cont P k' (split R z)[1] T ω' else 0 else 0) := by
        funext ω'
        simp only [growMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, tailStream_consStream]
      rw [hrew]
      have hi0 : Integrable (fun ω' => if h0 : 0 < (split R z).length then
          if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
            growMassWith ν K δ m cont P k' (split R z)[0] T ω' else 0 else 0) (process ν) := by
        split_ifs with h0 hge0
        · have hAsq := (region_split_subset R z _ (List.getElem_mem h0)).trans hR
          exact integrable_of_bounded (process ν)
            (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hAsq k' T)
            (fun ω' => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k' _ T ω')]; exact growMassWith_le ν K δ m hM hc_le P k' _ T ω')
        · exact integrable_zero _ _ _
        · exact integrable_zero _ _ _
      have hi1 : Integrable (fun ω' => if h1 : 1 < (split R z).length then
          if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
            growMassWith ν K δ m cont P k' (split R z)[1] T ω' else 0 else 0) (process ν) := by
        split_ifs with h1 hge1
        · have hAsq := (region_split_subset R z _ (List.getElem_mem h1)).trans hR
          exact integrable_of_bounded (process ν)
            (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hAsq k' T)
            (fun ω' => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k' _ T ω')]; exact growMassWith_le ν K δ m hM hc_le P k' _ T ω')
        · exact integrable_zero _ _ _
        · exact integrable_zero _ _ _
      rw [integral_add hi0 hi1]
      congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp

lemma tendsto_integral_carveMassWith (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω) (hc_le : ∀ R T ω, cont R T ω ≤ M)
    (hc_mono : ∀ R T ω, cont R T ω ≤ cont R (T + 1) ω)
    (hc_m : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    (hc_lim : ∀ A, A ∈ K → region A ⊆ region square →
      Filter.Tendsto (fun T => ∫ ω, cont A T ω ∂(process ν)) Filter.atTop (nhds 1))
    {P R0 R : Cell} (hP : region P ⊆ region square) (hR0 : region R0 ⊆ region square) (hR : region R ⊆ region square)
    (j : ℕ) (hactive : j = 0 ∨ eps m ≤ uPr ν K δ m P R0 j R) :
    Filter.Tendsto (fun T => ∫ ω, carveMassWith ν K δ m cont P R0 j R T ω ∂(process ν))
      Filter.atTop (nhds (uPr ν K δ m P R0 j R)) := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  induction j generalizing R with
  | zero =>
    unfold carveMassWith uPr baseCarve
    by_cases hg : goodChild K δ P R0 R
    · simp only [hg, if_true]; exact hc_lim R hg.1 hR
    · simp only [hg, if_false, integral_zero]; exact tendsto_const_nhds
  | succ j ih =>
    have hge : eps m ≤ uPr ν K δ m P R0 (j + 1) R := hactive.resolve_left (Nat.succ_ne_zero j)
    have hp_pos : 0 < ν.real {z | hit R z} := hit_pos_of_uPr_ge_eps ν K δ m P R0 R j hge
    let a : ℕ → ℝ := fun T => ∫ ω, carveMassWith ν K δ m cont P R0 (j + 1) R T ω ∂(process ν)
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun T => by
      have hi1 := integrable_of_bounded (process ν)
        (measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR0 hR (j + 1) T)
        (fun ω => by rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R0 (j + 1) R T ω)]; exact carveMassWith_le ν K δ m hM hc_le P R0 (j + 1) R T ω)
      have hi2 := integrable_of_bounded (process ν)
        (measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR0 hR (j + 1) (T + 1))
        (fun ω => by rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R0 (j + 1) R (T + 1) ω)]; exact carveMassWith_le ν K δ m hM hc_le P R0 (j + 1) R (T + 1) ω)
      exact integral_mono hi1 hi2 fun ω => carveMassWith_mono ν K δ m hc_nn hc_mono P R0 (j + 1) R T ω
    have ha_bdd : BddAbove (Set.range a) := ⟨M, by
      rintro _ ⟨T, rfl⟩
      have hi := integrable_of_bounded (process ν)
        (measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR0 hR (j + 1) T)
        (fun ω => by rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R0 (j + 1) R T ω)]; exact carveMassWith_le ν K δ m hM hc_le P R0 (j + 1) R T ω)
      calc a T ≤ ∫ _, M ∂(process ν) := integral_mono hi (integrable_const M)
            (fun ω => carveMassWith_le ν K δ m hM hc_le P R0 (j + 1) R T ω)
        _ = M := by simp⟩
    set L := ⨆ T, a T
    have ha_lim : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciSup ha_mono ha_bdd
    have hsucc_lim : Filter.Tendsto (fun T => a (T + 1)) Filter.atTop (nhds L) :=
      ha_lim.comp (Filter.tendsto_add_atTop_nat 1)
    let g : ℕ → Draw → ℝ := fun T z => match bestChild m (uPr ν K δ m P R0 j) R z with
      | none => 0
      | some A => ∫ ω', carveMassWith ν K δ m cont P R0 j A T ω' ∂(process ν)
    let gLim : Draw → ℝ := fun z => (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R0 j) A) b) 0
    have hlt : ¬ uPr ν K δ m P R0 (j + 1) R < eps m := not_lt.mpr hge
    have hg_meas : ∀ T, AEStronglyMeasurable (g T) (ν.restrict {z | hit R z}) := fun T => by
      have hfm := measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR0 hR (j + 1) (T + 1)
      have hbd : ∀ ω, |carveMassWith ν K δ m cont P R0 (j + 1) R (T + 1) ω| ≤ M := fun ω => by
        rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R0 (j + 1) R (T + 1) ω)]
        exact carveMassWith_le ν K δ m hM hc_le P R0 (j + 1) R (T + 1) ω
      refine (integrable_consStream_inner ν hfm hbd).integrableOn.aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z hz => ?_
      have hrew : (fun ω' => carveMassWith ν K δ m cont P R0 (j + 1) R (T + 1) (consStream z ω')) =
          (match bestChild m (uPr ν K δ m P R0 j) R z with
           | none => fun _ => (0 : ℝ)
           | some A => fun ω' => carveMassWith ν K δ m cont P R0 j A T ω') := by
        funext ω'
        simp only [carveMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, tailStream_consStream]
        cases bestChild m (uPr ν K δ m P R0 j) R z <;> rfl
      dsimp only; rw [hrew]; cases hbc : bestChild m (uPr ν K δ m P R0 j) R z <;> simp [g, hbc]
    have hg_bd : ∀ T, ∀ᵐ z ∂(ν.restrict {z | hit R z}), ‖g T z‖ ≤ M := fun T => by
      refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
      dsimp only [g]
      cases hbc : bestChild m (uPr ν K δ m P R0 j) R z with
      | none => simpa using hM
      | some A =>
        have hAsq : region A ⊆ region square := (region_split_subset R z A (bestChild_mem_split hbc).1).trans hR
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω' => carveMassWith_nonneg ν K δ m hc_nn P R0 j A T ω')]
        have hi := integrable_of_bounded (process ν)
          (measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR0 hAsq j T)
          (fun ω' => by rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R0 j A T ω')]; exact carveMassWith_le ν K δ m hM hc_le P R0 j A T ω')
        calc ∫ ω', carveMassWith ν K δ m cont P R0 j A T ω' ∂(process ν)
            ≤ ∫ _, M ∂(process ν) := integral_mono hi (integrable_const M) (fun ω' => carveMassWith_le ν K δ m hM hc_le P R0 j A T ω')
          _ = M := by simp
    have hg_lim : ∀ᵐ z ∂(ν.restrict {z | hit R z}), Filter.Tendsto (fun T => g T z) Filter.atTop (nhds (gLim z)) := by
      refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
      dsimp only [g, gLim]
      rw [foldr_max_eq_bestChild m (uPr ν K δ m P R0 j) (uPr_nonneg ν K δ m P R0 j) R z]
      cases hbc : bestChild m (uPr ν K δ m P R0 j) R z with
      | none => exact tendsto_const_nhds
      | some A =>
        obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
        have hAsq : region A ⊆ region square := (region_split_subset R z A hmem).trans hR
        exact ih hAsq (Or.inr hgeA)
    have hhit_lim : Filter.Tendsto (fun T => ∫ z in {z | hit R z}, g T z ∂ν) Filter.atTop
        (nhds (∫ z in {z | hit R z}, gLim z ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M) hg_meas (integrableOn_const (measure_ne_top ν _)) hg_bd ?_
      exact hg_lim
    have heq_hit : ∫ z in {z | hit R z}, gLim z ∂ν = ν.real {z | hit R z} * uPr ν K δ m P R0 (j + 1) R := by
      change ∫ z in {z | hit R z}, gLim z ∂ν =
        ν.real {z | hit R z} * ∫ z, gLim z ∂(ProbabilityTheory.cond ν {z | hit R z})
      rw [cond_apply_eq_inv_mul_setIntegral ν, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp_pos), one_mul]
    have hrhs_lim : Filter.Tendsto (fun T => (1 - ν.real {z | hit R z}) * a T + ∫ z in {z | hit R z}, g T z ∂ν)
        Filter.atTop (nhds ((1 - ν.real {z | hit R z}) * L + ν.real {z | hit R z} * uPr ν K δ m P R0 (j + 1) R)) := by
      rw [← heq_hit]; exact (ha_lim.const_mul _).add hhit_lim
    have heq_seq : (fun T => a (T + 1)) = fun T => (1 - ν.real {z | hit R z}) * a T + ∫ z in {z | hit R z}, g T z ∂ν :=
      funext fun T => integral_carveMassWith_succ_eq ν K hK δ hδ m cont hM hc_nn hc_le hc_m hP hR0 hR j T hge
    rw [heq_seq] at hsucc_lim
    have hL_eq : L = (1 - ν.real {z | hit R z}) * L + ν.real {z | hit R z} * uPr ν K δ m P R0 (j + 1) R :=
      tendsto_nhds_unique hsucc_lim hrhs_lim
    have hLu : L = uPr ν K δ m P R0 (j + 1) R := by nlinarith
    rwa [hLu] at ha_lim

lemma tendsto_integral_growMassWith (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (cont : Cell → ℕ → Stream → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc_nn : ∀ R T ω, 0 ≤ cont R T ω) (hc_le : ∀ R T ω, cont R T ω ≤ M)
    (hc_mono : ∀ R T ω, cont R T ω ≤ cont R (T + 1) ω)
    (hc_m : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont ⟨nA, p.1⟩ T' p.2)))
    (hc_lim : ∀ A, A ∈ K → region A ⊆ region square →
      Filter.Tendsto (fun T => ∫ ω, cont A T ω ∂(process ν)) Filter.atTop (nhds 1))
    {P R : Cell} (hP : region P ⊆ region square) (hR : region R ⊆ region square)
    (k : ℕ) (hge : eps m ≤ vPr ν K δ m P k R) :
    Filter.Tendsto (fun T => ∫ ω, growMassWith ν K δ m cont P k R T ω ∂(process ν))
      Filter.atTop (nhds (vPr ν K δ m P k R)) := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  induction k generalizing R with
  | zero =>
    have hp_pos : 0 < ν.real {z | hit R z} := hit_pos_of_vPr_ge_eps ν K δ m P R 0 hge
    let a : ℕ → ℝ := fun T => ∫ ω, growMassWith ν K δ m cont P 0 R T ω ∂(process ν)
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun T => by
      have hi1 := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR 0 T)
        (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P 0 R T ω)]; simpa using growMassWith_le ν K δ m hM hc_le P 0 R T ω)
      have hi2 := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR 0 (T + 1))
        (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P 0 R (T + 1) ω)]; simpa using growMassWith_le ν K δ m hM hc_le P 0 R (T + 1) ω)
      exact integral_mono hi1 hi2 fun ω => growMassWith_mono ν K δ m hc_nn hc_mono P 0 R T ω
    have ha_bdd : BddAbove (Set.range a) := ⟨M, by
      rintro _ ⟨T, rfl⟩
      have hi := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR 0 T)
        (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P 0 R T ω)]; simpa using growMassWith_le ν K δ m hM hc_le P 0 R T ω)
      calc a T ≤ ∫ _, M ∂(process ν) := integral_mono hi (integrable_const M)
            (fun ω => by simpa using growMassWith_le ν K δ m hM hc_le P 0 R T ω)
        _ = M := by simp⟩
    set L := ⨆ T, a T
    have ha_lim : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciSup ha_mono ha_bdd
    have hsucc_lim : Filter.Tendsto (fun T => a (T + 1)) Filter.atTop (nhds L) :=
      ha_lim.comp (Filter.tendsto_add_atTop_nat 1)
    let g : ℕ → Draw → ℝ := fun T z => match bestChild m (uPr ν K δ m P R 3) R z with
      | none => 0
      | some A => ∫ ω', carveMassWith ν K δ m cont P R 3 A T ω' ∂(process ν)
    let gLim : Draw → ℝ := fun z => (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R 3) A) b) 0
    have hlt : ¬ vPr ν K δ m P 0 R < eps m := not_lt.mpr hge
    have hg_meas : ∀ T, AEStronglyMeasurable (g T) (ν.restrict {z | hit R z}) := fun T => by
      have hfm := measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR 0 (T + 1)
      have hbd : ∀ ω, |growMassWith ν K δ m cont P 0 R (T + 1) ω| ≤ M := fun ω => by
        rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P 0 R (T + 1) ω)]; simpa using growMassWith_le ν K δ m hM hc_le P 0 R (T + 1) ω
      refine (integrable_consStream_inner ν hfm hbd).integrableOn.aestronglyMeasurable.congr ?_
      refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z hz => ?_
      have hrew : (fun ω' => growMassWith ν K δ m cont P 0 R (T + 1) (consStream z ω')) =
          (match bestChild m (uPr ν K δ m P R 3) R z with
           | none => fun _ => (0 : ℝ)
           | some A => fun ω' => carveMassWith ν K δ m cont P R 3 A T ω') := by
        funext ω'; simp only [growMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, tailStream_consStream]
        cases bestChild m (uPr ν K δ m P R 3) R z <;> rfl
      dsimp only; rw [hrew]; cases hbc : bestChild m (uPr ν K δ m P R 3) R z <;> simp [g, hbc]
    have hg_bd : ∀ T, ∀ᵐ z ∂(ν.restrict {z | hit R z}), ‖g T z‖ ≤ M := fun T => by
      refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
      dsimp only [g]
      cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
      | none => simpa using hM
      | some A =>
        have hAsq := (region_split_subset R z _ (bestChild_mem_split hbc).1).trans hR
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω' => carveMassWith_nonneg ν K δ m hc_nn P R 3 A T ω')]
        have hi := integrable_of_bounded (process ν) (measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR hAsq 3 T)
          (fun ω' => by rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R 3 A T ω')]; exact carveMassWith_le ν K δ m hM hc_le P R 3 A T ω')
        calc ∫ ω', carveMassWith ν K δ m cont P R 3 A T ω' ∂(process ν)
            ≤ ∫ _, M ∂(process ν) := integral_mono hi (integrable_const M) (fun ω' => carveMassWith_le ν K δ m hM hc_le P R 3 A T ω')
          _ = M := by simp
    have hg_lim : ∀ᵐ z ∂(ν.restrict {z | hit R z}), Filter.Tendsto (fun T => g T z) Filter.atTop (nhds (gLim z)) := by
      refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
      dsimp only [g, gLim]
      rw [foldr_max_eq_bestChild m (uPr ν K δ m P R 3) (uPr_nonneg ν K δ m P R 3) R z]
      cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
      | none => exact tendsto_const_nhds
      | some A =>
        obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
        exact tendsto_integral_carveMassWith ν K hK δ hδ m cont hM hc_nn hc_le hc_mono hc_m hc_lim hP hR
          ((region_split_subset R z _ hmem).trans hR) 3 (Or.inr hgeA)
    have hhit_lim := tendsto_integral_of_dominated_convergence (fun _ => M) hg_meas
      (integrableOn_const (measure_ne_top ν _)) hg_bd hg_lim
    have heq_hit : ∫ z in {z | hit R z}, gLim z ∂ν = ν.real {z | hit R z} * vPr ν K δ m P 0 R := by
      change ∫ z in {z | hit R z}, gLim z ∂ν =
        ν.real {z | hit R z} * ∫ z, gLim z ∂(ProbabilityTheory.cond ν {z | hit R z})
      rw [cond_apply_eq_inv_mul_setIntegral ν, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp_pos), one_mul]
    have hrhs_lim := (ha_lim.const_mul (1 - ν.real {z | hit R z})).add (by rwa [heq_hit] at hhit_lim)
    have heq_seq : (fun T => a (T + 1)) = fun T => (1 - ν.real {z | hit R z}) * a T + ∫ z in {z | hit R z}, g T z ∂ν :=
      funext fun T => integral_growMassWith_succ_eq ν K hK δ hδ m cont hM hc_nn hc_le hc_m hP hR 0 T hge
    rw [heq_seq] at hsucc_lim
    have hL_eq : L = (1 - ν.real {z | hit R z}) * L + ν.real {z | hit R z} * vPr ν K δ m P 0 R :=
      tendsto_nhds_unique hsucc_lim hrhs_lim
    have hLv : L = vPr ν K δ m P 0 R := by nlinarith
    rwa [hLv] at ha_lim
  | succ k' ih =>
    have hp_pos : 0 < ν.real {z | hit R z} := hit_pos_of_vPr_ge_eps ν K δ m P R (k' + 1) hge
    let M' : ℝ := (2 : ℝ) ^ (k' + 1) * M
    have hM' : 0 ≤ M' := by positivity
    let a : ℕ → ℝ := fun T => ∫ ω, growMassWith ν K δ m cont P (k' + 1) R T ω ∂(process ν)
    have ha_mono : Monotone a := monotone_nat_of_le_succ fun T => by
      have hi1 := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR (k' + 1) T)
        (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P (k' + 1) R T ω)]; exact growMassWith_le ν K δ m hM hc_le P (k' + 1) R T ω)
      have hi2 := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR (k' + 1) (T + 1))
        (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P (k' + 1) R (T + 1) ω)]; exact growMassWith_le ν K δ m hM hc_le P (k' + 1) R (T + 1) ω)
      exact integral_mono hi1 hi2 fun ω => growMassWith_mono ν K δ m hc_nn hc_mono P (k' + 1) R T ω
    have ha_bdd : BddAbove (Set.range a) := ⟨M', by
      rintro _ ⟨T, rfl⟩
      have hi := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR (k' + 1) T)
        (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P (k' + 1) R T ω)]; exact growMassWith_le ν K δ m hM hc_le P (k' + 1) R T ω)
      calc a T ≤ ∫ _, M' ∂(process ν) := integral_mono hi (integrable_const M')
            (fun ω => growMassWith_le ν K δ m hM hc_le P (k' + 1) R T ω)
        _ = M' := by simp⟩
    set L := ⨆ T, a T
    have ha_lim : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciSup ha_mono ha_bdd
    have hsucc_lim : Filter.Tendsto (fun T => a (T + 1)) Filter.atTop (nhds L) :=
      ha_lim.comp (Filter.tendsto_add_atTop_nat 1)
    have hlt : ¬ vPr ν K δ m P (k' + 1) R < eps m := not_lt.mpr hge
    by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
    · have hv_eq : vPr ν K δ m P (k' + 1) R = carvePr ν K δ m P R := max_eq_left hcg
      let g : ℕ → Draw → ℝ := fun T z => match bestChild m (uPr ν K δ m P R 3) R z with
        | none => 0
        | some A => ∫ ω', carveMassWith ν K δ m cont P R 3 A T ω' ∂(process ν)
      let gLim : Draw → ℝ := fun z => (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R 3) A) b) 0
      have hg_meas : ∀ T, AEStronglyMeasurable (g T) (ν.restrict {z | hit R z}) := fun T => by
        have hfm := measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR (k' + 1) (T + 1)
        have hbd : ∀ ω, |growMassWith ν K δ m cont P (k' + 1) R (T + 1) ω| ≤ M' := fun ω => by
          rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P (k' + 1) R (T + 1) ω)]; exact growMassWith_le ν K δ m hM hc_le P (k' + 1) R (T + 1) ω
        refine (integrable_consStream_inner ν hfm hbd).integrableOn.aestronglyMeasurable.congr ?_
        refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z hz => ?_
        have hrew : (fun ω' => growMassWith ν K δ m cont P (k' + 1) R (T + 1) (consStream z ω')) =
            (match bestChild m (uPr ν K δ m P R 3) R z with
             | none => fun _ => (0 : ℝ)
             | some A => fun ω' => carveMassWith ν K δ m cont P R 3 A T ω') := by
          funext ω'; simp only [growMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, if_true, tailStream_consStream]
          cases bestChild m (uPr ν K δ m P R 3) R z <;> rfl
        dsimp only; rw [hrew]; cases hbc : bestChild m (uPr ν K δ m P R 3) R z <;> simp [g, hbc]
      have hg_bd : ∀ T, ∀ᵐ z ∂(ν.restrict {z | hit R z}), ‖g T z‖ ≤ M := fun T => by
        refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
        dsimp only [g]
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => simpa using hM
        | some A =>
          have hAsq := (region_split_subset R z _ (bestChild_mem_split hbc).1).trans hR
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω' => carveMassWith_nonneg ν K δ m hc_nn P R 3 A T ω')]
          have hi := integrable_of_bounded (process ν) (measurable_carveMassWith ν K hK δ hδ m cont hc_m hP hR hAsq 3 T)
            (fun ω' => by rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m hc_nn P R 3 A T ω')]; exact carveMassWith_le ν K δ m hM hc_le P R 3 A T ω')
          calc ∫ ω', carveMassWith ν K δ m cont P R 3 A T ω' ∂(process ν)
              ≤ ∫ _, M ∂(process ν) := integral_mono hi (integrable_const M) (fun ω' => carveMassWith_le ν K δ m hM hc_le P R 3 A T ω')
            _ = M := by simp
      have hg_lim : ∀ᵐ z ∂(ν.restrict {z | hit R z}), Filter.Tendsto (fun T => g T z) Filter.atTop (nhds (gLim z)) := by
        refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
        dsimp only [g, gLim]
        rw [foldr_max_eq_bestChild m (uPr ν K δ m P R 3) (uPr_nonneg ν K δ m P R 3) R z]
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => exact tendsto_const_nhds
        | some A =>
          obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
          exact tendsto_integral_carveMassWith ν K hK δ hδ m cont hM hc_nn hc_le hc_mono hc_m hc_lim hP hR
            ((region_split_subset R z _ hmem).trans hR) 3 (Or.inr hgeA)
      have hhit_lim := tendsto_integral_of_dominated_convergence (fun _ => M) hg_meas
        (integrableOn_const (measure_ne_top ν _)) hg_bd hg_lim
      have heq_hit : ∫ z in {z | hit R z}, gLim z ∂ν = ν.real {z | hit R z} * vPr ν K δ m P (k' + 1) R := by
        rw [hv_eq]
        change ∫ z in {z | hit R z}, gLim z ∂ν =
          ν.real {z | hit R z} * ∫ z, gLim z ∂(ProbabilityTheory.cond ν {z | hit R z})
        rw [cond_apply_eq_inv_mul_setIntegral ν, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp_pos), one_mul]
      have hrhs_lim := (ha_lim.const_mul (1 - ν.real {z | hit R z})).add (by rwa [heq_hit] at hhit_lim)
      have heq_seq : (fun T => a (T + 1)) = fun T => (1 - ν.real {z | hit R z}) * a T + ∫ z in {z | hit R z}, g T z ∂ν :=
        funext fun T => by
          dsimp only [a]
          rw [integral_growMassWith_succ_eq ν K hK δ hδ m cont hM hc_nn hc_le hc_m hP hR (k' + 1) T hge]
          simp [hcg, g]
      rw [heq_seq] at hsucc_lim
      have hL_eq : L = (1 - ν.real {z | hit R z}) * L + ν.real {z | hit R z} * vPr ν K δ m P (k' + 1) R :=
        tendsto_nhds_unique hsucc_lim hrhs_lim
      have hLv : L = vPr ν K δ m P (k' + 1) R := by nlinarith
      rwa [hLv] at ha_lim
    · have hv_eq : vPr ν K δ m P (k' + 1) R = eGrowPr ν K δ m P k' R := max_eq_right (le_of_not_ge hcg)
      let g : ℕ → Draw → ℝ := fun T z =>
        (if h0 : 0 < (split R z).length then
          if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
            ∫ ω', growMassWith ν K δ m cont P k' (split R z)[0] T ω' ∂(process ν) else 0 else 0) +
        (if h1 : 1 < (split R z).length then
          if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
            ∫ ω', growMassWith ν K δ m cont P k' (split R z)[1] T ω' ∂(process ν) else 0 else 0)
      let gLim : Draw → ℝ := fun z => ((split R z).map (prune m (vPr ν K δ m P k'))).sum
      have hg_meas : ∀ T, AEStronglyMeasurable (g T) (ν.restrict {z | hit R z}) := fun T => by
        have hfm := measurable_growMassWith ν K hK δ hδ m cont hc_m hP hR (k' + 1) (T + 1)
        have hbd : ∀ ω, |growMassWith ν K δ m cont P (k' + 1) R (T + 1) ω| ≤ M' := fun ω => by
          rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P (k' + 1) R (T + 1) ω)]; exact growMassWith_le ν K δ m hM hc_le P (k' + 1) R (T + 1) ω
        refine (integrable_consStream_inner ν hfm hbd).integrableOn.aestronglyMeasurable.congr ?_
        refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z hz => ?_
        have hrew : (fun ω' => growMassWith ν K δ m cont P (k' + 1) R (T + 1) (consStream z ω')) =
            fun ω' =>
              (if h0 : 0 < (split R z).length then
                if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                  growMassWith ν K δ m cont P k' (split R z)[0] T ω' else 0 else 0) +
              (if h1 : 1 < (split R z).length then
                if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                  growMassWith ν K δ m cont P k' (split R z)[1] T ω' else 0 else 0) := by
          funext ω'; simp only [growMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, tailStream_consStream]
        dsimp only; rw [hrew]
        have hi0 : Integrable (fun ω' => if h0 : 0 < (split R z).length then
            if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
              growMassWith ν K δ m cont P k' (split R z)[0] T ω' else 0 else 0) (process ν) := by
          split_ifs with h0 hge0
          · have hAsq := (region_split_subset R z _ (List.getElem_mem h0)).trans hR
            exact integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hAsq k' T)
              (fun ω' => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k' _ T ω')]; exact growMassWith_le ν K δ m hM hc_le P k' _ T ω')
          · exact integrable_zero _ _ _
          · exact integrable_zero _ _ _
        have hi1 : Integrable (fun ω' => if h1 : 1 < (split R z).length then
            if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
              growMassWith ν K δ m cont P k' (split R z)[1] T ω' else 0 else 0) (process ν) := by
          split_ifs with h1 hge1
          · have hAsq := (region_split_subset R z _ (List.getElem_mem h1)).trans hR
            exact integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hAsq k' T)
              (fun ω' => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k' _ T ω')]; exact growMassWith_le ν K δ m hM hc_le P k' _ T ω')
          · exact integrable_zero _ _ _
          · exact integrable_zero _ _ _
        rw [integral_add hi0 hi1]
        dsimp only [g]; congr 1 <;> split_ifs <;> simp
      have hg_bd : ∀ T, ∀ᵐ z ∂(ν.restrict {z | hit R z}), ‖g T z‖ ≤ M' := fun T => by
        refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
        have h0nn : (0 : ℝ) ≤ (if h0 : 0 < (split R z).length then
            if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
              ∫ ω', growMassWith ν K δ m cont P k' (split R z)[0] T ω' ∂(process ν) else 0 else 0) := by
          split_ifs with h0 hge0
          · exact integral_nonneg fun ω' => growMassWith_nonneg ν K δ m hc_nn P k' _ T ω'
          · exact le_rfl
          · exact le_rfl
        have h1nn : (0 : ℝ) ≤ (if h1 : 1 < (split R z).length then
            if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
              ∫ ω', growMassWith ν K δ m cont P k' (split R z)[1] T ω' ∂(process ν) else 0 else 0) := by
          split_ifs with h1 hge1
          · exact integral_nonneg fun ω' => growMassWith_nonneg ν K δ m hc_nn P k' _ T ω'
          · exact le_rfl
          · exact le_rfl
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg h0nn h1nn)]
        have h0le : (if h0 : 0 < (split R z).length then
            if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
              ∫ ω', growMassWith ν K δ m cont P k' (split R z)[0] T ω' ∂(process ν) else 0 else 0) ≤ (2 : ℝ) ^ k' * M := by
          split_ifs with h0 hge0
          · have hAsq := (region_split_subset R z _ (List.getElem_mem h0)).trans hR
            have hi := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hAsq k' T)
              (fun ω' => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k' _ T ω')]; exact growMassWith_le ν K δ m hM hc_le P k' _ T ω')
            calc ∫ ω', growMassWith ν K δ m cont P k' _ T ω' ∂(process ν)
                ≤ ∫ _, (2 : ℝ) ^ k' * M ∂(process ν) := integral_mono hi (integrable_const _) (fun ω' => growMassWith_le ν K δ m hM hc_le P k' _ T ω')
              _ = (2 : ℝ) ^ k' * M := by simp
          · positivity
          · positivity
        have h1le : (if h1 : 1 < (split R z).length then
            if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
              ∫ ω', growMassWith ν K δ m cont P k' (split R z)[1] T ω' ∂(process ν) else 0 else 0) ≤ (2 : ℝ) ^ k' * M := by
          split_ifs with h1 hge1
          · have hAsq := (region_split_subset R z _ (List.getElem_mem h1)).trans hR
            have hi := integrable_of_bounded (process ν) (measurable_growMassWith ν K hK δ hδ m cont hc_m hP hAsq k' T)
              (fun ω' => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m hc_nn P k' _ T ω')]; exact growMassWith_le ν K δ m hM hc_le P k' _ T ω')
            calc ∫ ω', growMassWith ν K δ m cont P k' _ T ω' ∂(process ν)
                ≤ ∫ _, (2 : ℝ) ^ k' * M ∂(process ν) := integral_mono hi (integrable_const _) (fun ω' => growMassWith_le ν K δ m hM hc_le P k' _ T ω')
              _ = (2 : ℝ) ^ k' * M := by simp
          · positivity
          · positivity
        have : (2 : ℝ) ^ k' * M + (2 : ℝ) ^ k' * M = M' := by dsimp only [M']; ring
        linarith
      have hg_lim : ∀ᵐ z ∂(ν.restrict {z | hit R z}), Filter.Tendsto (fun T => g T z) Filter.atTop (nhds (gLim z)) := by
        refine ae_restrict_of_forall_mem (measurableSet_hit_cell hR) fun z _ => ?_
        have hl := split_length_le_two R z
        have hgl : gLim z =
            (if h0 : 0 < (split R z).length then prune m (vPr ν K δ m P k') (split R z)[0] else 0) +
            (if h1 : 1 < (split R z).length then prune m (vPr ν K δ m P k') (split R z)[1] else 0) := by
          dsimp only [gLim]
          match hsp : split R z with
          | [] => simp
          | [A] => simp
          | [A₁, A₂] => simp
          | A₁ :: A₂ :: A₃ :: rest => rw [hsp] at hl; simp at hl
        rw [hgl]
        refine Filter.Tendsto.add ?_ ?_
        · by_cases h0 : 0 < (split R z).length
          · simp only [h0, ↓reduceDIte]
            by_cases hge0 : eps m ≤ vPr ν K δ m P k' (split R z)[0]
            · simp only [prune, hge0, if_true]
              exact ih ((region_split_subset R z _ (List.getElem_mem h0)).trans hR) hge0
            · simp only [prune, hge0, if_false]; exact tendsto_const_nhds
          · simp only [h0, ↓reduceDIte]; exact tendsto_const_nhds
        · by_cases h1 : 1 < (split R z).length
          · simp only [h1, ↓reduceDIte]
            by_cases hge1 : eps m ≤ vPr ν K δ m P k' (split R z)[1]
            · simp only [prune, hge1, if_true]
              exact ih ((region_split_subset R z _ (List.getElem_mem h1)).trans hR) hge1
            · simp only [prune, hge1, if_false]; exact tendsto_const_nhds
          · simp only [h1, ↓reduceDIte]; exact tendsto_const_nhds
      have hhit_lim := tendsto_integral_of_dominated_convergence (fun _ => M') hg_meas
        (integrableOn_const (measure_ne_top ν _)) hg_bd hg_lim
      have heq_hit : ∫ z in {z | hit R z}, gLim z ∂ν = ν.real {z | hit R z} * vPr ν K δ m P (k' + 1) R := by
        rw [hv_eq]
        change ∫ z in {z | hit R z}, gLim z ∂ν =
          ν.real {z | hit R z} * ∫ z, gLim z ∂(ProbabilityTheory.cond ν {z | hit R z})
        rw [cond_apply_eq_inv_mul_setIntegral ν, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp_pos), one_mul]
      have hrhs_lim := (ha_lim.const_mul (1 - ν.real {z | hit R z})).add (by rwa [heq_hit] at hhit_lim)
      have heq_seq : (fun T => a (T + 1)) = fun T => (1 - ν.real {z | hit R z}) * a T + ∫ z in {z | hit R z}, g T z ∂ν :=
        funext fun T => by
          dsimp only [a]
          rw [integral_growMassWith_succ_eq ν K hK δ hδ m cont hM hc_nn hc_le hc_m hP hR (k' + 1) T hge]
          simp [hcg, g]
      rw [heq_seq] at hsucc_lim
      have hL_eq : L = (1 - ν.real {z | hit R z}) * L + ν.real {z | hit R z} * vPr ν K δ m P (k' + 1) R :=
        tendsto_nhds_unique hsucc_lim hrhs_lim
      have hLv : L = vPr ν K δ m P (k' + 1) R := by nlinarith
      rwa [hLv] at ha_lim

lemma tendsto_integral_WFin (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P) :
    ∀ n P, P ∈ K → region P ⊆ region square →
      Filter.Tendsto (fun T => ∫ ω, WFin ν K δ m n P T ω ∂(process ν)) Filter.atTop (nhds 1) := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  intro n
  induction n with
  | zero => intro P _ _; simp [WFin]
  | succ n ih =>
    intro P hPK hPsq
    have hv52 : (5 : ℝ) / 2 ≤ vPr ν K δ m P m P := five_half_le_vPr_self ν K hK δ hδ m hgrow hPK hPsq
    have hv2 : (2 : ℝ) ≤ vPr ν K δ m P m P := by linarith
    have hv_eps : eps m ≤ vPr ν K δ m P m P := (eps_le_one m).trans (by linarith)
    have hglim := tendsto_integral_growMassWith ν K hK δ hδ m (WFin ν K δ m n)
      (M := ((2 : ℝ) ^ m) ^ n) (by positivity) (WFin_nonneg ν K δ m n) (WFin_le ν K δ m n)
      (fun R T ω => WFin_mono ν K δ m n R (Nat.le_succ T) ω) (fun nA T' => measurable_WFin_on ν K hK δ hδ m n nA T') ih hPsq hPsq m hv_eps
    have heq : (fun T => ∫ ω, WFin ν K δ m (n + 1) P T ω ∂(process ν)) =
        fun T => (vPr ν K δ m P m P)⁻¹ * ∫ ω, growMassWith ν K δ m (WFin ν K δ m n) P m P T ω ∂(process ν) := by
      funext T; simp only [WFin, hv2, if_true, integral_const_mul]
    rw [heq]
    have hres := hglim.const_mul (vPr ν K δ m P m P)⁻¹
    rwa [inv_mul_cancel₀ (by linarith)] at hres

lemma integral_growMassWith_one_le (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    {P : Cell} (hP : region P ⊆ region square) (T : ℕ)
    (hge : eps m ≤ vPr ν K δ m P m P) :
    ∫ ω, growMassWith ν K δ m (fun _ _ _ => 1) P m P T ω ∂(process ν) ≤ vPr ν K δ m P m P := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  let a : ℕ → ℝ := fun t => ∫ ω, growMassWith ν K δ m (fun _ _ _ => 1) P m P t ω ∂(process ν)
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun t => by
    have hi1 := integrable_of_bounded (process ν)
      (measurable_growMassWith ν K hK δ hδ m (fun _ _ _ => 1) (fun nA _ => measurable_const.indicator ((measurableSet_subset_square nA).prod MeasurableSet.univ)) hP hP m t)
      (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m (fun _ _ _ => zero_le_one) P m P t ω)]; exact growMassWith_le ν K δ m zero_le_one (fun _ _ _ => le_rfl) P m P t ω)
    have hi2 := integrable_of_bounded (process ν)
      (measurable_growMassWith ν K hK δ hδ m (fun _ _ _ => 1) (fun nA _ => measurable_const.indicator ((measurableSet_subset_square nA).prod MeasurableSet.univ)) hP hP m (t + 1))
      (fun ω => by rw [abs_of_nonneg (growMassWith_nonneg ν K δ m (fun _ _ _ => zero_le_one) P m P (t + 1) ω)]; exact growMassWith_le ν K δ m zero_le_one (fun _ _ _ => le_rfl) P m P (t + 1) ω)
    exact integral_mono hi1 hi2 fun ω => growMassWith_mono ν K δ m (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) P m P t ω
  have hlim := tendsto_integral_growMassWith ν K hK δ hδ m (fun _ _ _ => 1) zero_le_one
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun nA _ => measurable_const.indicator ((measurableSet_subset_square nA).prod MeasurableSet.univ))
    (fun _ _ _ => by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; exact tendsto_const_nhds)
    hP hP m hge
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨T, fun t ht => ha_mono ht⟩)

lemma carve_diag_bound (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hB_le : ∀ A ∈ K, region A ⊆ region square → ∀ T, ∫ ω, WFin ν K δ m n A T ω ^ 2 ∂(process ν) ≤ B)
    {P R0 R : Cell} (hP : region P ⊆ region square) (hR0 : region R0 ⊆ region square) (hR : region R ⊆ region square)
    (j T : ℕ) :
    ∫ ω, carveMassWith ν K δ m (WFin ν K δ m n) P R0 j R T ω ^ 2 ∂(process ν) ≤
      (∫ ω, carveMassWith ν K δ m (fun _ _ _ => 1) P R0 j R T ω ∂(process ν)) * B := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  let cont1 : Cell → ℕ → Stream → ℝ := fun _ _ _ => 1
  have hc1_m : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont1 ⟨nA, p.1⟩ T' p.2)) :=
    fun nA _ => measurable_const.indicator ((measurableSet_subset_square nA).prod MeasurableSet.univ)
  let M : ℝ := ((2 : ℝ) ^ m) ^ n
  have hM : 0 ≤ M := by positivity
  induction T generalizing j R with
  | zero =>
    cases j with
    | zero =>
      unfold carveMassWith
      by_cases hg : goodChild K δ P R0 R
      · simp only [hg, if_true, integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact hB_le R hg.1 hR 0
      · simp [hg]
    | succ j => simp [carveMassWith]
  | succ T ih =>
    cases j with
    | zero =>
      unfold carveMassWith
      by_cases hg : goodChild K δ P R0 R
      · simp only [hg, if_true, integral_const, probReal_univ, smul_eq_mul, one_mul]
        exact hB_le R hg.1 hR (T + 1)
      · simp [hg]
    | succ j =>
      by_cases hlt : uPr ν K δ m P R0 (j + 1) R < eps m
      · simp [carveMassWith, hlt]
      · have hge : eps m ≤ uPr ν K δ m P R0 (j + 1) R := le_of_not_gt hlt
        have hfm := measurable_carveMassWith ν K hK δ hδ m (WFin ν K δ m n)
          (fun nA T' => measurable_WFin_on ν K hK δ hδ m n nA T') hP hR0 hR (j + 1) (T + 1)
        have hsq_bd : ∀ ω, |carveMassWith ν K δ m (WFin ν K δ m n) P R0 (j + 1) R (T + 1) ω ^ 2| ≤ M ^ 2 := fun ω => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (carveMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ ω)
            (carveMassWith_le ν K δ m hM (WFin_le ν K δ m n) _ _ _ _ _ ω) 2
        rw [integral_head_tail ν _ (hfm.pow_const 2) (M ^ 2) hsq_bd,
            integral_hit_split ν hR (integrable_consStream_inner ν (hfm.pow_const 2) hsq_bd)
              (C := ∫ ω', carveMassWith ν K δ m (WFin ν K δ m n) P R0 (j + 1) R T ω' ^ 2 ∂(process ν))
              (fun z hz => by congr 1; funext ω'; simp [carveMassWith, hlt, hz, consStream_zero, tailStream_consStream]),
            integral_carveMassWith_succ_eq ν K hK δ hδ m cont1 zero_le_one (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) hc1_m hP hR0 hR j T hge,
            add_mul, mul_assoc]
        refine add_le_add (mul_le_mul_of_nonneg_left (ih hR (j + 1)) (by
          have : ν.real {z | hit R z} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          linarith)) ?_
        rw [← integral_mul_const]
        have hi_l := (integrable_consStream_inner ν (hfm.pow_const 2) hsq_bd).integrableOn (s := {z | hit R z})
        have hfm1 := measurable_carveMassWith ν K hK δ hδ m cont1 hc1_m hP hR0 hR (j + 1) (T + 1)
        have hbd1 : ∀ ω, |carveMassWith ν K δ m cont1 P R0 (j + 1) R (T + 1) ω| ≤ 1 := fun ω => by
          rw [abs_of_nonneg (carveMassWith_nonneg ν K δ m (fun _ _ _ => zero_le_one) _ _ _ _ _ ω)]
          exact carveMassWith_le ν K δ m zero_le_one (fun _ _ _ => le_rfl) _ _ _ _ _ ω
        have hi_r : IntegrableOn (fun z => (match bestChild m (uPr ν K δ m P R0 j) R z with
            | none => 0
            | some A => ∫ ω', carveMassWith ν K δ m cont1 P R0 j A T ω' ∂(process ν)) * B) {z | hit R z} ν := by
          refine ((integrable_consStream_inner ν hfm1 hbd1).integrableOn (s := {z | hit R z}) |>.congr_fun ?_ (measurableSet_hit_cell hR)).mul_const B
          intro z hz
          have hrew : (fun ω' => carveMassWith ν K δ m cont1 P R0 (j + 1) R (T + 1) (consStream z ω')) =
              (match bestChild m (uPr ν K δ m P R0 j) R z with
               | none => fun _ => (0 : ℝ)
               | some A => fun ω' => carveMassWith ν K δ m cont1 P R0 j A T ω') := by
            funext ω'; simp only [carveMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, tailStream_consStream]
            cases bestChild m (uPr ν K δ m P R0 j) R z <;> rfl
          dsimp only; rw [hrew]; cases bestChild m (uPr ν K δ m P R0 j) R z <;> simp
        refine setIntegral_mono_on hi_l hi_r (measurableSet_hit_cell hR) fun z hz => ?_
        have hrew : (fun ω' => carveMassWith ν K δ m (WFin ν K δ m n) P R0 (j + 1) R (T + 1) (consStream z ω') ^ 2) =
            (match bestChild m (uPr ν K δ m P R0 j) R z with
             | none => fun _ => (0 : ℝ)
             | some A => fun ω' => carveMassWith ν K δ m (WFin ν K δ m n) P R0 j A T ω' ^ 2) := by
          funext ω'; simp only [carveMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, tailStream_consStream]
          cases bestChild m (uPr ν K δ m P R0 j) R z <;> simp
        change ∫ ω', carveMassWith ν K δ m (WFin ν K δ m n) P R0 (j + 1) R (T + 1) (consStream z ω') ^ 2 ∂(process ν) ≤ _
        rw [hrew]
        cases hbc : bestChild m (uPr ν K δ m P R0 j) R z with
        | none => simp
        | some A => exact ih ((region_split_subset R z _ (bestChild_mem_split hbc).1).trans hR) j

lemma slot_diag_bound (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hB_le : ∀ A ∈ K, region A ⊆ region square → ∀ T, ∫ ω, WFin ν K δ m n A T ω ^ 2 ∂(process ν) ≤ B)
    {P R : Cell} (hP : region P ⊆ region square) (hR : region R ⊆ region square)
    (i k slot T : ℕ) :
    ∫ ω, slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot T ω ^ 2 ∂(process ν) ≤
      (∫ ω, slotGrowMassWith ν K δ m (fun _ _ _ => 1) P i k R slot T ω ∂(process ν)) * B := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  let cont1 : Cell → ℕ → Stream → ℝ := fun _ _ _ => 1
  have hc1_m : ∀ nA T', Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
      (fun p : CellAt nA × Stream => cont1 ⟨nA, p.1⟩ T' p.2)) :=
    fun nA _ => measurable_const.indicator ((measurableSet_subset_square nA).prod MeasurableSet.univ)
  have hWm := fun nA T' => measurable_WFin_on ν K hK δ hδ m n nA T'
  let M : ℝ := ((2 : ℝ) ^ m) ^ n
  have hM : 0 ≤ M := by positivity
  induction T generalizing k R slot with
  | zero => simp [slotGrowMassWith]
  | succ T ih =>
    by_cases hlt : vPr ν K δ m P k R < eps m
    · simp [slotGrowMassWith, hlt]
    · have hge : eps m ≤ vPr ν K δ m P k R := le_of_not_gt hlt
      have hfm := measurable_slotGrowMassWith ν K hK δ hδ m (WFin ν K δ m n) hWm hP hR i k slot (T + 1)
      have hbd : ∀ ω, |slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot (T + 1) ω ^ 2| ≤ ((2 : ℝ) ^ k * M) ^ 2 := fun ω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω)
          ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω).trans
            (growMassWith_le ν K δ m hM (WFin_le ν K δ m n) _ _ _ _ ω)) 2
      have hfm1 := measurable_slotGrowMassWith ν K hK δ hδ m cont1 hc1_m hP hR i k slot (T + 1)
      have hbd1 : ∀ ω, |slotGrowMassWith ν K δ m cont1 P i k R slot (T + 1) ω| ≤ (2 : ℝ) ^ k := fun ω => by
        rw [abs_of_nonneg (slotGrowMassWith_nonneg ν K δ m (fun _ _ _ => zero_le_one) _ _ _ _ _ _ ω)]
        exact (slotGrowMassWith_le_growMassWith ν K δ m (fun _ _ _ => zero_le_one) _ _ _ _ _ _ ω).trans
          (by simpa using growMassWith_le ν K δ m zero_le_one (fun _ _ _ => le_rfl) _ _ _ _ ω)
      rw [integral_head_tail ν _ (hfm.pow_const 2) _ hbd,
          integral_hit_split ν hR (integrable_consStream_inner ν (hfm.pow_const 2) hbd)
            (C := ∫ ω', slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot T ω' ^ 2 ∂(process ν))
            (fun z hz => by congr 1; funext ω'; simp [slotGrowMassWith, hlt, hz, consStream_zero, tailStream_consStream]),
          integral_head_tail ν _ hfm1 _ hbd1,
          integral_hit_split ν hR (integrable_consStream_inner ν hfm1 hbd1)
            (C := ∫ ω', slotGrowMassWith ν K δ m cont1 P i k R slot T ω' ∂(process ν))
            (fun z hz => by congr 1; funext ω'; simp [slotGrowMassWith, hlt, hz, consStream_zero, tailStream_consStream]),
          add_mul, mul_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_left (ih hR k slot) (by
        have : ν.real {z | hit R z} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        linarith)) ?_
      rw [← integral_mul_const]
      refine setIntegral_mono_on
        ((integrable_consStream_inner ν (hfm.pow_const 2) hbd).integrableOn)
        ((integrable_consStream_inner ν hfm1 hbd1).integrableOn.mul_const B)
        (measurableSet_hit_cell hR) fun z hz => ?_
      cases k with
      | zero =>
        by_cases hi : i = slot
        · have hrew : ∀ (c : Cell → ℕ → Stream → ℝ),
              (fun ω' => slotGrowMassWith ν K δ m c P i 0 R slot (T + 1) (consStream z ω')) =
              match bestChild m (uPr ν K δ m P R 3) R z with
              | none => fun _ => (0 : ℝ)
              | some A => fun ω' => carveMassWith ν K δ m c P R 3 A T ω' := fun c => by
            funext ω'; simp only [slotGrowMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hi, if_true, tailStream_consStream]
            cases bestChild m (uPr ν K δ m P R 3) R z <;> rfl
          have hrew_sq : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i 0 R slot (T + 1) (consStream z ω') ^ 2) =
              match bestChild m (uPr ν K δ m P R 3) R z with
              | none => fun _ => (0 : ℝ)
              | some A => fun ω' => carveMassWith ν K δ m (WFin ν K δ m n) P R 3 A T ω' ^ 2 := by
            funext ω'; have := congr_fun (hrew (WFin ν K δ m n)) ω'; rw [this]
            cases bestChild m (uPr ν K δ m P R 3) R z <;> simp
          rw [hrew_sq, hrew cont1]
          cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
          | none => simp
          | some A => exact carve_diag_bound ν K hK δ hδ m n hB hB_le hP hR ((region_split_subset R z _ (bestChild_mem_split hbc).1).trans hR) 3 T
        · simp [slotGrowMassWith, hlt, show hit R z from hz, hi, consStream_zero]
      | succ k' =>
        by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
        · by_cases hi : i = slot * 2 ^ (k' + 1)
          · have hrew : ∀ (c : Cell → ℕ → Stream → ℝ),
                (fun ω' => slotGrowMassWith ν K δ m c P i (k' + 1) R slot (T + 1) (consStream z ω')) =
                match bestChild m (uPr ν K δ m P R 3) R z with
                | none => fun _ => (0 : ℝ)
                | some A => fun ω' => carveMassWith ν K δ m c P R 3 A T ω' := fun c => by
              funext ω'; simp only [slotGrowMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, if_true, hi, tailStream_consStream]
              cases bestChild m (uPr ν K δ m P R 3) R z <;> rfl
            have hrew_sq : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') ^ 2) =
                match bestChild m (uPr ν K δ m P R 3) R z with
                | none => fun _ => (0 : ℝ)
                | some A => fun ω' => carveMassWith ν K δ m (WFin ν K δ m n) P R 3 A T ω' ^ 2 := by
              funext ω'; have := congr_fun (hrew (WFin ν K δ m n)) ω'; rw [this]
              cases bestChild m (uPr ν K δ m P R 3) R z <;> simp
            rw [hrew_sq, hrew cont1]
            cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
            | none => simp
            | some A => exact carve_diag_bound ν K hK δ hδ m n hB hB_le hP hR ((region_split_subset R z _ (bestChild_mem_split hbc).1).trans hR) 3 T
          · simp [slotGrowMassWith, hlt, show hit R z from hz, hcg, hi, consStream_zero]
        · -- Disjoint slot ranges: at most one of the two children is nonzero for fixed i!
          have hdisj : ¬ ((2 * slot * 2 ^ k' ≤ i ∧ i < (2 * slot + 1) * 2 ^ k') ∧
              ((2 * slot + 1) * 2 ^ k' ≤ i ∧ i < (2 * slot + 1 + 1) * 2 ^ k')) := fun ⟨⟨_, hb⟩, ⟨ha, _⟩⟩ => Nat.not_lt_of_ge ha hb
          by_cases hin0 : 2 * slot * 2 ^ k' ≤ i ∧ i < (2 * slot + 1) * 2 ^ k'
          · have hnot1 : ¬ ((2 * slot + 1) * 2 ^ k' ≤ i ∧ i < (2 * slot + 1 + 1) * 2 ^ k') := fun h => hdisj ⟨hin0, h⟩
            have hrew : ∀ (c : Cell → ℕ → Stream → ℝ),
                (fun ω' => slotGrowMassWith ν K δ m c P i (k' + 1) R slot (T + 1) (consStream z ω')) =
                fun ω' => if h0 : 0 < (split R z).length then
                  if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m c P i k' (split R z)[0] (2 * slot) T ω' else 0 else 0 := fun c => by
              funext ω'
              simp only [slotGrowMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, tailStream_consStream]
              have hz1 : (if h1 : 1 < (split R z).length then
                  if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m c P i k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0) = 0 := by
                split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m c P i k' _ (2 * slot + 1) T ω' hnot1; rfl; rfl
              rw [hz1, add_zero]
            have hrew_sq : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') ^ 2) =
                fun ω' => if h0 : 0 < (split R z).length then
                  if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[0] (2 * slot) T ω' ^ 2 else 0 else 0 := by
              funext ω'; rw [congr_fun (hrew (WFin ν K δ m n)) ω']; split_ifs <;> simp
            rw [hrew_sq, hrew cont1]
            split_ifs with h0 hge0
            · exact ih ((region_split_subset R z _ (List.getElem_mem h0)).trans hR) k' (2 * slot)
            · simp
            · simp
          · have hrew : ∀ (c : Cell → ℕ → Stream → ℝ),
                (fun ω' => slotGrowMassWith ν K δ m c P i (k' + 1) R slot (T + 1) (consStream z ω')) =
                fun ω' => if h1 : 1 < (split R z).length then
                  if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m c P i k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0 := fun c => by
              funext ω'
              simp only [slotGrowMassWith, hlt, if_false, consStream_zero, show hit R z from hz, not_true_eq_false, if_false, hcg, tailStream_consStream]
              have hz0 : (if h0 : 0 < (split R z).length then
                  if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m c P i k' (split R z)[0] (2 * slot) T ω' else 0 else 0) = 0 := by
                split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m c P i k' _ (2 * slot) T ω' hin0; rfl; rfl
              rw [hz0, zero_add]
            have hrew_sq : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') ^ 2) =
                fun ω' => if h1 : 1 < (split R z).length then
                  if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[1] (2 * slot + 1) T ω' ^ 2 else 0 else 0 := by
              funext ω'; rw [congr_fun (hrew (WFin ν K δ m n)) ω']; split_ifs <;> simp
            rw [hrew_sq, hrew cont1]
            split_ifs with h1 hge1
            · exact ih ((region_split_subset R z _ (List.getElem_mem h1)).trans hR) k' (2 * slot + 1)
            · simp
            · simp

lemma sum_XFin_sq_le (ν : Measure Draw) [IsProbabilityMeasure ν]
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hB_le : ∀ A ∈ K, region A ⊆ region square → ∀ T, ∫ ω, WFin ν K δ m n A T ω ^ 2 ∂(process ν) ≤ B)
    {P : Cell} (hP : region P ⊆ region square) (T : ℕ) :
    ∑ i ∈ Finset.range (2 ^ m), ∫ ω, XFin ν K δ m n P i T ω ^ 2 ∂(process ν) ≤ B * (2 / 3) := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  by_cases hv : 2 ≤ vPr ν K δ m P m P
  · have hv_pos : 0 < vPr ν K δ m P m P := by linarith
    have hv_eps : eps m ≤ vPr ν K δ m P m P := (eps_le_one m).trans (by linarith)
    have hsum_step : ∑ i ∈ Finset.range (2 ^ m), ∫ ω, XFin ν K δ m n P i T ω ^ 2 ∂(process ν) ≤
        ((vPr ν K δ m P m P)⁻¹) ^ 2 *
          (∑ i ∈ Finset.range (2 ^ m), ∫ ω, slotGrowMassWith ν K δ m (fun _ _ _ => 1) P i m P 0 T ω ∂(process ν)) * B := by
      rw [mul_assoc]
      calc ∑ i ∈ Finset.range (2 ^ m), ∫ ω, XFin ν K δ m n P i T ω ^ 2 ∂(process ν)
          = ∑ i ∈ Finset.range (2 ^ m), ((vPr ν K δ m P m P)⁻¹) ^ 2 *
              ∫ ω, slotGrowMassWith ν K δ m (WFin ν K δ m n) P i m P 0 T ω ^ 2 ∂(process ν) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [XFin, hv, if_true, mul_pow, integral_const_mul]
        _ ≤ ∑ i ∈ Finset.range (2 ^ m), ((vPr ν K δ m P m P)⁻¹) ^ 2 *
              ((∫ ω, slotGrowMassWith ν K δ m (fun _ _ _ => 1) P i m P 0 T ω ∂(process ν)) * B) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (slot_diag_bound ν K hK δ hδ m n hB hB_le hP hP i m 0 T) (sq_nonneg _)
        _ = ((vPr ν K δ m P m P)⁻¹) ^ 2 *
              ((∑ i ∈ Finset.range (2 ^ m), ∫ ω, slotGrowMassWith ν K δ m (fun _ _ _ => 1) P i m P 0 T ω ∂(process ν)) * B) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hc1_m : ∀ (nA : ℕ) (T' : ℕ), Measurable ((({R : CellAt nA | region ⟨nA, R⟩ ⊆ region square}) ×ˢ (Set.univ : Set Stream)).indicator
        (fun p : CellAt nA × Stream => (1 : ℝ))) :=
      fun nA _ => measurable_const.indicator ((measurableSet_subset_square nA).prod MeasurableSet.univ)
    have hsum_eq : ∑ i ∈ Finset.range (2 ^ m), ∫ ω, slotGrowMassWith ν K δ m (fun _ _ _ => 1) P i m P 0 T ω ∂(process ν) =
        ∫ ω, growMassWith ν K δ m (fun _ _ _ => 1) P m P T ω ∂(process ν) := by
      rw [← integral_finset_sum]
      · congr 1; funext ω
        exact sum_slotGrowMassWith ν K δ m (fun _ _ _ => 1) P m P 0 T ω (Finset.range (2 ^ m))
          fun i ⟨_, hi⟩ => Finset.mem_range.mpr (by simpa using hi)
      · intro i _
        exact integrable_of_bounded (process ν)
          (measurable_slotGrowMassWith ν K hK δ hδ m (fun _ _ _ => 1) hc1_m hP hP i m 0 T)
          (fun ω => by
            rw [abs_of_nonneg (slotGrowMassWith_nonneg ν K δ m (fun _ _ _ => zero_le_one) _ _ _ _ _ _ ω)]
            exact (slotGrowMassWith_le_growMassWith ν K δ m (fun _ _ _ => zero_le_one) _ _ _ _ _ _ ω).trans
              (by simpa using growMassWith_le ν K δ m zero_le_one (fun _ _ _ => le_rfl) _ _ _ _ ω))
    have hgrow_le := integral_growMassWith_one_le ν K hK δ hδ m hP T hv_eps
    have hinv_le : (vPr ν K δ m P m P)⁻¹ ≤ 2 / 3 := by
      have : (vPr ν K δ m P m P)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hv
      linarith
    calc ∑ i ∈ Finset.range (2 ^ m), ∫ ω, XFin ν K δ m n P i T ω ^ 2 ∂(process ν)
        ≤ ((vPr ν K δ m P m P)⁻¹) ^ 2 * vPr ν K δ m P m P * B := by
          rw [hsum_eq] at hsum_step
          exact hsum_step.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgrow_le (sq_nonneg _)) hB)
      _ = (vPr ν K δ m P m P)⁻¹ * B := by field_simp
      _ ≤ (2 / 3) * B := mul_le_mul_of_nonneg_right hinv_le hB
      _ = B * (2 / 3) := mul_comm _ _
  · simp only [XFin, hv, if_false]; norm_num; positivity

end MomentAndDiag

/-! ### Section 5: Piecewise-Exponential Supermartingale & Cross-Term Bound -/

section Supermartingale

def alpha (m : ℕ) : ℝ := 4 * Lam m / eps m
def Kbig (δ : ℝ) (m : ℕ) : ℝ := (4 * Lam m ^ 2 / eps m ^ 2) * (320000 / δ)
def cPot (δ : ℝ) (m : ℕ) : ℝ := 2 * Kbig δ m
def qPot (δ : ℝ) (m : ℕ) : ℕ := max 1 (Nat.ceil (cPot δ m))
def psiQ (δ : ℝ) (m : ℕ) : ℝ :=
  Real.exp (cPot δ m * (1 / 2 : ℝ) ^ qPot δ m * (2 * ((m : ℝ) + 5)))

def psi (δ : ℝ) (m k rem : ℕ) : ℝ :=
  if qPot δ m ≤ k then
    Real.exp (cPot δ m * (1 / 2 : ℝ) ^ k * ((rem : ℝ) + (m : ℝ) + 5))
  else
    psiQ δ m * alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + rem)

lemma alpha_ge_four (m : ℕ) : (4 : ℝ) ≤ alpha m := by
  unfold alpha
  have h1 := one_le_Lam m
  have h2 := eps_le_one m
  have hp := eps_pos m
  rw [le_div_iff₀ hp]; nlinarith

lemma alpha_pos (m : ℕ) : 0 < alpha m := by linarith [alpha_ge_four m]
lemma Kbig_pos {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : 0 < Kbig δ m := by
  unfold Kbig; have := Lam_pos m; have := eps_pos m; positivity
lemma cPot_pos {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : 0 < cPot δ m := by
  unfold cPot; linarith [Kbig_pos hδ m]
lemma one_le_qPot (δ : ℝ) (m : ℕ) : 1 ≤ qPot δ m := le_max_left _ _

lemma cPot_mul_pow_qPot_le_one {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    cPot δ m * (1 / 2 : ℝ) ^ qPot δ m ≤ 1 := by
  have hc : cPot δ m ≤ (qPot δ m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (cPot δ m)))
  have h2 : (qPot δ m : ℝ) ≤ (2 : ℝ) ^ qPot δ m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := qPot δ m)).le
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (hc.trans h2) (by positivity)

lemma ratio_pow_qPot_le_half {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    (320000 / δ) * (1 / 2 : ℝ) ^ qPot δ m ≤ 1 / 2 := by
  have hlam : (1 : ℝ) ≤ Lam m ^ 2 := by nlinarith [one_le_Lam m]
  have heps : eps m ^ 2 ≤ 1 := by nlinarith [eps_pos m, eps_le_one m]
  have hfac : (1 : ℝ) ≤ 4 * Lam m ^ 2 / eps m ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (eps_pos m))]; nlinarith
  have hle : (320000 / δ) ≤ cPot δ m / 2 := by
    unfold cPot Kbig; nlinarith [div_pos (by norm_num : (0 : ℝ) < 320000) hδ]
  have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ qPot δ m)
  linarith [cPot_mul_pow_qPot_le_one hδ m]

lemma overlap_le_Kbig {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : 320000 / δ ≤ Kbig δ m := by
  unfold Kbig
  have hlam : (1 : ℝ) ≤ Lam m ^ 2 := by nlinarith [one_le_Lam m]
  have heps : eps m ^ 2 ≤ 1 := by nlinarith [eps_pos m, eps_le_one m]
  have hfac : (1 : ℝ) ≤ 4 * Lam m ^ 2 / eps m ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (eps_pos m))]; nlinarith
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 320000) hδ]

lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 - x / 2 := by linarith
  have h2 : (1 - x / 2) * (1 + x) ≥ 1 := by nlinarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) hpos]
  calc (1 - x / 2)⁻¹ ≤ 1 + x := by rw [inv_le_iff_one_le_mul₀ hpos]; linarith
    _ ≤ Real.exp x := h1

lemma one_le_psiQ {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : 1 ≤ psiQ δ m := by
  unfold psiQ; exact Real.one_le_exp (mul_nonneg (mul_nonneg (cPot_pos hδ m).le (by positivity)) (by positivity))

lemma one_le_psi {δ : ℝ} (hδ : 0 < δ) (m k rem : ℕ) : 1 ≤ psi δ m k rem := by
  unfold psi; split_ifs
  · exact Real.one_le_exp (mul_nonneg (mul_nonneg (cPot_pos hδ m).le (by positivity)) (by positivity))
  · exact one_le_mul_of_one_le_of_one_le (one_le_psiQ hδ m)
      (one_le_pow₀ (by linarith [alpha_ge_four m]))

lemma psi_pos {δ : ℝ} (hδ : 0 < δ) (m k rem : ℕ) : 0 < psi δ m k rem := by
  linarith [one_le_psi hδ m k rem]

lemma psi_mono_rem {δ : ℝ} (hδ : 0 < δ) (m k : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    psi δ m k r₁ ≤ psi δ m k r₂ := by
  unfold psi; split_ifs
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by have : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr h; linarith)
      (mul_nonneg (cPot_pos hδ m).le (by positivity))
  · apply mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [alpha_ge_four m]) (by omega))
      (by linarith [one_le_psiQ hδ m])

lemma psi_step_dec_ratio {δ : ℝ} (hδ : 0 < δ) (m k rem : ℕ) :
    psi δ m k rem ≤
      (if qPot δ m ≤ k then 1 - Kbig δ m * (1 / 2 : ℝ) ^ k else (alpha m)⁻¹) * psi δ m k (rem + 1) := by
  by_cases hq : qPot δ m ≤ k
  · simp only [psi, hq, if_true]
    have hx0 : 0 ≤ cPot δ m * (1 / 2 : ℝ) ^ k := mul_nonneg (cPot_pos hδ m).le (by positivity)
    have hx1 : cPot δ m * (1 / 2 : ℝ) ^ k ≤ 1 := by
      calc cPot δ m * (1 / 2 : ℝ) ^ k
          ≤ cPot δ m * (1 / 2 : ℝ) ^ qPot δ m := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hq) (cPot_pos hδ m).le
        _ ≤ 1 := cPot_mul_pow_qPot_le_one hδ m
    have hexp : Real.exp (-(cPot δ m * (1 / 2 : ℝ) ^ k)) ≤ 1 - Kbig δ m * (1 / 2 : ℝ) ^ k := by
      have := exp_neg_le_one_sub_half hx0 hx1
      have hK : cPot δ m * (1 / 2 : ℝ) ^ k / 2 = Kbig δ m * (1 / 2 : ℝ) ^ k := by unfold cPot; ring
      linarith
    have hsplit : Real.exp (cPot δ m * (1 / 2 : ℝ) ^ k * ((rem : ℝ) + (m : ℝ) + 5)) =
        Real.exp (-(cPot δ m * (1 / 2 : ℝ) ^ k)) *
        Real.exp (cPot δ m * (1 / 2 : ℝ) ^ k * (((rem + 1 : ℕ) : ℝ) + (m : ℝ) + 5)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  · simp only [psi, hq, if_false]
    have ha : alpha m ≠ 0 := ne_of_gt (alpha_pos m)
    have hpow : alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + (rem + 1)) =
        alpha m * alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + rem) := by
      rw [← pow_succ', Nat.add_assoc]
    rw [hpow]; field_simp; exact le_rfl

lemma psi_step_gen_ratio {δ : ℝ} (hδ : 0 < δ) (m k : ℕ) :
    psi δ m (k + 1) (m + 5) ≤
      (if qPot δ m ≤ k then 1 - Kbig δ m * (1 / 2 : ℝ) ^ k else (alpha m)⁻¹) * psi δ m k 2 := by
  by_cases hq : qPot δ m ≤ k
  · have hq1 : qPot δ m ≤ k + 1 := by omega
    simp only [psi, hq, hq1, if_true]
    have hx0 : 0 ≤ cPot δ m * (1 / 2 : ℝ) ^ k := mul_nonneg (cPot_pos hδ m).le (by positivity)
    have hx1 : cPot δ m * (1 / 2 : ℝ) ^ k ≤ 1 := by
      calc cPot δ m * (1 / 2 : ℝ) ^ k
          ≤ cPot δ m * (1 / 2 : ℝ) ^ qPot δ m := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hq) (cPot_pos hδ m).le
        _ ≤ 1 := cPot_mul_pow_qPot_le_one hδ m
    have hexp : Real.exp (-(cPot δ m * (1 / 2 : ℝ) ^ k)) ≤ 1 - Kbig δ m * (1 / 2 : ℝ) ^ k := by
      have := exp_neg_le_one_sub_half hx0 hx1
      have hK : cPot δ m * (1 / 2 : ℝ) ^ k / 2 = Kbig δ m * (1 / 2 : ℝ) ^ k := by unfold cPot; ring
      linarith
    have harg : cPot δ m * (1 / 2 : ℝ) ^ (k + 1) * (((m + 5 : ℕ) : ℝ) + (m : ℝ) + 5) ≤
        -(cPot δ m * (1 / 2 : ℝ) ^ k) + cPot δ m * (1 / 2 : ℝ) ^ k * (((2 : ℕ) : ℝ) + (m : ℝ) + 5) := by
      have : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := by rw [pow_succ]
      rw [this]; push_cast; nlinarith [cPot_pos hδ m, (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)]
    calc Real.exp (cPot δ m * (1 / 2 : ℝ) ^ (k + 1) * (((m + 5 : ℕ) : ℝ) + (m : ℝ) + 5))
        ≤ Real.exp (-(cPot δ m * (1 / 2 : ℝ) ^ k) + cPot δ m * (1 / 2 : ℝ) ^ k * (((2 : ℕ) : ℝ) + (m : ℝ) + 5)) :=
          Real.exp_le_exp.mpr harg
      _ = Real.exp (-(cPot δ m * (1 / 2 : ℝ) ^ k)) *
          Real.exp (cPot δ m * (1 / 2 : ℝ) ^ k * (((2 : ℕ) : ℝ) + (m : ℝ) + 5)) := Real.exp_add _ _
      _ ≤ (1 - Kbig δ m * (1 / 2 : ℝ) ^ k) *
          Real.exp (cPot δ m * (1 / 2 : ℝ) ^ k * (((2 : ℕ) : ℝ) + (m : ℝ) + 5)) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  · simp only [psi, hq, if_false]
    have ha : alpha m ≠ 0 := ne_of_gt (alpha_pos m)
    by_cases hq1 : qPot δ m ≤ k + 1
    · have hk_eq : k + 1 = qPot δ m := by omega
      simp only [hq1, if_true, hk_eq, le_refl]
      have harg_eq : cPot δ m * (1 / 2 : ℝ) ^ qPot δ m * (((m + 5 : ℕ) : ℝ) + (m : ℝ) + 5) =
          cPot δ m * (1 / 2 : ℝ) ^ qPot δ m * (2 * ((m : ℝ) + 5)) := by push_cast; ring
      rw [harg_eq]; change psiQ δ m ≤ _
      have hexp_eq : (qPot δ m - 1 - k) * (m + 5) + 2 = 2 := by rw [show qPot δ m - 1 - k = 0 by omega]; simp
      rw [hexp_eq]
      have : (alpha m)⁻¹ * (psiQ δ m * alpha m ^ 2) = psiQ δ m * alpha m := by field_simp
      rw [this]; nlinarith [one_le_psiQ hδ m, alpha_ge_four m]
    · simp only [hq1, if_false]
      have hle_exp : (qPot δ m - 1 - (k + 1)) * (m + 5) + (m + 5) ≤ (qPot δ m - 1 - k) * (m + 5) + 1 := by
        have hsub : qPot δ m - 1 - k = qPot δ m - 1 - (k + 1) + 1 := by omega
        rw [hsub]; nlinarith
      have hmul : (alpha m)⁻¹ * (psiQ δ m * alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + 2)) =
          psiQ δ m * alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + 1) := by
        have : alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + 2) =
            alpha m * alpha m ^ ((qPot δ m - 1 - k) * (m + 5) + 1) := by rw [← pow_succ']
        rw [this]; field_simp
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [alpha_ge_four m]) hle_exp)
        (by linarith [one_le_psiQ hδ m])

lemma psi_le_top {δ : ℝ} (hδ : 0 < δ) (m k rem : ℕ) (hr : rem ≤ m + 5) :
    psi δ m k rem ≤ psi δ m 0 (m + 5) := by
  have h1q := one_le_qPot δ m
  by_cases hq : qPot δ m ≤ k
  · have hq0 : ¬ qPot δ m ≤ 0 := by omega
    simp only [psi, hq, if_true, hq0, if_false]
    have hle1 : Real.exp (cPot δ m * (1 / 2 : ℝ) ^ k * ((rem : ℝ) + (m : ℝ) + 5)) ≤ psiQ δ m := by
      unfold psiQ; apply Real.exp_le_exp.mpr
      have hp : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ qPot δ m := pow_le_pow_of_le_one (by positivity) (by norm_num) hq
      have hrr : (rem : ℝ) + (m : ℝ) + 5 ≤ 2 * ((m : ℝ) + 5) := by
        have : (rem : ℝ) ≤ (m : ℝ) + 5 := by exact_mod_cast hr
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (cPot_pos hδ m).le) hrr (by positivity)
        (mul_nonneg (cPot_pos hδ m).le (by positivity))
    exact hle1.trans (le_mul_of_one_le_right (zero_le_one.trans (one_le_psiQ hδ m))
      (one_le_pow₀ (by linarith [alpha_ge_four m])))
  · have hq0 : ¬ qPot δ m ≤ 0 := by omega
    simp only [psi, hq, hq0, if_false]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (one_le_psiQ hδ m))
    exact pow_le_pow_right₀ (by linarith [alpha_ge_four m]) (Nat.add_le_add (Nat.mul_le_mul_right (m + 5) (show qPot δ m - 1 - k ≤ qPot δ m - 1 - 0 by omega)) (by omega))

/-! ### Active node type, potential `nodeU`, single-step transition `nodeStep`, and `nodeRunU` -/

inductive Node : Type
  | done (scale : ℝ)
  | carve (remGen gen : ℕ) (P R0 : Cell) (j : ℕ) (R : Cell) (scale : ℝ)
  | grow (remGen gen : ℕ) (P : Cell) (k : ℕ) (R : Cell) (scale : ℝ)

def nodeU (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) : Node → ℝ
  | .done s => s
  | .carve _ gen P R0 j R s => s * uPr ν K δ m P R0 j R * psi δ m gen (j + 1)
  | .grow _ gen P k R s => s * vPr ν K δ m P k R * psi δ m gen (k + 5)

def nodeCell : Node → Option Cell
  | .done _ => none
  | .carve _ _ _ _ _ R _ => some R
  | .grow _ _ _ _ R _ => some R

def nodeGen : Node → ℕ
  | .done _ => 0
  | .carve _ gen _ _ _ _ _ => gen
  | .grow _ gen _ _ _ _ => gen

def nodeScale : Node → ℝ
  | .done s => s
  | .carve _ _ _ _ _ _ s => s
  | .grow _ _ _ _ _ s => s

def nodeStep (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (a : Node) (z : Draw) : List Node :=
  match a with
  | .done s => [.done s]
  | .carve remGen gen P R0 j R s =>
    if ¬ hit R z then [.carve remGen gen P R0 j R s]
    else match j with
      | 0 => []
      | 1 => match bestChild m (uPr ν K δ m P R0 0) R z with
        | none => []
        | some A =>
          if goodChild K δ P R0 A then
            match remGen with
            | 0 => [.done s]
            | r + 1 =>
              if 2 ≤ vPr ν K δ m A m A then [.grow r (gen + 1) A m A (s * (vPr ν K δ m A m A)⁻¹)]
              else []
          else []
      | j' + 2 => match bestChild m (uPr ν K δ m P R0 (j' + 1)) R z with
        | none => []
        | some A => [.carve remGen gen P R0 (j' + 1) A s]
  | .grow remGen gen P k R s =>
    if ¬ hit R z then [.grow remGen gen P k R s]
    else match k with
      | 0 => match bestChild m (uPr ν K δ m P R 3) R z with
        | none => []
        | some A => [.carve remGen gen P R 3 A s]
      | k' + 1 =>
        if eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R then
          match bestChild m (uPr ν K δ m P R 3) R z with
          | none => []
          | some A => [.carve remGen gen P R 3 A s]
        else
          let l := split R z
          (if h0 : 0 < l.length then
            if eps m ≤ vPr ν K δ m P k' l[0] then [.grow remGen gen P k' l[0] s] else []
           else []) ++
          (if h1 : 1 < l.length then
            if eps m ≤ vPr ν K δ m P k' l[1] then [.grow remGen gen P k' l[1] s] else []
           else [])

def nodeRunU (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (a : Node) : ℕ → Stream → ℝ
  | 0, _ => nodeU ν K δ m a
  | T + 1, ω => ((nodeStep ν K δ m a (ω 0)).map fun c => nodeRunU ν K δ m c T (tailStream ω)).sum

lemma nodeScale_nonneg_step {ν : Measure Draw} {K : Set Cell} {δ : ℝ} {m : ℕ}
    {a c : Node} {z : Draw} (hs : 0 ≤ nodeScale a) (hc : c ∈ nodeStep ν K δ m a z) :
    0 ≤ nodeScale c := by
  cases a with
  | done s => simp [nodeStep] at hc; subst hc; exact hs
  | carve remGen gen P R0 j R s =>
    unfold nodeStep at hc; dsimp only at hc
    by_cases hh : ¬ hit R z
    · rw [if_pos hh] at hc; simp at hc; subst hc; exact hs
    · rw [if_neg hh] at hc
      cases j with
      | zero => simp at hc
      | succ j' =>
        cases j' with
        | zero =>
          cases hbc : bestChild m (uPr ν K δ m P R0 0) R z with
          | none => simp [hbc, List.map_nil, List.sum_nil] at hc
          | some A =>
            simp only [hbc] at hc
            by_cases hg : goodChild K δ P R0 A
            · rw [if_pos hg] at hc
              cases remGen with
              | zero => simp at hc; subst hc; exact hs
              | succ r =>
                dsimp only at hc
                by_cases hv : 2 ≤ vPr ν K δ m A m A
                · rw [if_pos hv] at hc; simp at hc; subst hc; exact mul_nonneg hs (inv_nonneg.mpr (by linarith))
                · rw [if_neg hv] at hc; simp at hc
            · rw [if_neg hg] at hc; simp at hc
        | succ j'' =>
          cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z with
          | none => simp [hbc] at hc
          | some A => simp [hbc] at hc; subst hc; exact hs
  | grow remGen gen P k R s =>
    unfold nodeStep at hc; dsimp only at hc
    by_cases hh : ¬ hit R z
    · rw [if_pos hh] at hc; simp at hc; subst hc; exact hs
    · rw [if_neg hh] at hc
      cases k with
      | zero =>
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => simp [hbc] at hc
        | some A => simp [hbc] at hc; subst hc; exact hs
      | succ k' =>
        dsimp only at hc
        by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
        · rw [if_pos hcg] at hc
          cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
          | none => simp [hbc] at hc
          | some A => simp [hbc] at hc; subst hc; exact hs
        · rw [if_neg hcg] at hc; simp only [List.mem_append] at hc
          rcases hc with h0 | h1
          · split_ifs at h0 <;> simp_all <;> subst_vars <;> exact hs
          · split_ifs at h1 <;> simp_all <;> subst_vars <;> exact hs

lemma nodeU_nonneg (ν : Measure Draw) (K : Set Cell) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    {a : Node} (hs : 0 ≤ nodeScale a) : 0 ≤ nodeU ν K δ m a := by
  cases a with
  | done s => exact hs
  | carve _ gen P R0 j R s =>
    exact mul_nonneg (mul_nonneg hs (uPr_nonneg ν K δ m P R0 j R)) (psi_pos hδ m gen _).le
  | grow _ gen P k R s =>
    exact mul_nonneg (mul_nonneg hs (vPr_nonneg ν K δ m P k R)) (psi_pos hδ m gen _).le

lemma nodeStep_length_le_two (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (a : Node) (z : Draw) :
    (nodeStep ν K δ m a z).length ≤ 2 := by
  cases a with
  | done _ => simp [nodeStep]
  | carve remGen gen P R0 j R s =>
    unfold nodeStep; dsimp only; by_cases hh : ¬ hit R z
    · rw [if_pos hh]; simp
    · rw [if_neg hh]
      cases j with
      | zero => simp
      | succ j' =>
        cases j' with
        | zero =>
          cases bestChild m (uPr ν K δ m P R0 0) R z with
          | none => simp
          | some A =>
            dsimp only
            by_cases hg : goodChild K δ P R0 A
            · rw [if_pos hg]; cases remGen with
              | zero => simp
              | succ r => dsimp only; by_cases hv : 2 ≤ vPr ν K δ m A m A <;> simp [hv]
            · rw [if_neg hg]; simp
        | succ j'' => dsimp only; cases bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z <;> simp
  | grow remGen gen P k R s =>
    unfold nodeStep; dsimp only; by_cases hh : ¬ hit R z
    · rw [if_pos hh]; simp
    · rw [if_neg hh]
      cases k with
      | zero => cases bestChild m (uPr ν K δ m P R 3) R z <;> simp
      | succ k' =>
        dsimp only; by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
        · rw [if_pos hcg]; cases bestChild m (uPr ν K δ m P R 3) R z <;> simp
        · rw [if_neg hcg]; simp only [List.length_append]
          have h0 : (if h0 : 0 < (split R z).length then
              if eps m ≤ vPr ν K δ m P k' (split R z)[0] then [Node.grow remGen gen P k' (split R z)[0] s] else [] else []).length ≤ 1 := by
            split_ifs <;> simp
          have h1 : (if h1 : 1 < (split R z).length then
              if eps m ≤ vPr ν K δ m P k' (split R z)[1] then [Node.grow remGen gen P k' (split R z)[1] s] else [] else []).length ≤ 1 := by
            split_ifs <;> simp
          omega

/-- Structural well-formedness & geometric separation invariant for a node inside half-plane `H_own`. -/
def NodeOK (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ)
    (P0 : Cell) (H_own H_opp : Set Point) : Node → Prop
  | .done s => 0 ≤ s
  | .carve _ gen P R0 j R s =>
    0 ≤ s ∧ 1 ≤ j ∧ j ≤ 3 ∧ eps m ≤ uPr ν K δ m P R0 j R ∧
    region P ⊆ region square ∧ region R0 ⊆ region square ∧ region R ⊆ region square ∧
    region R ⊆ region R0 ∧ region R0 ⊆ region P ∧ region R0 ⊆ H_own ∧
    Metric.diam (region P) ≤ (1 / 2 : ℝ) ^ gen * Metric.diam (region P0) ∧
    (1 ≤ gen → ∀ x ∈ region P, ∀ y ∈ H_opp, δ * Metric.diam (region P0) ≤ dist x y) ∧
    0 < Metric.diam (region P0) ∧ (gen = 0 → P = P0)
  | .grow _ gen P k R s =>
    0 ≤ s ∧ k ≤ m ∧ eps m ≤ vPr ν K δ m P k R ∧
    region P ⊆ region square ∧ region R ⊆ region square ∧
    region R ⊆ region P ∧ region R ⊆ H_own ∧
    Metric.diam (region P) ≤ (1 / 2 : ℝ) ^ gen * Metric.diam (region P0) ∧
    (1 ≤ gen → ∀ x ∈ region P, ∀ y ∈ H_opp, δ * Metric.diam (region P0) ≤ dist x y) ∧
    0 < Metric.diam (region P0) ∧ (gen = 0 → P = P0)

lemma nodeStep_ok (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    {P0 : Cell} {R_lca : Cell} {z_lca : Draw} {s_lca : ℝ} (hs_lca : s_lca = 1 ∨ s_lca = -1)
    {a c : Node} {z : Draw}
    (ha : NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_lca))) (region (add R_lca (wall z_lca (-s_lca)))) a)
    (hc : c ∈ nodeStep ν K δ m a z) :
    NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_lca))) (region (add R_lca (wall z_lca (-s_lca)))) c := by
  cases a with
  | done s => simp [nodeStep] at hc; subst hc; exact ha
  | carve remGen gen P R0 j R s =>
    rcases ha with ⟨hs, hj1, hj3, hu, hPsq, hR0sq, hRsq, hRR0, hR0P, hR0H, hdiam, hclr, hdP0, hP0eq⟩
    unfold nodeStep at hc; dsimp only at hc
    by_cases hh : ¬ hit R z
    · rw [if_pos hh] at hc; simp only [List.mem_singleton] at hc; subst hc
      exact ⟨hs, hj1, hj3, hu, hPsq, hR0sq, hRsq, hRR0, hR0P, hR0H, hdiam, hclr, hdP0, hP0eq⟩
    · rw [if_neg hh] at hc
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          cases hbc : bestChild m (uPr ν K δ m P R0 0) R z with
          | none => simp [hbc, List.map_nil, List.sum_nil] at hc
          | some A =>
            obtain ⟨hmem, _⟩ := bestChild_mem_split hbc
            simp only [hbc] at hc
            by_cases hg : goodChild K δ P R0 A
            · simp only [hg, if_true] at hc
              cases remGen with
              | zero => simp at hc; subst hc; exact hs
              | succ r =>
                simp only at hc
                by_cases hv : 2 ≤ vPr ν K δ m A m A
                · simp only [hv, if_true, List.mem_singleton] at hc; subst hc
                  have hAR : region A ⊆ region R := region_split_subset R z A hmem
                  have hAR0 : region A ⊆ region R0 := hAR.trans hRR0
                  have hAP : region A ⊆ region P := hAR0.trans hR0P
                  have hAsq : region A ⊆ region square := hAP.trans hPsq
                  refine ⟨mul_nonneg hs (inv_nonneg.mpr (by linarith)), le_rfl, (eps_le_one m).trans (by linarith),
                    hAsq, hAsq, Set.Subset.rfl, hAR0.trans hR0H, ?_, ?_, hdP0, fun h => by omega⟩
                  · have h2d : 2 * Metric.diam (region A) ≤ Metric.diam (region P) := hg.2.1
                    have : (1 / 2 : ℝ) ^ (gen + 1) = (1 / 2 : ℝ) ^ gen * (1 / 2) := by rw [pow_succ]
                    rw [this]; linarith
                  · intro _
                    cases gen with
                    | zero =>
                      exact region_add_opposite_sep hs_lca hR0H (by simpa [hP0eq rfl] using hg.2.2)
                    | succ g' =>
                      intro x hx y hy; exact hclr (by omega) x (hAP hx) y hy
                · simp [hv] at hc
            · simp [hg] at hc
        | succ j'' =>
          cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z with
          | none => simp [hbc] at hc
          | some A =>
            obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
            simp only [hbc, List.mem_singleton] at hc; subst hc
            have hAR : region A ⊆ region R := region_split_subset R z A hmem
            exact ⟨hs, by omega, by omega, hgeA, hPsq, hR0sq, hAR.trans hRsq,
              hAR.trans hRR0, hR0P, hR0H, hdiam, hclr, hdP0, hP0eq⟩
  | grow remGen gen P k R s =>
    rcases ha with ⟨hs, hk, hv, hPsq, hRsq, hRP, hRH, hdiam, hclr, hdP0, hP0eq⟩
    unfold nodeStep at hc; dsimp only at hc
    by_cases hh : ¬ hit R z
    · rw [if_pos hh] at hc; simp only [List.mem_singleton] at hc; subst hc
      exact ⟨hs, hk, hv, hPsq, hRsq, hRP, hRH, hdiam, hclr, hdP0, hP0eq⟩
    · rw [if_neg hh] at hc
      cases k with
      | zero =>
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => simp [hbc] at hc
        | some A =>
          obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
          simp only [hbc, List.mem_singleton] at hc; subst hc
          have hAR := region_split_subset R z A hmem
          exact ⟨hs, by norm_num, by norm_num, hgeA, hPsq, hRsq, hAR.trans hRsq,
            hAR, hRP, hRH, hdiam, hclr, hdP0, hP0eq⟩
      | succ k' =>
        dsimp only at hc
        by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
        · simp only [hcg, if_true] at hc
          cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
          | none => simp [hbc] at hc
          | some A =>
            obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
            simp only [hbc, List.mem_singleton] at hc; subst hc
            have hAR := region_split_subset R z A hmem
            exact ⟨hs, by norm_num, by norm_num, hgeA, hPsq, hRsq, hAR.trans hRsq,
              hAR, hRP, hRH, hdiam, hclr, hdP0, hP0eq⟩
        · simp only [hcg, if_false, List.mem_append] at hc
          rcases hc with h0 | h1
          · split_ifs at h0 with hl hge0
            · simp only [List.mem_singleton] at h0; subst h0
              have hAR := region_split_subset R z _ (List.getElem_mem hl)
              exact ⟨hs, by omega, hge0, hPsq, hAR.trans hRsq, hAR.trans hRP, hAR.trans hRH, hdiam, hclr, hdP0, hP0eq⟩
            · simp at h0
            · simp at h0
          · split_ifs at h1 with hl hge1
            · simp only [List.mem_singleton] at h1; subst h1
              have hAR := region_split_subset R z _ (List.getElem_mem hl)
              exact ⟨hs, by omega, hge1, hPsq, hAR.trans hRsq, hAR.trans hRP, hAR.trans hRH, hdiam, hclr, hdP0, hP0eq⟩
            · simp at h1
            · simp at h1

lemma nodeStep_of_not_hit {ν : Measure Draw} {K : Set Cell} {δ : ℝ} {m : ℕ}
    {a : Node} {R : Cell} {z : Draw} (hc : nodeCell a = some R) (hh : ¬ hit R z) :
    nodeStep ν K δ m a z = [a] := by
  cases a <;> simp_all [nodeCell, nodeStep]

def nodePsi (δ : ℝ) (m : ℕ) : Node → ℝ
  | .done _ => 1
  | .carve _ gen _ _ j _ _ => psi δ m gen (j + 1)
  | .grow _ gen _ k _ _ => psi δ m gen (k + 5)

def nodeVal (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) : Node → ℝ
  | .done s => s
  | .carve _ _ P R0 j A s => s * uPr ν K δ m P R0 j A
  | .grow _ _ P k A s => s * vPr ν K δ m P k A

lemma nodeStep_child_psi_le (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {a c : Node} {z : Draw}
    {P0 : Cell} {H_own H_opp : Set Point} (ha : NodeOK ν K δ m P0 H_own H_opp a)
    (hc : c ∈ nodeStep ν K δ m a z) {R : Cell} (hcell : nodeCell a = some R) (hh : hit R z) :
    nodePsi δ m c ≤
      (if qPot δ m ≤ nodeGen a then 1 - Kbig δ m * (1 / 2 : ℝ) ^ nodeGen a else (alpha m)⁻¹) * nodePsi δ m a := by
  cases a with
  | done _ => simp [nodeCell] at hcell
  | carve remGen gen P R0 j R' s =>
    simp only [nodeCell, Option.some.injEq] at hcell; subst R'
    rcases ha with ⟨_, hj1, _, _, _, _, _, _, _, _, _, _, _⟩
    unfold nodeStep at hc; dsimp only at hc; rw [if_neg (not_not.mpr hh)] at hc
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        cases hbc : bestChild m (uPr ν K δ m P R0 0) R z with
        | none => simp [hbc] at hc
        | some A =>
          simp only [hbc] at hc
          by_cases hg : goodChild K δ P R0 A
          · rw [if_pos hg] at hc
            cases remGen with
            | zero =>
              simp at hc; subst hc; dsimp only [nodeGen]
              by_cases hq : qPot δ m ≤ gen
              · simp only [hq, if_true]
                have h1 := psi_step_gen_ratio hδ m gen
                simp only [hq, if_true] at h1
                exact (one_le_psi hδ m (gen + 1) (m + 5)).trans h1
              · simp only [hq, if_false]
                have h1 := psi_step_gen_ratio hδ m gen
                simp only [hq, if_false] at h1
                exact (one_le_psi hδ m (gen + 1) (m + 5)).trans h1
            | succ r =>
              dsimp only at hc
              by_cases hv : 2 ≤ vPr ν K δ m A m A
              · rw [if_pos hv] at hc; simp at hc; subst hc; exact psi_step_gen_ratio hδ m gen
              · rw [if_neg hv] at hc; simp at hc
          · rw [if_neg hg] at hc; simp at hc
      | succ j'' =>
        cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z with
        | none => simp [hbc] at hc
        | some A =>
          simp only [hbc, List.mem_singleton] at hc; subst hc
          exact psi_step_dec_ratio hδ m gen (j'' + 2)
  | grow remGen gen P k R' s =>
    simp only [nodeCell, Option.some.injEq] at hcell; subst R'
    unfold nodeStep at hc; dsimp only at hc; rw [if_neg (not_not.mpr hh)] at hc
    cases k with
    | zero =>
      cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
      | none => simp [hbc] at hc
      | some A =>
        simp only [hbc, List.mem_singleton] at hc; subst hc
        exact psi_step_dec_ratio hδ m gen 4
    | succ k' =>
      dsimp only at hc
      by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
      · rw [if_pos hcg] at hc
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => simp [hbc] at hc
        | some A =>
          simp only [hbc, List.mem_singleton] at hc; subst hc
          exact (psi_mono_rem hδ m gen (by omega : 4 ≤ k' + 5)).trans (psi_step_dec_ratio hδ m gen (k' + 5))
      · rw [if_neg hcg] at hc; simp only [List.mem_append] at hc
        rcases hc with h0 | h1
        · by_cases hl0 : 0 < (split R z).length
          · by_cases hg0 : eps m ≤ vPr ν K δ m P k' (split R z)[0]
            · simp only [hl0, hg0, ↓reduceDIte, if_true, List.mem_singleton] at h0; subst h0
              have hst := psi_step_dec_ratio hδ m gen (k' + 5)
              rwa [show k' + 5 + 1 = k' + 1 + 5 by omega] at hst
            · simp [hl0, hg0] at h0
          · simp [hl0] at h0
        · by_cases hl1 : 1 < (split R z).length
          · by_cases hg1 : eps m ≤ vPr ν K δ m P k' (split R z)[1]
            · simp only [hl1, hg1, ↓reduceDIte, if_true, List.mem_singleton] at h1; subst h1
              have hst := psi_step_dec_ratio hδ m gen (k' + 5)
              rwa [show k' + 5 + 1 = k' + 1 + 5 by omega] at hst
            · simp [hl1, hg1] at h1
          · simp [hl1] at h1

lemma nodeStep_child_val_le (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (δ : ℝ) (m : ℕ) {a c : Node} {z : Draw}
    {P0 : Cell} {H_own H_opp : Set Point} (ha : NodeOK ν K δ m P0 H_own H_opp a)
    (hc : c ∈ nodeStep ν K δ m a z) {R : Cell} (hcell : nodeCell a = some R) (hh : hit R z) :
    nodeVal ν K δ m c ≤ nodeScale a * Lam m := by
  cases a with
  | done _ => simp [nodeCell] at hcell
  | carve remGen gen P R0 j R' s =>
    simp only [nodeCell, Option.some.injEq] at hcell; subst R'
    rcases ha with ⟨hs, hj1, _, _, _, _, _, _, _, _, _, _, _, _⟩
    unfold nodeStep at hc; dsimp only at hc; rw [if_neg (not_not.mpr hh)] at hc
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero =>
        cases hbc : bestChild m (uPr ν K δ m P R0 0) R z with
        | none => simp [hbc] at hc
        | some A =>
          simp only [hbc] at hc
          by_cases hg : goodChild K δ P R0 A
          · rw [if_pos hg] at hc
            cases remGen with
            | zero => simp at hc; subst hc; exact le_mul_of_one_le_right hs (one_le_Lam m)
            | succ r =>
              dsimp only at hc
              by_cases hv : 2 ≤ vPr ν K δ m A m A
              · rw [if_pos hv] at hc; simp at hc; subst hc
                dsimp only [nodeVal, nodeScale]
                have : s * (vPr ν K δ m A m A)⁻¹ * vPr ν K δ m A m A = s := by
                  have hne : vPr ν K δ m A m A ≠ 0 := by linarith
                  field_simp [hne]
                rw [this]; exact le_mul_of_one_le_right hs (one_le_Lam m)
              · rw [if_neg hv] at hc; simp at hc
          · rw [if_neg hg] at hc; simp at hc
      | succ j'' =>
        cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z with
        | none => simp [hbc] at hc
        | some A =>
          simp only [hbc, List.mem_singleton] at hc; subst hc
          exact mul_le_mul_of_nonneg_left ((uPr_le_one ν K δ m P R0 _ A).trans (one_le_Lam m)) hs
  | grow remGen gen P k R' s =>
    simp only [nodeCell, Option.some.injEq] at hcell; subst R'
    rcases ha with ⟨hs, hk, _, _, _, _, _, _, _, _, _⟩
    unfold nodeStep at hc; dsimp only at hc; rw [if_neg (not_not.mpr hh)] at hc
    cases k with
    | zero =>
      cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
      | none => simp [hbc] at hc
      | some A =>
        simp only [hbc, List.mem_singleton] at hc; subst hc
        exact mul_le_mul_of_nonneg_left ((uPr_le_one ν K δ m P R 3 A).trans (one_le_Lam m)) hs
    | succ k' =>
      dsimp only at hc
      by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
      · rw [if_pos hcg] at hc
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => simp [hbc] at hc
        | some A =>
          simp only [hbc, List.mem_singleton] at hc; subst hc
          exact mul_le_mul_of_nonneg_left ((uPr_le_one ν K δ m P R 3 A).trans (one_le_Lam m)) hs
      · rw [if_neg hcg] at hc; simp only [List.mem_append] at hc
        rcases hc with h0 | h1
        · split_ifs at h0 <;> simp_all <;> subst_vars <;>
            exact mul_le_mul_of_nonneg_left ((vPr_le_pow ν K δ m P k' _).trans
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) hs
        · split_ifs at h1 <;> simp_all <;> subst_vars <;>
            exact mul_le_mul_of_nonneg_left ((vPr_le_pow ν K δ m P k' _).trans
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))) hs

lemma nodeStep_val_sum_eq (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    {a : Node} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a) {R : Cell} (hcell : nodeCell a = some R) :
    ∫ z in {z | hit R z}, ((nodeStep ν K δ m a z).map (nodeVal ν K δ m)).sum ∂ν =
      ν.real {z | hit R z} * nodeVal ν K δ m a := by
  cases a with
  | done _ => simp [nodeCell] at hcell
  | carve remGen gen P R0 j R' s =>
    simp only [nodeCell, Option.some.injEq] at hcell; subst R'
    rcases ha with ⟨hs, hj1, _, hu, hPsq, hR0sq, hRsq, hRR0, hR0P, _, _, _, _, _⟩
    have hp_pos : 0 < ν.real {z | hit R z} := by
      cases j with
      | zero => omega
      | succ j' => exact hit_pos_of_uPr_ge_eps ν K δ m P R0 R j' hu
    cases j with
    | zero => omega
    | succ j' =>
      have heq_on : Set.EqOn (fun z => ((nodeStep ν K δ m (.carve remGen gen P R0 (j' + 1) R s) z).map (nodeVal ν K δ m)).sum)
          (fun z => s * (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R0 j') A) b) 0)
          {z | hit R z} := by
        intro z hz
        dsimp only; rw [foldr_max_eq_bestChild m (uPr ν K δ m P R0 j') (uPr_nonneg ν K δ m P R0 j') R z]
        unfold nodeStep; dsimp only; rw [if_neg (show ¬¬hit R z from not_not.mpr hz)]
        cases j' with
        | zero =>
          cases hbc : bestChild m (uPr ν K δ m P R0 0) R z with
          | none => simp [hbc, List.map_nil, List.sum_nil]
          | some A =>
            simp only [hbc]
            by_cases hg : goodChild K δ P R0 A
            · simp only [hg, if_true]
              have hAsq : region A ⊆ region square :=
                (region_split_subset R z A (bestChild_mem_split hbc).1).trans hRsq
              cases remGen with
              | zero => simp [nodeVal, uPr, baseCarve, hg]
              | succ r =>
                have hv52 := five_half_le_vPr_self ν K hK δ hδ m hgrow hg.1 hAsq
                have hv2 : 2 ≤ vPr ν K δ m A m A := by linarith
                simp only [hv2, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, nodeVal, uPr, baseCarve, hg, mul_one]
                have hne : vPr ν K δ m A m A ≠ 0 := by linarith
                field_simp [hne]
            · simp [hg, uPr, baseCarve]
        | succ j'' =>
          cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z <;> simp [hbc, nodeVal]
      rw [setIntegral_congr_fun (measurableSet_hit_cell hRsq) heq_on, integral_const_mul]
      have hcond_eq : uPr ν K δ m P R0 (j' + 1) R =
          (ν.real {z | hit R z})⁻¹ * ∫ z in {z | hit R z},
            (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R0 j') A) b) 0 ∂ν :=
        cond_apply_eq_inv_mul_setIntegral ν _
      dsimp only [nodeVal]; rw [hcond_eq]; field_simp [ne_of_gt hp_pos]
  | grow remGen gen P k R' s =>
    simp only [nodeCell, Option.some.injEq] at hcell; subst R'
    rcases ha with ⟨hs, hk, hv, hPsq, hRsq, _, _, _, _, _, _⟩
    have hp_pos : 0 < ν.real {z | hit R z} := hit_pos_of_vPr_ge_eps ν K δ m P R k hv
    cases k with
    | zero =>
      have heq_on : Set.EqOn (fun z => ((nodeStep ν K δ m (.grow remGen gen P 0 R s) z).map (nodeVal ν K δ m)).sum)
          (fun z => s * (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R 3) A) b) 0)
          {z | hit R z} := by
        intro z hz
        dsimp only
        rw [foldr_max_eq_bestChild m (uPr ν K δ m P R 3) (uPr_nonneg ν K δ m P R 3) R z]
        unfold nodeStep; dsimp only; rw [if_neg (show ¬¬hit R z from not_not.mpr hz)]
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z <;> simp [hbc, nodeVal]
      rw [setIntegral_congr_fun (measurableSet_hit_cell hRsq) heq_on, integral_const_mul]
      have hcond_eq : vPr ν K δ m P 0 R =
          (ν.real {z | hit R z})⁻¹ * ∫ z in {z | hit R z},
            (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R 3) A) b) 0 ∂ν :=
        cond_apply_eq_inv_mul_setIntegral ν _
      dsimp only [nodeVal]; rw [hcond_eq]; field_simp [ne_of_gt hp_pos]
    | succ k' =>
      by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
      · have hv_eq : vPr ν K δ m P (k' + 1) R = carvePr ν K δ m P R := max_eq_left hcg
        have heq_on : Set.EqOn (fun z => ((nodeStep ν K δ m (.grow remGen gen P (k' + 1) R s) z).map (nodeVal ν K δ m)).sum)
            (fun z => s * (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R 3) A) b) 0)
            {z | hit R z} := by
          intro z hz
          dsimp only
          rw [foldr_max_eq_bestChild m (uPr ν K δ m P R 3) (uPr_nonneg ν K δ m P R 3) R z]
          unfold nodeStep; dsimp only; rw [if_neg (show ¬¬hit R z from not_not.mpr hz)]; simp only [hcg, if_true]
          cases hbc : bestChild m (uPr ν K δ m P R 3) R z <;> simp [hbc, nodeVal]
        rw [setIntegral_congr_fun (measurableSet_hit_cell hRsq) heq_on, integral_const_mul]
        dsimp only [nodeVal]; rw [hv_eq]
        have hcond_eq : carvePr ν K δ m P R =
            (ν.real {z | hit R z})⁻¹ * ∫ z in {z | hit R z},
              (split R z).foldr (fun A b => max (prune m (uPr ν K δ m P R 3) A) b) 0 ∂ν :=
          cond_apply_eq_inv_mul_setIntegral ν _
        rw [hcond_eq]; field_simp [ne_of_gt hp_pos]
      · have hv_eq : vPr ν K δ m P (k' + 1) R = eGrowPr ν K δ m P k' R := max_eq_right (le_of_not_ge hcg)
        have heq_on : Set.EqOn (fun z => ((nodeStep ν K δ m (.grow remGen gen P (k' + 1) R s) z).map (nodeVal ν K δ m)).sum)
            (fun z => s * ((split R z).map (prune m (vPr ν K δ m P k'))).sum)
            {z | hit R z} := by
          intro z hz
          unfold nodeStep; dsimp only; rw [if_neg (show ¬¬hit R z from not_not.mpr hz)]; simp only [hcg, if_false, List.map_append, List.sum_append]
          have hl := split_length_le_two R z
          match hsp : split R z with
          | [] => simp
          | [A] => simp [prune, nodeVal]; split_ifs <;> simp [nodeVal]
          | [A₁, A₂] => simp [prune, nodeVal]; split_ifs <;> simp [nodeVal] <;> ring
          | A₁ :: A₂ :: A₃ :: rest => rw [hsp] at hl; simp at hl
        rw [setIntegral_congr_fun (measurableSet_hit_cell hRsq) heq_on, integral_const_mul]
        dsimp only [nodeVal]; rw [hv_eq]
        have hcond_eq : eGrowPr ν K δ m P k' R =
            (ν.real {z | hit R z})⁻¹ * ∫ z in {z | hit R z},
              ((split R z).map (prune m (vPr ν K δ m P k'))).sum ∂ν :=
          cond_apply_eq_inv_mul_setIntegral ν _
        rw [hcond_eq]; field_simp [ne_of_gt hp_pos]

/-- Joint measurability of `((nodeStep a z).map f).sum` for a node `a` whose child values are measurable. -/
lemma measurable_nodeStep_sum (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    {a : Node} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a)
    (f : Node → ℝ)
    (hf_j1 : ∀ remGen gen (P R0 : Cell) (nA : ℕ) s,
      region P ⊆ region square → region R0 ⊆ region square →
      Measurable (fun A : CellAt nA =>
        if region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩ then
          match remGen with
          | 0 => f (.done s)
          | r + 1 =>
            if 2 ≤ vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩ then
              f (.grow r (gen + 1) ⟨nA, A⟩ m ⟨nA, A⟩ (s * (vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩)⁻¹))
            else 0
        else 0))
    (hf_carve : ∀ remGen gen (P R0 : Cell) j (nA : ℕ) s,
      region P ⊆ region square → region R0 ⊆ region square →
      Measurable (fun A : CellAt nA =>
        (if region ⟨nA, A⟩ ⊆ region square then f (.carve remGen gen P R0 j ⟨nA, A⟩ s) else 0)))
    (hf_grow : ∀ remGen gen (P : Cell) k (nA : ℕ) s,
      region P ⊆ region square →
      Measurable (fun A : CellAt nA =>
        (if region ⟨nA, A⟩ ⊆ region square then f (.grow remGen gen P k ⟨nA, A⟩ s) else 0))) :
    Measurable (fun z : Draw => ((nodeStep ν K δ m a z).map f).sum) := by
  cases a with
  | done s => simp [nodeStep]
  | carve remGen gen P R0 j R s =>
    rcases ha with ⟨hs, hj1, _, _, hPsq, hR0sq, hRsq, _, _, _, _, _, _, _⟩
    have hhm := measurableSet_hit_cell hRsq
    have hhit_m : Measurable (fun z : Draw =>
        if hit R z then ((nodeStep ν K δ m (.carve remGen gen P R0 j R s) z).map f).sum else 0) := by
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          let gu : Unit × CellAt (R.1 + 1) → ℝ := fun q =>
            (sqSet3 P.1 R0.1 (R.1 + 1)).indicator
              (fun p => uPr ν K δ m ⟨P.1, p.1⟩ ⟨R0.1, p.2.1⟩ 0 ⟨R.1 + 1, p.2.2⟩) (P.2, R0.2, q.2)
          have hgu : Measurable gu :=
            (measurable_uPr_on ν K hK δ hδ m 0 P.1 R0.1 (R.1 + 1)).comp
              ((measurable_const (a := P.2)).prodMk ((measurable_const (a := R0.2)).prodMk measurable_snd))
          let gf : Unit × CellAt (R.1 + 1) → ℝ := fun q =>
            if region ⟨R.1 + 1, q.2⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨R.1 + 1, q.2⟩ then
              match remGen with
              | 0 => f (.done s)
              | r + 1 =>
                if 2 ≤ vPr ν K δ m ⟨R.1 + 1, q.2⟩ m ⟨R.1 + 1, q.2⟩ then
                  f (.grow r (gen + 1) ⟨R.1 + 1, q.2⟩ m ⟨R.1 + 1, q.2⟩ (s * (vPr ν K δ m ⟨R.1 + 1, q.2⟩ m ⟨R.1 + 1, q.2⟩)⁻¹))
                else 0
            else 0
          have hgf : Measurable gf := by
            have h := (hf_j1 remGen gen P R0 (R.1 + 1) s hPsq hR0sq).comp (measurable_snd : Measurable (Prod.snd : Unit × CellAt (R.1 + 1) → CellAt (R.1 + 1)))
            convert h using 1; funext ⟨_, A⟩; dsimp only [gf]; cases remGen <;> rfl
          let fReal : Unit → Cell → ℝ := fun _ A =>
            if goodChild K δ P R0 A then
              match remGen with
              | 0 => f (.done s)
              | r + 1 =>
                if 2 ≤ vPr ν K δ m A m A then f (.grow r (gen + 1) A m A (s * (vPr ν K δ m A m A)⁻¹)) else 0
            else 0
          have hbc := measurable_bestChild_step (α := Unit) m R.1 (fun _ => R.2) measurable_const
            Set.univ MeasurableSet.univ (fun _ => uPr ν K δ m P R0 0) (fun _ A => uPr_nonneg ν K δ m P R0 0 A)
            gu hgu (fun _ _ _ A hA => Set.indicator_of_mem (show (P.2, R0.2, A) ∈ sqSet3 P.1 R0.1 (R.1 + 1) from ⟨hPsq, hR0sq, hA⟩) _)
            fReal gf hgf (fun _ _ _ A hA => by dsimp only [gf, fReal]; by_cases hg : goodChild K δ P R0 ⟨R.1 + 1, A⟩ <;> simp [hA, hg])
          have hcomp := hbc.comp ((measurable_const (a := ())).prodMk measurable_id)
          convert hcomp using 1
          funext z
          simp only [Function.comp_apply, Set.univ_prod_univ, Set.univ_inter]
          rw [Set.indicator_of_mem (show ((), id z) ∈ {p : Unit × Draw | region ⟨R.fst, R.snd⟩ ⊆ region square} from hRsq)]
          by_cases hz : hit R z
          · simp only [hz, if_true, nodeStep, not_true_eq_false, if_false]
            cases hbc' : bestChild m (uPr ν K δ m P R0 0) R z with
            | none => simp [hz, hbc']
            | some A =>
              by_cases hg : goodChild K δ P R0 A
              · cases remGen with
                | zero => simp [hz, hbc', hg, fReal]
                | succ r =>
                  by_cases hv : 2 ≤ vPr ν K δ m A m A <;> simp [hz, hbc', hg, hv, fReal]
              · simp [hz, hbc', hg, fReal]
          · simp [hz]
        | succ j'' =>
          let gu : Unit × CellAt (R.1 + 1) → ℝ := fun q =>
            (sqSet3 P.1 R0.1 (R.1 + 1)).indicator
              (fun p => uPr ν K δ m ⟨P.1, p.1⟩ ⟨R0.1, p.2.1⟩ (j'' + 1) ⟨R.1 + 1, p.2.2⟩) (P.2, R0.2, q.2)
          have hgu : Measurable gu :=
            (measurable_uPr_on ν K hK δ hδ m (j'' + 1) P.1 R0.1 (R.1 + 1)).comp
              ((measurable_const (a := P.2)).prodMk ((measurable_const (a := R0.2)).prodMk measurable_snd))
          have hgf : Measurable (fun q : Unit × CellAt (R.1 + 1) =>
              if region ⟨R.1 + 1, q.2⟩ ⊆ region square then f (.carve remGen gen P R0 (j'' + 1) ⟨R.1 + 1, q.2⟩ s) else 0) :=
            (hf_carve remGen gen P R0 (j'' + 1) (R.1 + 1) s hPsq hR0sq).comp measurable_snd
          have hbc := measurable_bestChild_step (α := Unit) m R.1 (fun _ => R.2) measurable_const
            Set.univ MeasurableSet.univ (fun _ => uPr ν K δ m P R0 (j'' + 1)) (fun _ A => uPr_nonneg ν K δ m P R0 _ A)
            gu hgu (fun _ _ _ A hA => Set.indicator_of_mem (show (P.2, R0.2, A) ∈ sqSet3 P.1 R0.1 (R.1 + 1) from ⟨hPsq, hR0sq, hA⟩) _)
            (fun _ A => f (.carve remGen gen P R0 (j'' + 1) A s))
            (fun q => if region ⟨R.1 + 1, q.2⟩ ⊆ region square then f (.carve remGen gen P R0 (j'' + 1) ⟨R.1 + 1, q.2⟩ s) else 0) hgf
            (fun _ _ _ A hA => if_pos hA)
          have hcomp := hbc.comp ((measurable_const (a := ())).prodMk measurable_id)
          convert hcomp using 1
          funext z
          simp only [Function.comp_apply, Set.univ_prod_univ, Set.univ_inter]
          rw [Set.indicator_of_mem (show ((), id z) ∈ {p : Unit × Draw | region ⟨R.fst, R.snd⟩ ⊆ region square} from hRsq)]
          by_cases hz : hit R z
          · simp only [hz, if_true, nodeStep, not_true_eq_false, if_false]
            cases hbc' : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z <;> simp [hz, hbc']
          · simp [hz]
    have heq : (fun z : Draw => ((nodeStep ν K δ m (.carve remGen gen P R0 j R s) z).map f).sum) =
        fun z => if hit R z then (if hit R z then ((nodeStep ν K δ m (.carve remGen gen P R0 j R s) z).map f).sum else 0)
          else f (.carve remGen gen P R0 j R s) := by
      funext z; by_cases hz : hit R z
      · simp [hz]
      · simp [hz, nodeStep]
    rw [heq]; exact measurable_ite_prop hhm hhit_m measurable_const
  | grow remGen gen P k R s =>
    rcases ha with ⟨hs, _, _, hPsq, hRsq, _, _, _, _, _, _⟩
    have hhm := measurableSet_hit_cell hRsq
    have hhit_m : Measurable (fun z : Draw =>
        if hit R z then ((nodeStep ν K δ m (.grow remGen gen P k R s) z).map f).sum else 0) := by
      have hcarve_b : Measurable (fun z : Draw =>
          if hit R z then match bestChild m (uPr ν K δ m P R 3) R z with
            | none => 0
            | some A => f (.carve remGen gen P R 3 A s)
          else 0) := by
        let gu : Unit × CellAt (R.1 + 1) → ℝ := fun q =>
          (sqSet3 P.1 R.1 (R.1 + 1)).indicator
            (fun p => uPr ν K δ m ⟨P.1, p.1⟩ ⟨R.1, p.2.1⟩ 3 ⟨R.1 + 1, p.2.2⟩) (P.2, R.2, q.2)
        have hgu : Measurable gu :=
          (measurable_uPr_on ν K hK δ hδ m 3 P.1 R.1 (R.1 + 1)).comp
            ((measurable_const (a := P.2)).prodMk ((measurable_const (a := R.2)).prodMk measurable_snd))
        have hgf : Measurable (fun q : Unit × CellAt (R.1 + 1) =>
            if region ⟨R.1 + 1, q.2⟩ ⊆ region square then f (.carve remGen gen P R 3 ⟨R.1 + 1, q.2⟩ s) else 0) :=
          (hf_carve remGen gen P R 3 (R.1 + 1) s hPsq hRsq).comp measurable_snd
        have hbc := measurable_bestChild_step (α := Unit) m R.1 (fun _ => R.2) measurable_const
          Set.univ MeasurableSet.univ (fun _ => uPr ν K δ m P R 3) (fun _ A => uPr_nonneg ν K δ m P R 3 A)
          gu hgu (fun _ _ _ A hA => Set.indicator_of_mem (show (P.2, R.2, A) ∈ sqSet3 P.1 R.1 (R.1 + 1) from ⟨hPsq, hRsq, hA⟩) _)
          (fun _ A => f (.carve remGen gen P R 3 A s))
          (fun q => if region ⟨R.1 + 1, q.2⟩ ⊆ region square then f (.carve remGen gen P R 3 ⟨R.1 + 1, q.2⟩ s) else 0) hgf
          (fun _ _ _ A hA => if_pos hA)
        have hcomp := hbc.comp ((measurable_const (a := ())).prodMk measurable_id)
        convert hcomp using 1
        funext z
        simp only [Function.comp_apply, Set.univ_prod_univ, Set.univ_inter]
        rw [Set.indicator_of_mem (show ((), id z) ∈ {p : Unit × Draw | region ⟨R.fst, R.snd⟩ ⊆ region square} from hRsq)]
        by_cases hz : hit R z
        · simp only [hz, if_true]
          cases hbc' : bestChild m (uPr ν K δ m P R 3) R z <;> simp [hz, hbc']
        · simp [hz]
      cases k with
      | zero =>
        have heq : (fun z : Draw => if hit R z then ((nodeStep ν K δ m (.grow remGen gen P 0 R s) z).map f).sum else 0) =
            fun z => if hit R z then match bestChild m (uPr ν K δ m P R 3) R z with
              | none => 0 | some A => f (.carve remGen gen P R 3 A s) else 0 := by
          funext z; by_cases hz : hit R z
          · simp only [hz, if_true, nodeStep, not_true_eq_false, if_false]
            cases hbc : bestChild m (uPr ν K δ m P R 3) R z <;> simp [hbc, nodeVal]
          · simp [hz]
        rw [heq]; exact hcarve_b
      | succ k' =>
        by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
        · have heq : (fun z : Draw => if hit R z then ((nodeStep ν K δ m (.grow remGen gen P (k' + 1) R s) z).map f).sum else 0) =
              fun z => if hit R z then match bestChild m (uPr ν K δ m P R 3) R z with
                | none => 0 | some A => f (.carve remGen gen P R 3 A s) else 0 := by
            funext z; by_cases hz : hit R z
            · simp only [hz, if_true, nodeStep, not_true_eq_false, if_false, hcg, if_true]
              cases hbc : bestChild m (uPr ν K δ m P R 3) R z <;> simp [hbc, nodeVal]
            · simp [hz]
          rw [heq]; exact hcarve_b
        · let gC : Unit × CellAt (R.1 + 1) → ℝ := fun q =>
            if eps m ≤ (sqSet2 P.1 (R.1 + 1)).indicator
                (fun p => vPr ν K δ m ⟨P.1, p.1⟩ k' ⟨R.1 + 1, p.2⟩) (P.2, q.2)
            then (if region ⟨R.1 + 1, q.2⟩ ⊆ region square then f (.grow remGen gen P k' ⟨R.1 + 1, q.2⟩ s) else 0)
            else 0
          have hgC : Measurable gC := by
            have hv : Measurable (fun q : Unit × CellAt (R.1 + 1) =>
                (sqSet2 P.1 (R.1 + 1)).indicator
                  (fun p => vPr ν K δ m ⟨P.1, p.1⟩ k' ⟨R.1 + 1, p.2⟩) (P.2, q.2)) :=
              (measurable_vPr_on ν K hK δ hδ m k' P.1 (R.1 + 1)).comp
                ((measurable_const (a := P.2)).prodMk measurable_snd)
            have hf' : Measurable (fun q : Unit × CellAt (R.1 + 1) =>
                if region ⟨R.1 + 1, q.2⟩ ⊆ region square then f (.grow remGen gen P k' ⟨R.1 + 1, q.2⟩ s) else 0) :=
              (hf_grow remGen gen P k' (R.1 + 1) s hPsq).comp measurable_snd
            exact measurable_ite_prop (measurableSet_le (measurable_const (a := eps m)) hv) hf' (measurable_const (a := (0 : ℝ)))
          have hsp := measurable_eval_split_pair (α := Unit) R.1 (fun _ => R.2) measurable_const
            Set.univ MeasurableSet.univ
            (fun _ z => if hit R z then ((nodeStep ν K δ m (.grow remGen gen P (k' + 1) R s) z).map f).sum else 0)
            gC hgC gC hgC (· + ·) (measurable_fst.add measurable_snd)
            (fun _ _ _ z hh ha1 ha2 => by
              have h1s : region ⟨R.1 + 1, Fin.cons (wall z 1) R.2⟩ ⊆ region square := (region_add_subset R (wall z 1)).trans hRsq
              have h2s : region ⟨R.1 + 1, Fin.cons (wall z (-1)) R.2⟩ ⊆ region square := (region_add_subset R (wall z (-1))).trans hRsq
              simp only [hh, if_true, nodeStep, not_true_eq_false, if_false, hcg, split_eq_two hh ha1 ha2, add,
                List.length_cons, List.length_nil, Nat.lt_add_one, Nat.zero_lt_succ, ↓reduceDIte,
                List.getElem_cons_zero, List.getElem_cons_succ, List.map_append, List.sum_append, gC,
                Set.indicator_of_mem (show (P.2, Fin.cons (wall z 1) R.2) ∈ sqSet2 P.1 (R.1 + 1) from ⟨hPsq, h1s⟩),
                Set.indicator_of_mem (show (P.2, Fin.cons (wall z (-1)) R.2) ∈ sqSet2 P.1 (R.1 + 1) from ⟨hPsq, h2s⟩),
                h1s, h2s]
              congr 1 <;> split_ifs <;> simp)
            (fun _ _ _ z hh ha1 ha2 => by
              have h1s : region ⟨R.1 + 1, Fin.cons (wall z 1) R.2⟩ ⊆ region square := (region_add_subset R (wall z 1)).trans hRsq
              simp only [hh, if_true, nodeStep, not_true_eq_false, if_false, hcg, split_eq_left hh ha1 ha2, add,
                List.length_cons, List.length_nil, Nat.zero_lt_succ, lt_self_iff_false, ↓reduceDIte,
                List.getElem_cons_zero, List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero, gC,
                Set.indicator_of_mem (show (P.2, Fin.cons (wall z 1) R.2) ∈ sqSet2 P.1 (R.1 + 1) from ⟨hPsq, h1s⟩), h1s]
              split_ifs <;> simp)
            (fun _ _ _ z hh ha1 ha2 => by
              have h2s : region ⟨R.1 + 1, Fin.cons (wall z (-1)) R.2⟩ ⊆ region square := (region_add_subset R (wall z (-1))).trans hRsq
              simp only [hh, if_true, nodeStep, not_true_eq_false, if_false, hcg, split_eq_right hh ha1 ha2, add,
                List.length_cons, List.length_nil, Nat.zero_lt_succ, lt_self_iff_false, ↓reduceDIte,
                List.getElem_cons_zero, List.map_append, List.sum_append, List.map_nil, List.sum_nil, add_zero, gC,
                Set.indicator_of_mem (show (P.2, Fin.cons (wall z (-1)) R.2) ∈ sqSet2 P.1 (R.1 + 1) from ⟨hPsq, h2s⟩), h2s]
              split_ifs <;> simp)
            (fun _ _ _ z hh ha1 ha2 => by simp [hh, nodeStep, hcg, split_eq_nil hh ha1 ha2])
            (fun _ _ _ z hh => if_neg hh)
          have hcomp := hsp.comp ((measurable_const (a := ())).prodMk measurable_id)
          convert hcomp using 1
          funext z
          simp only [Function.comp_apply, Set.univ_prod_univ, Set.univ_inter]
          rw [Set.indicator_of_mem (show ((), id z) ∈ {p : Unit × Draw | region ⟨R.fst, R.snd⟩ ⊆ region square} from hRsq)]
          by_cases hz : hit R z <;> simp [hz]
    have heq : (fun z : Draw => ((nodeStep ν K δ m (.grow remGen gen P k R s) z).map f).sum) =
        fun z => if hit R z then (if hit R z then ((nodeStep ν K δ m (.grow remGen gen P k R s) z).map f).sum else 0)
          else f (.grow remGen gen P k R s) := by
      funext z; by_cases hz : hit R z
      · simp [hz]
      · simp [hz, nodeStep]
    rw [heq]; exact measurable_ite_prop hhm hhit_m measurable_const

/-- Exact 1-step `2 × 2` drift + cross-term supermartingale inequality! -/
lemma one_step_supermartingale (ν : Measure Draw) [IsProbabilityMeasure ν]
    (hoverlap : ∀ P Q : Cell, region P ⊆ region square → region Q ⊆ region square →
      0 < Metric.diam (region Q) → Metric.diam (region P) ≤ Metric.diam (region Q) →
      ∀ x ∈ region P, ∀ y ∈ region Q,
      dist x y * ν.real {z | hit P z ∧ hit Q z} ≤
        320000 * Metric.diam (region P) * ν.real {z | hit Q z})
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    {P0 R_lca : Cell} {z_lca : Draw} {s_lca : ℝ} (hs_lca : s_lca = 1 ∨ s_lca = -1)
    {a b : Node}
    (ha : NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_lca))) (region (add R_lca (wall z_lca (-s_lca)))) a)
    (hb : NodeOK ν K δ m P0 (region (add R_lca (wall z_lca (-s_lca)))) (region (add R_lca (wall z_lca s_lca))) b)
    (hint_a : Integrable (fun z => ((nodeStep ν K δ m a z).map (nodeU ν K δ m)).sum) ν)
    (hint_b : Integrable (fun z => ((nodeStep ν K δ m b z).map (nodeU ν K δ m)).sum) ν)
    (hint_ab : Integrable (fun z => ((nodeStep ν K δ m a z).map (nodeU ν K δ m)).sum *
        ((nodeStep ν K δ m b z).map (nodeU ν K δ m)).sum) ν)
    (hint_va : Integrable (fun z => ((nodeStep ν K δ m a z).map (fun c => match c with
      | .done s => s | .carve _ _ P R0 j A s => s * uPr ν K δ m P R0 j A | .grow _ _ P k A s => s * vPr ν K δ m P k A)).sum) ν)
    (hint_vb : Integrable (fun z => ((nodeStep ν K δ m b z).map (fun c => match c with
      | .done s => s | .carve _ _ P R0 j A s => s * uPr ν K δ m P R0 j A | .grow _ _ P k A s => s * vPr ν K δ m P k A)).sum) ν) :
    ∫ z, ((nodeStep ν K δ m a z).map (nodeU ν K δ m)).sum *
        ((nodeStep ν K δ m b z).map (nodeU ν K δ m)).sum ∂ν ≤
      nodeU ν K δ m a * nodeU ν K δ m b := by
  let S : Node → Draw → ℝ := fun x z => ((nodeStep ν K δ m x z).map (nodeU ν K δ m)).sum
  let dU : Node → Draw → ℝ := fun x z => S x z - nodeU ν K δ m x
  have hS_nn : ∀ x z, 0 ≤ nodeScale x → 0 ≤ S x z := fun x z hx =>
    List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
      exact nodeU_nonneg ν K hδ m (nodeScale_nonneg_step hx hc)
  -- Helper: expand E[S_a * S_b] - u_a * u_b = E[dU_a]*u_b + u_a*E[dU_b] + E[dU_a*dU_b]
  have h_expand : ∫ z, S a z * S b z ∂ν - nodeU ν K δ m a * nodeU ν K δ m b =
      (∫ z, dU a z ∂ν) * nodeU ν K δ m b +
      nodeU ν K δ m a * (∫ z, dU b z ∂ν) +
      ∫ z, dU a z * dU b z ∂ν := by
    have hda : Integrable (dU a) ν := hint_a.sub (integrable_const _)
    have hdb : Integrable (dU b) ν := hint_b.sub (integrable_const _)
    have hdab : Integrable (fun z => dU a z * dU b z) ν := by
      have : (fun z => dU a z * dU b z) = fun z =>
          S a z * S b z - nodeU ν K δ m b * S a z - nodeU ν K δ m a * S b z +
          nodeU ν K δ m a * nodeU ν K δ m b := funext fun z => by dsimp only [dU]; ring
      rw [this]; exact ((hint_ab.sub (hint_a.const_mul _)).sub (hint_b.const_mul _)).add (integrable_const _)
    have hrew : (fun z => S a z * S b z - nodeU ν K δ m a * nodeU ν K δ m b) =
        fun z => dU a z * nodeU ν K δ m b + nodeU ν K δ m a * dU b z + dU a z * dU b z :=
      funext fun z => by dsimp only [dU]; ring
    calc ∫ z, S a z * S b z ∂ν - nodeU ν K δ m a * nodeU ν K δ m b
        = ∫ z, (S a z * S b z - nodeU ν K δ m a * nodeU ν K δ m b) ∂ν := by
          rw [integral_sub hint_ab (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = ∫ z, (dU a z * nodeU ν K δ m b + nodeU ν K δ m a * dU b z + dU a z * dU b z) ∂ν := by rw [hrew]
      _ = (∫ z, dU a z ∂ν) * nodeU ν K δ m b + nodeU ν K δ m a * (∫ z, dU b z ∂ν) + ∫ z, dU a z * dU b z ∂ν := by
          have h1 : Integrable (fun z => dU a z * nodeU ν K δ m b) ν := hda.mul_const _
          have h2 : Integrable (fun z => nodeU ν K δ m a * dU b z) ν := hdb.const_mul _
          have h12 : Integrable (fun z => dU a z * nodeU ν K δ m b + nodeU ν K δ m a * dU b z) ν := h1.add h2
          rw [integral_add h12 hdab, integral_add h1 h2, integral_mul_const, integral_const_mul]
  -- Helper: drift and pointwise bounds for an active node
  have h_props : ∀ {H₁ H₂ : Set Point} {x : Node} {R : Cell},
      NodeOK ν K δ m P0 H₁ H₂ x → nodeCell x = some R →
      Integrable (S x) ν →
      Integrable (fun z => ((nodeStep ν K δ m x z).map (nodeVal ν K δ m)).sum) ν →
      let r_x := if qPot δ m ≤ nodeGen x then 1 - Kbig δ m * (1 / 2 : ℝ) ^ nodeGen x else (alpha m)⁻¹
      (∀ z, ¬ hit R z → dU x z = 0) ∧
      (∀ z, -nodeU ν K δ m x ≤ dU x z) ∧
      (∀ z, hit R z → ¬ qPot δ m ≤ nodeGen x → dU x z ≤ 0) ∧
      (∀ z, hit R z → qPot δ m ≤ nodeGen x → |dU x z| ≤ (2 * Lam m / eps m) * nodeU ν K δ m x) ∧
      (∫ z, dU x z ∂ν ≤ (r_x - 1) * nodeU ν K δ m x * ν.real {z | hit R z}) := by
    intro H₁ H₂ x R hx hcx hix hivx
    have hRsq : region R ⊆ region square := by
      cases x with | done _ => simp [nodeCell] at hcx | carve _ _ _ _ _ _ _ => simp only [nodeCell, Option.some.injEq] at hcx; subst hcx; exact hx.2.2.2.2.2.2.1 | grow _ _ _ _ _ _ => simp only [nodeCell, Option.some.injEq] at hcx; subst hcx; exact hx.2.2.2.2.1
    have hs_nn : 0 ≤ nodeScale x := by
      cases x with | done _ => exact hx | carve _ _ _ _ _ _ _ => exact hx.1 | grow _ _ _ _ _ _ => exact hx.1
    let val_of : Node → ℝ := fun y => match y with
        | .done s => s
        | .carve _ _ P R0 j A s => s * uPr ν K δ m P R0 j A
        | .grow _ _ P k A s => s * vPr ν K δ m P k A
    have hv_ge : nodeScale x * eps m ≤ val_of x := by
      cases x with
      | done _ => simp [nodeCell] at hcx
      | carve _ _ _ _ _ _ s => exact mul_le_mul_of_nonneg_left hx.2.2.2.1 hx.1
      | grow _ _ _ _ _ s => exact mul_le_mul_of_nonneg_left hx.2.2.1 hx.1
    let psi_x := match x with
      | .done _ => 1
      | .carve _ gen _ _ j _ _ => psi δ m gen (j + 1)
      | .grow _ gen _ k _ _ => psi δ m gen (k + 5)
    let r_x := if qPot δ m ≤ nodeGen x then 1 - Kbig δ m * (1 / 2 : ℝ) ^ nodeGen x else (alpha m)⁻¹
    have hu_eq : nodeU ν K δ m x = val_of x * psi_x := by
      cases x <;> simp only [nodeU, val_of, psi_x, mul_one]
    have hS_le : ∀ z, hit R z → S x z ≤ 2 * (nodeScale x * Lam m) * (r_x * psi_x) := fun z hz => by
      have hlen := nodeStep_length_le_two ν K δ m x z
      have hmem : ∀ c ∈ nodeStep ν K δ m x z, nodeU ν K δ m c ≤ (nodeScale x * Lam m) * (r_x * psi_x) := fun c hc => by
        have hvc : nodeVal ν K δ m c ≤ nodeScale x * Lam m := nodeStep_child_val_le ν K δ m hx hc hcx hz
        have hpc : nodePsi δ m c ≤ r_x * psi_x := nodeStep_child_psi_le ν K hδ m hx hc hcx hz
        have heq_c : nodeU ν K δ m c = nodeVal ν K δ m c * nodePsi δ m c := by
          cases c <;> simp [nodeU, nodeVal, nodePsi]
        rw [heq_c]
        have hv_nn : 0 ≤ nodeVal ν K δ m c := by
          cases c with
          | done s => exact nodeScale_nonneg_step hs_nn hc
          | carve _ _ P R0 j A s => exact mul_nonneg (nodeScale_nonneg_step hs_nn hc) (uPr_nonneg ν K δ m P R0 j A)
          | grow _ _ P k A s => exact mul_nonneg (nodeScale_nonneg_step hs_nn hc) (vPr_nonneg ν K δ m P k A)
        have hp_nn : 0 ≤ nodePsi δ m c := by
          cases c with
          | done _ => exact zero_le_one
          | carve _ _ _ _ _ _ _ => exact (psi_pos hδ _ _ _).le
          | grow _ _ _ _ _ _ => exact (psi_pos hδ _ _ _).le
        exact mul_le_mul hvc hpc hp_nn (mul_nonneg hs_nn (Lam_pos m).le)
      have hsum_bd : ∀ l : List Node, (∀ c ∈ l, nodeU ν K δ m c ≤ (nodeScale x * Lam m) * (r_x * psi_x)) →
          (l.map (nodeU ν K δ m)).sum ≤ (l.length : ℝ) * ((nodeScale x * Lam m) * (r_x * psi_x)) := fun l hl => by
        induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hl c (by simp), ihl (fun c' hc' => hl c' (by simp [hc']))]
      have hrx_nn : 0 ≤ r_x := by
        dsimp only [r_x]; split_ifs with hq
        · have : Kbig δ m * (1 / 2 : ℝ) ^ nodeGen x ≤ 1 / 2 := by
            have := cPot_mul_pow_qPot_le_one hδ m
            have hp : (1 / 2 : ℝ) ^ nodeGen x ≤ (1 / 2 : ℝ) ^ qPot δ m :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hq
            have hK : Kbig δ m * (1 / 2 : ℝ) ^ nodeGen x ≤ Kbig δ m * (1 / 2 : ℝ) ^ qPot δ m :=
              mul_le_mul_of_nonneg_left hp (Kbig_pos hδ m).le
            unfold cPot at this; linarith
          linarith
        · exact inv_nonneg.mpr (alpha_pos m).le
      have hpx_nn : 0 ≤ psi_x := by cases x <;> simp [psi_x]; all_goals exact (psi_pos hδ _ _ _).le
      calc S x z ≤ ((nodeStep ν K δ m x z).length : ℝ) * ((nodeScale x * Lam m) * (r_x * psi_x)) := hsum_bd _ hmem
        _ ≤ 2 * ((nodeScale x * Lam m) * (r_x * psi_x)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hlen)
            (mul_nonneg (mul_nonneg hs_nn (Lam_pos m).le) (mul_nonneg hrx_nn hpx_nn))
        _ = 2 * (nodeScale x * Lam m) * (r_x * psi_x) := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; dsimp only [dU, S]; rw [nodeStep_of_not_hit hcx hz]; simp
    · intro z; dsimp only [dU]; linarith [hS_nn x z hs_nn]
    · intro z hz hnq
      have h1 := hS_le z hz
      simp only [r_x, hnq, if_false] at h1
      have hpx_nn : 0 ≤ psi_x := by cases x <;> simp [psi_x]; all_goals exact (psi_pos hδ _ _ _).le
      have hcoef : 2 * Lam m * (alpha m)⁻¹ = eps m / 2 := by
        unfold alpha; have := Lam_pos m; have := eps_pos m; field_simp; ring
      have : 2 * (nodeScale x * Lam m) * ((alpha m)⁻¹ * psi_x) = (nodeScale x * (eps m / 2)) * psi_x := by
        calc _ = nodeScale x * (2 * Lam m * (alpha m)⁻¹) * psi_x := by ring
          _ = _ := by rw [hcoef]
      rw [this] at h1
      have hle_u : nodeScale x * (eps m / 2) * psi_x ≤ nodeU ν K δ m x := by
        rw [hu_eq]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (show eps m / 2 ≤ eps m by linarith [eps_pos m]) hs_nn).trans hv_ge) hpx_nn
      dsimp only [dU]; linarith
    · intro z hz hq
      have h1 := hS_le z hz
      simp only [r_x, hq, if_true] at h1
      have hpx_nn : 0 ≤ psi_x := by cases x <;> simp [psi_x]; all_goals exact (psi_pos hδ _ _ _).le
      have hrx_le : 1 - Kbig δ m * (1 / 2 : ℝ) ^ nodeGen x ≤ 1 := by
        linarith [mul_nonneg (Kbig_pos hδ m).le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ nodeGen x)]
      have h2 : S x z ≤ (2 * Lam m / eps m) * nodeU ν K δ m x := by
        calc S x z ≤ 2 * (nodeScale x * Lam m) * (1 * psi_x) := h1.trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrx_le hpx_nn)
                (mul_nonneg (by norm_num) (mul_nonneg hs_nn (Lam_pos m).le)))
          _ = (2 * Lam m / eps m) * ((nodeScale x * eps m) * psi_x) := by
              have := eps_pos m; field_simp
          _ ≤ (2 * Lam m / eps m) * nodeU ν K δ m x := by
              have : (nodeScale x * eps m) * psi_x ≤ nodeU ν K δ m x := by
                rw [hu_eq]; exact mul_le_mul_of_nonneg_right hv_ge hpx_nn
              exact mul_le_mul_of_nonneg_left this (div_nonneg (by linarith [Lam_pos m]) (eps_pos m).le)
      have hfac1 : (1 : ℝ) ≤ 2 * Lam m / eps m := by
        rw [le_div_iff₀ (eps_pos m)]; have h1 := one_le_Lam m; have h2 := eps_le_one m; linarith
      have hu_nn : 0 ≤ nodeU ν K δ m x := nodeU_nonneg ν K hδ m hs_nn
      have hf1u : nodeU ν K δ m x ≤ (2 * Lam m / eps m) * nodeU ν K δ m x :=
        le_mul_of_one_le_left hu_nn hfac1
      rw [abs_le]; dsimp only [dU]
      exact ⟨by linarith [hS_nn x z hs_nn, hf1u], by linarith [h2, hu_nn]⟩
    · -- Drift bound: ∫ dU_x ≤ (r_x - 1) * u_x * p_x
      have hval_sum := nodeStep_val_sum_eq ν K hK δ hδ m hgrow hx hcx
      have hpt : ∀ z, hit R z → S x z ≤ (r_x * psi_x) * ((nodeStep ν K δ m x z).map (nodeVal ν K δ m)).sum := fun z hz => by
        dsimp only [S]
        have hlist : ∀ l : List Node, (∀ c ∈ l, c ∈ nodeStep ν K δ m x z) →
            (l.map (nodeU ν K δ m)).sum ≤ (r_x * psi_x) * (l.map (fun c => match c with
              | .done s => s
              | .carve _ _ P R0 j A s => s * uPr ν K δ m P R0 j A
              | .grow _ _ P k A s => s * vPr ν K δ m P k A)).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons c l ihl =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            refine add_le_add ?_ (ihl fun c' hc' => hl c' (by simp [hc']))
            have hc := hl c (by simp)
            have hpc : nodePsi δ m c ≤ r_x * psi_x := nodeStep_child_psi_le ν K hδ m hx hc hcx hz
            have heq_c : nodeU ν K δ m c = nodeVal ν K δ m c * nodePsi δ m c := by
              cases c <;> simp [nodeU, nodeVal, nodePsi]
            have hv_nn : 0 ≤ nodeVal ν K δ m c := by
              cases c with
              | done s => exact nodeScale_nonneg_step hs_nn hc
              | carve _ _ P R0 j A s => exact mul_nonneg (nodeScale_nonneg_step hs_nn hc) (uPr_nonneg ν K δ m P R0 j A)
              | grow _ _ P k A s => exact mul_nonneg (nodeScale_nonneg_step hs_nn hc) (vPr_nonneg ν K δ m P k A)
            rw [heq_c, mul_comm]; exact mul_le_mul_of_nonneg_right hpc hv_nn
        exact hlist _ fun _ hc => hc
      have hhm := measurableSet_hit_cell hRsq
      have h_int_dU : ∫ z, dU x z ∂ν = ∫ z in {z | hit R z}, dU x z ∂ν := by
        have hda : Integrable (dU x) ν := hix.sub (integrable_const _)
        have hcomp0 : Set.EqOn (dU x) (fun _ => 0) {z | hit R z}ᶜ := fun z hz => by dsimp only [dU, S]; rw [nodeStep_of_not_hit hcx hz]; simp
        rw [← integral_add_compl hhm hda, setIntegral_congr_fun hhm.compl hcomp0, integral_zero, add_zero]
      rw [h_int_dU]
      have h_step_int : ∫ z in {z | hit R z}, S x z ∂ν ≤ (r_x * psi_x) *
          (ν.real {z | hit R z} * val_of x) := by
        rw [show ν.real {z | hit R z} * val_of x = ∫ z in {z | hit R z}, ((nodeStep ν K δ m x z).map (nodeVal ν K δ m)).sum ∂ν from
          by rw [hval_sum]; cases x <;> rfl]
        rw [← integral_const_mul]
        exact setIntegral_mono_on hix.integrableOn (hivx.integrableOn.const_mul _) hhm hpt
      have h_sub : ∫ z in {z | hit R z}, dU x z ∂ν =
          ∫ z in {z | hit R z}, S x z ∂ν - ν.real {z | hit R z} * nodeU ν K δ m x := by
        dsimp only [dU]
        rw [integral_sub hix.integrableOn (integrableOn_const (measure_ne_top ν _)), setIntegral_const, smul_eq_mul]
      rw [h_sub, hu_eq]; linarith
  -- Case split on whether a and b are done or active
  cases hca : nodeCell a with
  | none =>
    have ha_eq : ∀ z, dU a z = 0 := fun z => by
      cases a with | done s => simp [dU, S, nodeStep, nodeU] | carve _ _ _ _ _ _ _ => simp [nodeCell] at hca | grow _ _ _ _ _ _ => simp [nodeCell] at hca
    have : ∫ z, S a z * S b z ∂ν - nodeU ν K δ m a * nodeU ν K δ m b ≤ 0 := by
      rw [h_expand]; simp [ha_eq]
      cases hcb : nodeCell b with
      | none =>
        have hb_eq : ∀ z, dU b z = 0 := fun z => by
          cases b with | done s => simp [dU, S, nodeStep, nodeU] | carve _ _ _ _ _ _ _ => simp [nodeCell] at hcb | grow _ _ _ _ _ _ => simp [nodeCell] at hcb
        simp [hb_eq]
      | some Rb =>
        have hb_p := h_props hb hcb hint_b hint_vb
        have hrb : (if qPot δ m ≤ nodeGen b then 1 - Kbig δ m * (1 / 2 : ℝ) ^ nodeGen b else (alpha m)⁻¹) - 1 ≤ 0 := by
          split_ifs
          · linarith [mul_nonneg (Kbig_pos hδ m).le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ nodeGen b)]
          · linarith [inv_le_one_of_one_le₀ (by linarith [alpha_ge_four m] : (1 : ℝ) ≤ alpha m)]
        have hua : 0 ≤ nodeU ν K δ m a := nodeU_nonneg ν K hδ m (by cases a with | done _ => exact ha | carve _ _ _ _ _ _ _ => exact ha.1 | grow _ _ _ _ _ _ => exact ha.1)
        have hub : 0 ≤ nodeU ν K δ m b := nodeU_nonneg ν K hδ m (by cases b with | done _ => exact hb | carve _ _ _ _ _ _ _ => exact hb.1 | grow _ _ _ _ _ _ => exact hb.1)
        exact mul_nonpos_of_nonneg_of_nonpos hua (hb_p.2.2.2.2.trans
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hrb hub) measureReal_nonneg))
    linarith
  | some Ra =>
    cases hcb : nodeCell b with
    | none =>
      have hb_eq : ∀ z, dU b z = 0 := fun z => by
        cases b with | done s => simp [dU, S, nodeStep, nodeU] | carve _ _ _ _ _ _ _ => simp [nodeCell] at hcb | grow _ _ _ _ _ _ => simp [nodeCell] at hcb
      have : ∫ z, S a z * S b z ∂ν - nodeU ν K δ m a * nodeU ν K δ m b ≤ 0 := by
        rw [h_expand]; simp [hb_eq]
        have ha_p := h_props ha hca hint_a hint_va
        have hra : (if qPot δ m ≤ nodeGen a then 1 - Kbig δ m * (1 / 2 : ℝ) ^ nodeGen a else (alpha m)⁻¹) - 1 ≤ 0 := by
          split_ifs
          · linarith [mul_nonneg (Kbig_pos hδ m).le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ nodeGen a)]
          · linarith [inv_le_one_of_one_le₀ (by linarith [alpha_ge_four m] : (1 : ℝ) ≤ alpha m)]
        have hua : 0 ≤ nodeU ν K δ m a := nodeU_nonneg ν K hδ m (by cases a with | done _ => exact ha | carve _ _ _ _ _ _ _ => exact ha.1 | grow _ _ _ _ _ _ => exact ha.1)
        have hub : 0 ≤ nodeU ν K δ m b := nodeU_nonneg ν K hδ m (by cases b with | done _ => exact hb | carve _ _ _ _ _ _ _ => exact hb.1 | grow _ _ _ _ _ _ => exact hb.1)
        exact mul_nonpos_of_nonpos_of_nonneg (ha_p.2.2.2.2.trans
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hra hua) measureReal_nonneg)) hub
      linarith
    | some Rb =>
      have hRa_sq : region Ra ⊆ region square := by cases a with | done _ => simp [nodeCell] at hca | carve _ _ _ _ _ _ _ => simp only [nodeCell, Option.some.injEq] at hca; subst hca; exact ha.2.2.2.2.2.2.1 | grow _ _ _ _ _ _ => simp only [nodeCell, Option.some.injEq] at hca; subst hca; exact ha.2.2.2.2.1
      have hRb_sq : region Rb ⊆ region square := by cases b with | done _ => simp [nodeCell] at hcb | carve _ _ _ _ _ _ _ => simp only [nodeCell, Option.some.injEq] at hcb; subst hcb; exact hb.2.2.2.2.2.2.1 | grow _ _ _ _ _ _ => simp only [nodeCell, Option.some.injEq] at hcb; subst hcb; exact hb.2.2.2.2.1
      have hua : 0 ≤ nodeU ν K δ m a := nodeU_nonneg ν K hδ m (by cases a with | done _ => exact ha | carve _ _ _ _ _ _ _ => exact ha.1 | grow _ _ _ _ _ _ => exact ha.1)
      have hub : 0 ≤ nodeU ν K δ m b := nodeU_nonneg ν K hδ m (by cases b with | done _ => exact hb | carve _ _ _ _ _ _ _ => exact hb.1 | grow _ _ _ _ _ _ => exact hb.1)
      obtain ⟨ha_zero, ha_lo, ha_nq, ha_q, ha_drift⟩ := h_props ha hca hint_a hint_va
      obtain ⟨hb_zero, hb_lo, hb_nq, hb_q, hb_drift⟩ := h_props hb hcb hint_b hint_vb
      have hhm_ab : MeasurableSet {z : Draw | hit Ra z ∧ hit Rb z} :=
        (measurableSet_hit_cell hRa_sq).inter (measurableSet_hit_cell hRb_sq)
      have hp_a_nn : 0 ≤ ν.real {z | hit Ra z} := measureReal_nonneg
      have hp_b_nn : 0 ≤ ν.real {z | hit Rb z} := measureReal_nonneg
      have hp_ab_le_a : ν.real {z | hit Ra z ∧ hit Rb z} ≤ ν.real {z | hit Ra z} :=
        measureReal_mono fun _ h => h.1
      have hp_ab_le_b : ν.real {z | hit Ra z ∧ hit Rb z} ≤ ν.real {z | hit Rb z} :=
        measureReal_mono fun _ h => h.2
      have h_cross_le : ∀ {M : ℝ}, 0 ≤ M → (∀ z, hit Ra z → hit Rb z → dU a z * dU b z ≤ M) →
          ∫ z, dU a z * dU b z ∂ν ≤ M * ν.real {z | hit Ra z ∧ hit Rb z} := fun {M} hM hpt => by
        have hdab : Integrable (fun z => dU a z * dU b z) ν := by
          have : (fun z => dU a z * dU b z) = fun z =>
              S a z * S b z - nodeU ν K δ m b * S a z - nodeU ν K δ m a * S b z +
              nodeU ν K δ m a * nodeU ν K δ m b := funext fun z => by dsimp only [dU]; ring
          rw [this]; exact ((hint_ab.sub (hint_a.const_mul _)).sub (hint_b.const_mul _)).add (integrable_const _)
        rw [← integral_add_compl hhm_ab hdab,
            setIntegral_congr_fun hhm_ab.compl (g := fun _ => 0) (fun z hz => by
              by_cases h1 : hit Ra z
              · have h2 : ¬ hit Rb z := fun h2 => hz ⟨h1, h2⟩
                show dU a z * dU b z = 0; rw [hb_zero z h2, mul_zero]
              · show dU a z * dU b z = 0; rw [ha_zero z h1, zero_mul]),
            integral_zero, add_zero]
        calc ∫ z in {z | hit Ra z ∧ hit Rb z}, dU a z * dU b z ∂ν
            ≤ ∫ _ in {z | hit Ra z ∧ hit Rb z}, M ∂ν :=
              setIntegral_mono_on hdab.integrableOn (integrableOn_const (measure_ne_top ν _)) hhm_ab (fun z hz => hpt z hz.1 hz.2)
          _ = M * ν.real {z | hit Ra z ∧ hit Rb z} := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      -- Overlap helper for when at least one of gen a, gen b ≥ qPot ≥ 1
      have h_overlap : (qPot δ m ≤ nodeGen a ∨ qPot δ m ≤ nodeGen b) →
          ν.real {z | hit Ra z ∧ hit Rb z} ≤
            (320000 / δ) * (min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b)) *
            (ν.real {z | hit Ra z} + ν.real {z | hit Rb z}) := by
        intro hq_or
        have hpos_a : 0 < Metric.diam (region Ra) := by
          cases a with
          | done _ => simp [nodeCell] at hca
          | carve _ _ P R0 j R _ =>
            simp only [nodeCell, Option.some.injEq] at hca; subst R
            cases j with
            | zero => exact absurd ha.2.1 (by omega)
            | succ j' => exact diam_pos_of_hit_pos ν hRa_sq (hit_pos_of_uPr_ge_eps ν K δ m P R0 Ra j' ha.2.2.2.1)
          | grow _ _ P k R _ =>
            simp only [nodeCell, Option.some.injEq] at hca; subst R
            exact diam_pos_of_hit_pos ν hRa_sq (hit_pos_of_vPr_ge_eps ν K δ m P Ra k ha.2.2.1)
        have hpos_b : 0 < Metric.diam (region Rb) := by
          cases b with
          | done _ => simp [nodeCell] at hcb
          | carve _ _ P R0 j R _ =>
            simp only [nodeCell, Option.some.injEq] at hcb; subst R
            cases j with
            | zero => exact absurd hb.2.1 (by omega)
            | succ j' => exact diam_pos_of_hit_pos ν hRb_sq (hit_pos_of_uPr_ge_eps ν K δ m P R0 Rb j' hb.2.2.2.1)
          | grow _ _ P k R _ =>
            simp only [nodeCell, Option.some.injEq] at hcb; subst R
            exact diam_pos_of_hit_pos ν hRb_sq (hit_pos_of_vPr_ge_eps ν K δ m P Rb k hb.2.2.1)
        have hne_a : (region Ra).Nonempty := by
          cases a with
          | done _ => simp [nodeCell] at hca
          | carve _ _ P R0 j R _ =>
            simp only [nodeCell, Option.some.injEq] at hca; subst R
            cases j with
            | zero => exact absurd ha.2.1 (by omega)
            | succ j' => exact nonempty_of_hit_pos ν (hit_pos_of_uPr_ge_eps ν K δ m P R0 Ra j' ha.2.2.2.1)
          | grow _ _ P k R _ =>
            simp only [nodeCell, Option.some.injEq] at hca; subst R
            exact nonempty_of_hit_pos ν (hit_pos_of_vPr_ge_eps ν K δ m P Ra k ha.2.2.1)
        have hne_b : (region Rb).Nonempty := by
          cases b with
          | done _ => simp [nodeCell] at hcb
          | carve _ _ P R0 j R _ =>
            simp only [nodeCell, Option.some.injEq] at hcb; subst R
            cases j with
            | zero => exact absurd hb.2.1 (by omega)
            | succ j' => exact nonempty_of_hit_pos ν (hit_pos_of_uPr_ge_eps ν K δ m P R0 Rb j' hb.2.2.2.1)
          | grow _ _ P k R _ =>
            simp only [nodeCell, Option.some.injEq] at hcb; subst R
            exact nonempty_of_hit_pos ν (hit_pos_of_vPr_ge_eps ν K δ m P Rb k hb.2.2.1)
        have hdiam_a : Metric.diam (region Ra) ≤ (1 / 2 : ℝ) ^ nodeGen a * Metric.diam (region P0) := by
          cases a with
          | done _ => simp [nodeCell] at hca
          | carve _ gen P R0 _ R _ =>
            simp only [nodeCell, Option.some.injEq] at hca; subst R
            have hAP : region Ra ⊆ region P := ha.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.2.2.1
            exact (diam_mono_subset_square ha.2.2.2.2.1 hAP).trans ha.2.2.2.2.2.2.2.2.2.2.1
          | grow _ gen P _ R _ =>
            simp only [nodeCell, Option.some.injEq] at hca; subst R
            exact (diam_mono_subset_square ha.2.2.2.1 ha.2.2.2.2.2.1).trans ha.2.2.2.2.2.2.2.1
        have hdiam_b : Metric.diam (region Rb) ≤ (1 / 2 : ℝ) ^ nodeGen b * Metric.diam (region P0) := by
          cases b with
          | done _ => simp [nodeCell] at hcb
          | carve _ gen P R0 _ R _ =>
            simp only [nodeCell, Option.some.injEq] at hcb; subst R
            have hBP : region Rb ⊆ region P := hb.2.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2.2.1
            exact (diam_mono_subset_square hb.2.2.2.2.1 hBP).trans hb.2.2.2.2.2.2.2.2.2.2.1
          | grow _ gen P _ R _ =>
            simp only [nodeCell, Option.some.injEq] at hcb; subst R
            exact (diam_mono_subset_square hb.2.2.2.1 hb.2.2.2.2.2.1).trans hb.2.2.2.2.2.2.2.1
        have hdP0 : 0 < Metric.diam (region P0) := by cases a with | done _ => simp [nodeCell] at hca | carve _ _ _ _ _ _ _ => exact ha.2.2.2.2.2.2.2.2.2.2.2.2.1 | grow _ _ _ _ _ _ => exact ha.2.2.2.2.2.2.2.2.2.1
        have hdist : ∀ x ∈ region Ra, ∀ y ∈ region Rb, δ * Metric.diam (region P0) ≤ dist x y := by
          rcases hq_or with hqa | hqb
          · have h1a : 1 ≤ nodeGen a := (one_le_qPot δ m).trans hqa
            have hRbH : region Rb ⊆ region (add R_lca (wall z_lca (-s_lca))) := by
              cases b with
              | done _ => simp [nodeCell] at hcb
              | carve _ _ _ _ _ R _ => simp only [nodeCell, Option.some.injEq] at hcb; subst R; exact hb.2.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2.2.2.1
              | grow _ _ _ _ R _ => simp only [nodeCell, Option.some.injEq] at hcb; subst R; exact hb.2.2.2.2.2.2.1
            intro x hx y hy
            cases a with
            | done _ => simp [nodeCell] at hca
            | carve _ _ P _ _ R _ =>
              simp only [nodeCell, Option.some.injEq] at hca; subst R
              have hAP : region Ra ⊆ region P := ha.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.2.2.1
              exact ha.2.2.2.2.2.2.2.2.2.2.2.1 h1a x (hAP hx) y (hRbH hy)
            | grow _ _ P _ R _ =>
              simp only [nodeCell, Option.some.injEq] at hca; subst R
              exact ha.2.2.2.2.2.2.2.2.1 h1a x (ha.2.2.2.2.2.1 hx) y (hRbH hy)
          · have h1b : 1 ≤ nodeGen b := (one_le_qPot δ m).trans hqb
            have hRaH : region Ra ⊆ region (add R_lca (wall z_lca s_lca)) := by
              cases a with
              | done _ => simp [nodeCell] at hca
              | carve _ _ _ _ _ R _ => simp only [nodeCell, Option.some.injEq] at hca; subst R; exact ha.2.2.2.2.2.2.2.1.trans ha.2.2.2.2.2.2.2.2.2.1
              | grow _ _ _ _ R _ => simp only [nodeCell, Option.some.injEq] at hca; subst R; exact ha.2.2.2.2.2.2.1
            intro x hx y hy
            rw [dist_comm]
            cases b with
            | done _ => simp [nodeCell] at hcb
            | carve _ _ P _ _ R _ =>
              simp only [nodeCell, Option.some.injEq] at hcb; subst R
              have hBP : region Rb ⊆ region P := hb.2.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2.2.1
              exact hb.2.2.2.2.2.2.2.2.2.2.2.1 h1b y (hBP hy) x (hRaH hx)
            | grow _ _ P _ R _ =>
              simp only [nodeCell, Option.some.injEq] at hcb; subst R
              exact hb.2.2.2.2.2.2.2.2.1 h1b y (hb.2.2.2.2.2.1 hy) x (hRaH hx)
        obtain ⟨x0, hx0⟩ := hne_a
        obtain ⟨y0, hy0⟩ := hne_b
        have hd_pos : 0 < δ * Metric.diam (region P0) := mul_pos hδ hdP0
        rcases le_total (Metric.diam (region Ra)) (Metric.diam (region Rb)) with hle | hle
        · have hov := hoverlap Ra Rb hRa_sq hRb_sq hpos_b hle x0 hx0 y0 hy0
          have h1 : (δ * Metric.diam (region P0)) * ν.real {z | hit Ra z ∧ hit Rb z} ≤
              320000 * (min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) * Metric.diam (region P0)) * ν.real {z | hit Rb z} := by
            calc (δ * Metric.diam (region P0)) * ν.real {z | hit Ra z ∧ hit Rb z}
                ≤ dist x0 y0 * ν.real {z | hit Ra z ∧ hit Rb z} := mul_le_mul_of_nonneg_right (hdist x0 hx0 y0 hy0) measureReal_nonneg
              _ ≤ 320000 * Metric.diam (region Ra) * ν.real {z | hit Rb z} := hov
              _ ≤ 320000 * min ((1 / 2 : ℝ) ^ nodeGen a * Metric.diam (region P0)) ((1 / 2 : ℝ) ^ nodeGen b * Metric.diam (region P0)) * ν.real {z | hit Rb z} :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_min hdiam_a (hle.trans hdiam_b)) (by norm_num)) hp_b_nn
              _ = _ := by rw [min_mul_of_nonneg _ _ hdP0.le]
          have : ν.real {z | hit Ra z ∧ hit Rb z} ≤
              (320000 / δ) * min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) * ν.real {z | hit Rb z} := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
            nlinarith [h1, hdP0]
          exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (le_min (by positivity) (by positivity))))
        · have hov := hoverlap Rb Ra hRb_sq hRa_sq hpos_a hle y0 hy0 x0 hx0
          have hcomm : {z : Draw | hit Ra z ∧ hit Rb z} = {z : Draw | hit Rb z ∧ hit Ra z} := by ext z; exact and_comm
          rw [hcomm]
          have h1 : (δ * Metric.diam (region P0)) * ν.real {z | hit Rb z ∧ hit Ra z} ≤
              320000 * (min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) * Metric.diam (region P0)) * ν.real {z | hit Ra z} := by
            calc (δ * Metric.diam (region P0)) * ν.real {z | hit Rb z ∧ hit Ra z}
                ≤ dist y0 x0 * ν.real {z | hit Rb z ∧ hit Ra z} := mul_le_mul_of_nonneg_right (by rw [dist_comm]; exact hdist x0 hx0 y0 hy0) measureReal_nonneg
              _ ≤ 320000 * Metric.diam (region Rb) * ν.real {z | hit Ra z} := hov
              _ ≤ 320000 * min ((1 / 2 : ℝ) ^ nodeGen a * Metric.diam (region P0)) ((1 / 2 : ℝ) ^ nodeGen b * Metric.diam (region P0)) * ν.real {z | hit Ra z} :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_min (hle.trans hdiam_a) hdiam_b) (by norm_num)) hp_a_nn
              _ = _ := by rw [min_mul_of_nonneg _ _ hdP0.le]
          have : ν.real {z | hit Rb z ∧ hit Ra z} ≤
              (320000 / δ) * min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) * ν.real {z | hit Ra z} := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
          exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (le_min (by positivity) (by positivity))))
      -- Now finish the 4 cases of (qPot ≤ nodeGen a, qPot ≤ nodeGen b)
      have h_fin : ∫ z, S a z * S b z ∂ν - nodeU ν K δ m a * nodeU ν K δ m b ≤ 0 := by
        rw [h_expand]
        by_cases hqa : qPot δ m ≤ nodeGen a <;> by_cases hqb : qPot δ m ≤ nodeGen b
        · -- Case D: both ≥ qPot
          simp only [hqa, hqb, if_true] at ha_drift hb_drift
          have hcross := h_cross_le (M := (4 * Lam m ^ 2 / eps m ^ 2) * (nodeU ν K δ m a * nodeU ν K δ m b))
            (by have := Lam_pos m; have := eps_pos m; positivity) (fun z h1 h2 => by
              have h1' := abs_le.mp (ha_q z h1 hqa)
              have h2' := abs_le.mp (hb_q z h2 hqb)
              have hab := mul_le_mul (abs_le.mpr h1') (abs_le.mpr h2') (abs_nonneg _)
                (mul_nonneg (div_nonneg (by linarith [Lam_pos m]) (eps_pos m).le) hua)
              have hsq : |dU a z * dU b z| = |dU a z| * |dU b z| := abs_mul _ _
              calc dU a z * dU b z ≤ |dU a z * dU b z| := le_abs_self _
                _ = |dU a z| * |dU b z| := hsq
                _ ≤ (2 * Lam m / eps m * nodeU ν K δ m a) * (2 * Lam m / eps m * nodeU ν K δ m b) :=
                  mul_le_mul (ha_q z h1 hqa) (hb_q z h2 hqb) (abs_nonneg _) (mul_nonneg (div_nonneg (by linarith [Lam_pos m]) (eps_pos m).le) hua)
                _ = (4 * Lam m ^ 2 / eps m ^ 2) * (nodeU ν K δ m a * nodeU ν K δ m b) := by ring)
          have hov := h_overlap (Or.inl hqa)
          have hmin_le : min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) * (ν.real {z | hit Ra z} + ν.real {z | hit Rb z}) ≤
              (1 / 2 : ℝ) ^ nodeGen a * ν.real {z | hit Ra z} + (1 / 2 : ℝ) ^ nodeGen b * ν.real {z | hit Rb z} := by
            nlinarith [min_le_left ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b),
              min_le_right ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b)]
          have hKb : (4 * Lam m ^ 2 / eps m ^ 2) * (320000 / δ) = Kbig δ m := rfl
          have hcross' : ∫ z, dU a z * dU b z ∂ν ≤
              Kbig δ m * ((1 / 2 : ℝ) ^ nodeGen a * ν.real {z | hit Ra z} + (1 / 2 : ℝ) ^ nodeGen b * ν.real {z | hit Rb z}) *
              (nodeU ν K δ m a * nodeU ν K δ m b) := by
            calc _ ≤ (4 * Lam m ^ 2 / eps m ^ 2) * (nodeU ν K δ m a * nodeU ν K δ m b) *
                    ((320000 / δ) * min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) *
                    (ν.real {z | hit Ra z} + ν.real {z | hit Rb z})) := hcross.trans (mul_le_mul_of_nonneg_left hov (by positivity))
              _ = Kbig δ m * (min ((1 / 2 : ℝ) ^ nodeGen a) ((1 / 2 : ℝ) ^ nodeGen b) *
                    (ν.real {z | hit Ra z} + ν.real {z | hit Rb z})) * (nodeU ν K δ m a * nodeU ν K δ m b) := by
                    rw [← hKb]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le (Kbig_pos hδ m).le) (mul_nonneg hua hub)
          nlinarith
        · -- Case C: a ≥ qPot, b < qPot
          simp only [hqa, if_true] at ha_drift; simp only [hqb, if_false] at hb_drift
          have hcross := h_cross_le (M := nodeU ν K δ m a * nodeU ν K δ m b) (mul_nonneg hua hub)
            (fun z h1 h2 => by nlinarith [ha_lo z, hb_lo z, hb_nq z h2 hqb])
          have hov := (h_overlap (Or.inl hqa)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) (add_nonneg hp_a_nn hp_b_nn))
          have hsmall : (320000 / δ) * (1 / 2 : ℝ) ^ nodeGen a ≤ 1 / 2 := by
            have hp : (1 / 2 : ℝ) ^ nodeGen a ≤ (1 / 2 : ℝ) ^ qPot δ m :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hqa
            exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (ratio_pow_qPot_le_half hδ m)
          have hbig : (320000 / δ) ≤ Kbig δ m := overlap_le_Kbig hδ m
          have halp : (alpha m)⁻¹ - 1 ≤ -(1 / 2) := by
            have : (alpha m)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [alpha_ge_four m])
            linarith
          have hcoeff : ((alpha m)⁻¹ - 1) * ν.real {z | hit Rb z} +
              (-Kbig δ m * (1 / 2 : ℝ) ^ nodeGen a) * ν.real {z | hit Ra z} +
              (320000 / δ) * (1 / 2 : ℝ) ^ nodeGen a * (ν.real {z | hit Ra z} + ν.real {z | hit Rb z}) ≤ 0 := by
            have hp_pow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ nodeGen a := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hbig (mul_nonneg hp_pow hp_a_nn),
              mul_le_mul_of_nonneg_right hsmall hp_b_nn,
              mul_le_mul_of_nonneg_right halp hp_b_nn]
          nlinarith [mul_nonneg hua hub, mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hua hub)]
        · -- Case B: a < qPot, b ≥ qPot
          simp only [hqa, if_false] at ha_drift; simp only [hqb, if_true] at hb_drift
          have hcross := h_cross_le (M := nodeU ν K δ m a * nodeU ν K δ m b) (mul_nonneg hua hub)
            (fun z h1 h2 => by nlinarith [ha_lo z, ha_nq z h1 hqa, hb_lo z])
          have hov := (h_overlap (Or.inr hqb)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (add_nonneg hp_a_nn hp_b_nn))
          have hsmall : (320000 / δ) * (1 / 2 : ℝ) ^ nodeGen b ≤ 1 / 2 := by
            have hp : (1 / 2 : ℝ) ^ nodeGen b ≤ (1 / 2 : ℝ) ^ qPot δ m :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) hqb
            exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (ratio_pow_qPot_le_half hδ m)
          have hbig : (320000 / δ) ≤ Kbig δ m := overlap_le_Kbig hδ m
          have halp : (alpha m)⁻¹ - 1 ≤ -(1 / 2) := by
            have : (alpha m)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [alpha_ge_four m])
            linarith
          have hcoeff : ((alpha m)⁻¹ - 1) * ν.real {z | hit Ra z} +
              (-Kbig δ m * (1 / 2 : ℝ) ^ nodeGen b) * ν.real {z | hit Rb z} +
              (320000 / δ) * (1 / 2 : ℝ) ^ nodeGen b * (ν.real {z | hit Ra z} + ν.real {z | hit Rb z}) ≤ 0 := by
            have hp_pow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ nodeGen b := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hbig (mul_nonneg hp_pow hp_b_nn),
              mul_le_mul_of_nonneg_right hsmall hp_a_nn,
              mul_le_mul_of_nonneg_right halp hp_a_nn]
          nlinarith [mul_nonneg hua hub, mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hua hub)]
        · -- Case A: both < qPot (no overlap inequality needed!)
          simp only [hqa, hqb, if_false] at ha_drift hb_drift
          have hcross := h_cross_le (M := nodeU ν K δ m a * nodeU ν K δ m b) (mul_nonneg hua hub)
            (fun z h1 h2 => by
              have h2' : 0 ≤ -dU b z := by linarith [hb_nq z h2 hqb]
              calc dU a z * dU b z = (-dU a z) * (-dU b z) := by ring
                _ ≤ nodeU ν K δ m a * nodeU ν K δ m b :=
                  mul_le_mul (by linarith [ha_lo z]) (by linarith [hb_lo z]) h2' hua)
          have halp : (alpha m)⁻¹ - 1 ≤ -(1 / 2) := by
            have : (alpha m)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [alpha_ge_four m])
            linarith
          have hcoeff : ((alpha m)⁻¹ - 1) * ν.real {z | hit Ra z} + ((alpha m)⁻¹ - 1) * ν.real {z | hit Rb z} +
              ν.real {z | hit Ra z ∧ hit Rb z} ≤ 0 := by
            linarith [mul_le_mul_of_nonneg_right halp hp_a_nn, mul_le_mul_of_nonneg_right halp hp_b_nn]
          calc (∫ z, dU a z ∂ν) * nodeU ν K δ m b + nodeU ν K δ m a * ∫ z, dU b z ∂ν + ∫ z, dU a z * dU b z ∂ν
              ≤ (((alpha m)⁻¹ - 1) * nodeU ν K δ m a * ν.real {z | hit Ra z}) * nodeU ν K δ m b +
                nodeU ν K δ m a * (((alpha m)⁻¹ - 1) * nodeU ν K δ m b * ν.real {z | hit Rb z}) +
                nodeU ν K δ m a * nodeU ν K δ m b * ν.real {z | hit Ra z ∧ hit Rb z} :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha_drift hub) (mul_le_mul_of_nonneg_left hb_drift hua)) hcross
            _ = (nodeU ν K δ m a * nodeU ν K δ m b) * (((alpha m)⁻¹ - 1) * ν.real {z | hit Ra z} +
                ((alpha m)⁻¹ - 1) * ν.real {z | hit Rb z} + ν.real {z | hit Ra z ∧ hit Rb z}) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hua hub) hcoeff
      linarith

end Supermartingale

/-! ### Section 5b: `supermartingale_T`, `nodeRunU` Bounds, and `slot_cross_bound_T` -/

section CrossTerm

lemma measurableSet_goodChild_at (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ)
    {P R0 : Cell} (hPsq : region P ⊆ region square) (hR0sq : region R0 ⊆ region square) (nA : ℕ) :
    MeasurableSet {A : CellAt nA | region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩} := by
  have h1 : MeasurableSet {A : CellAt nA | ⟨nA, A⟩ ∈ K} := (measurable_sigmaMk_cellAt nA) hK
  have h2 := ((measurable_const (a := P.2)).prodMk measurable_id) (measurableSet_two_diam_le P.1 nA)
  have h3 := ((measurable_const (a := P.2)).prodMk ((measurable_const (a := R0.2)).prodMk measurable_id))
    (measurableSet_clearance P.1 R0.1 nA δ hδ)
  have heq : {A : CellAt nA | region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩} =
      ({A | region ⟨nA, A⟩ ⊆ region square} ∩ {A | ⟨nA, A⟩ ∈ K}) ∩
      ({A | region P ⊆ region square ∧ region ⟨nA, A⟩ ⊆ region square ∧
          2 * Metric.diam (region ⟨nA, A⟩) ≤ Metric.diam (region P)} ∩
       {A | region P ⊆ region square ∧ region R0 ⊆ region square ∧ region ⟨nA, A⟩ ⊆ region square ∧
          ∀ x ∈ region ⟨nA, A⟩, ∀ y ∉ region R0, δ * Metric.diam (region P) ≤ dist x y}) := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, goodChild, hPsq, hR0sq, true_and]; tauto
  rw [heq]; exact ((measurableSet_subset_square nA).inter h1).inter (h2.inter h3)

lemma measurable_nodeStep_nodeU (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    {a : Node} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a) :
    Measurable (fun z : Draw => ((nodeStep ν K δ m a z).map (nodeU ν K δ m)).sum) := by
  refine measurable_nodeStep_sum ν K hK δ hδ m ha (nodeU ν K δ m) ?_ ?_ ?_
  · intro remGen gen P R0 nA s hPsq hR0sq
    have hg := measurableSet_goodChild_at K hK δ hδ hPsq hR0sq nA
    cases remGen with
    | zero =>
      have hm := measurable_ite_prop hg (measurable_const (a := s)) (measurable_const (a := (0 : ℝ)))
      convert hm using 1; funext A; by_cases h : region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩ <;> simp [h, nodeU, nodeVal, nodePsi]
    | succ r =>
      have hv : Measurable (fun A : CellAt nA =>
          (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A)) :=
        (measurable_vPr_on ν K hK δ hδ m m nA nA).comp (measurable_id.prodMk measurable_id)
      have hge : MeasurableSet {A : CellAt nA |
          2 ≤ (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A)} :=
        measurableSet_le measurable_const hv
      have hm := measurable_ite_prop (hg.inter hge) (measurable_const (a := s * psi δ m (gen + 1) (m + 5))) (measurable_const (a := (0 : ℝ)))
      have heq : (fun A : CellAt nA =>
          if region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩ then
            if 2 ≤ vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩ then
              nodeU ν K δ m (.grow r (gen + 1) ⟨nA, A⟩ m ⟨nA, A⟩ (s * (vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩)⁻¹))
            else 0
          else 0) =
          fun A => if (region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩) ∧
              2 ≤ (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A) then
            s * psi δ m (gen + 1) (m + 5) else 0 := by
        funext A
        by_cases h1 : region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩
        · have hm2 : (A, A) ∈ sqSet2 nA nA := ⟨h1.1, h1.1⟩
          by_cases h2 : 2 ≤ vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩
          · simp only [h1, h2, and_self, if_true, Set.indicator_of_mem hm2, nodeU]
            have hne : vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩ ≠ 0 := by linarith
            field_simp [hne]
          · simp [h1, h2, Set.indicator_of_mem hm2]
        · simp [h1]
      rw [heq]; convert hm using 1; funext A
      by_cases h : (region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩) ∧
          2 ≤ (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A)
      · rw [if_pos h, if_pos ⟨h.1, h.2⟩]
      · rw [if_neg h, if_neg (fun hx => h ⟨hx.1, hx.2⟩)]
  · intro remGen gen P R0 j nA s hPsq hR0sq
    have hu := (measurable_uPr_on ν K hK δ hδ m j P.1 R0.1 nA).comp
      ((measurable_const (a := P.2)).prodMk ((measurable_const (a := R0.2)).prodMk measurable_id))
    have h := ((measurable_const (a := s)).mul hu).mul (measurable_const (a := psi δ m gen (j + 1)))
    have heq : (fun A : CellAt nA => if region ⟨nA, A⟩ ⊆ region square then nodeU ν K δ m (.carve remGen gen P R0 j ⟨nA, A⟩ s) else 0) =
        fun A => s * (sqSet3 P.1 R0.1 nA).indicator (fun p => uPr ν K δ m ⟨P.1, p.1⟩ ⟨R0.1, p.2.1⟩ j ⟨nA, p.2.2⟩) (P.2, R0.2, A) * psi δ m gen (j + 1) := by
      funext A; by_cases hA : region ⟨nA, A⟩ ⊆ region square
      · simp [hA, nodeU, Set.indicator_of_mem (show (P.2, R0.2, A) ∈ sqSet3 P.1 R0.1 nA from ⟨hPsq, hR0sq, hA⟩)]
      · simp [hA, Set.indicator_of_notMem (show (P.2, R0.2, A) ∉ sqSet3 P.1 R0.1 nA from fun h => hA h.2.2)]
    rw [heq]; exact h
  · intro remGen gen P k nA s hPsq
    have hv := (measurable_vPr_on ν K hK δ hδ m k P.1 nA).comp ((measurable_const (a := P.2)).prodMk measurable_id)
    have h := ((measurable_const (a := s)).mul hv).mul (measurable_const (a := psi δ m gen (k + 5)))
    have heq : (fun A : CellAt nA => if region ⟨nA, A⟩ ⊆ region square then nodeU ν K δ m (.grow remGen gen P k ⟨nA, A⟩ s) else 0) =
        fun A => s * (sqSet2 P.1 nA).indicator (fun p => vPr ν K δ m ⟨P.1, p.1⟩ k ⟨nA, p.2⟩) (P.2, A) * psi δ m gen (k + 5) := by
      funext A; by_cases hA : region ⟨nA, A⟩ ⊆ region square
      · simp [hA, nodeU, Set.indicator_of_mem (show (P.2, A) ∈ sqSet2 P.1 nA from ⟨hPsq, hA⟩)]
      · simp [hA, Set.indicator_of_notMem (show (P.2, A) ∉ sqSet2 P.1 nA from fun h => hA h.2)]
    rw [heq]; exact h

lemma measurable_nodeStep_val (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    {a : Node} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a) :
    Measurable (fun z : Draw => ((nodeStep ν K δ m a z).map (nodeVal ν K δ m)).sum) := by
  refine measurable_nodeStep_sum ν K hK δ hδ m ha _ ?_ ?_ ?_
  · intro remGen gen P R0 nA s hPsq hR0sq
    have hg := measurableSet_goodChild_at K hK δ hδ hPsq hR0sq nA
    cases remGen with
    | zero =>
      have hm := measurable_ite_prop hg (measurable_const (a := s)) (measurable_const (a := (0 : ℝ)))
      convert hm using 1; funext A; by_cases h : region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩ <;> simp [h, nodeU, nodeVal, nodePsi]
    | succ r =>
      have hv : Measurable (fun A : CellAt nA =>
          (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A)) :=
        (measurable_vPr_on ν K hK δ hδ m m nA nA).comp (measurable_id.prodMk measurable_id)
      have hge := measurableSet_le (measurable_const (a := (2 : ℝ))) hv
      have hm := measurable_ite_prop (hg.inter hge) (measurable_const (a := s)) (measurable_const (a := (0 : ℝ)))
      have heq : (fun A : CellAt nA =>
          if region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩ then
            if 2 ≤ vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩ then
              s * (vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩)⁻¹ * vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩ else 0
          else 0) =
          fun A => if (region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩) ∧
              2 ≤ (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A) then s else 0 := by
        funext A
        by_cases h1 : region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩
        · have hm2 : (A, A) ∈ sqSet2 nA nA := ⟨h1.1, h1.1⟩
          by_cases h2 : 2 ≤ vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩
          · simp only [h1, h2, and_self, if_true, Set.indicator_of_mem hm2]
            have hne : vPr ν K δ m ⟨nA, A⟩ m ⟨nA, A⟩ ≠ 0 := by linarith
            field_simp [hne]
          · simp [h1, h2, Set.indicator_of_mem hm2]
        · simp [h1]
      dsimp only [nodeVal]; rw [heq]; convert hm using 1; funext A
      by_cases h : (region ⟨nA, A⟩ ⊆ region square ∧ goodChild K δ P R0 ⟨nA, A⟩) ∧
          2 ≤ (sqSet2 nA nA).indicator (fun p => vPr ν K δ m ⟨nA, p.1⟩ m ⟨nA, p.2⟩) (A, A)
      · rw [if_pos h, if_pos ⟨h.1, h.2⟩]
      · rw [if_neg h, if_neg (fun hx => h ⟨hx.1, hx.2⟩)]
  · intro remGen gen P R0 j nA s hPsq hR0sq
    have hu := (measurable_uPr_on ν K hK δ hδ m j P.1 R0.1 nA).comp
      ((measurable_const (a := P.2)).prodMk ((measurable_const (a := R0.2)).prodMk measurable_id))
    have heq : (fun A : CellAt nA => if region ⟨nA, A⟩ ⊆ region square then nodeVal ν K δ m (.carve remGen gen P R0 j ⟨nA, A⟩ s) else 0) =
        fun A => s * (sqSet3 P.1 R0.1 nA).indicator (fun p => uPr ν K δ m ⟨P.1, p.1⟩ ⟨R0.1, p.2.1⟩ j ⟨nA, p.2.2⟩) (P.2, R0.2, A) := by
      funext A; by_cases hA : region ⟨nA, A⟩ ⊆ region square
      · simp [hA, nodeVal, Set.indicator_of_mem (show (P.2, R0.2, A) ∈ sqSet3 P.1 R0.1 nA from ⟨hPsq, hR0sq, hA⟩)]
      · simp [hA, Set.indicator_of_notMem (show (P.2, R0.2, A) ∉ sqSet3 P.1 R0.1 nA from fun h => hA h.2.2)]
    rw [heq]; exact measurable_const.mul hu
  · intro remGen gen P k nA s hPsq
    have hv := (measurable_vPr_on ν K hK δ hδ m k P.1 nA).comp ((measurable_const (a := P.2)).prodMk measurable_id)
    have heq : (fun A : CellAt nA => if region ⟨nA, A⟩ ⊆ region square then nodeVal ν K δ m (.grow remGen gen P k ⟨nA, A⟩ s) else 0) =
        fun A => s * (sqSet2 P.1 nA).indicator (fun p => vPr ν K δ m ⟨P.1, p.1⟩ k ⟨nA, p.2⟩) (P.2, A) := by
      funext A; by_cases hA : region ⟨nA, A⟩ ⊆ region square
      · simp [hA, nodeVal, Set.indicator_of_mem (show (P.2, A) ∈ sqSet2 P.1 nA from ⟨hPsq, hA⟩)]
      · simp [hA, Set.indicator_of_notMem (show (P.2, A) ∉ sqSet2 P.1 nA from fun h => hA h.2)]
    rw [heq]; exact measurable_const.mul hv

lemma nodeU_le_top (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {a : Node} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a) :
    nodeU ν K δ m a ≤ nodeScale a * (Lam m * psi δ m 0 (m + 5)) := by
  cases a with
  | done s =>
    have hs : 0 ≤ s := ha
    exact le_mul_of_one_le_right hs (one_le_mul_of_one_le_of_one_le (one_le_Lam m) (one_le_psi hδ m 0 (m + 5)))
  | carve _ gen P R0 j R s =>
    rcases ha with ⟨hs, _, hj3, _, _, _, _, _, _, _, _, _, _, _⟩
    dsimp only [nodeU, nodeScale]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((uPr_le_one ν K δ m P R0 j R).trans (one_le_Lam m))
        (psi_le_top hδ m gen (j + 1) (by omega)) (psi_pos hδ m gen _).le (Lam_pos m).le) hs
  | grow _ gen P k R s =>
    rcases ha with ⟨hs, hk, _, _, _, _, _, _, _, _, _⟩
    dsimp only [nodeU, nodeScale]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((vPr_le_pow ν K δ m P k R).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk))
        (psi_le_top hδ m gen (k + 5) (by omega)) (psi_pos hδ m gen _).le (Lam_pos m).le) hs

lemma nodeRunU_nonneg (ν : Measure Draw) (K : Set Cell) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    {a : Node} (hs : 0 ≤ nodeScale a) (T : ℕ) (ω : Stream) :
    0 ≤ nodeRunU ν K δ m a T ω := by
  induction T generalizing a ω with
  | zero => exact nodeU_nonneg ν K hδ m hs
  | succ T ih =>
    unfold nodeRunU
    exact List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
      exact ih (nodeScale_nonneg_step hs hc) (tailStream ω)

lemma nodeScale_le_step {ν : Measure Draw} {K : Set Cell} {δ : ℝ} {m : ℕ}
    {a c : Node} {z : Draw} (hs : 0 ≤ nodeScale a) (hc : c ∈ nodeStep ν K δ m a z) :
    nodeScale c ≤ nodeScale a := by
  cases a with
  | done s => simp [nodeStep] at hc; subst hc; exact le_rfl
  | carve remGen gen P R0 j R s =>
    unfold nodeStep at hc; dsimp only at hc; by_cases hh : ¬ hit R z
    · rw [if_pos hh] at hc; simp at hc; subst hc; exact le_rfl
    · rw [if_neg hh] at hc
      cases j with
      | zero => simp at hc
      | succ j' =>
        cases j' with
        | zero =>
          cases hbc : bestChild m (uPr ν K δ m P R0 0) R z with
          | none => simp [hbc, List.map_nil, List.sum_nil] at hc
          | some A =>
            simp only [hbc] at hc
            by_cases hg : goodChild K δ P R0 A
            · rw [if_pos hg] at hc
              cases remGen with
              | zero => simp at hc; subst hc; exact le_rfl
              | succ r =>
                dsimp only at hc
                by_cases hv : 2 ≤ vPr ν K δ m A m A
                · rw [if_pos hv, List.mem_singleton] at hc; subst hc
                  exact mul_le_of_le_one_right hs (inv_le_one_of_one_le₀ (by linarith))
                · rw [if_neg hv] at hc; simp at hc
            · rw [if_neg hg] at hc; simp at hc
        | succ j'' =>
          cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R z with
          | none => simp [hbc] at hc
          | some A => simp [hbc] at hc; subst hc; exact le_rfl
  | grow remGen gen P k R s =>
    unfold nodeStep at hc; dsimp only at hc; by_cases hh : ¬ hit R z
    · rw [if_pos hh] at hc; simp at hc; subst hc; exact le_rfl
    · rw [if_neg hh] at hc
      cases k with
      | zero =>
        cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
        | none => simp [hbc] at hc
        | some A => simp [hbc] at hc; subst hc; exact le_rfl
      | succ k' =>
        dsimp only at hc
        by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
        · rw [if_pos hcg] at hc
          cases hbc : bestChild m (uPr ν K δ m P R 3) R z with
          | none => simp [hbc] at hc
          | some A => simp [hbc] at hc; subst hc; exact le_rfl
        · rw [if_neg hcg] at hc; simp only [List.mem_append] at hc
          rcases hc with h0 | h1
          · by_cases hl0 : 0 < (split R z).length
            · by_cases hg0 : eps m ≤ vPr ν K δ m P k' (split R z)[0]
              · simp only [hl0, hg0, ↓reduceDIte, if_true, List.mem_singleton] at h0; subst h0; exact le_rfl
              · simp [hl0, hg0] at h0
            · simp [hl0] at h0
          · by_cases hl1 : 1 < (split R z).length
            · by_cases hg1 : eps m ≤ vPr ν K δ m P k' (split R z)[1]
              · simp only [hl1, hg1, ↓reduceDIte, if_true, List.mem_singleton] at h1; subst h1; exact le_rfl
              · simp [hl1, hg1] at h1
            · simp [hl1] at h1

lemma nodeRunU_le (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {P0 : Cell} {R_lca : Cell} {z_lca : Draw} {s_lca : ℝ}
    (hs_lca : s_lca = 1 ∨ s_lca = -1)
    {a : Node} (ha : NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_lca))) (region (add R_lca (wall z_lca (-s_lca)))) a)
    (T : ℕ) (ω : Stream) :
    nodeRunU ν K δ m a T ω ≤ (2 : ℝ) ^ T * (nodeScale a * (Lam m * psi δ m 0 (m + 5))) := by
  induction T generalizing a ω with
  | zero => simpa [nodeRunU] using nodeU_le_top ν K hδ m ha
  | succ T ih =>
    unfold nodeRunU
    have hs : 0 ≤ nodeScale a := by cases a with | done _ => assumption | carve _ _ _ _ _ _ _ => exact (by assumption : _ ∧ _).1 | grow _ _ _ _ _ _ => exact (by assumption : _ ∧ _).1
    have hbd_item : ∀ c ∈ nodeStep ν K δ m a (ω 0),
        nodeRunU ν K δ m c T (tailStream ω) ≤ (2 : ℝ) ^ T * (nodeScale a * (Lam m * psi δ m 0 (m + 5))) :=
      fun c hc => (ih (nodeStep_ok ν K δ hδ m hs_lca ha hc) (tailStream ω)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nodeScale_le_step hs hc)
          (mul_nonneg (Lam_pos m).le (psi_pos hδ m 0 _).le)) (by positivity))
    have hsum : ∀ l : List Node, (∀ c ∈ l, nodeRunU ν K δ m c T (tailStream ω) ≤
          (2 : ℝ) ^ T * (nodeScale a * (Lam m * psi δ m 0 (m + 5)))) →
        (l.map fun c => nodeRunU ν K δ m c T (tailStream ω)).sum ≤
          (l.length : ℝ) * ((2 : ℝ) ^ T * (nodeScale a * (Lam m * psi δ m 0 (m + 5)))) := fun l hl => by
      induction l with
      | nil => simp
      | cons c l ihl =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hl c (by simp), ihl (fun c' hc' => hl c' (by simp [hc']))]
    calc _ ≤ ((nodeStep ν K δ m a (ω 0)).length : ℝ) *
            ((2 : ℝ) ^ T * (nodeScale a * (Lam m * psi δ m 0 (m + 5)))) := hsum _ hbd_item
      _ ≤ 2 * ((2 : ℝ) ^ T * (nodeScale a * (Lam m * psi δ m 0 (m + 5)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast nodeStep_length_le_two ν K δ m a (ω 0))
            (mul_nonneg (by positivity) (mul_nonneg hs (mul_nonneg (Lam_pos m).le (psi_pos hδ m 0 _).le)))
      _ = (2 : ℝ) ^ (T + 1) * (nodeScale a * (Lam m * psi δ m 0 (m + 5))) := by ring

lemma nodeStep_val_le_top (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (δ : ℝ) (m : ℕ) {a c : Node} {z : Draw} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a) (hc : c ∈ nodeStep ν K δ m a z) :
    nodeVal ν K δ m c ≤ nodeScale a * Lam m := by
  have hs : 0 ≤ nodeScale a := by cases a with | done _ => assumption | carve _ _ _ _ _ _ _ => exact (by assumption : _ ∧ _).1 | grow _ _ _ _ _ _ => exact (by assumption : _ ∧ _).1
  cases hca : nodeCell a with
  | none =>
    cases a with
    | done s => simp [nodeStep] at hc; subst c; exact le_mul_of_one_le_right hs (one_le_Lam m)
    | carve _ _ _ _ _ _ _ => simp [nodeCell] at hca
    | grow _ _ _ _ _ _ => simp [nodeCell] at hca
  | some R =>
    by_cases hh : hit R z
    · exact nodeStep_child_val_le ν K δ m ha hc hca hh
    · rw [nodeStep_of_not_hit hca hh, List.mem_singleton] at hc; subst c
      cases a with
      | done _ => simp [nodeCell] at hca
      | carve _ _ P R0 j R' s =>
        exact mul_le_mul_of_nonneg_left ((uPr_le_one ν K δ m P R0 j R').trans (one_le_Lam m)) hs
      | grow _ _ P k R' s =>
        exact mul_le_mul_of_nonneg_left ((vPr_le_pow ν K δ m P k R').trans
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha.2.1)) hs

lemma nodeRunU_scale (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m : ℕ) (c : ℝ) :
    ∀ (a : Node) (T : ℕ) (ω : Stream),
      nodeRunU ν K δ m (match a with
        | .done s => .done (c * s)
        | .carve rg g P R0 j R s => .carve rg g P R0 j R (c * s)
        | .grow rg g P k R s => .grow rg g P k R (c * s)) T ω =
      c * nodeRunU ν K δ m a T ω := by
  intro a T
  induction T generalizing a with
  | zero => intro ω; cases a <;> simp [nodeRunU, nodeU] <;> ring
  | succ T ih =>
    intro ω; unfold nodeRunU
    cases a with
    | done s =>
      simpa only [nodeStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.done s) (tailStream ω)
    | carve rg g P R0 j R s =>
      unfold nodeStep; dsimp only
      by_cases hh : ¬ hit R (ω 0)
      · rw [if_pos hh, if_pos hh]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.carve rg g P R0 j R s) (tailStream ω)
      · rw [if_neg hh, if_neg hh]
        cases j with
        | zero => simp
        | succ j' =>
          cases j' with
          | zero =>
            cases bestChild m (uPr ν K δ m P R0 0) R (ω 0) with
            | none => simp
            | some A =>
              dsimp only
              by_cases hg : goodChild K δ P R0 A
              · rw [if_pos hg, if_pos hg]
                cases rg with
                | zero =>
                  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.done s) (tailStream ω)
                | succ r =>
                  dsimp only
                  by_cases hv : 2 ≤ vPr ν K δ m A m A
                  · rw [if_pos hv, if_pos hv]
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_assoc]
                    exact ih (.grow r (g + 1) A m A (s * (vPr ν K δ m A m A)⁻¹)) (tailStream ω)
                  · rw [if_neg hv, if_neg hv]; simp
              · rw [if_neg hg, if_neg hg]; simp
          | succ j'' =>
            cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R (ω 0) with
            | none => simp [hbc]
            | some A =>
              simpa only [hbc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.carve rg g P R0 (j'' + 1) A s) (tailStream ω)
    | grow rg g P k R s =>
      unfold nodeStep; dsimp only
      by_cases hh : ¬ hit R (ω 0)
      · rw [if_pos hh, if_pos hh]
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.grow rg g P k R s) (tailStream ω)
      · rw [if_neg hh, if_neg hh]
        cases k with
        | zero =>
          cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
          | none => simp
          | some A =>
            simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.carve rg g P R 3 A s) (tailStream ω)
        | succ k' =>
          dsimp only
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · rw [if_pos hcg, if_pos hcg]
            cases bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => simp
            | some A =>
              simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.carve rg g P R 3 A s) (tailStream ω)
          · rw [if_neg hcg, if_neg hcg]
            simp only [List.map_append, List.sum_append, mul_add]
            congr 1
            · split_ifs
              · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.grow rg g P k' _ s) (tailStream ω)
              all_goals simp
            · split_ifs
              · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ih (.grow rg g P k' _ s) (tailStream ω)
              all_goals simp

/-- Joint measurability of `nodeRunU` on valid cells inside `square` (with `scale = 1`). -/
lemma measurable_nodeRunU_on (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ∀ remGen gen T,
      (∀ j nP n0 nR,
        Measurable (((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
            nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ j ⟨nR, p.1.2.2⟩ 1) T p.2))) ∧
      (∀ k nP nR,
        Measurable (((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : (CellAt nP × CellAt nR) × Stream =>
            nodeRunU ν K δ m (.grow remGen gen ⟨nP, p.1.1⟩ k ⟨nR, p.1.2⟩ 1) T p.2))) := by
  have hdone1 : ∀ t w, nodeRunU ν K δ m (.done 1) t w = 1 := fun t w => by
    induction t generalizing w with
    | zero => rfl
    | succ t iht => simp [nodeRunU, nodeStep, iht]
  have hbody : ∀ (remGen gen : ℕ),
      (∀ T nA, match remGen with
        | 0 => True
        | r + 1 => Measurable (((sqSet2 nA nA) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : (CellAt nA × CellAt nA) × Stream =>
              nodeRunU ν K δ m (.grow r (gen + 1) ⟨nA, p.1.1⟩ m ⟨nA, p.1.2⟩ 1) T p.2))) →
      ∀ T,
        (∀ j nP n0 nR,
          Measurable (((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
              nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ j ⟨nR, p.1.2.2⟩ 1) T p.2))) ∧
        (∀ k nP nR,
          Measurable (((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : (CellAt nP × CellAt nR) × Stream =>
              nodeRunU ν K δ m (.grow remGen gen ⟨nP, p.1.1⟩ k ⟨nR, p.1.2⟩ 1) T p.2))) := by
    intro remGen gen hnext T
    induction T with
    | zero =>
      refine ⟨fun j nP n0 nR => ?_, fun k nP nR => ?_⟩
      · have hm := (((measurable_uPr_on ν K hK δ hδ m j nP n0 nR).comp
            (measurable_fst : Measurable (Prod.fst : (CellAt nP × CellAt n0 × CellAt nR) × Stream → _))).mul
          (measurable_const (a := psi δ m gen (j + 1)))).indicator
          ((measurableSet_sqSet3 nP n0 nR).prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set Stream)))
        convert hm using 1
        funext ⟨a, ω⟩; by_cases h : a ∈ sqSet3 nP n0 nR <;> simp [h, nodeRunU, nodeU]
      · have hm := (((measurable_vPr_on ν K hK δ hδ m k nP nR).comp
            (measurable_fst : Measurable (Prod.fst : (CellAt nP × CellAt nR) × Stream → _))).mul
          (measurable_const (a := psi δ m gen (k + 5)))).indicator
          ((measurableSet_sqSet2 nP nR).prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set Stream)))
        convert hm using 1
        funext ⟨a, ω⟩; by_cases h : a ∈ sqSet2 nP nR <;> simp [h, nodeRunU, nodeU]
    | succ T ihT =>
      have hstep : ∀ (j nP n0 nR : ℕ),
          Measurable (((sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : (CellAt nP × CellAt n0 × CellAt nR) × Stream =>
              nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ j ⟨nR, p.1.2.2⟩ 1) (T + 1) p.2)) := by
        intro j nP n0 nR
        let α := (CellAt nP × CellAt n0 × CellAt nR) × Stream
        let extraSet : Set α := {q : α | region ⟨nP, q.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.2.1⟩ ⊆ region square}
        have hα_extra : MeasurableSet extraSet :=
          ((measurable_fst.comp measurable_fst) (measurableSet_subset_square nP)).inter
          (((measurable_fst.comp measurable_snd).comp measurable_fst) (measurableSet_subset_square n0))
        let hitSet : Set α := {p : α | region ⟨nR, p.1.2.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2.2⟩ (p.2 0)}
        have hhit_set : MeasurableSet hitSet :=
          (measurableSet_hit_joint nR).preimage
            (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd))
        have hdec : Measurable (fun p : α => ((p.1, tailStream p.2), p.2 0)) :=
          (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd)).prodMk ((measurable_pi_apply 0).comp measurable_snd)
        have hnohit := (ihT.1 j nP n0 nR).comp (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd))
        cases j with
        | zero =>
          have hm := (hnohit.indicator hhit_set.compl).indicator ((measurableSet_sqSet3 nP n0 nR).prod MeasurableSet.univ)
          convert hm using 1
          funext ⟨a, ω⟩; by_cases hsq : a ∈ sqSet3 nP n0 nR
          · have hmS : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmS]
            by_cases hh : hit ⟨nR, a.2.2⟩ (ω 0)
            · have hmH : (a, ω) ∈ hitSet := ⟨hsq.2.2, hh⟩
              rw [Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hmH)]; simp [nodeRunU, nodeStep, hh]
            · have hmH : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hmH)]
              simp [Function.comp_apply, Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩), nodeRunU, nodeStep, hh]
          · simp [Set.indicator_of_notMem (show (a, ω) ∉ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) from fun h => hsq h.1)]
        | succ j' =>
          have hgu_m : Measurable (fun q : α × CellAt (nR + 1) =>
              (sqSet3 nP n0 (nR + 1)).indicator
                (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ j' ⟨nR + 1, p.2.2⟩) (q.1.1.1, q.1.1.2.1, q.2)) :=
            (measurable_uPr_on ν K hK δ hδ m j' nP n0 (nR + 1)).comp
              (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
                ((((measurable_fst.comp measurable_snd).comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
          let fReal : α → Cell → ℝ := match j' with
            | 0 => fun q A => if goodChild K δ ⟨nP, q.1.1⟩ ⟨n0, q.1.2.1⟩ A then
                match remGen with
                | 0 => 1
                | r + 1 => if 2 ≤ vPr ν K δ m A m A then
                    nodeRunU ν K δ m (.grow r (gen + 1) A m A (1 * (vPr ν K δ m A m A)⁻¹)) T q.2 else 0
                else 0
            | j'' + 1 => fun q A => nodeRunU ν K δ m (.carve remGen gen ⟨nP, q.1.1⟩ ⟨n0, q.1.2.1⟩ (j'' + 1) A 1) T q.2
          let gf_fn : α × CellAt (nR + 1) → ℝ := match j' with
            | 0 => fun q =>
              if (region ⟨nR + 1, q.2⟩ ⊆ region square ∧ goodChild K δ ⟨nP, q.1.1.1⟩ ⟨n0, q.1.1.2.1⟩ ⟨nR + 1, q.2⟩) ∧
                 (region ⟨nP, q.1.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.1.2.1⟩ ⊆ region square)
              then match remGen with
                | 0 => 1
                | r + 1 =>
                  let v := (sqSet2 (nR + 1) (nR + 1)).indicator (fun p => vPr ν K δ m ⟨nR + 1, p.1⟩ m ⟨nR + 1, p.2⟩) (q.2, q.2)
                  if 2 ≤ v then v⁻¹ * ((sqSet2 (nR + 1) (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
                    (fun p => nodeRunU ν K δ m (.grow r (gen + 1) ⟨nR + 1, p.1.1⟩ m ⟨nR + 1, p.1.2⟩ 1) T p.2)
                    ((q.2, q.2), q.1.2) else 0
              else 0
            | j'' + 1 => fun q => ((sqSet3 nP n0 (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
                (fun p => nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨n0, p.1.2.1⟩ (j'' + 1) ⟨nR + 1, p.1.2.2⟩ 1) T p.2)
                ((q.1.1.1, q.1.1.2.1, q.2), q.1.2)
          have hgf_m : Measurable gf_fn := by
            cases j' with
            | zero =>
              have h1 : MeasurableSet {q : α × CellAt (nR + 1) | ⟨nR + 1, q.2⟩ ∈ K} :=
                ((measurable_sigmaMk_cellAt (nR + 1)).comp measurable_snd) hK
              have hmP : Measurable (fun q : α × CellAt (nR + 1) => q.1.1.1) :=
                (measurable_fst.comp measurable_fst).comp measurable_fst
              have hm0 : Measurable (fun q : α × CellAt (nR + 1) => q.1.1.2.1) :=
                ((measurable_fst.comp measurable_snd).comp measurable_fst).comp measurable_fst
              have h2 := (measurableSet_two_diam_le nP (nR + 1)).preimage (hmP.prodMk measurable_snd)
              have h3 := (measurableSet_clearance nP n0 (nR + 1) δ hδ).preimage (hmP.prodMk (hm0.prodMk measurable_snd))
              have hgc : MeasurableSet {q : α × CellAt (nR + 1) |
                  (region ⟨nR + 1, q.2⟩ ⊆ region square ∧ goodChild K δ ⟨nP, q.1.1.1⟩ ⟨n0, q.1.1.2.1⟩ ⟨nR + 1, q.2⟩) ∧
                  (region ⟨nP, q.1.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.1.2.1⟩ ⊆ region square)} := by
                have heq_s : {q : α × CellAt (nR + 1) |
                    (region ⟨nR + 1, q.2⟩ ⊆ region square ∧ goodChild K δ ⟨nP, q.1.1.1⟩ ⟨n0, q.1.1.2.1⟩ ⟨nR + 1, q.2⟩) ∧
                    (region ⟨nP, q.1.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.1.2.1⟩ ⊆ region square)} =
                  {q | ⟨nR + 1, q.2⟩ ∈ K} ∩
                  ({q | region ⟨nP, q.1.1.1⟩ ⊆ region square ∧ region ⟨nR + 1, q.2⟩ ⊆ region square ∧
                    2 * Metric.diam (region ⟨nR + 1, q.2⟩) ≤ Metric.diam (region ⟨nP, q.1.1.1⟩)} ∩
                   {q | region ⟨nP, q.1.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.1.2.1⟩ ⊆ region square ∧
                    region ⟨nR + 1, q.2⟩ ⊆ region square ∧
                    ∀ x ∈ region ⟨nR + 1, q.2⟩, ∀ y ∉ region ⟨n0, q.1.1.2.1⟩,
                      δ * Metric.diam (region ⟨nP, q.1.1.1⟩) ≤ dist x y}) := by
                  ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, goodChild]; tauto
                rw [heq_s]; exact h1.inter (h2.inter h3)
              cases remGen with
              | zero =>
                convert measurable_ite_prop hgc (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ))) using 1
                funext q; dsimp only [gf_fn]
                by_cases h : (region ⟨nR + 1, q.2⟩ ⊆ region square ∧ goodChild K δ ⟨nP, q.1.1.1⟩ ⟨n0, q.1.1.2.1⟩ ⟨nR + 1, q.2⟩) ∧ (region ⟨nP, q.1.1.1⟩ ⊆ region square ∧ region ⟨n0, q.1.1.2.1⟩ ⊆ region square)
                · rw [if_pos h, if_pos h]
                · rw [if_neg h, if_neg h]
              | succ r =>
                have hv : Measurable (fun q : α × CellAt (nR + 1) =>
                    (sqSet2 (nR + 1) (nR + 1)).indicator (fun p => vPr ν K δ m ⟨nR + 1, p.1⟩ m ⟨nR + 1, p.2⟩) (q.2, q.2)) :=
                  (measurable_vPr_on ν K hK δ hδ m m (nR + 1) (nR + 1)).comp (measurable_snd.prodMk measurable_snd)
                have hgr := (hnext T (nR + 1)).comp (((measurable_snd : Measurable (Prod.snd : α × CellAt (nR + 1) → _)).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
                have hinner := measurable_ite_prop (measurableSet_le (measurable_const (a := (2 : ℝ))) hv) (hv.inv.mul hgr) (measurable_const (a := (0 : ℝ)))
                convert measurable_ite_prop hgc hinner (measurable_const (a := (0 : ℝ))) using 1
                funext q; dsimp only [gf_fn, hinner, Function.comp_apply, Pi.mul_apply, Pi.inv_apply]
                split_ifs <;> rfl
            | succ j'' =>
              have hmP : Measurable (fun q : α × CellAt (nR + 1) => q.1.1.1) :=
                (measurable_fst.comp measurable_fst).comp measurable_fst
              have hm0 : Measurable (fun q : α × CellAt (nR + 1) => q.1.1.2.1) :=
                ((measurable_fst.comp measurable_snd).comp measurable_fst).comp measurable_fst
              have hp : Measurable (fun q : α × CellAt (nR + 1) => ((q.1.1.1, q.1.1.2.1, q.2), q.1.2)) :=
                (hmP.prodMk (hm0.prodMk measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
              exact (ihT.1 (j'' + 1) nP n0 (nR + 1)).comp hp
          have hbc := (measurable_bestChild_step (α := α) m nR (fun q => q.1.2.2) ((measurable_snd.comp measurable_snd).comp measurable_fst)
            extraSet hα_extra (fun q => uPr ν K δ m ⟨nP, q.1.1⟩ ⟨n0, q.1.2.1⟩ j') (fun _ A => uPr_nonneg ν K δ m _ _ j' A)
            (fun q => (sqSet3 nP n0 (nR + 1)).indicator
              (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨n0, p.2.1⟩ j' ⟨nR + 1, p.2.2⟩) (q.1.1.1, q.1.1.2.1, q.2)) hgu_m
            (fun q he _ A hA => Set.indicator_of_mem (show (q.1.1, q.1.2.1, A) ∈ sqSet3 nP n0 (nR + 1) from ⟨he.1, he.2, hA⟩) _)
            fReal gf_fn hgf_m
            (fun q he _ A hA => by
              cases j' with
              | zero =>
                dsimp only [gf_fn, fReal]
                by_cases hg : goodChild K δ ⟨nP, q.1.1⟩ ⟨n0, q.1.2.1⟩ ⟨nR + 1, A⟩
                · simp only [hg, he.1, he.2, hA, and_self, if_true]
                  cases remGen with
                  | zero => rfl
                  | succ r =>
                    have hm2 : (A, A) ∈ sqSet2 (nR + 1) (nR + 1) := ⟨hA, hA⟩
                    simp only [Set.indicator_of_mem hm2]
                    by_cases hv : 2 ≤ vPr ν K δ m ⟨nR + 1, A⟩ m ⟨nR + 1, A⟩
                    · simp only [hv, if_true, one_mul,
                        Set.indicator_of_mem (show ((A, A), q.2) ∈ sqSet2 (nR + 1) (nR + 1) ×ˢ (Set.univ : Set Stream) from ⟨hm2, trivial⟩)]
                      have hscl := nodeRunU_scale ν K δ m (vPr ν K δ m ⟨nR + 1, A⟩ m ⟨nR + 1, A⟩)⁻¹
                        (.grow r (gen + 1) ⟨nR + 1, A⟩ m ⟨nR + 1, A⟩ 1) T q.2
                      dsimp only at hscl; rw [mul_one] at hscl; exact hscl.symm
                    · simp [hv]
                · simp [hg]
              | succ j'' => exact Set.indicator_of_mem (show ((q.1.1, q.1.2.1, A), q.2) ∈ sqSet3 nP n0 (nR + 1) ×ˢ Set.univ from ⟨⟨he.1, he.2, hA⟩, trivial⟩) _)).comp hdec
          have hcomb := ((hbc.indicator hhit_set).add (hnohit.indicator hhit_set.compl)).indicator
            ((measurableSet_sqSet3 nP n0 nR).prod MeasurableSet.univ)
          convert hcomb using 1
          funext ⟨a, ω⟩; by_cases hsq : a ∈ sqSet3 nP n0 nR
          · have hmS : (a, ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmS, Pi.add_apply]
            by_cases hh : hit ⟨nR, a.2.2⟩ (ω 0)
            · have hmH : (a, ω) ∈ hitSet := ⟨hsq.2.2, hh⟩
              have hmD : ((a, tailStream ω), ω 0) ∈ extraSet ×ˢ (Set.univ : Set Draw) ∩
                  {p : α × Draw | region ⟨nR, p.1.1.2.2⟩ ⊆ region square} := ⟨⟨⟨hsq.1, hsq.2.1⟩, trivial⟩, hsq.2.2⟩
              rw [Set.indicator_of_mem hmH, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hmH), add_zero]
              simp only [Function.comp_apply, Set.indicator_of_mem hmD, hh, if_true, nodeRunU, nodeStep, not_true_eq_false, if_false]
              cases j' with
              | zero =>
                cases bestChild m (uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ 0) ⟨nR, a.2.2⟩ (ω 0) with
                | none => simp
                | some A =>
                  dsimp only [fReal]; by_cases hg : goodChild K δ ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ A
                  · simp only [hg, if_true]; cases remGen with
                    | zero => simp [hdone1]
                    | succ r => split_ifs <;> simp
                  · simp [hg]
              | succ j'' =>
                cases hbc : bestChild m (uPr ν K δ m ⟨nP, a.1⟩ ⟨n0, a.2.1⟩ (j'' + 1)) ⟨nR, a.2.2⟩ (ω 0) <;> simp [hbc, fReal]
            · have hmH : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_notMem hmH, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hmH), zero_add]
              simp [Function.comp_apply, Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩), nodeRunU, nodeStep, hh]
          · simp [Set.indicator_of_notMem (show (a, ω) ∉ (sqSet3 nP n0 nR) ×ˢ (Set.univ : Set Stream) from fun h => hsq h.1)]
      refine ⟨hstep, fun k nP nR => ?_⟩
      let α := (CellAt nP × CellAt nR) × Stream
      let extraSet : Set α := {q : α | region ⟨nP, q.1.1⟩ ⊆ region square}
      have hα_extra : MeasurableSet extraSet := (measurable_fst.comp measurable_fst) (measurableSet_subset_square nP)
      let hitSet : Set α := {p : α | region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0)}
      have hhit_set : MeasurableSet hitSet :=
        (measurableSet_hit_joint nR).preimage
          ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd))
      have hdec : Measurable (fun p : α => ((p.1, tailStream p.2), p.2 0)) :=
        (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd)).prodMk ((measurable_pi_apply 0).comp measurable_snd)
      have hnohit := (ihT.2 k nP nR).comp (measurable_fst.prodMk (measurable_tailStream.comp measurable_snd))
      have hcarve_m : Measurable (fun p : α =>
          if region ⟨nP, p.1.1⟩ ⊆ region square ∧ region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0) then
            match bestChild m (uPr ν K δ m ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3) ⟨nR, p.1.2⟩ (p.2 0) with
            | none => 0
            | some A => nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3 A 1) T (tailStream p.2)
          else 0) := by
        have hgu_m : Measurable (fun q : α × CellAt (nR + 1) =>
            (sqSet3 nP nR (nR + 1)).indicator
              (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2.1⟩ 3 ⟨nR + 1, p.2.2⟩) (q.1.1.1, q.1.1.2, q.2)) :=
          (measurable_uPr_on ν K hK δ hδ m 3 nP nR (nR + 1)).comp
            (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
              (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
        have hp : Measurable (fun q : α × CellAt (nR + 1) => ((q.1.1.1, q.1.1.2, q.2), q.1.2)) :=
          ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
            (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst))
        have hbc := (measurable_bestChild_step (α := α) m nR (fun q => q.1.2) (measurable_snd.comp measurable_fst)
          extraSet hα_extra (fun q => uPr ν K δ m ⟨nP, q.1.1⟩ ⟨nR, q.1.2⟩ 3) (fun _ A => uPr_nonneg ν K δ m _ _ 3 A)
          (fun q => (sqSet3 nP nR (nR + 1)).indicator
            (fun p => uPr ν K δ m ⟨nP, p.1⟩ ⟨nR, p.2.1⟩ 3 ⟨nR + 1, p.2.2⟩) (q.1.1.1, q.1.1.2, q.2)) hgu_m
          (fun q he hR A hA => Set.indicator_of_mem (show (q.1.1, q.1.2, A) ∈ sqSet3 nP nR (nR + 1) from ⟨he, hR, hA⟩) _)
          (fun q A => nodeRunU ν K δ m (.carve remGen gen ⟨nP, q.1.1⟩ ⟨nR, q.1.2⟩ 3 A 1) T q.2)
          (fun q => ((sqSet3 nP nR (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p => nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨nR, p.1.2.1⟩ 3 ⟨nR + 1, p.1.2.2⟩ 1) T p.2)
            ((q.1.1.1, q.1.1.2, q.2), q.1.2)) ((ihT.1 3 nP nR (nR + 1)).comp hp)
          (fun q he hR A hA => Set.indicator_of_mem (show ((q.1.1, q.1.2, A), q.2) ∈ sqSet3 nP nR (nR + 1) ×ˢ Set.univ from ⟨⟨he, hR, hA⟩, trivial⟩) _)).comp hdec
        have heq_c : (fun p : α =>
            if region ⟨nP, p.1.1⟩ ⊆ region square ∧ region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0) then
              match bestChild m (uPr ν K δ m ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3) ⟨nR, p.1.2⟩ (p.2 0) with
              | none => 0
              | some A => nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3 A 1) T (tailStream p.2)
            else 0) =
            (((extraSet ×ˢ Set.univ ∩ {p | region ⟨nR, p.1.1.2⟩ ⊆ region square}).indicator fun p =>
              if hit ⟨nR, p.1.1.2⟩ p.2 then
                match bestChild m (uPr ν K δ m ⟨nP, p.1.1.1⟩ ⟨nR, p.1.1.2⟩ 3) ⟨nR, p.1.1.2⟩ p.2 with
                | none => 0
                | some A => nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1.1⟩ ⟨nR, p.1.1.2⟩ 3 A 1) T p.1.2
              else 0) ∘ fun p => ((p.1, tailStream p.2), p.2 0)) := by
          funext ⟨⟨P, R⟩, ω⟩
          by_cases hc : region ⟨nP, P⟩ ⊆ region square ∧ region ⟨nR, R⟩ ⊆ region square ∧ hit ⟨nR, R⟩ (ω 0)
          · have hmD : (((P, R), tailStream ω), ω 0) ∈ extraSet ×ˢ (Set.univ : Set Draw) ∩
                {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square} := ⟨⟨hc.1, trivial⟩, hc.2.1⟩
            rw [if_pos hc]; simp only [Function.comp_apply, Set.indicator_of_mem hmD, hc.2.2, if_true]
          · rw [if_neg hc]
            by_cases hmD : (((P, R), tailStream ω), ω 0) ∈ extraSet ×ˢ (Set.univ : Set Draw) ∩
                {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square}
            · have hnh : ¬ hit ⟨nR, R⟩ (ω 0) := fun hh => hc ⟨hmD.1.1, hmD.2, hh⟩
              simp only [Function.comp_apply, Set.indicator_of_mem hmD, hnh, if_false]
            · exact (Set.indicator_of_notMem hmD _).symm
        rw [heq_c]; exact hbc
      cases k with
      | zero =>
        have hcomb := ((hcarve_m.indicator hhit_set).add (hnohit.indicator hhit_set.compl)).indicator
          ((measurableSet_sqSet2 nP nR).prod MeasurableSet.univ)
        have heq : ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
            (fun p : α => nodeRunU ν K δ m (.grow remGen gen ⟨nP, p.1.1⟩ 0 ⟨nR, p.1.2⟩ 1) (T + 1) p.2) =
            ((sqSet2 nP nR) ×ˢ (Set.univ : Set Stream)).indicator
              (hitSet.indicator (fun p =>
                if region ⟨nP, p.1.1⟩ ⊆ region square ∧ region ⟨nR, p.1.2⟩ ⊆ region square ∧ hit ⟨nR, p.1.2⟩ (p.2 0) then
                  match bestChild m (uPr ν K δ m ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3) ⟨nR, p.1.2⟩ (p.2 0) with
                  | none => 0
                  | some A => nodeRunU ν K δ m (.carve remGen gen ⟨nP, p.1.1⟩ ⟨nR, p.1.2⟩ 3 A 1) T (tailStream p.2)
                else 0) +
              hitSetᶜ.indicator (((sqSet2 nP nR ×ˢ Set.univ).indicator fun p =>
                nodeRunU ν K δ m (.grow remGen gen ⟨nP, p.1.1⟩ 0 ⟨nR, p.1.2⟩ 1) T p.2) ∘ fun a => (a.1, (tailStream ∘ Prod.snd) a))) := by
          funext ⟨a, ω⟩; by_cases hsq : a ∈ sqSet2 nP nR
          · have hmS : (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
            rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmS, Pi.add_apply]
            by_cases hh : hit ⟨nR, a.2⟩ (ω 0)
            · have hmH : (a, ω) ∈ hitSet := ⟨hsq.2, hh⟩
              rw [Set.indicator_of_mem hmH, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hmH), add_zero]
              simp only [hsq.1, hsq.2, hh, and_self, if_true, nodeRunU, nodeStep, not_true_eq_false, if_false]
              cases bestChild m (uPr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩ 3) ⟨nR, a.2⟩ (ω 0) <;> simp
            · have hmH : (a, ω) ∉ hitSet := fun h => hh h.2
              rw [Set.indicator_of_notMem hmH, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hmH), zero_add]
              simp [Function.comp_apply, Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩), nodeRunU, nodeStep, hh]
          · simp [Set.indicator_of_notMem (show (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from fun h => hsq h.1)]
        rw [heq]; exact hcomb
      | succ k' =>
        let gChild : α × CellAt (nR + 1) → ℝ := fun q =>
          if eps m ≤ (sqSet2 nP (nR + 1)).indicator
              (fun a => vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, a.2⟩) (q.1.1.1, q.2)
          then ((sqSet2 nP (nR + 1)) ×ˢ (Set.univ : Set Stream)).indicator
              (fun p => nodeRunU ν K δ m (.grow remGen gen ⟨nP, p.1.1⟩ k' ⟨nR + 1, p.1.2⟩ 1) T p.2)
              ((q.1.1.1, q.2), q.1.2)
          else 0
        have hg_child : Measurable gChild := by
          have hp1 : Measurable (fun q : α × CellAt (nR + 1) => (q.1.1.1, q.2)) :=
            ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd
          have hv : Measurable (fun q : α × CellAt (nR + 1) =>
              (sqSet2 nP (nR + 1)).indicator (fun a => vPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR + 1, a.2⟩) (q.1.1.1, q.2)) :=
            (measurable_vPr_on ν K hK δ hδ m k' nP (nR + 1)).comp hp1
          have hgr := (ihT.2 k' nP (nR + 1)).comp (hp1.prodMk (measurable_snd.comp measurable_fst))
          exact measurable_ite_prop (measurableSet_le measurable_const hv) hgr measurable_const
        have hsp := (measurable_eval_split_pair (α := α) nR (fun q => q.1.2) (measurable_snd.comp measurable_fst)
          extraSet hα_extra
          (fun q z => if hit ⟨nR, q.1.2⟩ z then
            let l := split ⟨nR, q.1.2⟩ z
            (if h0 : 0 < l.length then if eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' l[0] then
              nodeRunU ν K δ m (.grow remGen gen ⟨nP, q.1.1⟩ k' l[0] 1) T q.2 else 0 else 0) +
            (if h1 : 1 < l.length then if eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' l[1] then
              nodeRunU ν K δ m (.grow remGen gen ⟨nP, q.1.1⟩ k' l[1] 1) T q.2 else 0 else 0)
            else 0)
          gChild hg_child gChild hg_child (· + ·) (measurable_fst.add measurable_snd)
          (fun q he hR z hh ha1 ha2 => by
            have h1s : region ⟨nR + 1, Fin.cons (wall z 1) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
            have h2s : region ⟨nR + 1, Fin.cons (wall z (-1)) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
            rw [if_pos hh]; dsimp only [gChild]
            rw [split_eq_two hh ha1 ha2]
            simp only [add, List.length_cons, List.length_nil, Nat.lt_add_one, Nat.zero_lt_succ, ↓reduceDIte,
              List.getElem_cons_zero, List.getElem_cons_succ,
              Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z 1) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h1s⟩),
              Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z (-1)) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h2s⟩),
              Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z 1) q.1.2), q.2) ∈ sqSet2 nP (nR + 1) ×ˢ Set.univ from ⟨⟨he, h1s⟩, trivial⟩),
              Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z (-1)) q.1.2), q.2) ∈ sqSet2 nP (nR + 1) ×ˢ Set.univ from ⟨⟨he, h2s⟩, trivial⟩)]
            congr 1)
          (fun q he hR z hh ha1 ha2 => by
            have h1s : region ⟨nR + 1, Fin.cons (wall z 1) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
            rw [if_pos hh]; dsimp only [gChild]
            rw [split_eq_left hh ha1 ha2]
            simp only [add, List.length_cons, List.length_nil, Nat.zero_lt_succ, lt_self_iff_false, ↓reduceDIte,
              List.getElem_cons_zero, add_zero,
              Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z 1) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h1s⟩),
              Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z 1) q.1.2), q.2) ∈ sqSet2 nP (nR + 1) ×ˢ Set.univ from ⟨⟨he, h1s⟩, trivial⟩)]
            by_cases h : eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' ⟨nR + 1, Fin.cons (wall z 1) q.1.2⟩ <;> simp [h])
          (fun q he hR z hh ha1 ha2 => by
            have h2s : region ⟨nR + 1, Fin.cons (wall z (-1)) q.1.2⟩ ⊆ region square := (region_add_subset _ _).trans hR
            rw [if_pos hh]; dsimp only [gChild]
            rw [split_eq_right hh ha1 ha2]
            simp only [add, List.length_cons, List.length_nil, Nat.zero_lt_succ, lt_self_iff_false, ↓reduceDIte,
              List.getElem_cons_zero, add_zero,
              Set.indicator_of_mem (show (q.1.1, Fin.cons (wall z (-1)) q.1.2) ∈ sqSet2 nP (nR + 1) from ⟨he, h2s⟩),
              Set.indicator_of_mem (show ((q.1.1, Fin.cons (wall z (-1)) q.1.2), q.2) ∈ sqSet2 nP (nR + 1) ×ˢ Set.univ from ⟨⟨he, h2s⟩, trivial⟩)]
            by_cases h : eps m ≤ vPr ν K δ m ⟨nP, q.1.1⟩ k' ⟨nR + 1, Fin.cons (wall z (-1)) q.1.2⟩ <;> simp [h])
          (fun q _ _ z hh ha1 ha2 => by rw [if_pos hh]; simp [split_eq_nil hh ha1 ha2])
          (fun q _ _ z hh => if_neg hh)).comp hdec
        let cgSet : Set α := {p : α |
          (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) p.1 ≤
          (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) p.1}
        have hcg_set : MeasurableSet cgSet :=
          measurableSet_le ((measurable_eGrowPr_on ν K hK δ hδ m k' nP nR).comp measurable_fst)
            ((measurable_carvePr_on ν K hK δ hδ m nP nR).comp measurable_fst)
        have hcomb := ((((hcarve_m.indicator hcg_set).add (hsp.indicator hcg_set.compl)).indicator hhit_set).add
          (hnohit.indicator hhit_set.compl)).indicator ((measurableSet_sqSet2 nP nR).prod MeasurableSet.univ)
        convert hcomb using 1
        funext ⟨a, ω⟩; by_cases hsq : a ∈ sqSet2 nP nR
        · have hmS : (a, ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) := ⟨hsq, trivial⟩
          rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hmS, Pi.add_apply]
          by_cases hh : hit ⟨nR, a.2⟩ (ω 0)
          · have hmH : (a, ω) ∈ hitSet := ⟨hsq.2, hh⟩
            rw [Set.indicator_of_mem hmH, Set.indicator_of_notMem (show (a, ω) ∉ hitSetᶜ from not_not.mpr hmH), add_zero, Pi.add_apply]
            by_cases hcg : eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩ ≤ carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩
            · have hmC : (a, ω) ∈ cgSet := by
                change (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) a ≤
                  (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) a
                rw [Set.indicator_of_mem hsq, Set.indicator_of_mem hsq]; exact hcg
              rw [Set.indicator_of_mem hmC, Set.indicator_of_notMem (show (a, ω) ∉ cgSetᶜ from not_not.mpr hmC), add_zero]
              simp only [hsq.1, hsq.2, hh, and_self, if_true, nodeRunU, nodeStep, not_true_eq_false, if_false, hcg]
              cases bestChild m (uPr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩ 3) ⟨nR, a.2⟩ (ω 0) <;> simp
            · have hmC : (a, ω) ∉ cgSet := by
                change ¬ (sqSet2 nP nR).indicator (fun a => eGrowPr ν K δ m ⟨nP, a.1⟩ k' ⟨nR, a.2⟩) a ≤
                  (sqSet2 nP nR).indicator (fun a => carvePr ν K δ m ⟨nP, a.1⟩ ⟨nR, a.2⟩) a
                rw [Set.indicator_of_mem hsq, Set.indicator_of_mem hsq]; exact hcg
              have hmD : ((a, tailStream ω), ω 0) ∈ extraSet ×ˢ (Set.univ : Set Draw) ∩
                  {p : α × Draw | region ⟨nR, p.1.1.2⟩ ⊆ region square} := ⟨⟨hsq.1, trivial⟩, hsq.2⟩
              rw [Set.indicator_of_notMem hmC, Set.indicator_of_mem (show (a, ω) ∈ cgSetᶜ from hmC), zero_add]
              simp only [Function.comp_apply, Set.indicator_of_mem hmD, Function.uncurry, hh, if_true, nodeRunU, nodeStep, not_true_eq_false, if_false, hcg, List.map_append, List.sum_append]
              congr 1 <;> split_ifs <;> simp
          · have hmH : (a, ω) ∉ hitSet := fun h => hh h.2
            rw [Set.indicator_of_notMem hmH, Set.indicator_of_mem (show (a, ω) ∈ hitSetᶜ from hmH), zero_add]
            simp [Function.comp_apply, Set.indicator_of_mem (show (a, tailStream ω) ∈ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from ⟨hsq, trivial⟩), nodeRunU, nodeStep, hh]
        · simp [Set.indicator_of_notMem (show (a, ω) ∉ (sqSet2 nP nR) ×ˢ (Set.univ : Set Stream) from fun h => hsq h.1)]
  intro remGen
  induction remGen with
  | zero => intro gen T; exact hbody 0 gen (fun _ _ => trivial) T
  | succ r ihr => intro gen T; exact hbody (r + 1) gen (fun T' nA => (ihr (gen + 1) T').2 m nA nA) T

lemma measurable_nodeRunU (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    {a : Node} {P0 : Cell} {H_own H_opp : Set Point}
    (ha : NodeOK ν K δ m P0 H_own H_opp a) (T : ℕ) :
    Measurable (nodeRunU ν K δ m a T) := by
  cases a with
  | done s =>
    have heq : nodeRunU ν K δ m (.done s) T = fun _ => s :=
      funext fun ω => by induction T generalizing ω with | zero => rfl | succ T ih => simp [nodeRunU, nodeStep, ih]
    rw [heq]; exact measurable_const
  | carve rg g P R0 j R s =>
    have h1 := ((measurable_nodeRunU_on ν K hK δ hδ m rg g T).1 j P.1 R0.1 R.1).comp
      ((measurable_const (a := (P.2, R0.2, R.2))).prodMk measurable_id)
    have heq : nodeRunU ν K δ m (.carve rg g P R0 j R s) T = fun ω => s *
        (((sqSet3 P.1 R0.1 R.1) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : (CellAt P.1 × CellAt R0.1 × CellAt R.1) × Stream =>
            nodeRunU ν K δ m (.carve rg g ⟨P.1, p.1.1⟩ ⟨R0.1, p.1.2.1⟩ j ⟨R.1, p.1.2.2⟩ 1) T p.2)
          ((P.2, R0.2, R.2), ω)) := by
      funext ω
      rw [Set.indicator_of_mem (s := sqSet3 P.1 R0.1 R.1 ×ˢ Set.univ) ⟨⟨ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1⟩, trivial⟩]
      simpa using nodeRunU_scale ν K δ m s (.carve rg g P R0 j R 1) T ω
    rw [heq]; exact measurable_const.mul h1
  | grow rg g P k R s =>
    have h1 := ((measurable_nodeRunU_on ν K hK δ hδ m rg g T).2 k P.1 R.1).comp
      ((measurable_const (a := (P.2, R.2))).prodMk measurable_id)
    have heq : nodeRunU ν K δ m (.grow rg g P k R s) T = fun ω => s *
        (((sqSet2 P.1 R.1) ×ˢ (Set.univ : Set Stream)).indicator
          (fun p : (CellAt P.1 × CellAt R.1) × Stream =>
            nodeRunU ν K δ m (.grow rg g ⟨P.1, p.1.1⟩ k ⟨R.1, p.1.2⟩ 1) T p.2)
          ((P.2, R.2), ω)) := by
      funext ω
      rw [Set.indicator_of_mem (s := sqSet2 P.1 R.1 ×ˢ Set.univ) ⟨⟨ha.2.2.2.1, ha.2.2.2.2.1⟩, trivial⟩]
      simpa using nodeRunU_scale ν K δ m s (.grow rg g P k R 1) T ω
    rw [heq]; exact measurable_const.mul h1

/-- Multi-step supermartingale bound for any separated pair of nodes! -/
lemma supermartingale_T (ν : Measure Draw) [IsProbabilityMeasure ν]
    (hoverlap : ∀ P Q : Cell, region P ⊆ region square → region Q ⊆ region square →
      0 < Metric.diam (region Q) → Metric.diam (region P) ≤ Metric.diam (region Q) →
      ∀ x ∈ region P, ∀ y ∈ region Q,
      dist x y * ν.real {z | hit P z ∧ hit Q z} ≤
        320000 * Metric.diam (region P) * ν.real {z | hit Q z})
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    {P0 R_lca : Cell} {z_lca : Draw} {s_lca : ℝ} (hs_lca : s_lca = 1 ∨ s_lca = -1)
    (T : ℕ) {a b : Node}
    (ha : NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_lca))) (region (add R_lca (wall z_lca (-s_lca)))) a)
    (hb : NodeOK ν K δ m P0 (region (add R_lca (wall z_lca (-s_lca)))) (region (add R_lca (wall z_lca s_lca))) b) :
    ∫ ω, nodeRunU ν K δ m a T ω * nodeRunU ν K δ m b T ω ∂(process ν) ≤
      nodeU ν K δ m a * nodeU ν K δ m b := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  have hs_lca' : -s_lca = 1 ∨ -s_lca = -1 := by rcases hs_lca with rfl | rfl <;> simp
  induction T generalizing a b with
  | zero => simp [nodeRunU]
  | succ T ih =>
    have hma := measurable_nodeRunU ν K hK δ hδ m ha (T + 1)
    have hmb := measurable_nodeRunU ν K hK δ hδ m hb (T + 1)
    have hsa : 0 ≤ nodeScale a := by cases a with | done _ => exact ha | carve _ _ _ _ _ _ _ => exact ha.1 | grow _ _ _ _ _ _ => exact ha.1
    have hsb : 0 ≤ nodeScale b := by cases b with | done _ => exact hb | carve _ _ _ _ _ _ _ => exact hb.1 | grow _ _ _ _ _ _ => exact hb.1
    have hMa : ∀ ω, nodeRunU ν K δ m a (T + 1) ω ≤ (2 : ℝ) ^ (T + 1) * (nodeScale a * (Lam m * psi δ m 0 (m + 5))) :=
      nodeRunU_le ν K hδ m hs_lca ha (T + 1)
    have hMb : ∀ ω, nodeRunU ν K δ m b (T + 1) ω ≤ (2 : ℝ) ^ (T + 1) * (nodeScale b * (Lam m * psi δ m 0 (m + 5))) :=
      fun ω => by
        have := nodeRunU_le ν K hδ m hs_lca' (by simpa only [neg_neg] using hb) (T + 1) ω
        exact this
    have hbd_prod : ∀ ω, |nodeRunU ν K δ m a (T + 1) ω * nodeRunU ν K δ m b (T + 1) ω| ≤
        ((2 : ℝ) ^ (T + 1) * (nodeScale a * (Lam m * psi δ m 0 (m + 5)))) *
        ((2 : ℝ) ^ (T + 1) * (nodeScale b * (Lam m * psi δ m 0 (m + 5)))) := fun ω => by
      rw [abs_of_nonneg (mul_nonneg (nodeRunU_nonneg ν K hδ m hsa _ _) (nodeRunU_nonneg ν K hδ m hsb _ _))]
      exact mul_le_mul (hMa ω) (hMb ω) (nodeRunU_nonneg ν K hδ m hsb _ _) (by
        have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity)
    have hht := integral_head_tail ν (fun ω => nodeRunU ν K δ m a (T + 1) ω * nodeRunU ν K δ m b (T + 1) ω) (hma.mul hmb) _ hbd_prod
    rw [hht]
    have hS_bd : ∀ {s_l : ℝ} (hsl : s_l = 1 ∨ s_l = -1) {x : Node},
        NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_l))) (region (add R_lca (wall z_lca (-s_l)))) x →
        ∀ z, |((nodeStep ν K δ m x z).map (nodeU ν K δ m)).sum| ≤ 2 * (nodeScale x * (Lam m * psi δ m 0 (m + 5))) := by
      intro s_l hsl x hx z
      have hsx : 0 ≤ nodeScale x := by cases x with | done _ => exact hx | carve _ _ _ _ _ _ _ => exact hx.1 | grow _ _ _ _ _ _ => exact hx.1
      have hnn : 0 ≤ ((nodeStep ν K δ m x z).map (nodeU ν K δ m)).sum :=
        List.sum_nonneg fun y hy => by
          rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
          exact nodeU_nonneg ν K hδ m (nodeScale_nonneg_step hsx hc)
      rw [abs_of_nonneg hnn]
      have hbd_l : ∀ l : List Node, (∀ c ∈ l, c ∈ nodeStep ν K δ m x z) →
          (l.map (nodeU ν K δ m)).sum ≤ (l.length : ℝ) * (nodeScale x * (Lam m * psi δ m 0 (m + 5))) := fun l hl => by
        induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hc := hl c (by simp)
          have hcv : nodeU ν K δ m c ≤ nodeScale x * (Lam m * psi δ m 0 (m + 5)) := by
            have hv := nodeStep_val_le_top ν K δ m hx hc
            have hp : nodePsi δ m c ≤ psi δ m 0 (m + 5) := by
              cases c with
              | done _ => exact one_le_psi hδ m 0 (m + 5)
              | carve _ g _ _ j _ _ =>
                rcases nodeStep_ok ν K δ hδ m hsl hx hc with ⟨_, _, hj3, _⟩
                exact psi_le_top hδ m g (j + 1) (by omega)
              | grow _ g _ k _ _ =>
                rcases nodeStep_ok ν K δ hδ m hsl hx hc with ⟨_, hk, _⟩
                exact psi_le_top hδ m g (k + 5) (by omega)
            have hvn : 0 ≤ nodeVal ν K δ m c := by
              cases c with
              | done s => exact nodeScale_nonneg_step hsx hc
              | carve _ _ P R0 j A s => exact mul_nonneg (nodeScale_nonneg_step hsx hc) (uPr_nonneg ν K δ m P R0 j A)
              | grow _ _ P k A s => exact mul_nonneg (nodeScale_nonneg_step hsx hc) (vPr_nonneg ν K δ m P k A)
            have heq_u : nodeU ν K δ m c = nodeVal ν K δ m c * nodePsi δ m c := by
              cases c <;> simp [nodeU, nodeVal, nodePsi]
            rw [heq_u, ← mul_assoc]
            have hp_nn : 0 ≤ nodePsi δ m c := by
              cases c with
              | done _ => exact zero_le_one
              | carve _ _ _ _ _ _ _ => exact (psi_pos hδ _ _ _).le
              | grow _ _ _ _ _ _ => exact (psi_pos hδ _ _ _).le
            exact mul_le_mul hv hp hp_nn (mul_nonneg hsx (Lam_pos m).le)
          linarith [ihl fun c' hc' => hl c' (by simp [hc'])]
      exact (hbd_l _ fun _ hc => hc).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast nodeStep_length_le_two ν K δ m x z)
        (mul_nonneg hsx (mul_nonneg (Lam_pos m).le (psi_pos hδ m 0 _).le)))
    have hV_bd : ∀ {H₁ H₂ : Set Point} {x : Node}, NodeOK ν K δ m P0 H₁ H₂ x →
        ∀ z, |((nodeStep ν K δ m x z).map (nodeVal ν K δ m)).sum| ≤
          2 * (nodeScale x * Lam m) := by
      intro H₁ H₂ x hx z
      have hsx : 0 ≤ nodeScale x := by cases x with | done _ => exact hx | carve _ _ _ _ _ _ _ => exact hx.1 | grow _ _ _ _ _ _ => exact hx.1
      have hnn : 0 ≤ ((nodeStep ν K δ m x z).map (nodeVal ν K δ m)).sum :=
        List.sum_nonneg fun y hy => by
          rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
          cases c with
          | done s => exact nodeScale_nonneg_step hsx hc
          | carve _ _ P R0 j A s => exact mul_nonneg (nodeScale_nonneg_step hsx hc) (uPr_nonneg ν K δ m P R0 j A)
          | grow _ _ P k A s => exact mul_nonneg (nodeScale_nonneg_step hsx hc) (vPr_nonneg ν K δ m P k A)
      rw [abs_of_nonneg hnn]
      have hbd_l : ∀ l : List Node, (∀ c ∈ l, c ∈ nodeStep ν K δ m x z) →
          (l.map (nodeVal ν K δ m)).sum ≤
            (l.length : ℝ) * (nodeScale x * Lam m) := fun l hl => by
        induction l with
        | nil => simp
        | cons c l ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hvt : nodeVal ν K δ m c ≤ nodeScale x * Lam m := nodeStep_val_le_top ν K δ m hx (hl c (by simp))
          linarith [hvt, ihl fun c' hc' => hl c' (by simp [hc'])]
      exact (hbd_l _ fun _ hc => hc).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast nodeStep_length_le_two ν K δ m x z) (mul_nonneg hsx (Lam_pos m).le))
    have hint_a := integrable_of_bounded ν (measurable_nodeStep_nodeU ν K hK δ hδ m ha) (hS_bd hs_lca ha)
    have hint_b := integrable_of_bounded ν (measurable_nodeStep_nodeU ν K hK δ hδ m hb) (hS_bd hs_lca' (by simpa only [neg_neg] using hb))
    have hint_ab := integrable_of_bounded ν ((measurable_nodeStep_nodeU ν K hK δ hδ m ha).mul
      (measurable_nodeStep_nodeU ν K hK δ hδ m hb))
      (fun z => by
        show |((nodeStep ν K δ m a z).map (nodeU ν K δ m)).sum * ((nodeStep ν K δ m b z).map (nodeU ν K δ m)).sum| ≤ _
        rw [abs_mul]
        exact mul_le_mul (hS_bd hs_lca ha z) (hS_bd hs_lca' (by simpa only [neg_neg] using hb) z) (abs_nonneg _)
          (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity))
    have hint_va := integrable_of_bounded ν (measurable_nodeStep_val ν K hK δ hδ m ha) (hV_bd ha)
    have hint_vb := integrable_of_bounded ν (measurable_nodeStep_val ν K hK δ hδ m hb) (hV_bd hb)
    refine (integral_mono (integrable_consStream_inner ν (hma.mul hmb) hbd_prod) hint_ab fun z => ?_).trans
      (one_step_supermartingale ν hoverlap K hK δ hδ m hgrow hs_lca ha hb hint_a hint_b hint_ab hint_va hint_vb)
    have hprod_sum : ∀ (l₁ l₂ : List Node),
        (∀ c ∈ l₁, NodeOK ν K δ m P0 (region (add R_lca (wall z_lca s_lca))) (region (add R_lca (wall z_lca (-s_lca)))) c) →
        (∀ d ∈ l₂, NodeOK ν K δ m P0 (region (add R_lca (wall z_lca (-s_lca)))) (region (add R_lca (wall z_lca s_lca))) d) →
        ∫ ω', (l₁.map fun c => nodeRunU ν K δ m c T ω').sum * (l₂.map fun d => nodeRunU ν K δ m d T ω').sum ∂(process ν) ≤
          (l₁.map (nodeU ν K δ m)).sum * (l₂.map (nodeU ν K δ m)).sum := by
      intro l₁ l₂ hl₁ hl₂
      induction l₁ with
      | nil => simp
      | cons c l₁ ihl₁ =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        have h_one : ∀ l : List Node,
            (∀ d ∈ l, NodeOK ν K δ m P0 (region (add R_lca (wall z_lca (-s_lca)))) (region (add R_lca (wall z_lca s_lca))) d) →
            ∫ ω', nodeRunU ν K δ m c T ω' * (l.map fun d => nodeRunU ν K δ m d T ω').sum ∂(process ν) ≤
              nodeU ν K δ m c * (l.map (nodeU ν K δ m)).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons d l ihl =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            have hc_ok := hl₁ c (by simp)
            have hd_ok := hl d (by simp)
            have hcd := ih hc_ok hd_ok
            have hmc := measurable_nodeRunU ν K hK δ hδ m hc_ok T
            have hmd := measurable_nodeRunU ν K hK δ hδ m hd_ok T
            have hsc : 0 ≤ nodeScale c := by cases c with | done _ => exact hc_ok | carve _ _ _ _ _ _ _ => exact hc_ok.1 | grow _ _ _ _ _ _ => exact hc_ok.1
            have hsd : 0 ≤ nodeScale d := by cases d with | done _ => exact hd_ok | carve _ _ _ _ _ _ _ => exact hd_ok.1 | grow _ _ _ _ _ _ => exact hd_ok.1
            have hi1 := integrable_of_bounded (process ν) (hmc.mul hmd)
              (fun ω' => by
                show |nodeRunU ν K δ m c T ω' * nodeRunU ν K δ m d T ω'| ≤
                  ((2 : ℝ) ^ T * (nodeScale c * (Lam m * psi δ m 0 (m + 5)))) * ((2 : ℝ) ^ T * (nodeScale d * (Lam m * psi δ m 0 (m + 5))))
                rw [abs_of_nonneg (mul_nonneg (nodeRunU_nonneg ν K hδ m hsc _ _) (nodeRunU_nonneg ν K hδ m hsd _ _))]
                exact mul_le_mul (nodeRunU_le ν K hδ m hs_lca hc_ok T ω')
                  (nodeRunU_le ν K hδ m hs_lca' (by simpa only [neg_neg] using hd_ok) T ω')
                  (nodeRunU_nonneg ν K hδ m hsd _ _) (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity))
            have hi2 : Integrable (fun ω' => nodeRunU ν K δ m c T ω' * (l.map fun d' => nodeRunU ν K δ m d' T ω').sum) (process ν) := by
              clear ihl hcd hd_ok hmd hsd hi1
              induction l with
              | nil => simp
              | cons d' l' ihl' =>
                simp only [List.map_cons, List.sum_cons, mul_add]
                have hd' := hl d' (by simp)
                have hsd' : 0 ≤ nodeScale d' := by cases d' with | done _ => exact hd' | carve _ _ _ _ _ _ _ => exact hd'.1 | grow _ _ _ _ _ _ => exact hd'.1
                exact (integrable_of_bounded (process ν) (hmc.mul (measurable_nodeRunU ν K hK δ hδ m hd' T))
                  (fun ω' => by
                    show |nodeRunU ν K δ m c T ω' * nodeRunU ν K δ m d' T ω'| ≤
                      ((2 : ℝ) ^ T * (nodeScale c * (Lam m * psi δ m 0 (m + 5)))) * ((2 : ℝ) ^ T * (nodeScale d' * (Lam m * psi δ m 0 (m + 5))))
                    rw [abs_of_nonneg (mul_nonneg (nodeRunU_nonneg ν K hδ m hsc _ _) (nodeRunU_nonneg ν K hδ m hsd' _ _))]
                    exact mul_le_mul (nodeRunU_le ν K hδ m hs_lca hc_ok T ω')
                      (nodeRunU_le ν K hδ m hs_lca' (by simpa only [neg_neg] using hd') T ω')
                      (nodeRunU_nonneg ν K hδ m hsd' _ _) (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity))).add
                  (ihl' fun x hx => hl x (by rcases List.mem_cons.mp hx with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            rw [integral_add (f := fun ω' => nodeRunU ν K δ m c T ω' * nodeRunU ν K δ m d T ω') hi1 hi2]
            exact add_le_add hcd (ihl fun x hx => hl x (by simp [hx]))
        have h_hi1 : Integrable (fun ω' => nodeRunU ν K δ m c T ω' * (l₂.map fun d => nodeRunU ν K δ m d T ω').sum) (process ν) := by
          clear ihl₁ h_one
          have hc_ok := hl₁ c (by simp)
          have hsc : 0 ≤ nodeScale c := by cases c with | done _ => exact hc_ok | carve _ _ _ _ _ _ _ => exact hc_ok.1 | grow _ _ _ _ _ _ => exact hc_ok.1
          have hmc := measurable_nodeRunU ν K hK δ hδ m hc_ok T
          induction l₂ with
          | nil => simp
          | cons d l' ihl' =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            have hd := hl₂ d (by simp)
            have hsd : 0 ≤ nodeScale d := by cases d with | done _ => exact hd | carve _ _ _ _ _ _ _ => exact hd.1 | grow _ _ _ _ _ _ => exact hd.1
            exact (integrable_of_bounded (process ν) (hmc.mul (measurable_nodeRunU ν K hK δ hδ m hd T))
              (fun ω' => by
                show |nodeRunU ν K δ m c T ω' * nodeRunU ν K δ m d T ω'| ≤
                  ((2 : ℝ) ^ T * (nodeScale c * (Lam m * psi δ m 0 (m + 5)))) * ((2 : ℝ) ^ T * (nodeScale d * (Lam m * psi δ m 0 (m + 5))))
                rw [abs_of_nonneg (mul_nonneg (nodeRunU_nonneg ν K hδ m hsc _ _) (nodeRunU_nonneg ν K hδ m hsd _ _))]
                exact mul_le_mul (nodeRunU_le ν K hδ m hs_lca hc_ok T ω')
                  (nodeRunU_le ν K hδ m hs_lca' (by simpa only [neg_neg] using hd) T ω')
                  (nodeRunU_nonneg ν K hδ m hsd _ _) (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity))).add
              (ihl' fun x hx => hl₂ x (by simp [hx]))
        have h_hi2 : Integrable (fun ω' => (l₁.map fun c' => nodeRunU ν K δ m c' T ω').sum * (l₂.map fun d => nodeRunU ν K δ m d T ω').sum) (process ν) := by
          clear h_one h_hi1 ihl₁
          induction l₁ with
          | nil => simp
          | cons c' l₁' ihl₁' =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            have hc' := hl₁ c' (by simp)
            have hsc' : 0 ≤ nodeScale c' := by cases c' with | done _ => exact hc' | carve _ _ _ _ _ _ _ => exact hc'.1 | grow _ _ _ _ _ _ => exact hc'.1
            have hmc' := measurable_nodeRunU ν K hK δ hδ m hc' T
            refine Integrable.add ?_ (ihl₁' fun x hx => hl₁ x (by rcases List.mem_cons.mp hx with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            clear ihl₁'
            induction l₂ with
            | nil => simp
            | cons d l' ihl' =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              have hd := hl₂ d (by simp)
              have hsd : 0 ≤ nodeScale d := by cases d with | done _ => exact hd | carve _ _ _ _ _ _ _ => exact hd.1 | grow _ _ _ _ _ _ => exact hd.1
              exact (integrable_of_bounded (process ν) (hmc'.mul (measurable_nodeRunU ν K hK δ hδ m hd T))
                (fun ω' => by
                  show |nodeRunU ν K δ m c' T ω' * nodeRunU ν K δ m d T ω'| ≤
                    ((2 : ℝ) ^ T * (nodeScale c' * (Lam m * psi δ m 0 (m + 5)))) * ((2 : ℝ) ^ T * (nodeScale d * (Lam m * psi δ m 0 (m + 5))))
                  rw [abs_of_nonneg (mul_nonneg (nodeRunU_nonneg ν K hδ m hsc' _ _) (nodeRunU_nonneg ν K hδ m hsd _ _))]
                  exact mul_le_mul (nodeRunU_le ν K hδ m hs_lca hc' T ω')
                    (nodeRunU_le ν K hδ m hs_lca' (by simpa only [neg_neg] using hd) T ω')
                    (nodeRunU_nonneg ν K hδ m hsd _ _) (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity))).add
                (ihl' fun x hx => hl₂ x (by simp [hx]))
        rw [integral_add h_hi1 h_hi2]
        exact add_le_add (h_one l₂ hl₂) (ihl₁ fun x hx => hl₁ x (by simp [hx]))
    have hrew : (fun ω' => nodeRunU ν K δ m a (T + 1) (consStream z ω') * nodeRunU ν K δ m b (T + 1) (consStream z ω')) =
        fun ω' => ((nodeStep ν K δ m a z).map fun c => nodeRunU ν K δ m c T ω').sum *
          ((nodeStep ν K δ m b z).map fun d => nodeRunU ν K δ m d T ω').sum := by
      funext ω'; simp [nodeRunU, consStream_zero, tailStream_consStream]
    dsimp only [Pi.mul_apply]
    rw [hrew]
    exact hprod_sum _ _ (fun c hc => nodeStep_ok ν K δ hδ m hs_lca ha hc)
      (fun d hd => by simpa only [neg_neg] using nodeStep_ok ν K δ hδ m hs_lca' (by simpa only [neg_neg] using hb) hd)

/-- Pointwise dominance: finite-horizon branching mass ≤ `nodeRunU`. -/
lemma mass_le_nodeRunU (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P) :
    ∀ remGen gen T,
      (∀ (P R0 R : Cell) (j : ℕ) (ω : Stream),
        1 ≤ j → eps m ≤ uPr ν K δ m P R0 j R →
        region P ⊆ region square → region R0 ⊆ region square → region R ⊆ region square →
        carveMassWith ν K δ m (WFin ν K δ m remGen) P R0 j R T ω ≤
          nodeRunU ν K δ m (.carve remGen gen P R0 j R 1) T ω) ∧
      (∀ (P R : Cell) (k : ℕ) (ω : Stream),
        eps m ≤ vPr ν K δ m P k R →
        region P ⊆ region square → region R ⊆ region square →
        growMassWith ν K δ m (WFin ν K δ m remGen) P k R T ω ≤
          nodeRunU ν K δ m (.grow remGen gen P k R 1) T ω) := by
  intro remGen
  induction remGen with
  | zero =>
    intro gen T
    induction T generalizing gen with
    | zero =>
      refine ⟨fun P R0 R j ω hj hu _ _ _ => ?_, fun P R k ω hv _ _ => ?_⟩
      · cases j with | zero => omega | succ j' => exact nodeU_nonneg ν K hδ m zero_le_one
      · exact nodeU_nonneg ν K hδ m zero_le_one
    | succ T ih =>
      refine ⟨fun P R0 R j ω hj hu hP hR0 hR => ?_, fun P R k ω hv hP hR => ?_⟩
      · unfold carveMassWith nodeRunU nodeStep
        have hlt : ¬ uPr ν K δ m P R0 j R < eps m := not_lt.mpr hu
        cases j with
        | zero => omega
        | succ j' =>
          simp only [hlt, if_false]
          by_cases hh : ¬ hit R (ω 0)
          · rw [if_pos hh, if_pos hh]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact (ih gen).1 P R0 R (j' + 1) (tailStream ω) (by omega) hu hP hR0 hR
          · rw [if_neg hh, if_neg hh]
            cases j' with
            | zero =>
              cases hbc : bestChild m (uPr ν K δ m P R0 0) R (ω 0) with
              | none => simp
              | some A =>
                simp only [carveMassWith]
                by_cases hg : goodChild K δ P R0 A
                · simp only [hg, if_true, WFin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                  have hd : ∀ t w, nodeRunU ν K δ m (.done 1) t w = 1 := fun t w => by
                    induction t generalizing w with | zero => rfl | succ t iht => simp [nodeRunU, nodeStep, iht]
                  rw [hd]
                · simp [hg]
            | succ j'' =>
              cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R (ω 0) with
              | none => simp [hbc]
              | some A =>
                obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
                simp only [hbc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                exact (ih gen).1 P R0 A (j'' + 1) (tailStream ω) (by omega) hgeA hP hR0 ((region_split_subset R (ω 0) A hmem).trans hR)
      · unfold growMassWith nodeRunU nodeStep
        have hlt : ¬ vPr ν K δ m P k R < eps m := not_lt.mpr hv
        simp only [hlt, if_false]
        by_cases hh : ¬ hit R (ω 0)
        · rw [if_pos hh, if_pos hh]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact (ih gen).2 P R k (tailStream ω) hv hP hR
        · rw [if_neg hh, if_neg hh]
          cases k with
          | zero =>
            cases hbc : bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => simp
            | some A =>
              obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              exact (ih gen).1 P R A 3 (tailStream ω) (by norm_num) hgeA hP hR ((region_split_subset R (ω 0) A hmem).trans hR)
          | succ k' =>
            dsimp only
            by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
            · rw [if_pos hcg, if_pos hcg]
              cases hbc : bestChild m (uPr ν K δ m P R 3) R (ω 0) with
              | none => simp
              | some A =>
                obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                exact (ih gen).1 P R A 3 (tailStream ω) (by norm_num) hgeA hP hR ((region_split_subset R (ω 0) A hmem).trans hR)
            · rw [if_neg hcg, if_neg hcg]
              simp only [List.map_append, List.sum_append]
              refine add_le_add ?_ ?_
              · by_cases h0 : 0 < (split R (ω 0)).length
                · by_cases hge0 : eps m ≤ vPr ν K δ m P k' (split R (ω 0))[0]
                  · simp only [h0, hge0, ↓reduceDIte, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                    exact (ih gen).2 P _ k' (tailStream ω) hge0 hP ((region_split_subset R (ω 0) _ (List.getElem_mem h0)).trans hR)
                  · simp [h0, hge0]
                · simp [h0]
              · by_cases h1 : 1 < (split R (ω 0)).length
                · by_cases hge1 : eps m ≤ vPr ν K δ m P k' (split R (ω 0))[1]
                  · simp only [h1, hge1, ↓reduceDIte, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                    exact (ih gen).2 P _ k' (tailStream ω) hge1 hP ((region_split_subset R (ω 0) _ (List.getElem_mem h1)).trans hR)
                  · simp [h1, hge1]
                · simp [h1]
  | succ r ihr =>
    intro gen T
    induction T generalizing gen with
    | zero =>
      refine ⟨fun P R0 R j ω hj hu _ _ _ => ?_, fun P R k ω hv _ _ => ?_⟩
      · cases j with | zero => omega | succ j' => exact nodeU_nonneg ν K hδ m zero_le_one
      · exact nodeU_nonneg ν K hδ m zero_le_one
    | succ T ih =>
      refine ⟨fun P R0 R j ω hj hu hP hR0 hR => ?_, fun P R k ω hv hP hR => ?_⟩
      · unfold carveMassWith nodeRunU nodeStep
        have hlt : ¬ uPr ν K δ m P R0 j R < eps m := not_lt.mpr hu
        cases j with
        | zero => omega
        | succ j' =>
          simp only [hlt, if_false]
          by_cases hh : ¬ hit R (ω 0)
          · rw [if_pos hh, if_pos hh]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            exact (ih gen).1 P R0 R (j' + 1) (tailStream ω) (by omega) hu hP hR0 hR
          · rw [if_neg hh, if_neg hh]
            cases j' with
            | zero =>
              cases hbc : bestChild m (uPr ν K δ m P R0 0) R (ω 0) with
              | none => simp
              | some A =>
                obtain ⟨hmem, _⟩ := bestChild_mem_split hbc
                simp only [carveMassWith]
                by_cases hg : goodChild K δ P R0 A
                · have hAsq := (region_split_subset R (ω 0) A hmem).trans hR
                  have hv2 : 2 ≤ vPr ν K δ m A m A := by linarith [five_half_le_vPr_self ν K hK δ hδ m hgrow hg.1 hAsq]
                  simp only [hg, if_true, hv2, WFin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
                  have hscl := nodeRunU_scale ν K δ m (vPr ν K δ m A m A)⁻¹ (.grow r (gen + 1) A m A 1) T (tailStream ω)
                  dsimp only at hscl; rw [mul_one] at hscl; rw [hscl]
                  exact mul_le_mul_of_nonneg_left ((ihr (gen + 1) T).2 A A m (tailStream ω) ((eps_le_one m).trans (by linarith)) hAsq hAsq)
                    (inv_nonneg.mpr (by linarith))
                · simp [hg]
            | succ j'' =>
              cases hbc : bestChild m (uPr ν K δ m P R0 (j'' + 1)) R (ω 0) with
              | none => simp [hbc]
              | some A =>
                obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
                simp only [hbc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                exact (ih gen).1 P R0 A (j'' + 1) (tailStream ω) (by omega) hgeA hP hR0 ((region_split_subset R (ω 0) A hmem).trans hR)
      · unfold growMassWith nodeRunU nodeStep
        have hlt : ¬ vPr ν K δ m P k R < eps m := not_lt.mpr hv
        simp only [hlt, if_false]
        by_cases hh : ¬ hit R (ω 0)
        · rw [if_pos hh, if_pos hh]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact (ih gen).2 P R k (tailStream ω) hv hP hR
        · rw [if_neg hh, if_neg hh]
          cases k with
          | zero =>
            cases hbc : bestChild m (uPr ν K δ m P R 3) R (ω 0) with
            | none => simp
            | some A =>
              obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              exact (ih gen).1 P R A 3 (tailStream ω) (by norm_num) hgeA hP hR ((region_split_subset R (ω 0) A hmem).trans hR)
          | succ k' =>
            dsimp only
            by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
            · rw [if_pos hcg, if_pos hcg]
              cases hbc : bestChild m (uPr ν K δ m P R 3) R (ω 0) with
              | none => simp
              | some A =>
                obtain ⟨hmem, hgeA⟩ := bestChild_mem_split hbc
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                exact (ih gen).1 P R A 3 (tailStream ω) (by norm_num) hgeA hP hR ((region_split_subset R (ω 0) A hmem).trans hR)
            · rw [if_neg hcg, if_neg hcg]
              simp only [List.map_append, List.sum_append]
              refine add_le_add ?_ ?_
              · by_cases h0 : 0 < (split R (ω 0)).length
                · by_cases hge0 : eps m ≤ vPr ν K δ m P k' (split R (ω 0))[0]
                  · simp only [h0, hge0, ↓reduceDIte, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                    exact (ih gen).2 P _ k' (tailStream ω) hge0 hP ((region_split_subset R (ω 0) _ (List.getElem_mem h0)).trans hR)
                  · simp [h0, hge0]
                · simp [h0]
              · by_cases h1 : 1 < (split R (ω 0)).length
                · by_cases hge1 : eps m ≤ vPr ν K δ m P k' (split R (ω 0))[1]
                  · simp only [h1, hge1, ↓reduceDIte, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                    exact (ih gen).2 P _ k' (tailStream ω) hge1 hP ((region_split_subset R (ω 0) _ (List.getElem_mem h1)).trans hR)
                  · simp [h1, hge1]
                · simp [h1]

lemma slot_cross_bound_core (ν : Measure Draw) [IsProbabilityMeasure ν]
    (hoverlap : ∀ P Q : Cell, region P ⊆ region square → region Q ⊆ region square →
      0 < Metric.diam (region Q) → Metric.diam (region P) ≤ Metric.diam (region Q) →
      ∀ x ∈ region P, ∀ y ∈ region Q,
      dist x y * ν.real {z | hit P z ∧ hit Q z} ≤
        320000 * Metric.diam (region P) * ν.real {z | hit Q z})
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    {P R : Cell} (hPsq : region P ⊆ region square) (hRsq : region R ⊆ region square) (hRP : region R ⊆ region P)
    {i j : ℕ} (hij : i ≠ j) (k slot T : ℕ) (hk : k ≤ m) :
    ∫ ω, slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot T ω *
        slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k R slot T ω ∂(process ν) ≤
      (Lam m * psi δ m 0 (m + 5)) ^ 2 := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  let Mc : ℝ := (Lam m * psi δ m 0 (m + 5)) ^ 2
  have hMc_nn : 0 ≤ Mc := sq_nonneg _
  have hWm := fun nA T' => measurable_WFin_on ν K hK δ hδ m n nA T'
  let M : ℝ := ((2 : ℝ) ^ m) ^ n
  have hM : 0 ≤ M := by positivity
  induction T generalizing k R slot with
  | zero => simp [slotGrowMassWith]; exact hMc_nn
  | succ T ih =>
    by_cases hlt : vPr ν K δ m P k R < eps m
    · simp [slotGrowMassWith, hlt]; exact hMc_nn
    · have hge : eps m ≤ vPr ν K δ m P k R := le_of_not_gt hlt
      have hmi := measurable_slotGrowMassWith ν K hK δ hδ m (WFin ν K δ m n) hWm hPsq hRsq i k slot (T + 1)
      have hmj := measurable_slotGrowMassWith ν K hK δ hδ m (WFin ν K δ m n) hWm hPsq hRsq j k slot (T + 1)
      have hbd : ∀ ω, |slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot (T + 1) ω *
          slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k R slot (T + 1) ω| ≤ ((2 : ℝ) ^ k * M) ^ 2 := fun ω => by
        rw [abs_of_nonneg (mul_nonneg (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω)
          (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω)), sq]
        exact mul_le_mul
          ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω).trans
            (growMassWith_le ν K δ m hM (WFin_le ν K δ m n) _ _ _ _ ω))
          ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω).trans
            (growMassWith_le ν K δ m hM (WFin_le ν K δ m n) _ _ _ _ ω))
          (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω) (by positivity)
      have hht := integral_head_tail ν (fun ω => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot (T + 1) ω * slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k R slot (T + 1) ω) (hmi.mul hmj) _ hbd
      rw [hht,
          integral_hit_split ν hRsq (integrable_consStream_inner ν (f := fun ω => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot (T + 1) ω * slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k R slot (T + 1) ω) (hmi.mul hmj) hbd)
            (C := ∫ ω', slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot T ω' *
              slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k R slot T ω' ∂(process ν))
            (fun z hz => by congr 1; funext ω'; simp [slotGrowMassWith, hlt, hz, consStream_zero, tailStream_consStream])]
      have hp_le : ν.real {z | hit R z} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h_hit_le : ∫ z in {z | hit R z}, ∫ ω',
          slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k R slot (T + 1) (consStream z ω') *
          slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k R slot (T + 1) (consStream z ω') ∂(process ν) ∂ν ≤
          ν.real {z | hit R z} * Mc := by
        rw [show ν.real {z | hit R z} * Mc = ∫ _ in {z | hit R z}, Mc ∂ν by rw [setIntegral_const, smul_eq_mul]]
        refine setIntegral_mono_on (integrable_consStream_inner ν (hmi.mul hmj) hbd).integrableOn
          (integrableOn_const (measure_ne_top ν _)) (measurableSet_hit_cell hRsq) fun z hz => ?_
        cases k with
        | zero =>
          by_cases hi : i = slot
          · have hj : j ≠ slot := fun h => hij (hi.trans h.symm)
            simp [slotGrowMassWith, hlt, show hit R z from hz, hj, consStream_zero]; exact hMc_nn
          · simp [slotGrowMassWith, hlt, show hit R z from hz, hi, consStream_zero]; exact hMc_nn
        | succ k' =>
          by_cases hcg : eGrowPr ν K δ m P k' R ≤ carvePr ν K δ m P R
          · by_cases hi : i = slot * 2 ^ (k' + 1)
            · have hj : j ≠ slot * 2 ^ (k' + 1) := fun h => hij (hi.trans h.symm)
              simp [slotGrowMassWith, hlt, show hit R z from hz, hcg, hj, consStream_zero]; exact hMc_nn
            · simp [slotGrowMassWith, hlt, show hit R z from hz, hcg, hi, consStream_zero]; exact hMc_nn
          · have hsplit_pair : ∀ c,
                (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P c (k' + 1) R slot (T + 1) (consStream z ω')) =
                fun ω' => (if h0 : 0 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P c k' (split R z)[0] (2 * slot) T ω' else 0 else 0) +
                  (if h1 : 1 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P c k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0) :=
              fun c => funext fun ω' => by simp [slotGrowMassWith, hlt, show hit R z from hz, hcg, consStream_zero, tailStream_consStream]
            have hlca_bd : ∀ (i' j' : ℕ),
                (h0 : 0 < (split R z).length) → (h1 : 1 < (split R z).length) →
                eps m ≤ vPr ν K δ m P k' (split R z)[0] → eps m ≤ vPr ν K δ m P k' (split R z)[1] →
                ∫ ω', slotGrowMassWith ν K δ m (WFin ν K δ m n) P i' k' (split R z)[0] (2 * slot) T ω' *
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P j' k' (split R z)[1] (2 * slot + 1) T ω' ∂(process ν) ≤ Mc := by
              intro i' j' h0 h1 hge0 hge1
              have hl2 : 2 ≤ (split R z).length := h1
              have ha12 : alive (add R (wall z 1)) ∧ alive (add R (wall z (-1))) := by
                by_contra h; push Not at h
                by_cases ha1 : alive (add R (wall z 1))
                · rw [split_eq_left hz ha1 (h ha1)] at hl2; simp at hl2
                · by_cases ha2 : alive (add R (wall z (-1)))
                  · rw [split_eq_right hz ha1 ha2] at hl2; simp at hl2
                  · rw [split_eq_nil hz ha1 ha2] at hl2; simp at hl2
              have hsp2 := split_eq_two hz ha12.1 ha12.2
              have h0eq : (split R z)[0] = add R (wall z 1) := by simp [hsp2]
              have h1eq : (split R z)[1] = add R (wall z (-1)) := by simp [hsp2]
              have hA0P : region (add R (wall z 1)) ⊆ region P := (region_add_subset R _).trans hRP
              have hA1P : region (add R (wall z (-1))) ⊆ region P := (region_add_subset R _).trans hRP
              have hdP : 0 < Metric.diam (region P) := diam_pos_of_hit hPsq (by obtain ⟨⟨x, hxR, hlt1⟩, ⟨y, hyR, hgt1⟩⟩ := hz; exact ⟨⟨x, hRP hxR, hlt1⟩, ⟨y, hRP hyR, hgt1⟩⟩)
              let a : Node := .grow n 0 P k' (add R (wall z 1)) 1
              let b : Node := .grow n 0 P k' (add R (wall z (-1))) 1
              have ha_ok : NodeOK ν K δ m P (region (add R (wall z 1))) (region (add R (wall z (-1)))) a :=
                ⟨zero_le_one, by omega, by rwa [← h0eq], hPsq, hA0P.trans hPsq, hA0P, Set.Subset.rfl, by simp, fun h => by omega, hdP, fun _ => rfl⟩
              have hb_ok : NodeOK ν K δ m P (region (add R (wall z (-1)))) (region (add R (wall z 1))) b :=
                ⟨zero_le_one, by omega, by rwa [← h1eq], hPsq, hA1P.trans hPsq, hA1P, Set.Subset.rfl, by simp, fun h => by omega, hdP, fun _ => rfl⟩
              have hdom : ∀ ω',
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P i' k' (split R z)[0] (2 * slot) T ω' *
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P j' k' (split R z)[1] (2 * slot + 1) T ω' ≤
                  nodeRunU ν K δ m a T ω' * nodeRunU ν K δ m b T ω' := fun ω' => by
                rw [h0eq, h1eq]
                exact mul_le_mul
                  ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω').trans
                    ((mass_le_nodeRunU ν K hK δ hδ m hgrow n 0 T).2 P _ k' ω' (by rwa [← h0eq]) hPsq (hA0P.trans hPsq)))
                  ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω').trans
                    ((mass_le_nodeRunU ν K hK δ hδ m hgrow n 0 T).2 P _ k' ω' (by rwa [← h1eq]) hPsq (hA1P.trans hPsq)))
                  (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω')
                  (nodeRunU_nonneg ν K hδ m zero_le_one T ω')
              have hi_l := integrable_of_bounded (process ν)
                ((measurable_slotGrowMassWith ν K hK δ hδ m (WFin ν K δ m n) hWm hPsq ((region_split_subset R z _ (List.getElem_mem h0)).trans hRsq) i' k' (2 * slot) T).mul
                 (measurable_slotGrowMassWith ν K hK δ hδ m (WFin ν K δ m n) hWm hPsq ((region_split_subset R z _ (List.getElem_mem h1)).trans hRsq) j' k' (2 * slot + 1) T))
                (fun ω' => by
                  show |slotGrowMassWith ν K δ m (WFin ν K δ m n) P i' k' (split R z)[0] (2 * slot) T ω' *
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j' k' (split R z)[1] (2 * slot + 1) T ω'| ≤ ((2 : ℝ) ^ k' * M) ^ 2
                  rw [abs_of_nonneg (mul_nonneg (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω')
                    (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω')), sq]
                  exact mul_le_mul
                    ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω').trans (growMassWith_le ν K δ m hM (WFin_le ν K δ m n) _ _ _ _ ω'))
                    ((slotGrowMassWith_le_growMassWith ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω').trans (growMassWith_le ν K δ m hM (WFin_le ν K δ m n) _ _ _ _ ω'))
                    (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω') (by positivity))
              have hi_r := integrable_of_bounded (process ν)
                ((measurable_nodeRunU ν K hK δ hδ m ha_ok T).mul (measurable_nodeRunU ν K hK δ hδ m hb_ok T))
                (fun ω' => by
                  show |nodeRunU ν K δ m a T ω' * nodeRunU ν K δ m b T ω'| ≤ ((2 : ℝ) ^ T * (1 * (Lam m * psi δ m 0 (m + 5)))) ^ 2
                  rw [abs_of_nonneg (mul_nonneg (nodeRunU_nonneg ν K hδ m zero_le_one T ω') (nodeRunU_nonneg ν K hδ m zero_le_one T ω')), sq]
                  exact mul_le_mul (nodeRunU_le ν K hδ m (Or.inl rfl) ha_ok T ω')
                    (nodeRunU_le ν K hδ m (Or.inr rfl) (by simpa only [neg_neg] using hb_ok) T ω')
                    (nodeRunU_nonneg ν K hδ m zero_le_one T ω') (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity))
              calc _ ≤ ∫ ω', nodeRunU ν K δ m a T ω' * nodeRunU ν K δ m b T ω' ∂(process ν) := integral_mono hi_l hi_r hdom
                _ ≤ nodeU ν K δ m a * nodeU ν K δ m b :=
                    supermartingale_T ν hoverlap K hK δ hδ m hgrow (Or.inl rfl) T ha_ok (by simpa only [neg_neg] using hb_ok)
                _ ≤ (1 * (Lam m * psi δ m 0 (m + 5))) * (1 * (Lam m * psi δ m 0 (m + 5))) :=
                    mul_le_mul (nodeU_le_top ν K hδ m ha_ok) (nodeU_le_top ν K hδ m hb_ok) (nodeU_nonneg ν K hδ m zero_le_one)
                      (by have := Lam_pos m; have := psi_pos hδ m 0 (m + 5); positivity)
                _ = Mc := by dsimp only [Mc]; ring
            by_cases hi0 : 2 * slot * 2 ^ k' ≤ i ∧ i < (2 * slot + 1) * 2 ^ k' <;>
            by_cases hj0 : 2 * slot * 2 ^ k' ≤ j ∧ j < (2 * slot + 1) * 2 ^ k'
            · have hni : ¬ ((2 * slot + 1) * 2 ^ k' ≤ i ∧ i < (2 * slot + 1 + 1) * 2 ^ k') := fun ⟨a, _⟩ => Nat.not_lt_of_ge a hi0.2
              have hnj : ¬ ((2 * slot + 1) * 2 ^ k' ≤ j ∧ j < (2 * slot + 1 + 1) * 2 ^ k') := fun ⟨a, _⟩ => Nat.not_lt_of_ge a hj0.2
              have hrew : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') *
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P j (k' + 1) R slot (T + 1) (consStream z ω')) =
                  fun ω' => if h0 : 0 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[0] (2 * slot) T ω' *
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[0] (2 * slot) T ω' else 0 else 0 := by
                funext ω'; simp only [congr_fun (hsplit_pair i) ω', congr_fun (hsplit_pair j) ω']
                have hzi : (if h1 : 1 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P i k' _ (2 * slot + 1) T ω' hni; rfl; rfl
                have hzj : (if h1 : 1 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P j k' _ (2 * slot + 1) T ω' hnj; rfl; rfl
                rw [hzi, hzj, add_zero, add_zero]; split_ifs <;> simp
              rw [hrew]; split_ifs with h0 hge0
              · have hAs := region_split_subset R z _ (List.getElem_mem h0)
                exact ih (hAs.trans hRsq) (hAs.trans hRP) k' (2 * slot) (by omega)
              all_goals simp; exact hMc_nn
            · have hni : ¬ ((2 * slot + 1) * 2 ^ k' ≤ i ∧ i < (2 * slot + 1 + 1) * 2 ^ k') := fun ⟨a, _⟩ => Nat.not_lt_of_ge a hi0.2
              have hrew : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') *
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P j (k' + 1) R slot (T + 1) (consStream z ω')) =
                  fun ω' => if h0 : 0 < (split R z).length then if h1 : 1 < (split R z).length then
                    if eps m ≤ vPr ν K δ m P k' (split R z)[0] then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                      slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[0] (2 * slot) T ω' *
                      slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[1] (2 * slot + 1) T ω'
                    else 0 else 0 else 0 else 0 := by
                funext ω'; simp only [congr_fun (hsplit_pair i) ω', congr_fun (hsplit_pair j) ω']
                have hzi : (if h1 : 1 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P i k' _ (2 * slot + 1) T ω' hni; rfl; rfl
                have hzj : (if h0 : 0 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[0] (2 * slot) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P j k' _ (2 * slot) T ω' hj0; rfl; rfl
                rw [hzi, hzj, add_zero, zero_add]; split_ifs <;> simp
              rw [hrew]; split_ifs with h0 h1 hge0 hge1
              · exact hlca_bd i j h0 h1 hge0 hge1
              all_goals simp; exact hMc_nn
            · have hnj : ¬ ((2 * slot + 1) * 2 ^ k' ≤ j ∧ j < (2 * slot + 1 + 1) * 2 ^ k') := fun ⟨a, _⟩ => Nat.not_lt_of_ge a hj0.2
              have hrew : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') *
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P j (k' + 1) R slot (T + 1) (consStream z ω')) =
                  fun ω' => if h0 : 0 < (split R z).length then if h1 : 1 < (split R z).length then
                    if eps m ≤ vPr ν K δ m P k' (split R z)[0] then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                      slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[0] (2 * slot) T ω' *
                      slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[1] (2 * slot + 1) T ω'
                    else 0 else 0 else 0 else 0 := by
                funext ω'; simp only [congr_fun (hsplit_pair i) ω', congr_fun (hsplit_pair j) ω']
                have hzi : (if h0 : 0 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[0] (2 * slot) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P i k' _ (2 * slot) T ω' hi0; rfl; rfl
                have hzj : (if h1 : 1 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P j k' _ (2 * slot + 1) T ω' hnj; rfl; rfl
                rw [hzi, hzj, zero_add, add_zero]; split_ifs <;> simp [mul_comm]
              rw [hrew]; split_ifs with h0 h1 hge0 hge1
              · exact hlca_bd j i h0 h1 hge0 hge1
              all_goals simp; exact hMc_nn
            · have hrew : (fun ω' => slotGrowMassWith ν K δ m (WFin ν K δ m n) P i (k' + 1) R slot (T + 1) (consStream z ω') *
                  slotGrowMassWith ν K δ m (WFin ν K δ m n) P j (k' + 1) R slot (T + 1) (consStream z ω')) =
                  fun ω' => if h1 : 1 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[1] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[1] (2 * slot + 1) T ω' *
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[1] (2 * slot + 1) T ω' else 0 else 0 := by
                funext ω'; simp only [congr_fun (hsplit_pair i) ω', congr_fun (hsplit_pair j) ω']
                have hzi : (if h0 : 0 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P i k' (split R z)[0] (2 * slot) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P i k' _ (2 * slot) T ω' hi0; rfl; rfl
                have hzj : (if h0 : 0 < (split R z).length then if eps m ≤ vPr ν K δ m P k' (split R z)[0] then
                    slotGrowMassWith ν K δ m (WFin ν K δ m n) P j k' (split R z)[0] (2 * slot) T ω' else 0 else 0) = 0 := by
                  split_ifs; exact slotGrowMassWith_zero_of_not_mem ν K δ m _ P j k' _ (2 * slot) T ω' hj0; rfl; rfl
                rw [hzi, hzj, zero_add, zero_add]; split_ifs <;> simp
              rw [hrew]; split_ifs with h1 hge1
              · have hAs := region_split_subset R z _ (List.getElem_mem h1)
                exact ih (hAs.trans hRsq) (hAs.trans hRP) k' (2 * slot + 1) (by omega)
              all_goals simp; exact hMc_nn
      have h_ih := ih hRsq hRP k slot hk
      nlinarith [measureReal_nonneg (μ := ν) (s := {z | hit R z})]

lemma slot_cross_bound_T (ν : Measure Draw) [IsProbabilityMeasure ν]
    (hoverlap : ∀ P Q : Cell, region P ⊆ region square → region Q ⊆ region square →
      0 < Metric.diam (region Q) → Metric.diam (region P) ≤ Metric.diam (region Q) →
      ∀ x ∈ region P, ∀ y ∈ region Q,
      dist x y * ν.real {z | hit P z ∧ hit Q z} ≤
        320000 * Metric.diam (region P) * ν.real {z | hit Q z})
    (K : Set Cell) (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    {P : Cell} (hPsq : region P ⊆ region square) {i j : ℕ} (hij : i ≠ j) (T : ℕ) :
    ∫ ω, XFin ν K δ m n P i T ω * XFin ν K δ m n P j T ω ∂(process ν) ≤
      (Lam m * psi δ m 0 (m + 5) / 2) ^ 2 := by
  by_cases hv : 2 ≤ vPr ν K δ m P m P
  · have hrew : (fun ω => XFin ν K δ m n P i T ω * XFin ν K δ m n P j T ω) =
        fun ω => ((vPr ν K δ m P m P)⁻¹) ^ 2 *
          (slotGrowMassWith ν K δ m (WFin ν K δ m n) P i m P 0 T ω *
           slotGrowMassWith ν K δ m (WFin ν K δ m n) P j m P 0 T ω) := by
      funext ω; simp only [XFin, hv, if_true]; ring
    rw [hrew, integral_const_mul]
    have hinv_le : ((vPr ν K δ m P m P)⁻¹) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (by simpa using inv_anti₀ (by norm_num) hv) 2
    have hcore := slot_cross_bound_core ν hoverlap K hK δ hδ m n hgrow hPsq hPsq Set.Subset.rfl hij m 0 T le_rfl
    calc ((vPr ν K δ m P m P)⁻¹) ^ 2 * ∫ ω, _ ∂(process ν)
        ≤ (1 / 2 : ℝ) ^ 2 * (Lam m * psi δ m 0 (m + 5)) ^ 2 :=
          mul_le_mul hinv_le hcore
            (integral_nonneg fun ω => mul_nonneg (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω)
              (slotGrowMassWith_nonneg ν K δ m (WFin_nonneg ν K δ m n) _ _ _ _ _ _ ω)) (by positivity)
      _ = (Lam m * psi δ m 0 (m + 5) / 2) ^ 2 := by ring
  · simp [XFin, hv]; exact sq_nonneg _

end CrossTerm

/-! ### Section 6: Monotone Limits `W_lim`, `X_lim`, Supremum `B`, and Final Assembly -/

section LimitsAndAssembly

def WLim (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (ω : Stream) : ℝ :=
  ⨆ T : ℕ, WFin ν K δ m n P T ω

def XLim (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i : ℕ) (ω : Stream) : ℝ :=
  ⨆ T : ℕ, XFin ν K δ m n P i T ω

lemma WLim_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (ω : Stream) :
    0 ≤ WLim ν K δ m n P ω :=
  Real.iSup_nonneg fun T => WFin_nonneg ν K δ m n P T ω

lemma WLim_le (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (ω : Stream) :
    WLim ν K δ m n P ω ≤ ((2 : ℝ) ^ m) ^ n :=
  ciSup_le fun T => WFin_le ν K δ m n P T ω

lemma tendsto_WFin_WLim (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (ω : Stream) :
    Filter.Tendsto (fun T => WFin ν K δ m n P T ω) Filter.atTop (nhds (WLim ν K δ m n P ω)) :=
  tendsto_atTop_ciSup (fun a b hab => WFin_mono ν K δ m n P hab ω)
    ⟨((2 : ℝ) ^ m) ^ n, by rintro _ ⟨T, rfl⟩; exact WFin_le ν K δ m n P T ω⟩

lemma XLim_nonneg (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i : ℕ) (ω : Stream) :
    0 ≤ XLim ν K δ m n P i ω :=
  Real.iSup_nonneg fun T => XFin_nonneg ν K δ m n P i T ω

lemma XLim_le (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i : ℕ) (ω : Stream) :
    XLim ν K δ m n P i ω ≤ ((2 : ℝ) ^ m) ^ (n + 1) :=
  ciSup_le fun T => XFin_le ν K δ m n P i T ω

lemma tendsto_XFin_XLim (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (i : ℕ) (ω : Stream) :
    Filter.Tendsto (fun T => XFin ν K δ m n P i T ω) Filter.atTop (nhds (XLim ν K δ m n P i ω)) :=
  tendsto_atTop_ciSup (fun a b hab => XFin_mono ν K δ m n P i hab ω)
    ⟨((2 : ℝ) ^ m) ^ (n + 1), by rintro _ ⟨T, rfl⟩; exact XFin_le ν K δ m n P i T ω⟩

lemma measurable_WLim (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ) {P : Cell} (hP : region P ⊆ region square) :
    Measurable (WLim ν K δ m n P) :=
  Measurable.iSup fun T => measurable_WFin ν K hK δ hδ m n hP T

lemma measurable_XLim (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m n : ℕ) {P : Cell} (hP : region P ⊆ region square) (i : ℕ) :
    Measurable (XLim ν K δ m n P i) :=
  Measurable.iSup fun T => measurable_XFin ν K hK δ hδ m n hP i T

lemma sum_XLim_eq_WLim (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (P : Cell) (ω : Stream) :
    ∑ i ∈ Finset.range (2 ^ m), XLim ν K δ m n P i ω = WLim ν K δ m (n + 1) P ω := by
  have hl : Filter.Tendsto (fun T => ∑ i ∈ Finset.range (2 ^ m), XFin ν K δ m n P i T ω) Filter.atTop
      (nhds (∑ i ∈ Finset.range (2 ^ m), XLim ν K δ m n P i ω)) :=
    tendsto_finset_sum _ fun i _ => tendsto_XFin_XLim ν K δ m n P i ω
  have hr : Filter.Tendsto (fun T => WFin ν K δ m (n + 1) P T ω) Filter.atTop (nhds (WLim ν K δ m (n + 1) P ω)) :=
    tendsto_WFin_WLim ν K δ m (n + 1) P ω
  have heq : (fun T => ∑ i ∈ Finset.range (2 ^ m), XFin ν K δ m n P i T ω) =
      fun T => WFin ν K δ m (n + 1) P T ω := funext fun T => sum_XFin_eq_WFin ν K δ m n P T ω
  rw [heq] at hl; exact tendsto_nhds_unique hl hr

lemma integral_WLim_eq_one (ν : Measure Draw) [IsProbabilityMeasure ν] (K : Set Cell)
    (hK : MeasurableSet K) (δ : ℝ) (hδ : 0 < δ) (m : ℕ)
    (hgrow : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P)
    (n : ℕ) {P : Cell} (hPK : P ∈ K) (hPsq : region P ⊆ region square) :
    ∫ ω, WLim ν K δ m n P ω ∂(process ν) = 1 := by
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  have h1 := tendsto_integral_of_dominated_convergence (fun _ => ((2 : ℝ) ^ m) ^ n)
    (fun T => (measurable_WFin ν K hK δ hδ m n hPsq T).aestronglyMeasurable)
    (integrable_const (μ := process ν) _)
    (fun T => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (WFin_nonneg ν K δ m n P T ω)]
      exact WFin_le ν K δ m n P T ω)
    (ae_of_all _ fun ω => tendsto_WFin_WLim ν K δ m n P ω)
  have h2 := tendsto_integral_WFin ν K hK δ hδ m hgrow n P hPK hPsq
  exact tendsto_nhds_unique h1 h2

lemma WLim_mem_live (ν : Measure Draw) (K : Set Cell) (δ : ℝ) (m n : ℕ) (ω : Stream)
    (hne : WLim ν K δ m n square ω ≠ 0) : ω ∈ live n := by
  have hpos : 0 < WLim ν K δ m n square ω := lt_of_le_of_ne (WLim_nonneg ν K δ m n square ω) (Ne.symm hne)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, 0 < WFin ν K δ m n square T ω := by
    by_contra h; push Not at h
    have : WLim ν K δ m n square ω ≤ 0 := ciSup_le h
    linarith
  have hres := WFin_live ν K δ m n square T ω ω 0 (fun t => by simp) (by simp [cells]) hT
  simpa [live] using hres

lemma h2_proof : OMA.R_mo_95052_R1.H2 := by
  intro ν hν hoverlap K δ m hK hsqK hδ hgrow
  have : IsProbabilityMeasure (process ν) := by unfold process; infer_instance
  have hgrow' : ∀ P ∈ K, 3 ≤ vRaw ν K δ P m P := fun P hPK => by
    rw [vRaw_eq_grow_iter]
    have hu4 : ∀ R, uRaw ν K δ P R 4 R = carveRaw ν K δ P R := fun R => rfl
    have hstep_eq : (fun v R => max (uRaw ν K δ P R 4 R) (∫ z, (List.map v (split R z)).sum ∂ProbabilityTheory.cond ν {z | hit R z})) =
        (fun v R => max (carveRaw ν K δ P R) (∫ z, (List.map v (split R z)).sum ∂ProbabilityTheory.cond ν {z | hit R z})) := by
      funext v R; rw [hu4 R]
    have heq_f : (fun R => uRaw ν K δ P R 4 R) = carveRaw ν K δ P := funext hu4
    have hcarve_eq : carveRaw ν K δ P = fun R => (fun u R => (fun R f => ∫ z, f (split R z) ∂ProbabilityTheory.cond ν {z | hit R z}) R
        fun l => List.foldr (fun A b => max (u A) b) 0 l)^[4]
        (fun A => if A ∈ K ∧ 2 * Metric.diam (region A) ≤ Metric.diam (region P) ∧
          ∀ x ∈ region A, ∀ y ∉ region R, δ * Metric.diam (region P) ≤ dist x y then 1 else 0) R := by
      funext R
      have hbase : baseCarve K δ P R = fun A => if A ∈ K ∧ 2 * Metric.diam (region A) ≤ Metric.diam (region P) ∧
          ∀ x ∈ region A, ∀ y ∉ region R, δ * Metric.diam (region P) ≤ dist x y then 1 else 0 := by
        funext A; dsimp only [baseCarve, goodChild]
        by_cases h : A ∈ K ∧ 2 * Metric.diam (region A) ≤ Metric.diam (region P) ∧
          ∀ x ∈ region A, ∀ y ∉ region R, δ * Metric.diam (region P) ≤ dist x y <;> simp [h]
      change (pickRaw ν)^[4] (baseCarve K δ P R) R = (pickRaw ν)^[4] _ R
      rw [hbase]
    change 3 ≤ (fun v R => max (uRaw ν K δ P R 4 R) (∫ z, (List.map v (split R z)).sum ∂ProbabilityTheory.cond ν {z | hit R z}))^[m] (fun R => uRaw ν K δ P R 4 R) P
    rw [hstep_eq, heq_f]
    convert hgrow P hPK using 2
    funext v R; exact congr_arg (max · _) (congr_fun hcarve_eq R)
  let μ := process ν
  let K0 : Set Cell := {P : Cell | P ∈ K ∧ region P ⊆ region square}
  have hsqK0 : square ∈ K0 := ⟨hsqK, Set.Subset.rfl⟩
  let W_fn : ℕ → Stream → ℝ := fun n ω => WLim ν K δ m n square ω
  let B : ℕ → ℝ := fun n => sSup ((fun P => ∫ ω, WLim ν K δ m n P ω ^ 2 ∂μ) '' K0)
  have hB_bdd : ∀ n, BddAbove ((fun P => ∫ ω, WLim ν K δ m n P ω ^ 2 ∂μ) '' K0) := fun n =>
    ⟨(((2 : ℝ) ^ m) ^ n) ^ 2, by
      rintro _ ⟨P, hP, rfl⟩
      have hi := integrable_of_bounded μ ((measurable_WLim ν K hK δ hδ m n hP.2).pow_const 2)
        (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (WLim_nonneg ν K δ m n P ω) (WLim_le ν K δ m n P ω) 2)
      calc ∫ ω, WLim ν K δ m n P ω ^ 2 ∂μ ≤ ∫ _, (((2 : ℝ) ^ m) ^ n) ^ 2 ∂μ :=
            integral_mono hi (integrable_const _) fun ω => pow_le_pow_left₀ (WLim_nonneg ν K δ m n P ω) (WLim_le ν K δ m n P ω) 2
        _ = (((2 : ℝ) ^ m) ^ n) ^ 2 := by simp⟩
  have hB_ne : ∀ n, ((fun P => ∫ ω, WLim ν K δ m n P ω ^ 2 ∂μ) '' K0).Nonempty :=
    fun n => ⟨_, square, hsqK0, rfl⟩
  have hB_nn : ∀ n, 0 ≤ B n := fun n =>
    (integral_nonneg fun ω => sq_nonneg (WLim ν K δ m n square ω)).trans (le_csSup (hB_bdd n) ⟨square, hsqK0, rfl⟩)
  have hB_le : ∀ n P, P ∈ K0 → ∫ ω, WLim ν K δ m n P ω ^ 2 ∂μ ≤ B n :=
    fun n P hP => le_csSup (hB_bdd n) ⟨P, hP, rfl⟩
  have hB_fin_le : ∀ n P, P ∈ K0 → ∀ T, ∫ ω, WFin ν K δ m n P T ω ^ 2 ∂μ ≤ B n := fun n P hP T => by
    have hi1 := integrable_of_bounded μ ((measurable_WFin ν K hK δ hδ m n hP.2 T).pow_const 2)
      (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (WFin_nonneg ν K δ m n P T ω) (WFin_le ν K δ m n P T ω) 2)
    have hi2 := integrable_of_bounded μ ((measurable_WLim ν K hK δ hδ m n hP.2).pow_const 2)
      (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (WLim_nonneg ν K δ m n P ω) (WLim_le ν K δ m n P ω) 2)
    refine (integral_mono hi1 hi2 fun ω => ?_).trans (hB_le n P hP)
    exact pow_le_pow_left₀ (WFin_nonneg ν K δ m n P T ω)
      (le_ciSup ⟨((2 : ℝ) ^ m) ^ n, by rintro _ ⟨t, rfl⟩; exact WFin_le ν K δ m n P t ω⟩ T) 2
  have hP_choice : ∀ n, ∃ P ∈ K0, B (n + 1) ≤ ∫ ω, WLim ν K δ m (n + 1) P ω ^ 2 ∂μ + 1 := fun n => by
    have hlt : B (n + 1) - 1 < B (n + 1) := by linarith
    obtain ⟨y, ⟨P, hP, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hB_ne (n + 1)) hlt
    exact ⟨P, hP, by linarith⟩
  choose Pseq hPseq_mem hPseq_max using hP_choice
  let X_fn : ℕ → ℕ → Stream → ℝ := fun n i ω => XLim ν K δ m n (Pseq n) i ω
  let C0 : ℝ := (Lam m * psi δ m 0 (m + 5) / 2) ^ 2
  refine ⟨W_fn, B, X_fn, 2 ^ m, C0, 0, sq_nonneg _, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- B 0 ≤ 1
    refine csSup_le (hB_ne 0) ?_
    rintro _ ⟨P, _, rfl⟩
    simp [WLim, WFin]
  · -- Integrable (W n)
    intro n
    exact integrable_of_bounded μ (measurable_WLim ν K hK δ hδ m n Set.Subset.rfl)
      (fun ω => by rw [abs_of_nonneg (WLim_nonneg ν K δ m n square ω)]; exact WLim_le ν K δ m n square ω)
  · -- Integrable (W n ^ 2)
    intro n
    exact integrable_of_bounded μ ((measurable_WLim ν K hK δ hδ m n Set.Subset.rfl).pow_const 2)
      (fun ω => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (WLim_nonneg ν K δ m n square ω) (WLim_le ν K δ m n square ω) 2)
  · -- Mean = 1
    intro n; exact integral_WLim_eq_one ν K hK δ hδ m hgrow' n hsqK Set.Subset.rfl
  · -- Support in live n
    intro n; exact ae_of_all _ fun ω hne => WLim_mem_live ν K δ m n ω hne
  · -- ∫ W n ^ 2 ≤ B n
    intro n; exact hB_le n square hsqK0
  · -- Integrable (X n i * X n j)
    intro n i j
    have hPsq := (hPseq_mem n).2
    exact integrable_of_bounded μ ((measurable_XLim ν K hK δ hδ m n hPsq i).mul (measurable_XLim ν K hK δ hδ m n hPsq j))
      (fun ω => by
        rw [abs_of_nonneg (mul_nonneg (XLim_nonneg ν K δ m n _ i ω) (XLim_nonneg ν K δ m n _ j ω))]
        exact mul_le_mul (XLim_le ν K δ m n _ i ω) (XLim_le ν K δ m n _ j ω) (XLim_nonneg ν K δ m n _ j ω) (by positivity))
  · -- B (n + 1) ≤ ∫ (∑ X n i)^2 + 1
    intro n
    have heq : (fun ω => (∑ i ∈ Finset.range (2 ^ m), X_fn n i ω) ^ 2) =
        fun ω => WLim ν K δ m (n + 1) (Pseq n) ω ^ 2 :=
      funext fun ω => by rw [sum_XLim_eq_WLim]
    rw [heq]; exact hPseq_max n
  · -- Diagonal bound: ∑ ∫ X n i ^ 2 ≤ B n * (2 / 3)
    intro n
    have hPsq := (hPseq_mem n).2
    have hlim : Filter.Tendsto (fun T => ∑ i ∈ Finset.range (2 ^ m), ∫ ω, XFin ν K δ m n (Pseq n) i T ω ^ 2 ∂μ)
        Filter.atTop (nhds (∑ i ∈ Finset.range (2 ^ m), ∫ ω, X_fn n i ω ^ 2 ∂μ)) := by
      refine tendsto_finset_sum _ fun i _ => ?_
      exact tendsto_integral_of_dominated_convergence (fun _ => (((2 : ℝ) ^ m) ^ (n + 1)) ^ 2)
        (fun T => ((measurable_XFin ν K hK δ hδ m n hPsq i T).pow_const 2).aestronglyMeasurable)
        (integrable_const _)
        (fun T => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (XFin_nonneg ν K δ m n _ i T ω) (XFin_le ν K δ m n _ i T ω) 2)
        (ae_of_all _ fun ω => (tendsto_XFin_XLim ν K δ m n (Pseq n) i ω).pow 2)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun T =>
      sum_XFin_sq_le ν K hK δ hδ m n (hB_nn n) (fun A hAK hAsq t => hB_fin_le n A ⟨hAK, hAsq⟩ t) hPsq T)
  · -- Off-diagonal bound: ∫ X n i * X n j ≤ C0 * ∏ (1 + 0 * (1/2)^k)
    intro n i j hij
    have hPsq := (hPseq_mem n).2
    simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one]
    have hlim : Filter.Tendsto (fun T => ∫ ω, XFin ν K δ m n (Pseq n) i T ω * XFin ν K δ m n (Pseq n) j T ω ∂μ)
        Filter.atTop (nhds (∫ ω, X_fn n i ω * X_fn n j ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (((2 : ℝ) ^ m) ^ (n + 1)) ^ 2)
        (fun T => ((measurable_XFin ν K hK δ hδ m n hPsq i T).mul (measurable_XFin ν K hK δ hδ m n hPsq j T)).aestronglyMeasurable)
        (integrable_const _)
        (fun T => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (XFin_nonneg ν K δ m n _ i T ω) (XFin_nonneg ν K δ m n _ j T ω)), sq]
          exact mul_le_mul (XFin_le ν K δ m n _ i T ω) (XFin_le ν K δ m n _ j T ω) (XFin_nonneg ν K δ m n _ j T ω) (by positivity))
        (ae_of_all _ fun ω => (tendsto_XFin_XLim ν K δ m n (Pseq n) i ω).mul (tendsto_XFin_XLim ν K δ m n (Pseq n) j ω))
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun T =>
      slot_cross_bound_T ν hoverlap K hK δ hδ m n hgrow' hPsq hij T)

end LimitsAndAssembly

end
end Mo95052H2

theorem OMA.solution : OMA.R_mo_95052_R1.H2 := Mo95052H2.h2_proof

