import OMAStatements.S_mo_317026
import Mathlib

/-! ## Part A: crossing-free continuous drawings become polygonal chains

The definitions `pseg`, `poseg`, `toProd`, `chainUnion`, `IsSimpleChain`, the helper lemmas of this
part and the body of `planar_chains` are copied (index type generalized from `ℕ`, conclusion changed
to return the chains) from the accepted proof
`proofs/Erdos604.erdos_604.variants.average.R2.H2.R1.H1.R1.H1.lean` on Left to Solve
(Part 4, `planar_curveDrawing_bound`: radial balls around vertices, uniform-continuity sampling and
loop erasure). Credit: the authors of that file (Erdos604 crossing-lemma development).
-/

namespace OMA.Kast317026

open scoped Classical

/-- Closed line segment between two points in `ℝ × ℝ`. -/
def pseg (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)}

/-- Open line segment between two points in `ℝ × ℝ`. -/
def poseg (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)}

/-- A continuous curve drawing indexed by a finite set of edges. -/
structure CurveDrawing {ι : Type*} (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ι) where
  γ : ι → C(unitInterval, EuclideanSpace ℝ (Fin 2))
  hinj : ∀ i ∈ E, Function.Injective (γ i)
  h0 : ∀ i ∈ E, γ i 0 ∈ A
  h1 : ∀ i ∈ E, γ i 1 ∈ A
  hint : ∀ i ∈ E, ∀ t : unitInterval, 0 < t → t < 1 → γ i t ∉ A

lemma curveDrawing_ends_ne {ι : Type*} {A : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset ι}
    (D : CurveDrawing A E) {i : ι} (hi : i ∈ E) : D.γ i 0 ≠ D.γ i 1 :=
  fun h => zero_ne_one (D.hinj i hi h)

/- ### Part 4: Planar Curve Drawing → Simple Polygonal Drawing (`planar_curveDrawing_bound`) -/

def toProd (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

lemma toProd_inj : Function.Injective toProd := by
  intro x y h
  have h0 : x 0 = y 0 := congrArg Prod.fst h
  have h1 : x 1 = y 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact h0
  · exact h1

def seg2 (a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • a + t • b}

def oseg2 (a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = (1 - t) • a + t • b}

lemma mem_pseg_toProd {a b x : EuclideanSpace ℝ (Fin 2)} :
    toProd x ∈ pseg (toProd a) (toProd b) ↔ x ∈ seg2 a b := by
  constructor
  · rintro ⟨t, ht0, ht1, h⟩
    refine ⟨t, ht0, ht1, toProd_inj ?_⟩
    rw [h]; apply Prod.ext <;> simp [toProd]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    apply Prod.ext <;> simp [toProd]

lemma mem_poseg_toProd {a b x : EuclideanSpace ℝ (Fin 2)} :
    toProd x ∈ poseg (toProd a) (toProd b) ↔ x ∈ oseg2 a b := by
  constructor
  · rintro ⟨t, ht0, ht1, h⟩
    refine ⟨t, ht0, ht1, toProd_inj ?_⟩
    rw [h]; apply Prod.ext <;> simp [toProd]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    apply Prod.ext <;> simp [toProd]

lemma toProd_surj (p : ℝ × ℝ) : ∃ x : EuclideanSpace ℝ (Fin 2), toProd x = p := by
  refine ⟨!₂[p.1, p.2], ?_⟩
  apply Prod.ext <;> simp [toProd]

lemma isCompact_seg2 (a b : EuclideanSpace ℝ (Fin 2)) : IsCompact (seg2 a b) := by
  have heq : seg2 a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [seg2, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, rfl⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, rfl⟩
  rw [heq]
  exact isCompact_Icc.image (by fun_prop)

lemma dist_seg2_le {a b p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (ha : dist a p ≤ r) (hb : dist b p ≤ r) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ seg2 a b) :
    dist x p ≤ r := by
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  rw [dist_eq_norm] at ha hb ⊢
  have heq : (1 - t) • a + t • b - p = (1 - t) • (a - p) + t • (b - p) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [heq]
  calc ‖(1 - t) • (a - p) + t • (b - p)‖
      ≤ ‖(1 - t) • (a - p)‖ + ‖t • (b - p)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - p‖ + t * ‖b - p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * r + t * r := by nlinarith
    _ = r := by ring

lemma radial_seg2_dist_eq {w a x : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (ha : dist a w = δ) (hx : x ∈ seg2 w a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • w + t • a ∧ dist x w = t * δ := by
  rcases hx with ⟨t, ht0, ht1, rfl⟩
  refine ⟨t, ht0, ht1, rfl, ?_⟩
  rw [dist_eq_norm] at ha ⊢
  have heq : (1 - t) • w + t • a - w = t • (a - w) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [heq, norm_smul, Real.norm_of_nonneg ht0, ha]

lemma radial_seg2_inter {w a b x : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : 0 < δ) (ha : dist a w = δ) (hb : dist b w = δ) (hab : a ≠ b)
    (hx1 : x ∈ seg2 w a) (hx2 : x ∈ seg2 w b) : x = w := by
  obtain ⟨t, ht0, ht1, hxt, hdt⟩ := radial_seg2_dist_eq ha hx1
  obtain ⟨s, hs0, hs1, hxs, hds⟩ := radial_seg2_dist_eq hb hx2
  have hts : t = s := by nlinarith
  subst hts
  by_cases ht : t = 0
  · subst ht; rw [hxt]; simp
  · exfalso
    have hdiff : t • (a - w) = t • (b - w) := by
      have h1 : (1 - t) • w + t • a - w = t • (a - w) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      have h2 : (1 - t) • w + t • b - w = t • (b - w) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [← h1, ← h2, ← hxt, ← hxs]
    have hsub : a - w = b - w := smul_right_injective _ ht hdiff
    exact hab (sub_left_injective hsub)

lemma radial_seg2_sphere_eq {w a x : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : 0 < δ) (ha : dist a w = δ) (hx : x ∈ seg2 w a) (hdx : dist x w = δ) : x = a := by
  obtain ⟨t, ht0, ht1, hxt, hdt⟩ := radial_seg2_dist_eq ha hx
  have ht1' : t = 1 := by nlinarith
  subst ht1'; rw [hxt]; simp

lemma exists_pos_dist_of_disjoint_compact
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, d ≤ dist x y := by
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2) :=
        continuous_fst.dist continuous_snd
      obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ :=
        (hK₁.prod hK₂).exists_isMinOn (h1.prod h2) hcont.continuousOn
      have hne : x₀ ≠ y₀ := fun h => by
        subst h
        exact Set.disjoint_left.mp hdisj hmem.1 hmem.2
      refine ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => ?_⟩
      exact isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      subst h2; exact ⟨1, one_pos, fun _ _ _ hy => hy.elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    subst h1; exact ⟨1, one_pos, fun _ hx => hx.elim⟩

/- #### Loop erasure on polygonal chains in `ℝ × ℝ` -/

def chainUnion (L : List (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | ∃ (k : ℕ) (hk : k + 1 < L.length), x ∈ pseg (L[k]'(by omega)) (L[k + 1]'hk)}

def IsSimpleChain (L : List (ℝ × ℝ)) : Prop :=
  2 ≤ L.length ∧
  L.Nodup ∧
  (∀ (k₁ : ℕ) (h1 : k₁ + 1 < L.length) (k₂ : ℕ) (h2 : k₂ + 1 < L.length), k₁ ≠ k₂ →
    poseg (L[k₁]'(by omega)) (L[k₁ + 1]'h1) ∩ pseg (L[k₂]'(by omega)) (L[k₂ + 1]'h2) = ∅) ∧
  (∀ (k : ℕ) (hk : k + 1 < L.length) (r : ℝ × ℝ), r ∈ L →
    r ∉ poseg (L[k]'(by omega)) (L[k + 1]'hk))

lemma pseg_sub_of_mem {a b c : ℝ × ℝ} (hc : c ∈ pseg a b) :
    pseg a c ⊆ pseg a b ∧ pseg c b ⊆ pseg a b := by
  rcases hc with ⟨t, ht0, ht1, rfl⟩
  constructor
  · rintro x ⟨s, hs0, hs1, rfl⟩
    refine ⟨s * t, by nlinarith, by nlinarith, ?_⟩
    apply Prod.ext <;> dsimp only <;> ring
  · rintro x ⟨s, hs0, hs1, rfl⟩
    refine ⟨(1 - s) * t + s, by nlinarith, by nlinarith, ?_⟩
    apply Prod.ext <;> dsimp only <;> ring

lemma poseg_subset_pseg {a b : ℝ × ℝ} : poseg a b ⊆ pseg a b :=
  fun _ ⟨t, h0, h1, hx⟩ => ⟨t, h0.le, h1.le, hx⟩

lemma poseg_adj_collinear {a b c p : ℝ × ℝ} (hac : a ≠ c)
    (hp1 : p ∈ poseg a b) (hp2 : p ∈ poseg b c) :
    a ∈ poseg b c ∨ c ∈ poseg a b := by
  rcases hp1 with ⟨t, ht0, ht1, hp1⟩
  rcases hp2 with ⟨s, hs0, hs1, hp2⟩
  have heq : ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) =
             ((1 - s) * b.1 + s * c.1, (1 - s) * b.2 + s * c.2) := hp1.symm.trans hp2
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  rcases lt_trichotomy (1 - t) s with hlt | heqts | hgt
  · right
    refine ⟨1 - (1 - t) / s, by rw [sub_pos, div_lt_one hs0]; exact hlt,
      by have : 0 < (1 - t) / s := div_pos (by linarith) hs0; linarith, ?_⟩
    apply Prod.ext <;> dsimp only
    · field_simp [hs0.ne']; linarith
    · field_simp [hs0.ne']; linarith
  · exfalso
    apply hac
    rw [← heqts] at h1 h2
    apply Prod.ext
    · have : (1 - t) * a.1 = (1 - t) * c.1 := by linarith
      exact mul_left_cancel₀ (by linarith) this
    · have : (1 - t) * a.2 = (1 - t) * c.2 := by linarith
      exact mul_left_cancel₀ (by linarith) this
  · left
    have hpos : 0 < 1 - t := by linarith
    refine ⟨s / (1 - t), div_pos hs0 hpos, (div_lt_one hpos).mpr hgt, ?_⟩
    apply Prod.ext <;> dsimp only
    · field_simp [hpos.ne']; linarith
    · field_simp [hpos.ne']; linarith

lemma exists_simple_chain :
    ∀ (n : ℕ) (L : List (ℝ × ℝ)), L.length = n → (hge2 : 2 ≤ L.length) →
      L[0]'(by omega) ≠ L[L.length - 1]'(by omega) →
      ∃ L' : List (ℝ × ℝ), IsSimpleChain L' ∧
        ∃ (h0 : 0 < L'.length) (h1 : L'.length - 1 < L'.length),
          L'[0]'h0 = L[0]'(by omega) ∧
          L'[L'.length - 1]'h1 = L[L.length - 1]'(by omega) ∧
          chainUnion L' ⊆ chainUnion L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hLen hge2 hne
    -- Case 1: L has a duplicate vertex
    by_cases hnd : L.Nodup
    · -- Case 2: some vertex of L lies on an open segment of L
      by_cases hv : ∃ (k : ℕ) (hk : k + 1 < L.length) (b : ℕ) (hb : b < L.length),
          L[b]'hb ∈ poseg (L[k]'(by omega)) (L[k + 1]'hk)
      · obtain ⟨k, hk, b, hb, hmem⟩ := hv
        have hne_k : L[k]'(by omega) ≠ L[k + 1]'hk := fun h => by
          have := hnd.getElem_inj_iff.mp h; omega
        have hbk : b ≠ k := by
          rintro rfl
          rcases hmem with ⟨t, ht0, _, heq⟩
          apply hne_k; apply Prod.ext
          · have h1 := congrArg Prod.fst heq; dsimp only at h1; nlinarith
          · have h2 := congrArg Prod.snd heq; dsimp only at h2; nlinarith
        have hbk1 : b ≠ k + 1 := by
          rintro rfl
          rcases hmem with ⟨t, _, ht1, heq⟩
          apply hne_k; apply Prod.ext
          · have h1 := congrArg Prod.fst heq; dsimp only at h1; nlinarith
          · have h2 := congrArg Prod.snd heq; dsimp only at h2; nlinarith
        rcases lt_or_gt_of_ne hbk with hlt | hgt
        · -- b < k: shortcut L[b] directly to L[k + 1]
          let L₁ := L.take (b + 1) ++ L.drop (k + 1)
          have hlen1 : L₁.length = b + 1 + (L.length - (k + 1)) := by
            simp [L₁, Nat.min_eq_left (by omega : b + 1 ≤ L.length)]
          have hlt_len : L₁.length < n := by omega
          have hge2_1 : 2 ≤ L₁.length := by omega
          have hget1 : ∀ (m : ℕ) (hm : m < L₁.length),
              L₁[m]'hm = if h : m ≤ b then L[m]'(by omega) else L[m + (k - b)]'(by omega) := by
            intro m hm
            dsimp only [L₁]
            rw [List.getElem_append]
            have htl : (L.take (b + 1)).length = b + 1 := by simp [Nat.min_eq_left (by omega : b + 1 ≤ L.length)]
            split_ifs with h1 h2
            · simp
            · omega
            · omega
            · simp only [List.getElem_drop, htl]; congr 1; omega
          have h0_1 : L₁[0]'(by omega) = L[0]'(by omega) := by
            rw [hget1 0 (by omega)]; simp
          have hlast_1 : L₁[L₁.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
            rw [hget1 (L₁.length - 1) (by omega)]
            rw [dif_neg (by omega)]; congr 1; omega
          have hsub1 : chainUnion L₁ ⊆ chainUnion L := by
            rintro x ⟨m, hm, hx⟩
            rw [hget1 m (by omega), hget1 (m + 1) hm] at hx
            by_cases hmb : m < b
            · rw [dif_pos (by omega), dif_pos (by omega)] at hx
              exact ⟨m, by omega, hx⟩
            · by_cases hmeq : m = b
              · rw [dif_pos (by omega), dif_neg (by omega)] at hx
                have hidx : m + 1 + (k - b) = k + 1 := by omega
                have hx' : x ∈ pseg (L[b]'hb) (L[k + 1]'hk) := by
                  convert hx using 2; simp [hmeq]; congr 1; exact hidx.symm
                exact ⟨k, hk, (pseg_sub_of_mem (poseg_subset_pseg hmem)).2 hx'⟩
              · rw [dif_neg (by omega), dif_neg (by omega)] at hx
                refine ⟨m + (k - b), by omega, ?_⟩
                convert hx using 2; congr 1; omega
          obtain ⟨L', hS, h0', h1', he0, he1, hsub⟩ :=
            ih L₁.length hlt_len L₁ rfl hge2_1 (by rw [h0_1, hlast_1]; exact hne)
          exact ⟨L', hS, h0', h1', he0.trans h0_1, he1.trans hlast_1, hsub.trans hsub1⟩
        · -- k + 1 < b: shortcut L[k] directly to L[b]
          have hgt1 : k + 1 < b := by omega
          let L₁ := L.take (k + 1) ++ L.drop b
          have hlen1 : L₁.length = k + 1 + (L.length - b) := by
            simp [L₁, Nat.min_eq_left (by omega : k + 1 ≤ L.length)]
          have hlt_len : L₁.length < n := by omega
          have hge2_1 : 2 ≤ L₁.length := by omega
          have hget1 : ∀ (m : ℕ) (hm : m < L₁.length),
              L₁[m]'hm = if h : m ≤ k then L[m]'(by omega) else L[m + (b - k - 1)]'(by omega) := by
            intro m hm
            dsimp only [L₁]
            rw [List.getElem_append]
            have htl : (L.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left (by omega : k + 1 ≤ L.length)]
            split_ifs with h1 h2
            · simp
            · omega
            · omega
            · simp only [List.getElem_drop, htl]; congr 1; omega
          have h0_1 : L₁[0]'(by omega) = L[0]'(by omega) := by
            rw [hget1 0 (by omega)]; simp
          have hlast_1 : L₁[L₁.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
            rw [hget1 (L₁.length - 1) (by omega)]
            rw [dif_neg (by omega)]; congr 1; omega
          have hsub1 : chainUnion L₁ ⊆ chainUnion L := by
            rintro x ⟨m, hm, hx⟩
            rw [hget1 m (by omega), hget1 (m + 1) hm] at hx
            by_cases hmk : m < k
            · rw [dif_pos (by omega), dif_pos (by omega)] at hx
              exact ⟨m, by omega, hx⟩
            · by_cases hmeq : m = k
              · rw [dif_pos (by omega), dif_neg (by omega)] at hx
                have hx' : x ∈ pseg (L[k]'(by omega)) (L[b]'hb) := by
                  convert hx using 2; simp [hmeq]; congr 1; omega
                exact ⟨k, hk, (pseg_sub_of_mem (poseg_subset_pseg hmem)).1 hx'⟩
              · rw [dif_neg (by omega), dif_neg (by omega)] at hx
                refine ⟨m + (b - k - 1), by omega, ?_⟩
                convert hx using 2; congr 1; omega
          obtain ⟨L', hS, h0', h1', he0, he1, hsub⟩ :=
            ih L₁.length hlt_len L₁ rfl hge2_1 (by rw [h0_1, hlast_1]; exact hne)
          exact ⟨L', hS, h0', h1', he0.trans h0_1, he1.trans hlast_1, hsub.trans hsub1⟩
      · -- Case 3: some two distinct segments cross
        by_cases hcr : ∃ (k₁ : ℕ) (h1 : k₁ + 1 < L.length) (k₂ : ℕ) (h2 : k₂ + 1 < L.length),
            k₁ ≠ k₂ ∧ ∃ p, p ∈ poseg (L[k₁]'(by omega)) (L[k₁ + 1]'h1) ∩
              pseg (L[k₂]'(by omega)) (L[k₂ + 1]'h2)
        · obtain ⟨k₁, h1, k₂, h2, hne_k, p, hp1, hp2⟩ := hcr
          -- p cannot be L[k₂] or L[k₂ + 1] (else contradicts ¬ hv), so p ∈ poseg L[k₂] L[k₂ + 1]!
          have hp2_open : p ∈ poseg (L[k₂]'(by omega)) (L[k₂ + 1]'h2) := by
            rcases hp2 with ⟨t, ht0, ht1, rfl⟩
            have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => by
              subst h; apply hv
              exact ⟨k₁, h1, k₂, by omega, by simpa using hp1⟩)
            have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => by
              subst h; apply hv
              exact ⟨k₁, h1, k₂ + 1, h2, by simpa using hp1⟩)
            exact ⟨t, ht0', ht1', rfl⟩
          -- WLOG a < b with p ∈ poseg a ∩ poseg b
          obtain ⟨a, ha, b, hb, hab, hpa, hpb⟩ :
              ∃ (a : ℕ) (ha : a + 1 < L.length) (b : ℕ) (hb : b + 1 < L.length),
                a < b ∧ p ∈ poseg (L[a]'(by omega)) (L[a + 1]'ha) ∧
                p ∈ poseg (L[b]'(by omega)) (L[b + 1]'hb) := by
            rcases lt_or_gt_of_ne hne_k with hlt | hgt
            · exact ⟨k₁, h1, k₂, h2, hlt, hp1, hp2_open⟩
            · exact ⟨k₂, h2, k₁, h1, hgt, hp2_open, hp1⟩
          -- Cannot have b = a + 1 by poseg_adj_collinear + ¬ hv!
          have hab2 : a + 2 ≤ b := by
            by_contra h
            have hba : b = a + 1 := by omega
            subst hba
            have hne_ac : L[a]'(by omega) ≠ L[a + 2]'hb := fun heq => by
              have := hnd.getElem_inj_iff.mp heq; omega
            rcases poseg_adj_collinear hne_ac hpa hpb with hmemA | hmemC
            · exact hv ⟨a + 1, hb, a, by omega, hmemA⟩
            · exact hv ⟨a, ha, a + 2, hb, hmemC⟩
          -- Splice: L₁ = L.take (a + 1) ++ (p :: L.drop (b + 1))
          let L₁ := L.take (a + 1) ++ (p :: L.drop (b + 1))
          have hlen1 : L₁.length = a + 2 + (L.length - (b + 1)) := by
            simp [L₁, Nat.min_eq_left (by omega : a + 1 ≤ L.length)]; omega
          have hlt_len : L₁.length < n := by omega
          have hge2_1 : 2 ≤ L₁.length := by omega
          have hget1 : ∀ (m : ℕ) (hm : m < L₁.length),
              L₁[m]'hm =
                if h1 : m ≤ a then L[m]'(by omega)
                else if h2 : m = a + 1 then p
                else L[m + (b - a - 1)]'(by omega) := by
            intro m hm
            dsimp only [L₁]
            rw [List.getElem_append]
            have htl : (L.take (a + 1)).length = a + 1 := by simp [Nat.min_eq_left (by omega : a + 1 ≤ L.length)]
            split_ifs with hlt hle heq
            · simp
            · omega
            · omega
            · omega
            · rw [List.getElem_cons]
              simp [htl, show m - (a + 1) = 0 by omega]
            · rw [List.getElem_cons]
              have hpos : m - (L.take (a + 1)).length ≠ 0 := by omega
              simp only [hpos, dite_false, List.getElem_drop]
              congr 1; omega
          have h0_1 : L₁[0]'(by omega) = L[0]'(by omega) := by
            rw [hget1 0 (by omega)]; simp
          have hlast_1 : L₁[L₁.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
            rw [hget1 (L₁.length - 1) (by omega)]
            rw [dif_neg (by omega), dif_neg (by omega)]; congr 1; omega
          have hsub1 : chainUnion L₁ ⊆ chainUnion L := by
            rintro x ⟨m, hm, hx⟩
            rw [hget1 m (by omega), hget1 (m + 1) hm] at hx
            by_cases hm1 : m < a
            · rw [dif_pos (by omega), dif_pos (by omega)] at hx
              exact ⟨m, by omega, hx⟩
            · by_cases hm2 : m = a
              · rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)] at hx
                have hx' : x ∈ pseg (L[a]'(by omega)) p := by convert hx using 2; simp [hm2]
                exact ⟨a, ha, (pseg_sub_of_mem (poseg_subset_pseg hpa)).1 hx'⟩
              · by_cases hm3 : m = a + 1
                · rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)] at hx
                  have hx' : x ∈ pseg p (L[b + 1]'hb) := by
                    convert hx using 2; congr 1; omega
                  exact ⟨b, hb, (pseg_sub_of_mem (poseg_subset_pseg hpb)).2 hx'⟩
                · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at hx
                  refine ⟨m + (b - a - 1), by omega, ?_⟩
                  convert hx using 2; congr 1; omega
          obtain ⟨L', hS, h0', h1', he0, he1, hsub⟩ :=
            ih L₁.length hlt_len L₁ rfl hge2_1 (by rw [h0_1, hlast_1]; exact hne)
          exact ⟨L', hS, h0', h1', he0.trans h0_1, he1.trans hlast_1, hsub.trans hsub1⟩
        · -- Case 4: L is already simple!
          refine ⟨L, ⟨hge2, hnd, ?_, ?_⟩, by omega, by omega, rfl, rfl, Set.Subset.rfl⟩
          · intro k₁ h1 k₂ h2 hne_k
            ext p; simp only [Set.mem_empty_iff_false, iff_false]
            intro hp; exact hcr ⟨k₁, h1, k₂, h2, hne_k, p, hp⟩
          · intro k hk r hr hmem
            obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hr
            exact hv ⟨k, hk, b, hb, hmem⟩
    · -- Case 1: ¬ L.Nodup → find a < b with L[a] = L[b]
      have hdup : ∃ (a b : ℕ) (hb : b < L.length) (hab : a < b), L[a]'(by omega) = L[b]'hb := by
        by_contra hno
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        by_contra hne_ij
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hgt
        · exact hno ⟨i.val, j.val, j.isLt, hlt, hij⟩
        · exact hno ⟨j.val, i.val, i.isLt, hgt, hij.symm⟩
      obtain ⟨a, b, hb, hab, heq_ab⟩ := hdup
      have hnot_both : ¬ (a = 0 ∧ b = L.length - 1) := by
        rintro ⟨rfl, rfl⟩; exact hne heq_ab
      let L₁ := L.take (a + 1) ++ L.drop (b + 1)
      have hlen1 : L₁.length = a + 1 + (L.length - (b + 1)) := by
        simp [L₁, Nat.min_eq_left (by omega : a + 1 ≤ L.length)]
      have hlt_len : L₁.length < n := by omega
      have hge2_1 : 2 ≤ L₁.length := by omega
      have hget1 : ∀ (m : ℕ) (hm : m < L₁.length),
          L₁[m]'hm = if h : m ≤ a then L[m]'(by omega) else L[m + (b - a)]'(by omega) := by
        intro m hm
        dsimp only [L₁]
        rw [List.getElem_append]
        have htl : (L.take (a + 1)).length = a + 1 := by simp [Nat.min_eq_left (by omega : a + 1 ≤ L.length)]
        split_ifs with h1 h2
        · simp
        · omega
        · omega
        · simp only [List.getElem_drop, htl]; congr 1; omega
      have h0_1 : L₁[0]'(by omega) = L[0]'(by omega) := by
        rw [hget1 0 (by omega)]; simp
      have hlast_1 : L₁[L₁.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
        rw [hget1 (L₁.length - 1) (by omega)]
        by_cases hbl : b = L.length - 1
        · rw [dif_pos (by omega)]
          have hidx : L₁.length - 1 = a := by omega
          calc L[L₁.length - 1]'(by omega) = L[a]'(by omega) := by congr 1
            _ = L[b]'hb := heq_ab
            _ = L[L.length - 1]'(by omega) := by congr 1
        · rw [dif_neg (by omega)]; congr 1; omega
      have hsub1 : chainUnion L₁ ⊆ chainUnion L := by
        rintro x ⟨m, hm, hx⟩
        rw [hget1 m (by omega), hget1 (m + 1) hm] at hx
        by_cases hma : m < a
        · rw [dif_pos (by omega), dif_pos (by omega)] at hx
          exact ⟨m, by omega, hx⟩
        · by_cases hmeq : m = a
          · rw [dif_pos (by omega), dif_neg (by omega)] at hx
            refine ⟨b, by omega, ?_⟩
            convert hx using 2
            · calc L[b]'hb = L[a]'(by omega) := heq_ab.symm
                _ = L[m]'(by omega) := by congr 1; omega
            · congr 1; omega
          · rw [dif_neg (by omega), dif_neg (by omega)] at hx
            refine ⟨m + (b - a), by omega, ?_⟩
            convert hx using 2; congr 1; omega
      obtain ⟨L', hS, h0', h1', he0, he1, hsub⟩ :=
        ih L₁.length hlt_len L₁ rfl hge2_1 (by rw [h0_1, hlast_1]; exact hne)
      exact ⟨L', hS, h0', h1', he0.trans h0_1, he1.trans hlast_1, hsub.trans hsub1⟩

/-- Every crossing-free continuous curve drawing gives, for each edge, a polygonal chain between the
same endpoints; chains of distinct edges meet only at vertices, and a vertex on a chain is one of its
two ends. -/
theorem planar_chains {ι : Type*}
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (E : Finset ι) (D : CurveDrawing A E)
    (hdisj_int : ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set _) = ∅) :
    ∃ P : ι → List (ℝ × ℝ), ∀ i ∈ E, 2 ≤ (P i).length ∧
      (∃ (h0 : 0 < (P i).length) (h1 : (P i).length - 1 < (P i).length),
        (P i)[0]'h0 = toProd (D.γ i 0) ∧ (P i)[(P i).length - 1]'h1 = toProd (D.γ i 1)) ∧
      (∀ j ∈ E, i ≠ j → ∀ z : ℝ × ℝ, z ∈ chainUnion (P i) → z ∈ chainUnion (P j) →
        z ∈ A.image toProd) ∧
      (∀ w ∈ A, toProd w ∈ chainUnion (P i) → w = D.γ i 0 ∨ w = D.γ i 1) := by
  -- Step 1: Choose δ > 0 isolating all vertices in A and non-incident curves
  have hδ_A : ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ u ∈ A, ∀ v ∈ A, u ≠ v → d₁ ≤ dist u v := by
    let P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
    by_cases hP : P.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P (fun p => dist p.1 p.2) hP
      have hne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      refine ⟨dist p₀.1 p₀.2, dist_pos.mpr hne, fun u hu v hv huv => ?_⟩
      exact hmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      refine ⟨1, one_pos, fun u hu v hv huv => ?_⟩
      exfalso
      have : (u, v) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
      rw [hP] at this; exact Finset.notMem_empty _ this
  have hδ_C : ∃ d₂ : ℝ, 0 < d₂ ∧ ∀ i ∈ E, ∀ v ∈ A, v ≠ D.γ i 0 → v ≠ D.γ i 1 →
      ∀ t : unitInterval, d₂ ≤ dist v (D.γ i t) := by
    let Pairs := (E ×ˢ A).filter (fun p => p.2 ≠ D.γ p.1 0 ∧ p.2 ≠ D.γ p.1 1)
    have hper : ∀ p ∈ Pairs, ∃ d : ℝ, 0 < d ∧ ∀ t : unitInterval, d ≤ dist p.2 (D.γ p.1 t) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hiE : p.1 ∈ E := (Finset.mem_product.mp hp'.1).1
      have hvA : p.2 ∈ A := (Finset.mem_product.mp hp'.1).2
      have hdisj : Disjoint ({p.2} : Set _) (Set.range (D.γ p.1)) := by
        rw [Set.disjoint_singleton_left]
        rintro ⟨t, ht⟩
        by_cases h0 : t = 0
        · subst h0; exact hp'.2.1 ht.symm
        · by_cases h1 : t = 1
          · subst h1; exact hp'.2.2 ht.symm
          · exact D.hint p.1 hiE t (lt_of_le_of_ne t.2.1 (Ne.symm h0))
              (lt_of_le_of_ne t.2.2 h1) (ht.symm ▸ hvA)
      obtain ⟨d, hd, hle⟩ := exists_pos_dist_of_disjoint_compact isCompact_singleton
        (isCompact_range (D.γ p.1).continuous) hdisj
      exact ⟨d, hd, fun t => hle p.2 rfl (D.γ p.1 t) ⟨t, rfl⟩⟩
    by_cases hP : Pairs.Nonempty
    · let f : ι × EuclideanSpace ℝ (Fin 2) → ℝ := fun p =>
        if h : p ∈ Pairs then (hper p h).choose else 1
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image Pairs f hP
      have hpos : 0 < f p₀ := by dsimp only [f]; rw [dif_pos hp₀]; exact (hper p₀ hp₀).choose_spec.1
      refine ⟨f p₀, hpos, fun i hi v hv h0 h1 t => ?_⟩
      have hp : (i, v) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hv⟩, h0, h1⟩
      have hle1 : f p₀ ≤ f (i, v) := hmin (i, v) hp
      have hle2 : f (i, v) ≤ dist v (D.γ i t) := by
        dsimp only [f]; rw [dif_pos hp]; exact (hper (i, v) hp).choose_spec.2 t
      exact hle1.trans hle2
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      refine ⟨1, one_pos, fun i hi v hv h0 h1 _ => ?_⟩
      exfalso
      have : (i, v) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hv⟩, h0, h1⟩
      rw [hP] at this; exact Finset.notMem_empty _ this
  obtain ⟨d₁, hd₁, hA_sep⟩ := hδ_A
  obtain ⟨d₂, hd₂, hC_sep⟩ := hδ_C
  let δ : ℝ := min (d₁ / 4) (d₂ / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_A3 : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 3 * δ ≤ dist u v := fun u hu v hv huv => by
    have := hA_sep u hu v hv huv; have : δ ≤ d₁ / 4 := min_le_left _ _; linarith
  have hδ_C2 : ∀ i ∈ E, ∀ v ∈ A, v ≠ D.γ i 0 → v ≠ D.γ i 1 →
      ∀ t : unitInterval, 2 * δ ≤ dist v (D.γ i t) := fun i hi v hv h0 h1 t => by
    have := hC_sep i hi v hv h0 h1 t; have : δ ≤ d₂ / 4 := min_le_right _ _; linarith
  -- Step 2: For each edge i ∈ E, extract last exit s_i from B̄(u_i, δ) and first entry e_i into B̄(v_i, δ)
  have hex_se : ∀ i ∈ E, ∃ (s e : unitInterval),
      0 < s ∧ s < e ∧ e < 1 ∧
      dist (D.γ i s) (D.γ i 0) = δ ∧
      dist (D.γ i e) (D.γ i 1) = δ ∧
      (∀ t : unitInterval, s < t → δ < dist (D.γ i t) (D.γ i 0)) ∧
      (∀ t : unitInterval, s ≤ t → t < e → δ < dist (D.γ i t) (D.γ i 1)) := by
    intro i hi
    let u := D.γ i 0
    let v := D.γ i 1
    have huv : 3 * δ ≤ dist u v := hδ_A3 u (D.h0 i hi) v (D.h1 i hi) (curveDrawing_ends_ne D hi)
    -- Compact set S = {t | dist (γ i t) u ≤ δ}
    let S : Set unitInterval := {t | dist (D.γ i t) u ≤ δ}
    have hS_cl : IsClosed S := isClosed_le (continuous_dist.comp ((D.γ i).continuous.prodMk continuous_const)) continuous_const
    have hS_ne : S.Nonempty := ⟨0, by simp [S, u, hδ_pos.le]⟩
    obtain ⟨s, hsS, hs_max⟩ := hS_cl.isCompact.exists_isMaxOn hS_ne continuous_id.continuousOn
    have hs_lt1 : s < 1 := by
      refine lt_of_le_of_ne s.2.2 (fun h => ?_)
      subst h
      have h1 : dist v u ≤ δ := hsS
      rw [_root_.dist_comm] at h1; linarith
    have hs_gt : ∀ t : unitInterval, s < t → δ < dist (D.γ i t) u := by
      intro t hst
      by_contra hle; push Not at hle
      exact not_lt.mpr (hs_max hle) hst
    have hs_dist : dist (D.γ i s) u = δ := by
      apply le_antisymm hsS
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {t : unitInterval | dist (D.γ i t) u < δ} :=
        isOpen_lt (continuous_dist.comp ((D.γ i).continuous.prodMk continuous_const)) continuous_const
      have hnhds := hopen.mem_nhds hlt
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨r, hr, hball⟩ := hnhds
      let t_val : ℝ := s.1 + min (r / 2) ((1 - s.1) / 2)
      have ht_mem : t_val ∈ Set.Icc (0 : ℝ) 1 := by
        have h1 : 0 ≤ s.1 := s.2.1
        have h2 : s.1 < 1 := hs_lt1
        have hm : 0 < min (r / 2) ((1 - s.1) / 2) := lt_min (by linarith) (by linarith)
        have hm2 : min (r / 2) ((1 - s.1) / 2) ≤ (1 - s.1) / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      let t : unitInterval := ⟨t_val, ht_mem⟩
      have hst : s < t := by
        show s.1 < t_val
        have hm : 0 < min (r / 2) ((1 - s.1) / 2) := lt_min (by linarith) (by have : s.1 < 1 := hs_lt1; linarith)
        linarith
      have htb : t ∈ Metric.ball s r := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hm1 : min (r / 2) ((1 - s.1) / 2) ≤ r / 2 := min_le_left _ _
        have hm0 : 0 < min (r / 2) ((1 - s.1) / 2) := lt_min (by linarith) (by have : s.1 < 1 := hs_lt1; linarith)
        have hsub : t.1 - s.1 = min (r / 2) ((1 - s.1) / 2) := by dsimp only [t, t_val]; ring
        rw [hsub, abs_of_pos hm0]; linarith
      exact (not_lt.mpr (hs_gt t hst).le) (hball htb)
    have hs_pos : 0 < s := lt_of_le_of_ne s.2.1 (fun h => by
      have : dist (D.γ i 0) u = δ := h ▸ hs_dist
      simp [u] at this; linarith)
    -- Compact set T = {t | s ≤ t ∧ dist (γ i t) v ≤ δ}
    let T : Set unitInterval := {t | s ≤ t ∧ dist (D.γ i t) v ≤ δ}
    have hT_cl : IsClosed T :=
      (isClosed_le continuous_const continuous_id).inter
        (isClosed_le (continuous_dist.comp ((D.γ i).continuous.prodMk continuous_const)) continuous_const)
    have hT_ne : T.Nonempty := ⟨1, s.2.2, by simp [v, hδ_pos.le]⟩
    obtain ⟨e, heT, he_min⟩ := hT_cl.isCompact.exists_isMinOn hT_ne continuous_id.continuousOn
    have hs_lt_e : s < e := lt_of_le_of_ne heT.1 (fun h => by
      have hdv : dist (D.γ i s) v ≤ δ := h ▸ heT.2
      have htri := dist_triangle u (D.γ i s) v
      rw [dist_comm u (D.γ i s), hs_dist] at htri
      linarith)
    have he_lt : ∀ t : unitInterval, s ≤ t → t < e → δ < dist (D.γ i t) v := by
      intro t hst hte
      by_contra hle; push Not at hle
      exact not_lt.mpr (he_min ⟨hst, hle⟩) hte
    have he_dist : dist (D.γ i e) v = δ := by
      apply le_antisymm heT.2
      by_contra hlt; push Not at hlt
      have hopen : IsOpen {t : unitInterval | dist (D.γ i t) v < δ} :=
        isOpen_lt (continuous_dist.comp ((D.γ i).continuous.prodMk continuous_const)) continuous_const
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hlt)
      let t_val : ℝ := e.1 - min (r / 2) ((e.1 - s.1) / 2)
      have hse_r : s.1 < e.1 := hs_lt_e
      have hm0 : 0 < min (r / 2) ((e.1 - s.1) / 2) := lt_min (by linarith) (by linarith)
      have hm2 : min (r / 2) ((e.1 - s.1) / 2) ≤ (e.1 - s.1) / 2 := min_le_right _ _
      have ht_mem : t_val ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by have := s.2.1; linarith, by have := e.2.2; linarith⟩
      let t : unitInterval := ⟨t_val, ht_mem⟩
      have hst : s ≤ t := show s.1 ≤ t_val by linarith
      have hte : t < e := show t_val < e.1 by linarith
      have htb : t ∈ Metric.ball e r := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hm1 : min (r / 2) ((e.1 - s.1) / 2) ≤ r / 2 := min_le_left _ _
        have hsub : t.1 - e.1 = -min (r / 2) ((e.1 - s.1) / 2) := by dsimp only [t, t_val]; ring
        rw [hsub, abs_neg, abs_of_pos hm0]; linarith
      exact (not_lt.mpr (he_lt t hst hte).le) (hball htb)
    have he_lt1 : e < 1 := lt_of_le_of_ne e.2.2 (fun h => by
      have : dist (D.γ i 1) v = δ := h ▸ he_dist
      simp [v] at this; linarith)
    exact ⟨s, e, hs_pos, hs_lt_e, he_lt1, hs_dist, he_dist, hs_gt, he_lt⟩
  let sI (i : ι) : unitInterval := if h : i ∈ E then (hex_se i h).choose else 0
  let eI (i : ι) : unitInterval := if h : i ∈ E then (hex_se i h).choose_spec.choose else 1
  have hse_spec : ∀ i ∈ E,
      0 < sI i ∧ sI i < eI i ∧ eI i < 1 ∧
      dist (D.γ i (sI i)) (D.γ i 0) = δ ∧
      dist (D.γ i (eI i)) (D.γ i 1) = δ ∧
      (∀ t : unitInterval, sI i < t → δ < dist (D.γ i t) (D.γ i 0)) ∧
      (∀ t : unitInterval, sI i ≤ t → t < eI i → δ < dist (D.γ i t) (D.γ i 1)) := by
    intro i hi
    dsimp only [sI, eI]; rw [dif_pos hi, dif_pos hi]
    exact (hex_se i hi).choose_spec.choose_spec
  -- Define compact middle arcs M i and radial unions Krad i
  let M (i : ι) : Set (EuclideanSpace ℝ (Fin 2)) := D.γ i '' Set.Icc (sI i) (eI i)
  let Krad (i : ι) : Set (EuclideanSpace ℝ (Fin 2)) :=
    seg2 (D.γ i 0) (D.γ i (sI i)) ∪ seg2 (D.γ i 1) (D.γ i (eI i))
  have hM_comp : ∀ i, IsCompact (M i) := fun i => isCompact_Icc.image (D.γ i).continuous
  have hKrad_comp : ∀ i, IsCompact (Krad i) := fun i =>
    (isCompact_seg2 _ _).union (isCompact_seg2 _ _)
  -- Key disjointness properties between M i, Krad j, and A!
  have hM_dist_A : ∀ i ∈ E, ∀ x ∈ M i, ∀ w ∈ A, δ ≤ dist x w := by
    intro i hi x hx w hw
    obtain ⟨t, ⟨hts, hte⟩, rfl⟩ := hx
    have hsp := hse_spec i hi
    by_cases hw0 : w = D.γ i 0
    · subst hw0
      rcases eq_or_lt_of_le hts with rfl | hlt
      · exact hsp.2.2.2.1.ge
      · exact (hsp.2.2.2.2.2.1 t hlt).le
    · by_cases hw1 : w = D.γ i 1
      · subst hw1
        rcases eq_or_lt_of_le hte with rfl | hlt
        · exact hsp.2.2.2.2.1.ge
        · exact (hsp.2.2.2.2.2.2 t hts hlt).le
      · rw [_root_.dist_comm]; linarith [hδ_C2 i hi w hw hw0 hw1 t]
  have hM_disj_M : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ := hxi
    obtain ⟨t₂, _, h2eq⟩ := hxj
    have hsp1 := hse_spec i hi
    have hnotA : D.γ i t₁ ∉ (A : Set _) :=
      D.hint i hi t₁ (lt_of_lt_of_le hsp1.1 h1a) (lt_of_le_of_lt h1b hsp1.2.2.1)
    have hmem : D.γ i t₁ ∈ (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set _) :=
      ⟨⟨⟨t₁, rfl⟩, ⟨t₂, h2eq⟩⟩, hnotA⟩
    rw [hdisj_int i hi j hj hne] at hmem
    exact hmem
  have hM_disj_Krad : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (M i) (Krad j) := by
    intro i hi j hj hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ := hxi
    have hsp1 := hse_spec i hi
    have hsp2 := hse_spec j hj
    have hnotA : D.γ i t₁ ∉ (A : Set _) :=
      D.hint i hi t₁ (lt_of_lt_of_le hsp1.1 h1a) (lt_of_le_of_lt h1b hsp1.2.2.1)
    rcases hxj with hx0 | hx1
    · have hle : dist (D.γ i t₁) (D.γ j 0) ≤ δ :=
        dist_seg2_le (by simp [hδ_pos.le]) hsp2.2.2.2.1.le hx0
      have hge : δ ≤ dist (D.γ i t₁) (D.γ j 0) := hM_dist_A i hi _ ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ _ (D.h0 j hj)
      have heq : D.γ i t₁ = D.γ j (sI j) :=
        radial_seg2_sphere_eq hδ_pos hsp2.2.2.2.1 hx0 (le_antisymm hle hge)
      have hmem : D.γ i t₁ ∈ (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set _) :=
        ⟨⟨⟨t₁, rfl⟩, ⟨sI j, heq.symm⟩⟩, hnotA⟩
      rw [hdisj_int i hi j hj hne] at hmem; exact hmem
    · have hle : dist (D.γ i t₁) (D.γ j 1) ≤ δ :=
        dist_seg2_le (by simp [hδ_pos.le]) hsp2.2.2.2.2.1.le hx1
      have hge : δ ≤ dist (D.γ i t₁) (D.γ j 1) := hM_dist_A i hi _ ⟨t₁, ⟨h1a, h1b⟩, rfl⟩ _ (D.h1 j hj)
      have heq : D.γ i t₁ = D.γ j (eI j) :=
        radial_seg2_sphere_eq hδ_pos hsp2.2.2.2.2.1 hx1 (le_antisymm hle hge)
      have hmem : D.γ i t₁ ∈ (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set _) :=
        ⟨⟨⟨t₁, rfl⟩, ⟨eI j, heq.symm⟩⟩, hnotA⟩
      rw [hdisj_int i hi j hj hne] at hmem; exact hmem
  have hKrad_inter : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ x ∈ Krad i, x ∈ Krad j → x ∈ A := by
    intro i hi j hj hne x hxi hxj
    have hsp1 := hse_spec i hi
    have hsp2 := hse_spec j hj
    have haux : ∀ (w₁ a₁ w₂ a₂ : EuclideanSpace ℝ (Fin 2)),
        w₁ ∈ A → w₂ ∈ A → dist a₁ w₁ = δ → dist a₂ w₂ = δ → a₁ ≠ a₂ →
        x ∈ seg2 w₁ a₁ → x ∈ seg2 w₂ a₂ → x ∈ A := by
      intro w₁ a₁ w₂ a₂ hw1 hw2 ha1 ha2 hnea h1 h2
      by_cases hw : w₁ = w₂
      · subst hw
        have := radial_seg2_inter hδ_pos ha1 ha2 hnea h1 h2
        subst this; exact hw1
      · exfalso
        have hle1 : dist x w₁ ≤ δ := dist_seg2_le (by simp [hδ_pos.le]) ha1.le h1
        have hle2 : dist x w₂ ≤ δ := dist_seg2_le (by simp [hδ_pos.le]) ha2.le h2
        have hsep := hδ_A3 w₁ hw1 w₂ hw2 hw
        have htri := dist_triangle w₁ x w₂
        rw [dist_comm w₁ x] at htri
        linarith
    have hneq : ∀ (t₁ t₂ : unitInterval), 0 < t₁ → t₁ < 1 → D.γ i t₁ ≠ D.γ j t₂ := by
      intro t₁ t₂ h0 h1 heq
      have hnotA := D.hint i hi t₁ h0 h1
      have hmem : D.γ i t₁ ∈ (Set.range (D.γ i) ∩ Set.range (D.γ j)) \ (A : Set _) :=
        ⟨⟨⟨t₁, rfl⟩, ⟨t₂, heq.symm⟩⟩, hnotA⟩
      rw [hdisj_int i hi j hj hne] at hmem; exact hmem
    rcases hxi with h1 | h1 <;> rcases hxj with h2 | h2
    · exact haux _ _ _ _ (D.h0 i hi) (D.h0 j hj) hsp1.2.2.2.1 hsp2.2.2.2.1
        (hneq _ _ hsp1.1 (hsp1.2.1.trans hsp1.2.2.1)) h1 h2
    · exact haux _ _ _ _ (D.h0 i hi) (D.h1 j hj) hsp1.2.2.2.1 hsp2.2.2.2.2.1
        (hneq _ _ hsp1.1 (hsp1.2.1.trans hsp1.2.2.1)) h1 h2
    · exact haux _ _ _ _ (D.h1 i hi) (D.h0 j hj) hsp1.2.2.2.2.1 hsp2.2.2.2.1
        (hneq _ _ (hsp1.1.trans hsp1.2.1) hsp1.2.2.1) h1 h2
    · exact haux _ _ _ _ (D.h1 i hi) (D.h1 j hj) hsp1.2.2.2.2.1 hsp2.2.2.2.2.1
        (hneq _ _ (hsp1.1.trans hsp1.2.1) hsp1.2.2.1) h1 h2
  -- Step 3: Pick ε > 0 with 3*ε ≤ δ and 3*ε ≤ dist(M i, M j ∪ Krad j) for all i ≠ j!
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ 3 * ε ≤ δ ∧
      ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ x ∈ M i, ∀ y ∈ M j ∪ Krad j, 3 * ε ≤ dist x y := by
    let Pairs := (E ×ˢ E).filter (fun p => p.1 ≠ p.2)
    have hper : ∀ p ∈ Pairs, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ M p.1, ∀ y ∈ M p.2 ∪ Krad p.2, d ≤ dist x y := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have h1 := (Finset.mem_product.mp hp'.1).1
      have h2 := (Finset.mem_product.mp hp'.1).2
      exact exists_pos_dist_of_disjoint_compact (hM_comp p.1)
        ((hM_comp p.2).union (hKrad_comp p.2))
        (Set.disjoint_union_right.mpr ⟨hM_disj_M p.1 h1 p.2 h2 hp'.2, hM_disj_Krad p.1 h1 p.2 h2 hp'.2⟩)
    by_cases hP : Pairs.Nonempty
    · let f : ι × ι → ℝ := fun p => if h : p ∈ Pairs then (hper p h).choose else 1
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image Pairs f hP
      have hpos : 0 < f p₀ := by dsimp only [f]; rw [dif_pos hp₀]; exact (hper p₀ hp₀).choose_spec.1
      refine ⟨min (δ / 3) (f p₀ / 3), lt_min (by linarith) (by linarith),
        by have := min_le_left (δ / 3) (f p₀ / 3); linarith, fun i hi j hj hne x hx y hy => ?_⟩
      have hp : (i, j) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hne⟩
      have hle1 : f p₀ ≤ f (i, j) := hmin (i, j) hp
      have hle2 : f (i, j) ≤ dist x y := by
        dsimp only [f]; rw [dif_pos hp]; exact (hper (i, j) hp).choose_spec.2 x hx y hy
      have hm : min (δ / 3) (f p₀ / 3) ≤ f p₀ / 3 := min_le_right _ _
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      refine ⟨δ / 3, by linarith, by linarith, fun i hi j hj hne _ _ _ _ => ?_⟩
      exfalso
      have : (i, j) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hne⟩
      rw [hP] at this; exact Finset.notMem_empty _ this
  obtain ⟨ε, hε_pos, hε_δ, hε_sep⟩ := hε_ex
  -- Step 4: Uniform-continuity polygonal sampling of each M i + loop erasure!
  have hraw_chain : ∀ i ∈ E, ∃ L : List (ℝ × ℝ),
      IsSimpleChain L ∧
      (∃ (h0 : 0 < L.length) (h1 : L.length - 1 < L.length),
        L[0]'h0 = toProd (D.γ i 0) ∧ L[L.length - 1]'h1 = toProd (D.γ i 1)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), toProd x ∈ chainUnion L →
        x ∈ Krad i ∨ ∃ y ∈ M i, dist x y < ε := by
    intro i hi
    have hsp := hse_spec i hi
    have huc : UniformContinuous (D.γ i) := CompactSpace.uniformContinuous_of_continuous (D.γ i).continuous
    obtain ⟨η, hη_pos, hη_dist⟩ := Metric.uniformContinuous_iff.mp huc ε hε_pos
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / η)
    let N : ℕ := N0 + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_inv : 1 / (N : ℝ) < η := by
      have h1 : 1 / η < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast Nat.le_succ N0)
      rw [div_lt_iff₀ hN_pos]
      have h2 := (div_lt_iff₀ hη_pos).mp h1
      linarith
    -- Grid points tGrid k ∈ [sI i, eI i] for k = 0..N
    let tGrid (k : ℕ) : unitInterval :=
      if hk : k ≤ N then
        ⟨(1 - (k : ℝ) / (N : ℝ)) * (sI i).1 + ((k : ℝ) / (N : ℝ)) * (eI i).1, by
          have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
          have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
          have hs0 := (sI i).2.1; have hs1 := (sI i).2.2
          have he0 := (eI i).2.1; have he1 := (eI i).2.2
          exact ⟨by nlinarith, by nlinarith⟩⟩
      else eI i
    have htGrid_0 : tGrid 0 = sI i := by
      apply Subtype.ext; dsimp only [tGrid]; rw [dif_pos (Nat.zero_le N)]; simp
    have htGrid_N : tGrid N = eI i := by
      apply Subtype.ext; dsimp only [tGrid]; rw [dif_pos (le_refl N)]
      simp
    have htGrid_mem : ∀ k ≤ N, tGrid k ∈ Set.Icc (sI i) (eI i) := by
      intro k hk
      have hse_le : (sI i).1 ≤ (eI i).1 := hsp.2.1.le
      have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
      constructor
      · show (sI i).1 ≤ (tGrid k).1
        dsimp only [tGrid]; rw [dif_pos hk]; nlinarith
      · show (tGrid k).1 ≤ (eI i).1
        dsimp only [tGrid]; rw [dif_pos hk]; nlinarith
    have htGrid_step : ∀ k < N, dist (D.γ i (tGrid k)) (D.γ i (tGrid (k + 1))) < ε := by
      intro k hk
      apply hη_dist
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [tGrid]; rw [dif_pos hk.le, dif_pos (Nat.succ_le_of_lt hk)]
      have hdiff : ((1 - (k : ℝ) / (N : ℝ)) * (sI i).1 + (k : ℝ) / (N : ℝ) * (eI i).1) -
          ((1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) * (sI i).1 + ((k + 1 : ℕ) : ℝ) / (N : ℝ) * (eI i).1) =
          -(((eI i).1 - (sI i).1) / (N : ℝ)) := by
        push_cast; field_simp [hN_pos.ne']; ring
      rw [hdiff, abs_neg]
      have hse_pos : 0 ≤ (eI i).1 - (sI i).1 := by have : (sI i).1 < (eI i).1 := hsp.2.1; linarith
      have hse_le1 : (eI i).1 - (sI i).1 ≤ 1 := by have := (eI i).2.2; have := (sI i).2.1; linarith
      rw [abs_of_nonneg (div_nonneg hse_pos hN_pos.le)]
      calc ((eI i).1 - (sI i).1) / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hse_le1 hN_pos.le
        _ < η := hN_inv
    -- Raw polygonal list: (γ i 0) :: ((grid 0..N) ++ [γ i 1])
    let rawPts : List (EuclideanSpace ℝ (Fin 2)) :=
      D.γ i 0 :: ((List.range (N + 1)).map (fun k => D.γ i (tGrid k)) ++ [D.γ i 1])
    let Lraw : List (ℝ × ℝ) := rawPts.map toProd
    have hLraw_len : Lraw.length = N + 3 := by simp [Lraw, rawPts]
    have hraw_get : ∀ (m : ℕ) (hm : m < N + 3),
        rawPts[m]'(by simp [rawPts]; omega) =
          if m = 0 then D.γ i 0
          else if m ≤ N + 1 then D.γ i (tGrid (m - 1))
          else D.γ i 1 := by
      intro m hm
      dsimp only [rawPts]
      rcases m with _ | m'
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getElem_cons_succ]
        rw [List.getElem_append]
        have hml : ((List.range (N + 1)).map (fun k => D.γ i (tGrid k))).length = N + 1 := by simp
        split_ifs with h1 h2
        · simp
        · omega
        · omega
        · simp
    have hLraw_0 : Lraw[0]'(by omega) = toProd (D.γ i 0) := by
      simp [Lraw, rawPts]
    have hLraw_last : Lraw[Lraw.length - 1]'(by omega) = toProd (D.γ i 1) := by
      have hidx : Lraw.length - 1 = N + 2 := by omega
      simp only [Lraw, List.getElem_map]
      have h1 : rawPts[Lraw.length - 1]'(by simp [rawPts, Lraw]) = rawPts[N + 2]'(by simp [rawPts]) := by
        congr 1
      rw [h1, hraw_get (N + 2) (by omega)]
      simp [show ¬ (N + 2 ≤ N + 1) by omega]
    have hLraw_cov : ∀ x : EuclideanSpace ℝ (Fin 2), toProd x ∈ chainUnion Lraw →
        x ∈ Krad i ∨ ∃ y ∈ M i, dist x y < ε := by
      rintro x ⟨m, hm, hx⟩
      rw [hLraw_len] at hm
      have hx' : x ∈ seg2 (rawPts[m]'(by simp [rawPts]; omega)) (rawPts[m + 1]'(by simp [rawPts]; omega)) := by
        rw [← mem_pseg_toProd]
        simpa [Lraw] using hx
      rw [hraw_get m (by omega), hraw_get (m + 1) hm] at hx'
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, show 1 ≤ N + 1 by omega,
          Nat.sub_self, htGrid_0] at hx'
        exact Or.inl (Or.inl hx')
      · by_cases hmN : m ≤ N
        · simp only [hm0, ↓reduceIte, show m ≤ N + 1 by omega, show ¬ (m + 1 = 0) by omega,
            show m + 1 ≤ N + 1 by omega, Nat.add_sub_cancel] at hx'
          right
          refine ⟨D.γ i (tGrid (m - 1)), ⟨tGrid (m - 1), htGrid_mem (m - 1) (by omega), rfl⟩, ?_⟩
          have hstep : dist (D.γ i (tGrid (m - 1))) (D.γ i (tGrid m)) < ε := by
            have := htGrid_step (m - 1) (by omega)
            rwa [show m - 1 + 1 = m by omega] at this
          rw [_root_.dist_comm] at hstep
          have hle := dist_seg2_le (p := D.γ i (tGrid (m - 1))) (r := dist (D.γ i (tGrid m)) (D.γ i (tGrid (m - 1))))
            (by simp [dist_nonneg]) le_rfl hx'
          exact lt_of_le_of_lt hle hstep
        · have hm_eq : m = N + 1 := by omega
          subst hm_eq
          simp only [show ¬ (N + 1 = 0) by omega, ↓reduceIte, le_refl, Nat.add_sub_cancel, htGrid_N,
            show ¬ (N + 1 + 1 = 0) by omega, show ¬ (N + 1 + 1 ≤ N + 1) by omega] at hx'
          left; right
          rcases hx' with ⟨t, ht0, ht1, rfl⟩
          refine ⟨1 - t, by linarith, by linarith, ?_⟩
          simp only [sub_sub_cancel]; abel
    have hne_raw : Lraw[0]'(by omega) ≠ Lraw[Lraw.length - 1]'(by omega) := by
      rw [hLraw_0, hLraw_last]
      exact fun h => curveDrawing_ends_ne D hi (toProd_inj h)
    obtain ⟨L', hS', h0', h1', he0', he1', hsub'⟩ :=
      exists_simple_chain Lraw.length Lraw rfl (by omega) hne_raw
    exact ⟨L', hS', ⟨h0', h1', he0'.trans hLraw_0, he1'.trans hLraw_last⟩,
      fun x hx => hLraw_cov x (hsub' hx)⟩
  -- Step 5: Assemble SimplePLDrawing (A.image toProd) E!
  let P (i : ι) : List (ℝ × ℝ) := if h : i ∈ E then (hraw_chain i h).choose else []
  have hP_spec : ∀ i ∈ E,
      IsSimpleChain (P i) ∧
      (∃ (h0 : 0 < (P i).length) (h1 : (P i).length - 1 < (P i).length),
        (P i)[0]'h0 = toProd (D.γ i 0) ∧ (P i)[(P i).length - 1]'h1 = toProd (D.γ i 1)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), toProd x ∈ chainUnion (P i) →
        x ∈ Krad i ∨ ∃ y ∈ M i, dist x y < ε := by
    intro i hi; dsimp only [P]; rw [dif_pos hi]; exact (hraw_chain i hi).choose_spec
  -- Cross-edge separation: for i ≠ j, chainUnion (P i) ∩ chainUnion (P j) ⊆ A.image toProd!
  have hcross_disj : ∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      ∀ z : ℝ × ℝ, z ∈ chainUnion (P i) → z ∈ chainUnion (P j) → z ∈ A.image toProd := by
    intro i hi j hj hne z hzi hzj
    obtain ⟨x, rfl⟩ := toProd_surj z
    have hxi := (hP_spec i hi).2.2 x hzi
    have hxj := (hP_spec j hj).2.2 x hzj
    have hxA : x ∈ A := by
      rcases hxi with hki | ⟨yi, hyi, hdi⟩
      · rcases hxj with hkj | ⟨yj, hyj, hdj⟩
        · exact hKrad_inter i hi j hj hne x hki hkj
        · exfalso
          have hsep := hε_sep j hj i hi hne.symm yj hyj x (Or.inr hki)
          rw [_root_.dist_comm] at hdj; linarith
      · rcases hxj with hkj | ⟨yj, hyj, hdj⟩
        · exfalso
          have hsep := hε_sep i hi j hj hne yi hyi x (Or.inr hkj)
          rw [_root_.dist_comm] at hdi; linarith
        · exfalso
          have hsep := hε_sep i hi j hj hne yi hyi yj (Or.inl hyj)
          have htri := dist_triangle yi x yj
          rw [_root_.dist_comm yi x] at htri; linarith
    exact Finset.mem_image_of_mem toProd hxA
  -- For any i ∈ E and w ∈ A, if toProd w ∈ chainUnion (P i), then w = D.γ i 0 ∨ w = D.γ i 1!
  have hA_in_chain : ∀ i ∈ E, ∀ w ∈ A, toProd w ∈ chainUnion (P i) →
      w = D.γ i 0 ∨ w = D.γ i 1 := by
    intro i hi w hw hmem
    rcases (hP_spec i hi).2.2 w hmem with hk | ⟨y, hy, hdy⟩
    · have hsp := hse_spec i hi
      rcases hk with h0 | h1
      · by_cases hw0 : w = D.γ i 0
        · exact Or.inl hw0
        · exfalso
          have hle := dist_seg2_le (p := D.γ i 0) (r := δ) (by simp [hδ_pos.le]) hsp.2.2.2.1.le h0
          have hsep := hδ_A3 w hw (D.γ i 0) (D.h0 i hi) hw0
          linarith
      · by_cases hw1 : w = D.γ i 1
        · exact Or.inr hw1
        · exfalso
          have hle := dist_seg2_le (p := D.γ i 1) (r := δ) (by simp [hδ_pos.le]) hsp.2.2.2.2.1.le h1
          have hsep := hδ_A3 w hw (D.γ i 1) (D.h1 i hi) hw1
          linarith
    · exfalso
      have hge := hM_dist_A i hi y hy w hw
      rw [_root_.dist_comm] at hdy; linarith
  -- Every vertex of P i lies in chainUnion (P i)
  exact ⟨P, fun i hi => ⟨(hP_spec i hi).1.1, (hP_spec i hi).2.1,
    fun j hj hne => hcross_disj i hi j hj hne, fun w hw => hA_in_chain i hi w hw⟩⟩

end OMA.Kast317026

/-! ## Part C: ray parities of segments

For a segment `p q` and a point `r`, `rayA p q r` is the parity of the number of crossings of the
downward vertical ray from `r` with the segment: it is `1` exactly when `r.1` lies strictly between
`p.1` and `q.1` and `r` lies strictly above the segment. The segment lemma says that for two disjoint
segments the four ray parities add up to the parity of the interleaving of the `x`-coordinates. -/

namespace OMA.Kast317026

/-- Height at abscissa `x` of the line through `p` and `q`. -/
noncomputable def yAt (p q : ℝ × ℝ) (x : ℝ) : ℝ :=
  p.2 + (x - p.1) / (q.1 - p.1) * (q.2 - p.2)

/-- Parity of the crossings of the downward vertical ray from `r` with the segment `p q`. -/
noncomputable def rayA (p q r : ℝ × ℝ) : ZMod 2 :=
  if min p.1 q.1 < r.1 ∧ r.1 < max p.1 q.1 ∧ yAt p q r.1 < r.2 then 1 else 0

/-- `1` when `p` lies strictly to the left of `r`. -/
noncomputable def phi (p r : ℝ × ℝ) : ZMod 2 := if p.1 < r.1 then 1 else 0

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma yAt_left' (p q : ℝ × ℝ) : yAt p q p.1 = p.2 := by
  simp [yAt]

lemma yAt_right' (p q : ℝ × ℝ) (h : p.1 ≠ q.1) : yAt p q q.1 = q.2 := by
  have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold yAt
  rw [div_self hne, one_mul]
  ring

lemma yAt_symm (p q : ℝ × ℝ) (h : p.1 ≠ q.1) (x : ℝ) : yAt p q x = yAt q p x := by
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h2 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h
  unfold yAt
  field_simp
  ring

lemma mem_pseg_yAt {p q : ℝ × ℝ} {x : ℝ} (hlt : p.1 < q.1) (hx1 : p.1 ≤ x) (hx2 : x ≤ q.1) :
    (x, yAt p q x) ∈ pseg p q := by
  refine ⟨(x - p.1) / (q.1 - p.1), div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hlt).le,
    (div_le_one (sub_pos.mpr hlt)).mpr (by linarith), ?_⟩
  have hne : q.1 - p.1 ≠ 0 := (sub_pos.mpr hlt).ne'
  apply Prod.ext
  · dsimp only
    field_simp
    ring
  · dsimp only [yAt]
    field_simp
    ring

lemma pseg_comm (p q : ℝ × ℝ) : pseg p q = pseg q p := by
  ext z
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply Prod.ext <;> dsimp only <;> ring
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply Prod.ext <;> dsimp only <;> ring

lemma rayA_comm (p q r : ℝ × ℝ) : rayA p q r = rayA q p r := by
  by_cases h : p.1 = q.1
  · unfold rayA
    rw [if_neg, if_neg]
    · rintro ⟨h1, h2, -⟩
      rw [h, min_self, max_self] at *
      linarith
    · rintro ⟨h1, h2, -⟩
      rw [h, min_self, max_self] at *
      linarith
  · unfold rayA
    rw [min_comm, max_comm, yAt_symm p q h]

lemma rayA_of_lt {p q r : ℝ × ℝ} (h : p.1 < q.1) :
    rayA p q r = if p.1 < r.1 ∧ r.1 < q.1 ∧ yAt p q r.1 < r.2 then 1 else 0 := by
  unfold rayA
  rw [min_eq_left h.le, max_eq_right h.le]

lemma rayA_zero_of_out {p q r : ℝ × ℝ} (h : p.1 < q.1) (hr : r.1 ≤ p.1 ∨ q.1 ≤ r.1) :
    rayA p q r = 0 := by
  rw [rayA_of_lt h, if_neg]
  rintro ⟨h1, h2, -⟩
  rcases hr with hr | hr <;> linarith

lemma rayA_of_in {p q r : ℝ × ℝ} (h : p.1 < q.1) (h1 : p.1 < r.1) (h2 : r.1 < q.1) :
    rayA p q r = if yAt p q r.1 < r.2 then 1 else 0 := by
  rw [rayA_of_lt h]
  simp only [h1, h2, true_and]

lemma phi_pos {p r : ℝ × ℝ} (h : p.1 < r.1) : phi p r = 1 := by
  unfold phi; rw [if_pos h]

lemma phi_neg {p r : ℝ × ℝ} (h : r.1 < p.1) : phi p r = 0 := by
  unfold phi; rw [if_neg (not_lt.mpr h.le)]

lemma phi_swap {p r : ℝ × ℝ} (h : p.1 ≠ r.1) : phi r p = phi p r + 1 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [phi_neg h', phi_pos h']; decide
  · rw [phi_pos h', phi_neg h']; decide

/-- Two disjoint non-vertical segments keep their vertical order over their common `x`-range. -/
lemma below_of_below {p q r s : ℝ × ℝ} (hpq : p.1 < q.1) (hrs : r.1 < s.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) {x1 x2 : ℝ}
    (h1a : p.1 ≤ x1) (h1b : x1 ≤ q.1) (h1c : r.1 ≤ x1) (h1d : x1 ≤ s.1)
    (h2a : p.1 ≤ x2) (h2b : x2 ≤ q.1) (h2c : r.1 ≤ x2) (h2d : x2 ≤ s.1)
    (hlt : yAt p q x1 < yAt r s x1) : yAt p q x2 < yAt r s x2 := by
  by_contra hge
  push Not at hge
  have hden : 0 < (yAt r s x1 - yAt p q x1) - (yAt r s x2 - yAt p q x2) := by linarith
  have hnum : 0 < yAt r s x1 - yAt p q x1 := by linarith
  set t := (yAt r s x1 - yAt p q x1) / ((yAt r s x1 - yAt p q x1) - (yAt r s x2 - yAt p q x2))
    with ht
  have ht0 : 0 < t := div_pos hnum hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  set xm := (1 - t) * x1 + t * x2 with hxm
  have haff : ∀ (a b : ℝ × ℝ), a.1 ≠ b.1 →
      yAt a b xm = (1 - t) * yAt a b x1 + t * yAt a b x2 := by
    intro a b hab
    have hne : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    simp only [hxm, yAt]
    field_simp
    ring
  have hzero : yAt p q xm = yAt r s xm := by
    rw [haff p q hpq.ne, haff r s hrs.ne]
    have key : (1 - t) * (yAt r s x1 - yAt p q x1) + t * (yAt r s x2 - yAt p q x2) = 0 := by
      rw [ht]
      field_simp
      ring
    linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hxa : p.1 ≤ xm := by
    nlinarith [mul_nonneg h1t (sub_nonneg.mpr h1a), mul_nonneg ht0.le (sub_nonneg.mpr h2a)]
  have hxb : xm ≤ q.1 := by
    nlinarith [mul_nonneg h1t (sub_nonneg.mpr h1b), mul_nonneg ht0.le (sub_nonneg.mpr h2b)]
  have hxc : r.1 ≤ xm := by
    nlinarith [mul_nonneg h1t (sub_nonneg.mpr h1c), mul_nonneg ht0.le (sub_nonneg.mpr h2c)]
  have hxd : xm ≤ s.1 := by
    nlinarith [mul_nonneg h1t (sub_nonneg.mpr h1d), mul_nonneg ht0.le (sub_nonneg.mpr h2d)]
  apply hd (xm, yAt p q xm) (mem_pseg_yAt hpq hxa hxb)
  rw [hzero]
  exact mem_pseg_yAt hrs hxc hxd

/-- The segment lemma for two non-vertical segments oriented left to right. -/
lemma seg_core {p q r s : ℝ × ℝ} (hpq : p.1 < q.1) (hrs : r.1 < s.1)
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) :
    rayA p q r + rayA p q s + rayA r s p + rayA r s q =
      phi p r + phi p s + phi q r + phi q s := by
  have hne : ∀ x, p.1 ≤ x → x ≤ q.1 → r.1 ≤ x → x ≤ s.1 → yAt p q x ≠ yAt r s x := by
    intro x h1 h2 h3 h4 heq
    exact hd _ (mem_pseg_yAt hpq h1 h2) (heq ▸ mem_pseg_yAt hrs h3 h4)
  have hiff : ∀ x1 x2, p.1 ≤ x1 → x1 ≤ q.1 → r.1 ≤ x1 → x1 ≤ s.1 →
      p.1 ≤ x2 → x2 ≤ q.1 → r.1 ≤ x2 → x2 ≤ s.1 →
      (yAt p q x1 < yAt r s x1 ↔ yAt p q x2 < yAt r s x2) := by
    intro x1 x2 h1a h1b h1c h1d h2a h2b h2c h2d
    exact ⟨below_of_below hpq hrs hd h1a h1b h1c h1d h2a h2b h2c h2d,
      below_of_below hpq hrs hd h2a h2b h2c h2d h1a h1b h1c h1d⟩
  have hr2 : r.2 = yAt r s r.1 := (yAt_left' r s).symm
  have hs2 : s.2 = yAt r s s.1 := (yAt_right' r s hrs.ne).symm
  have hp2 : p.2 = yAt p q p.1 := (yAt_left' p q).symm
  have hq2 : q.2 = yAt p q q.1 := (yAt_right' p q hpq.ne).symm
  rcases lt_or_gt_of_ne hps with hsp | hsp
  · -- p.1 < s.1
    rcases lt_or_gt_of_ne hqs with hsq | hsq
    · -- q.1 < s.1
      rcases lt_or_gt_of_ne hqr with hrq | hrq
      · -- q < r : p < q < r < s
        rw [rayA_zero_of_out hpq (Or.inr hrq.le), rayA_zero_of_out hpq (Or.inr hsq.le),
          rayA_zero_of_out hrs (Or.inl (by linarith)), rayA_zero_of_out hrs (Or.inl hrq.le),
          phi_pos (by linarith : p.1 < r.1), phi_pos hsp, phi_pos hrq, phi_pos hsq]
        decide
      · rcases lt_or_gt_of_ne hpr with hrp | hrp
        · -- p < r < q < s
          rw [rayA_of_in hpq hrp hrq, rayA_zero_of_out hpq (Or.inr hsq.le),
            rayA_zero_of_out hrs (Or.inl hrp.le), rayA_of_in hrs hrq hsq,
            phi_pos hrp, phi_pos hsp, phi_neg hrq, phi_pos hsq]
          have hI := hiff r.1 q.1 hrp.le hrq.le le_rfl hrs.le (by linarith) le_rfl hrq.le hsq.le
          have hN := hne q.1 (by linarith) le_rfl hrq.le hsq.le
          rw [← hr2] at hI
          rw [← hq2] at hI hN
          by_cases hB : yAt p q r.1 < r.2
          · have h2 : ¬ yAt r s q.1 < q.2 := fun h => by have := hI.mp hB; linarith
            rw [if_pos hB, if_neg h2]; decide
          · have h2 : yAt r s q.1 < q.2 := by
              have : ¬ q.2 < yAt r s q.1 := fun h => hB (hI.mpr h)
              push Not at this
              exact lt_of_le_of_ne this (fun h => hN h.symm)
            rw [if_neg hB, if_pos h2]; decide
        · -- r < p < q < s
          rw [rayA_zero_of_out hpq (Or.inl hrp.le), rayA_zero_of_out hpq (Or.inr hsq.le),
            rayA_of_in hrs hrp hsp, rayA_of_in hrs (by linarith) hsq,
            phi_neg hrp, phi_pos hsp, phi_neg hrq, phi_pos hsq]
          have hI := hiff p.1 q.1 le_rfl hpq.le hrp.le hsp.le hpq.le le_rfl hrq.le hsq.le
          have hN1 := hne p.1 le_rfl hpq.le hrp.le hsp.le
          have hN2 := hne q.1 hpq.le le_rfl hrq.le hsq.le
          rw [← hp2] at hI hN1
          rw [← hq2] at hI hN2
          by_cases hB : yAt r s p.1 < p.2
          · have h2 : yAt r s q.1 < q.2 := by
              have : ¬ q.2 < yAt r s q.1 := fun h => by have := hI.mpr h; linarith
              push Not at this
              exact lt_of_le_of_ne this (fun h => hN2 h.symm)
            rw [if_pos hB, if_pos h2]; decide
          · have h2 : ¬ yAt r s q.1 < q.2 := by
              intro h
              have h1 : p.2 < yAt r s p.1 := by
                push Not at hB
                exact lt_of_le_of_ne hB hN1
              have := hI.mp h1
              linarith
            rw [if_neg hB, if_neg h2]; decide
    · -- s.1 < q.1, p.1 < s.1
      rcases lt_or_gt_of_ne hpr with hrp | hrp
      · -- p < r < s < q
        rw [rayA_of_in hpq hrp (by linarith), rayA_of_in hpq hsp hsq,
          rayA_zero_of_out hrs (Or.inl hrp.le), rayA_zero_of_out hrs (Or.inr hsq.le),
          phi_pos hrp, phi_pos hsp, phi_neg (by linarith : r.1 < q.1), phi_neg hsq]
        have hI := hiff r.1 s.1 hrp.le (by linarith) le_rfl hrs.le hsp.le hsq.le hrs.le le_rfl
        rw [← hr2, ← hs2] at hI
        by_cases hB : yAt p q r.1 < r.2
        · rw [if_pos hB, if_pos (hI.mp hB)]
        · rw [if_neg hB, if_neg (fun h => hB (hI.mpr h))]; decide
      · -- r < p < s < q
        rw [rayA_zero_of_out hpq (Or.inl hrp.le), rayA_of_in hpq hsp hsq,
          rayA_of_in hrs hrp hsp, rayA_zero_of_out hrs (Or.inr hsq.le),
          phi_neg hrp, phi_pos hsp, phi_neg (by linarith : r.1 < q.1), phi_neg hsq]
        have hI := hiff p.1 s.1 le_rfl hpq.le hrp.le hsp.le hsp.le hsq.le hrs.le le_rfl
        have hN1 := hne p.1 le_rfl hpq.le hrp.le hsp.le
        rw [← hp2, ← hs2] at hI
        rw [← hp2] at hN1
        by_cases hB : yAt p q s.1 < s.2
        · have h2 : ¬ yAt r s p.1 < p.2 := fun h => by have := hI.mpr hB; linarith
          rw [if_pos hB, if_neg h2]
        · have h2 : yAt r s p.1 < p.2 := by
            have : ¬ p.2 < yAt r s p.1 := fun h => hB (hI.mp h)
            push Not at this
            exact lt_of_le_of_ne this (fun h => hN1 h.symm)
          rw [if_neg hB, if_pos h2]; decide
  · -- s.1 < p.1 : r < s < p < q
    rw [rayA_zero_of_out hpq (Or.inl (by linarith)), rayA_zero_of_out hpq (Or.inl hsp.le),
      rayA_zero_of_out hrs (Or.inr hsp.le), rayA_zero_of_out hrs (Or.inr (by linarith)),
      phi_neg (by linarith : r.1 < p.1), phi_neg hsp, phi_neg (by linarith : r.1 < q.1),
      phi_neg (by linarith : s.1 < q.1)]

lemma seg_core2 {p q r s : ℝ × ℝ} (hpq : p.1 < q.1) (hrs : r.1 ≠ s.1)
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) :
    rayA p q r + rayA p q s + rayA r s p + rayA r s q =
      phi p r + phi p s + phi q r + phi q s := by
  rcases lt_or_gt_of_ne hrs with h | h
  · exact seg_core hpq h hpr hps hqr hqs hd
  · have := seg_core hpq h hps hpr hqs hqr (by rw [pseg_comm s r]; exact hd)
    rw [rayA_comm s r p, rayA_comm s r q] at this
    linear_combination this

lemma seg_core3 {p q r s : ℝ × ℝ} (hpq : p.1 ≠ q.1) (hrs : r.1 ≠ s.1)
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) :
    rayA p q r + rayA p q s + rayA r s p + rayA r s q =
      phi p r + phi p s + phi q r + phi q s := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact seg_core2 h hrs hpr hps hqr hqs hd
  · have := seg_core2 h hrs hqr hqs hpr hps (by rw [pseg_comm q p]; exact hd)
    rw [rayA_comm q p r, rayA_comm q p s] at this
    linear_combination this

/-- A vertical segment `p q` and a disjoint non-vertical segment `r s`. -/
lemma seg_vert {p q r s : ℝ × ℝ} (hpq : p.1 = q.1) (hrs : r.1 < s.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) : rayA r s p = rayA r s q := by
  by_cases hin : r.1 < p.1 ∧ p.1 < s.1
  · rw [rayA_of_in hrs hin.1 hin.2, rayA_of_in hrs (hpq ▸ hin.1) (hpq ▸ hin.2), ← hpq]
    have hmem := mem_pseg_yAt hrs hin.1.le hin.2.le
    set y := yAt r s p.1 with hy
    -- a point of the vertical segment at height `y` is excluded
    have hcut : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 - u) * p.2 + u * q.2 ≠ y := by
      intro u hu0 hu1 heq
      apply hd (p.1, y) ⟨u, hu0, hu1, ?_⟩ hmem
      apply Prod.ext
      · dsimp only; rw [← hpq]; ring
      · dsimp only; linarith
    have hp : p.2 ≠ y := by have := hcut 0 le_rfl zero_le_one; simpa using this
    have hq : q.2 ≠ y := by have := hcut 1 zero_le_one le_rfl; simpa using this
    by_cases h1 : y < p.2
    · have h2 : y < q.2 := by
        by_contra h2
        push Not at h2
        have h2' : q.2 < y := lt_of_le_of_ne h2 hq
        have hden : 0 < p.2 - q.2 := by linarith
        have hden' : p.2 - q.2 ≠ 0 := hden.ne'
        apply hcut ((p.2 - y) / (p.2 - q.2)) (div_nonneg (by linarith) hden.le)
          ((div_le_one hden).mpr (by linarith))
        field_simp
        ring
      rw [if_pos h1, if_pos h2]
    · have h1' : p.2 < y := lt_of_le_of_ne (not_lt.mp h1) hp
      have h2 : ¬ y < q.2 := by
        intro h2
        have hden : 0 < q.2 - p.2 := by linarith
        have hden' : q.2 - p.2 ≠ 0 := hden.ne'
        apply hcut ((y - p.2) / (q.2 - p.2)) (div_nonneg (by linarith) hden.le)
          ((div_le_one hden).mpr (by linarith))
        field_simp
        ring
      rw [if_neg h1, if_neg h2]
  · have hin' : ¬ (r.1 < q.1 ∧ q.1 < s.1) := by rw [← hpq]; exact hin
    simp only [rayA_of_lt hrs]
    rw [if_neg (fun h => hin ⟨h.1, h.2.1⟩), if_neg (fun h => hin' ⟨h.1, h.2.1⟩)]

lemma seg_vert2 {p q r s : ℝ × ℝ} (hpq : p.1 = q.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) :
    rayA p q r + rayA p q s + rayA r s p + rayA r s q =
      phi p r + phi p s + phi q r + phi q s := by
  have h0 : ∀ v, rayA p q v = 0 := by
    intro v
    unfold rayA
    rw [if_neg]
    rintro ⟨h1, h2, -⟩
    rw [hpq, min_self, max_self] at *
    linarith
  have hphi : ∀ v, phi q v = phi p v := by intro v; unfold phi; rw [hpq]
  have hrs' : rayA r s p = rayA r s q := by
    rcases lt_trichotomy r.1 s.1 with h | h | h
    · exact seg_vert hpq h hd
    · unfold rayA
      rw [if_neg, if_neg]
      · rintro ⟨h1, h2, -⟩; rw [h, min_self, max_self] at *; linarith
      · rintro ⟨h1, h2, -⟩; rw [h, min_self, max_self] at *; linarith
    · rw [rayA_comm r s, rayA_comm r s]
      exact seg_vert hpq h (by rw [pseg_comm s r]; exact hd)
  rw [h0, h0, hrs', hphi, hphi]
  linear_combination z2_add_self (rayA r s q) - z2_add_self (phi p r) - z2_add_self (phi p s)

/-- The segment lemma. -/
theorem seg_lemma {p q r s : ℝ × ℝ}
    (hpr : p.1 ≠ r.1) (hps : p.1 ≠ s.1) (hqr : q.1 ≠ r.1) (hqs : q.1 ≠ s.1)
    (hd : ∀ z, z ∈ pseg p q → z ∉ pseg r s) :
    rayA p q r + rayA p q s + rayA r s p + rayA r s q =
      phi p r + phi p s + phi q r + phi q s := by
  by_cases hpq : p.1 = q.1
  · exact seg_vert2 hpq hd
  by_cases hrs : r.1 = s.1
  · have := seg_vert2 (p := r) (q := s) (r := p) (s := q) hrs
      (fun z hz hz' => hd z hz' hz)
    rw [phi_swap hpr, phi_swap hqr, phi_swap hps, phi_swap hqs] at this
    linear_combination this + z2_add_self (1 : ZMod 2) + z2_add_self (1 : ZMod 2)
  exact seg_core3 hpq hrs hpr hps hqr hqs hd

/-! ## Part D: ray parities of polygonal chains -/

/-- Ray parity of the chain `c 0, c 1, ..., c m` at the point `v`. -/
noncomputable def rayC (m : ℕ) (c : ℕ → ℝ × ℝ) (v : ℝ × ℝ) : ZMod 2 :=
  ∑ a ∈ Finset.range m, rayA (c a) (c (a + 1)) v

lemma tele (f : ℕ → ZMod 2) (k : ℕ) :
    ∑ b ∈ Finset.range k, (f b + f (b + 1)) = f 0 + f k := by
  induction k with
  | zero => simp [z2_add_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination z2_add_self (f k)

lemma tele2 (g : ℕ → ℕ → ZMod 2) (m k : ℕ) :
    ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range k,
      (g a b + g a (b + 1) + g (a + 1) b + g (a + 1) (b + 1)) =
      g 0 0 + g 0 k + g m 0 + g m k := by
  have hin : ∀ a, ∑ b ∈ Finset.range k,
      (g a b + g a (b + 1) + g (a + 1) b + g (a + 1) (b + 1)) =
      (g a 0 + g a k) + (g (a + 1) 0 + g (a + 1) k) := by
    intro a
    rw [← tele (g a) k, ← tele (g (a + 1)) k, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [hin]
  rw [show (∑ a ∈ Finset.range m, ((g a 0 + g a k) + (g (a + 1) 0 + g (a + 1) k))) =
      (g 0 0 + g 0 k) + (g m 0 + g m k) from tele (fun a => g a 0 + g a k) m]
  ring

/-- The chain lemma: for two chains whose segments are pairwise disjoint and whose points have
pairwise distinct `x`-coordinates across the chains, the four ray parities at the ends add up to
the interleaving parity of the ends. -/
theorem chain_lemma (m k : ℕ) (c d : ℕ → ℝ × ℝ)
    (hx : ∀ a ≤ m, ∀ b ≤ k, (c a).1 ≠ (d b).1)
    (hd : ∀ a < m, ∀ b < k, ∀ z, z ∈ pseg (c a) (c (a + 1)) → z ∉ pseg (d b) (d (b + 1))) :
    rayC m c (d 0) + rayC m c (d k) + rayC k d (c 0) + rayC k d (c m) =
      phi (c 0) (d 0) + phi (c 0) (d k) + phi (c m) (d 0) + phi (c m) (d k) := by
  have hpair : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range k,
      rayA (c a) (c (a + 1)) (d b) + rayA (c a) (c (a + 1)) (d (b + 1)) +
        rayA (d b) (d (b + 1)) (c a) + rayA (d b) (d (b + 1)) (c (a + 1)) =
      phi (c a) (d b) + phi (c a) (d (b + 1)) + phi (c (a + 1)) (d b) +
        phi (c (a + 1)) (d (b + 1)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    exact seg_lemma (hx a ha.le b hb.le) (hx a ha.le (b + 1) hb) (hx (a + 1) ha b hb.le)
      (hx (a + 1) ha (b + 1) hb) (hd a ha b hb)
  have hsum := Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (hpair a ha))
  have ht2 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range k, (phi (c a) (d b) +
      phi (c a) (d (b + 1)) + phi (c (a + 1)) (d b) + phi (c (a + 1)) (d (b + 1))) =
      phi (c 0) (d 0) + phi (c 0) (d k) + phi (c m) (d 0) + phi (c m) (d k) :=
    tele2 (fun a b => phi (c a) (d b)) m k
  rw [ht2] at hsum
  rw [← hsum]
  have hL1 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range k,
      (rayA (c a) (c (a + 1)) (d b) + rayA (c a) (c (a + 1)) (d (b + 1))) =
      rayC m c (d 0) + rayC m c (d k) := by
    unfold rayC
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact tele (fun b => rayA (c a) (c (a + 1)) (d b)) k
  have hL2 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range k,
      (rayA (d b) (d (b + 1)) (c a) + rayA (d b) (d (b + 1)) (c (a + 1))) =
      rayC k d (c 0) + rayC k d (c m) := by
    rw [Finset.sum_comm]
    unfold rayC
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    exact tele (fun a => rayA (d b) (d (b + 1)) (c a)) m
  calc rayC m c (d 0) + rayC m c (d k) + rayC k d (c 0) + rayC k d (c m)
      = (rayC m c (d 0) + rayC m c (d k)) + (rayC k d (c 0) + rayC k d (c m)) := by ring
    _ = _ := by
      rw [← hL1, ← hL2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring

end OMA.Kast317026

/-! ## Part E: a Kasteleyn signing read off the ray parities

For a perfect matching, the chain lemma applied to every pair of its edges turns the ray parities
into a sum of terms that depend on one edge only, plus the inversion parity of the matching in the
`x`-order of the black vertices. The signing `(-1) ^ (edge term)` therefore gives every perfect
matching the same sign in the determinant (Kasteleyn 1963, here without faces). -/

namespace OMA.Kast317026

open Finset

/-- `±1` from a parity. -/
noncomputable def chi (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

lemma z2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [chi, h11, h10]

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma chi_sum {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    chi (∑ x ∈ s, g x) = ∏ x ∈ s, chi (g x) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [chi_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma abs_chi (z : ZMod 2) : |chi z| = 1 := by
  unfold chi; split_ifs <;> simp

lemma chi_phi {p r : ℝ × ℝ} (h : p.1 ≠ r.1) :
    chi (phi p r) = -((r.1 - p.1) / |r.1 - p.1|) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [phi_pos h', abs_of_pos (sub_pos.mpr h'), div_self (sub_pos.mpr h').ne']
    simp [chi, h10]
  · rw [phi_neg h', abs_of_neg (sub_neg.mpr h'), div_neg, div_self (sub_neg.mpr h').ne]
    simp [chi]

lemma sum_pairs {n : ℕ} (F : Fin n → Fin n → ZMod 2) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (F i j + F j i) = ∑ i, ∑ j ∈ Finset.univ.erase i, F i j := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j =
      ∑ j, (if i < j then F i j else 0) + ∑ j, (if j < i then F i j else 0) := by
    intro i
    rw [← Finset.sum_add_distrib, ← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.mpr h.le]
  have h2 : ∀ i, ∑ j ∈ Finset.Ioi i, (F i j + F j i) =
      ∑ j, (if i < j then F i j + F j i else 0) := by
    intro i
    rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  have h3 : ∑ i, ∑ j, (if j < i then F i j else 0) =
      ∑ i, ∑ j, (if i < j then F j i else 0) := Finset.sum_comm
  simp_rw [h1, h2]
  rw [Finset.sum_add_distrib, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma sum_erase_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → ZMod 2) (i : Fin n) :
    ∑ i' ∈ Finset.univ.erase i, g (σ i') = ∑ j ∈ Finset.univ.erase (σ i), g j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Equiv.sum_comp σ g]

lemma sum_Ioi_add4 {n : ℕ} (a b c d : Fin n → Fin n → ZMod 2) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (a i j + b i j + c i j + d i j) =
      (∑ i, ∑ j ∈ Finset.Ioi i, a i j) + (∑ i, ∑ j ∈ Finset.Ioi i, b i j) +
        (∑ i, ∑ j ∈ Finset.Ioi i, c i j) + ∑ i, ∑ j ∈ Finset.Ioi i, d i j := by
  simp only [Finset.sum_add_distrib]

/-- Kasteleyn signing from polygonal chains in general position. -/
theorem kast_of_chains (n : ℕ) (E : Fin n → Fin n → Bool) (q : Fin n ⊕ Fin n → ℝ × ℝ)
    (m : Fin n → Fin n → ℕ) (c : Fin n → Fin n → ℕ → ℝ × ℝ)
    (h0 : ∀ i j, E i j = true → c i j 0 = q (Sum.inl i))
    (h1 : ∀ i j, E i j = true → c i j (m i j) = q (Sum.inr j))
    (hxv : ∀ u v, u ≠ v → (q u).1 ≠ (q v).1)
    (hx : ∀ i j k l, E i j = true → E k l = true → i ≠ k → j ≠ l →
      ∀ a ≤ m i j, ∀ b ≤ m k l, (c i j a).1 ≠ (c k l b).1)
    (hd : ∀ i j k l, E i j = true → E k l = true → i ≠ k → j ≠ l →
      ∀ a < m i j, ∀ b < m k l, ∀ z, z ∈ pseg (c i j a) (c i j (a + 1)) →
        z ∉ pseg (c k l b) (c k l (b + 1))) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |M i j| = if E i j then 1 else 0) ∧
      |M.det| = (Nat.card {σ : Equiv.Perm (Fin n) // ∀ i, E i (σ i) = true} : ℝ) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ × ℝ, ∀ i, q (Sum.inl i) = w i :=
    ⟨fun i => q (Sum.inl i), fun _ => rfl⟩
  obtain ⟨bl, hbl⟩ : ∃ bl : Fin n → ℝ × ℝ, ∀ j, q (Sum.inr j) = bl j :=
    ⟨fun j => q (Sum.inr j), fun _ => rfl⟩
  have h0' : ∀ i j, E i j = true → c i j 0 = w i := fun i j h => (h0 i j h).trans (hw i)
  have h1' : ∀ i j, E i j = true → c i j (m i j) = bl j := fun i j h => (h1 i j h).trans (hbl j)
  have hwb : ∀ i j, (w i).1 ≠ (bl j).1 := by
    intro i j
    rw [← hw, ← hbl]
    exact hxv _ _ Sum.inl_ne_inr
  have hf : ∀ j j', j ≠ j' → (bl j).1 ≠ (bl j').1 := by
    intro j j' h
    rw [← hbl, ← hbl]
    exact hxv _ _ (fun h' => h (Sum.inr_injective h'))
  obtain ⟨T0, hT0⟩ : ∃ T0 : Fin n → Fin n → ZMod 2, ∀ i j, T0 i j =
      (∑ i' ∈ univ.erase i, rayC (m i j) (c i j) (w i')) +
        ∑ j' ∈ univ.erase j, rayC (m i j) (c i j) (bl j') := ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin n → Fin n → ZMod 2, ∀ i j, T i j = T0 i j + phi (w i) (bl j) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ZMod 2, K = (∑ i, ∑ i' ∈ Ioi i, phi (w i) (w i')) +
      (∑ i, ∑ j, phi (w i) (bl j)) + ∑ i : Fin n, ∑ i' ∈ Ioi i, (1 : ZMod 2) :=
    ⟨(∑ i, ∑ i' ∈ Ioi i, phi (w i) (w i')) + (∑ i, ∑ j, phi (w i) (bl j)) +
      ∑ i : Fin n, ∑ i' ∈ Ioi i, (1 : ZMod 2), rfl⟩
  -- the parity identity for one perfect matching
  have key : ∀ σ : Equiv.Perm (Fin n), (∀ i, E i (σ i) = true) →
      ∑ i, T i (σ i) = K + ∑ i, ∑ i' ∈ Ioi i, phi (bl (σ i)) (bl (σ i')) := by
    intro σ hσ
    obtain ⟨X, hX⟩ : ∃ X : Fin n → Fin n → ZMod 2, ∀ i i', X i i' =
        rayC (m i (σ i)) (c i (σ i)) (w i') + rayC (m i (σ i)) (c i (σ i)) (bl (σ i')) :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin n → ZMod 2, ∀ i i', F i i' = phi (w i) (bl (σ i')) :=
      ⟨_, fun _ _ => rfl⟩
    have hpair : ∀ i i', i ≠ i' → X i i' + X i' i =
        phi (w i) (w i') + (F i i' + F i' i) + 1 + phi (bl (σ i)) (bl (σ i')) := by
      intro i i' hii
      have hne : σ i ≠ σ i' := σ.injective.ne hii
      have hcl := chain_lemma (m i (σ i)) (m i' (σ i')) (c i (σ i)) (c i' (σ i'))
        (hx i (σ i) i' (σ i') (hσ i) (hσ i') hii hne)
        (hd i (σ i) i' (σ i') (hσ i) (hσ i') hii hne)
      rw [h0' _ _ (hσ i), h1' _ _ (hσ i), h0' _ _ (hσ i'), h1' _ _ (hσ i'),
        phi_swap (hwb i' (σ i))] at hcl
      rw [hX i i', hX i' i, hF i i', hF i' i]
      linear_combination hcl
    have hLsum : ∑ i, ∑ i' ∈ Ioi i, (X i i' + X i' i) = ∑ i, T0 i (σ i) := by
      rw [sum_pairs X]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hX, Finset.sum_add_distrib, hT0]
      congr 1
      exact sum_erase_perm σ (fun j => rayC (m i (σ i)) (c i (σ i)) (bl j)) i
    have hFsum : ∀ i, ∑ i' ∈ univ.erase i, F i i' =
        ∑ j, phi (w i) (bl j) - phi (w i) (bl (σ i)) := by
      intro i
      simp only [hF]
      rw [show (∑ i' ∈ univ.erase i, phi (w i) (bl (σ i'))) =
          ∑ j ∈ univ.erase (σ i), phi (w i) (bl j) from
          sum_erase_perm σ (fun j => phi (w i) (bl j)) i,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    have hpairsF : ∑ i, ∑ i' ∈ Ioi i, (F i i' + F i' i) =
        ∑ i, (∑ j, phi (w i) (bl j) - phi (w i) (bl (σ i))) := by
      rw [sum_pairs F]
      exact Finset.sum_congr rfl (fun i _ => hFsum i)
    have hY : ∑ i, ∑ i' ∈ Ioi i, (X i i' + X i' i) =
        ∑ i, ∑ i' ∈ Ioi i,
          (phi (w i) (w i') + (F i i' + F i' i) + 1 + phi (bl (σ i)) (bl (σ i'))) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun i' hi' => hpair i i' (ne_of_lt (Finset.mem_Ioi.mp hi'))))
    rw [hLsum, sum_Ioi_add4 (fun i i' => phi (w i) (w i')) (fun i i' => F i i' + F i' i)
      (fun _ _ => (1 : ZMod 2)) (fun i i' => phi (bl (σ i)) (bl (σ i'))), hpairsF,
      Finset.sum_sub_distrib] at hY
    have hTs : ∑ i, T i (σ i) = ∑ i, T0 i (σ i) + ∑ i, phi (w i) (bl (σ i)) := by
      simp only [hT, Finset.sum_add_distrib]
    rw [hTs, hY, hK]
    ring
  -- Vandermonde: the inversion parity is the sign of the permutation, up to a constant
  have hD : ∀ σ : Equiv.Perm (Fin n), ∏ i, ∏ j ∈ Ioi i, ((bl (σ j)).1 - (bl (σ i)).1) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1) := by
    intro σ
    calc ∏ i, ∏ j ∈ Ioi i, ((bl (σ j)).1 - (bl (σ i)).1)
        = (Matrix.vandermonde (fun j => (bl (σ j)).1)).det :=
          (Matrix.det_vandermonde (fun j => (bl (σ j)).1)).symm
      _ = ((Matrix.vandermonde (fun j => (bl j).1)).submatrix σ id).det := by
          rw [show Matrix.vandermonde (fun j => (bl (σ j)).1) =
            (Matrix.vandermonde (fun j => (bl j).1)).submatrix σ id from by ext i j; rfl]
      _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Matrix.vandermonde (fun j => (bl j).1)).det :=
          Matrix.det_permute σ _
      _ = _ := by rw [Matrix.det_vandermonde]
  have hD1 : ∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
      (fun j hj => sub_ne_zero.mpr (hf _ _ (ne_of_gt (Finset.mem_Ioi.mp hj)))))
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ,
      ∀ i j, M i j = if E i j = true then chi (T i j) else 0 :=
    ⟨fun i j => if E i j = true then chi (T i j) else 0, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = chi K * (∏ i : Fin n, ∏ j ∈ Ioi i, (-1 : ℝ)) *
      ((∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1)) /
        |∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1)|) :=
    ⟨chi K * (∏ i : Fin n, ∏ j ∈ Ioi i, (-1 : ℝ)) * ((∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1)) /
        |∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1)|), rfl⟩
  have hterm : ∀ σ : Equiv.Perm (Fin n), (∀ i, E i (σ i) = true) →
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) = C := by
    intro σ hσ
    have hprod : ∏ i, M i (σ i) = chi (∑ i, T i (σ i)) := by
      rw [chi_sum]
      exact Finset.prod_congr rfl (fun i _ => by rw [hM, if_pos (hσ i)])
    rw [hprod, key σ hσ, chi_add]
    simp_rw [chi_sum]
    have hpp : ∀ i, ∏ i' ∈ Ioi i, chi (phi (bl (σ i)) (bl (σ i'))) =
        (∏ i' ∈ Ioi i, (-1 : ℝ)) * ((∏ i' ∈ Ioi i, ((bl (σ i')).1 - (bl (σ i)).1)) /
          |∏ i' ∈ Ioi i, ((bl (σ i')).1 - (bl (σ i)).1)|) := by
      intro i
      rw [Finset.abs_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i' hi'
      have hne : (bl (σ i)).1 ≠ (bl (σ i')).1 :=
        hf _ _ (σ.injective.ne (ne_of_lt (Finset.mem_Ioi.mp hi')))
      rw [chi_phi hne]
      ring
    simp only [hpp]
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Finset.abs_prod, hD σ, abs_mul]
    have hs2 : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hsabs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsabs, one_mul, hC]
    set s := ((Equiv.Perm.sign σ : ℤ) : ℝ)
    set D1 := ∏ i, ∏ j ∈ Ioi i, ((bl j).1 - (bl i).1)
    have : s * (chi K * ((∏ i : Fin n, ∏ j ∈ Ioi i, (-1 : ℝ)) * (s * D1 / |D1|))) =
        (s * s) * (chi K * (∏ i : Fin n, ∏ j ∈ Ioi i, (-1 : ℝ)) * (D1 / |D1|)) := by ring
    rw [this, hs2, one_mul]
  have hC1 : |C| = 1 := by
    rw [hC, abs_mul, abs_mul, abs_chi, abs_div, abs_abs, div_self (abs_ne_zero.mpr hD1),
      Finset.abs_prod]
    simp [Finset.abs_prod]
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rw [hM]
    split_ifs
    · exact abs_chi _
    · exact abs_zero
  · rw [← Matrix.det_transpose, Matrix.det_apply']
    have hsum : ∀ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Matrix.transpose M (σ i) i =
          if (∀ i, E i (σ i) = true) then C else 0 := by
      intro σ
      simp only [Matrix.transpose_apply]
      split_ifs with hσ
      · exact hterm σ hσ
      · obtain ⟨i, hi⟩ := not_forall.mp hσ
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hM, if_neg hi]), mul_zero]
    rw [Finset.sum_congr rfl (fun σ _ => hsum σ), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, abs_mul, hC1, mul_one, Nat.abs_cast,
      Nat.card_eq_fintype_card, Fintype.card_subtype]

end OMA.Kast317026

/-! ## Part B: from the planar drawing of the statement to chains in general position -/

namespace OMA.Kast317026

open scoped Classical
open OMA.S_mo_317026

/-- Copied from the accepted proof `proofs/Erdos604.erdos_604.variants.average.R2.H2.R1.H1.R1.H1.lean`
(Part 2b): a shear `(x, y) ↦ (x + c y, y)` separating the `x`-coordinates of a finite set. -/
lemma exists_shear_inj (Q : Finset (ℝ × ℝ)) :
    ∃ c : ℝ, ∀ p ∈ Q, ∀ q ∈ Q, p.1 + c * p.2 = q.1 + c * q.2 → p = q := by
  classical
  let bad : Finset ℝ :=
    (Q ×ˢ Q).image (fun pq => if pq.1.2 = pq.2.2 then 0 else -(pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2))
  have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨c, -, hc⟩ := hinf.exists_notMem_finset bad
  refine ⟨c, fun p hp q hq heq => ?_⟩
  by_cases hy : p.2 = q.2
  · exact Prod.ext (by rw [hy] at heq; linarith) hy
  · exfalso
    apply hc
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    rw [if_neg hy]
    have hne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
    field_simp [hne]
    linarith

/-- The plane `ℝ × ℝ` into the Euclidean plane. -/
noncomputable def toE (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1

lemma continuous_toE : Continuous toE :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma toProd_toE (p : ℝ × ℝ) : toProd (toE p) = p := by
  apply Prod.ext <;> simp [toProd, toE]

lemma toE_inj : Function.Injective toE := by
  intro p q h
  rw [← toProd_toE p, ← toProd_toE q, h]

lemma getD_mem_chainUnion (L : List (ℝ × ℝ)) (hL : 2 ≤ L.length) (a : ℕ) (ha : a ≤ L.length - 1) :
    L.getD a 0 ∈ chainUnion L := by
  by_cases h : a + 1 < L.length
  · refine ⟨a, h, ⟨0, le_refl _, zero_le_one, ?_⟩⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp
  · obtain rfl : a = L.length - 2 + 1 := by omega
    refine ⟨L.length - 2, by omega, ⟨1, zero_le_one, le_refl _, ?_⟩⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp

lemma pseg_sub_chainUnion (L : List (ℝ × ℝ)) (a : ℕ) (ha : a + 1 < L.length) :
    pseg (L.getD a 0) (L.getD (a + 1) 0) ⊆ chainUnion L := by
  intro z hz
  refine ⟨a, ha, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ha] at hz
  exact hz

lemma getD_mem_toFinset (L : List (ℝ × ℝ)) (a : ℕ) (ha : a < L.length) :
    L.getD a 0 ∈ L.toFinset := by
  rw [List.getD_eq_getElem _ _ ha, List.mem_toFinset]
  exact List.getElem_mem ha

lemma pseg_shear {κ : ℝ} {a b z : ℝ × ℝ}
    (hz : z ∈ pseg (a.1 + κ * a.2, a.2) (b.1 + κ * b.2, b.2)) :
    (z.1 - κ * z.2, z.2) ∈ pseg a b := by
  obtain ⟨t, ht0, ht1, rfl⟩ := hz
  refine ⟨t, ht0, ht1, ?_⟩
  apply Prod.ext <;> dsimp only <;> ring

/-- Chains in general position from the planar drawing of the statement. -/
theorem chains_of_drawing {n : ℕ} (E : Edges n) (hP : HasPlanarDrawing E) :
    ∃ (q : Fin n ⊕ Fin n → ℝ × ℝ) (m : Fin n → Fin n → ℕ) (c : Fin n → Fin n → ℕ → ℝ × ℝ),
      (∀ i j, E i j = true → c i j 0 = q (Sum.inl i)) ∧
      (∀ i j, E i j = true → c i j (m i j) = q (Sum.inr j)) ∧
      (∀ u v, u ≠ v → (q u).1 ≠ (q v).1) ∧
      (∀ i j k l, E i j = true → E k l = true → i ≠ k → j ≠ l →
        ∀ a ≤ m i j, ∀ b ≤ m k l, (c i j a).1 ≠ (c k l b).1) ∧
      (∀ i j k l, E i j = true → E k l = true → i ≠ k → j ≠ l →
        ∀ a < m i j, ∀ b < m k l, ∀ z, z ∈ pseg (c i j a) (c i j (a + 1)) →
          z ∉ pseg (c k l b) (c k l (b + 1))) := by
  obtain ⟨pos, hpos, arc, harc, hdisj⟩ := hP
  have hcont : ∀ i j, E i j = true →
      Continuous (fun t : unitInterval => toE (arc i j (t : ℝ))) := by
    intro i j h
    exact continuous_toE.comp ((harc i j h).1.comp_continuous continuous_subtype_val
      (fun t => t.2))
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin n × Fin n → C(unitInterval, EuclideanSpace ℝ (Fin 2)),
      ∀ e : Fin n × Fin n, E e.1 e.2 = true → ∀ t : unitInterval,
        γ e t = toE (arc e.1 e.2 (t : ℝ)) := by
    refine ⟨fun e => if h : E e.1 e.2 = true then ⟨_, hcont e.1 e.2 h⟩
      else ContinuousMap.const _ 0, ?_⟩
    intro e he t
    simp only [dif_pos he]
    try rfl
  let A : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image (fun v => toE (pos v))
  let Es : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => E e.1 e.2 = true)
  have hEs : ∀ e, e ∈ Es ↔ E e.1 e.2 = true := by
    intro e; simp [Es]
  have hmemI : ∀ t : unitInterval, (t : ℝ) ∈ interval := fun t => t.2
  have hγ0 : ∀ e ∈ Es, γ e 0 = toE (pos (Sum.inl e.1)) := by
    intro e he
    rw [hγ e ((hEs e).mp he)]
    exact congrArg toE (harc _ _ ((hEs e).mp he)).2.2.1
  have hγ1 : ∀ e ∈ Es, γ e 1 = toE (pos (Sum.inr e.2)) := by
    intro e he
    rw [hγ e ((hEs e).mp he)]
    exact congrArg toE (harc _ _ ((hEs e).mp he)).2.2.2.1
  have h0I : (0 : ℝ) ∈ interval := ⟨le_refl _, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_refl _⟩
  let D : CurveDrawing A Es :=
    { γ := γ
      hinj := by
        intro e he t s hts
        have hE := (hEs e).mp he
        rw [hγ e hE, hγ e hE] at hts
        exact Subtype.ext ((harc _ _ hE).2.1 (hmemI t) (hmemI s) (toE_inj hts))
      h0 := fun e he => by
        rw [hγ0 e he]; exact Finset.mem_image_of_mem (fun v => toE (pos v)) (Finset.mem_univ _)
      h1 := fun e he => by
        rw [hγ1 e he]; exact Finset.mem_image_of_mem (fun v => toE (pos v)) (Finset.mem_univ _)
      hint := by
        intro e he t ht0 ht1 hA
        have hE := (hEs e).mp he
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hA
        rw [hγ e hE] at hv
        have hv' := toE_inj hv
        have ht0' : (0 : ℝ) < t := ht0
        have ht1' : (t : ℝ) < 1 := ht1
        by_cases hv1 : v = Sum.inl e.1
        · subst hv1
          rw [← (harc _ _ hE).2.2.1] at hv'
          have := (harc _ _ hE).2.1 h0I (hmemI t) hv'
          linarith
        · by_cases hv2 : v = Sum.inr e.2
          · subst hv2
            rw [← (harc _ _ hE).2.2.2.1] at hv'
            have := (harc _ _ hE).2.1 h1I (hmemI t) hv'
            linarith
          · exact (harc _ _ hE).2.2.2.2 v hv1 hv2 ⟨t, hmemI t, hv'.symm⟩ }
  have hdisj_int : ∀ e ∈ Es, ∀ f ∈ Es, e ≠ f →
      (Set.range (D.γ e) ∩ Set.range (D.γ f)) \ (A : Set _) = ∅ := by
    intro e he f hf hef
    have hE := (hEs e).mp he
    have hF := (hEs f).mp hf
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨⟨t, rfl⟩, ⟨s, hs⟩⟩, hnA⟩
    have hA0 : ∀ g ∈ Es, ∀ r : unitInterval, ((r : ℝ) = 0 ∨ (r : ℝ) = 1) →
        D.γ g r ∈ (A : Set _) := by
      intro g hg r hr
      rcases hr with hr | hr
      · have : r = 0 := Subtype.ext hr
        subst this; exact D.h0 g hg
      · have : r = 1 := Subtype.ext hr
        subst this; exact D.h1 g hg
    have ht : (0 : ℝ) < t ∧ (t : ℝ) < 1 := by
      refine ⟨lt_of_le_of_ne t.2.1 (fun h => hnA (hA0 e he t (Or.inl h.symm))),
        lt_of_le_of_ne t.2.2 (fun h => hnA (hA0 e he t (Or.inr h)))⟩
    have hs' : (0 : ℝ) < s ∧ (s : ℝ) < 1 := by
      refine ⟨lt_of_le_of_ne s.2.1 (fun h => hnA (hs ▸ hA0 f hf s (Or.inl h.symm))),
        lt_of_le_of_ne s.2.2 (fun h => hnA (hs ▸ hA0 f hf s (Or.inr h)))⟩
    have heq : arc f.1 f.2 s = arc e.1 e.2 t := by
      have h12 : γ f s = γ e t := hs
      rw [hγ f hF, hγ e hE] at h12
      exact toE_inj h12
    have hne : (e.1, e.2) ≠ (f.1, f.2) := by simpa using hef
    exact Set.disjoint_left.mp (hdisj e.1 e.2 f.1 f.2 hE hF hne) ⟨(t : ℝ), ht, rfl⟩
      ⟨(s : ℝ), hs', heq⟩
  obtain ⟨P, hP⟩ := planar_chains A Es D hdisj_int
  -- vertices on chains, and disjointness of chains of disjoint edges
  have hV : ∀ e ∈ Es, ∀ v, pos v ∈ chainUnion (P e) → v = Sum.inl e.1 ∨ v = Sum.inr e.2 := by
    intro e he v hv
    rw [← toProd_toE (pos v)] at hv
    rcases (hP e he).2.2.2 (toE (pos v))
      (Finset.mem_image_of_mem (fun v => toE (pos v)) (Finset.mem_univ v)) hv
      with h | h
    · left; exact hpos (toE_inj (h.trans (hγ0 e he)))
    · right; exact hpos (toE_inj (h.trans (hγ1 e he)))
  have hX : ∀ e ∈ Es, ∀ f ∈ Es, e.1 ≠ f.1 → e.2 ≠ f.2 →
      ∀ z, z ∈ chainUnion (P e) → z ∉ chainUnion (P f) := by
    intro e he f hf h1 h2 z hze hzf
    have hef : e ≠ f := fun h => h1 (congrArg Prod.fst h)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ((hP e he).2.2.1 f hf hef z hze hzf)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    rw [toProd_toE] at hze hzf
    rcases hV e he v hze with rfl | rfl <;> rcases hV f hf _ hzf with h | h
    · exact h1 (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact h2 (Sum.inr_injective h)
  -- lengths and endpoints
  have hlen : ∀ e ∈ Es, 2 ≤ (P e).length := fun e he => (hP e he).1
  have hstart : ∀ e ∈ Es, (P e).getD 0 0 = pos (Sum.inl e.1) := by
    intro e he
    obtain ⟨h0, _, he0, _⟩ := (hP e he).2.1
    rw [List.getD_eq_getElem _ _ h0, he0]
    show toProd (γ e 0) = _
    rw [hγ0 e he, toProd_toE]
  have hend : ∀ e ∈ Es, (P e).getD ((P e).length - 1) 0 = pos (Sum.inr e.2) := by
    intro e he
    obtain ⟨_, h1, _, he1⟩ := (hP e he).2.1
    rw [List.getD_eq_getElem _ _ h1, he1]
    show toProd (γ e 1) = _
    rw [hγ1 e he, toProd_toE]
  -- the shear
  let Q : Finset (ℝ × ℝ) := Finset.univ.image pos ∪ Es.biUnion (fun e => (P e).toFinset)
  obtain ⟨κ, hκ⟩ := exists_shear_inj Q
  have hQv : ∀ v, pos v ∈ Q :=
    fun v => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hQc : ∀ e ∈ Es, ∀ a ≤ (P e).length - 1, (P e).getD a 0 ∈ Q := by
    intro e he a ha
    have := hlen e he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e, he, getD_mem_toFinset _ _ (by omega)⟩)
  let sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + κ * p.2, p.2)
  refine ⟨fun v => sh (pos v), fun i j => (P (i, j)).length - 1,
    fun i j a => sh ((P (i, j)).getD a 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have he : (i, j) ∈ Es := (hEs _).mpr h
    show sh _ = sh _
    rw [hstart _ he]
  · intro i j h
    have he : (i, j) ∈ Es := (hEs _).mpr h
    show sh _ = sh _
    rw [hend _ he]
  · intro u v huv hx
    exact huv (hpos (hκ _ (hQv u) _ (hQv v) hx))
  · intro i j k l hij hkl hik hjl a ha b hb hx
    have he : (i, j) ∈ Es := (hEs _).mpr hij
    have hf : (k, l) ∈ Es := (hEs _).mpr hkl
    have heq := hκ _ (hQc _ he a ha) _ (hQc _ hf b hb) hx
    exact hX _ he _ hf hik hjl _ (getD_mem_chainUnion _ (hlen _ he) a ha)
      (by rw [heq]; exact getD_mem_chainUnion _ (hlen _ hf) b hb)
  · intro i j k l hij hkl hik hjl a ha b hb z hz1 hz2
    have he : (i, j) ∈ Es := (hEs _).mpr hij
    have hf : (k, l) ∈ Es := (hEs _).mpr hkl
    have hl1 := hlen _ he
    have hl2 := hlen _ hf
    have ha' : a < (P (i, j)).length - 1 := ha
    have hb' : b < (P (k, l)).length - 1 := hb
    exact hX _ he _ hf hik hjl _
      (pseg_sub_chainUnion _ a (by omega) (pseg_shear hz1))
      (pseg_sub_chainUnion _ b (by omega) (pseg_shear hz2))

end OMA.Kast317026

/-! ## Part F: volumes of cube images and the assembly -/

namespace OMA.Kast317026

open OMA.S_mo_317026 MeasureTheory

lemma cubeVolume_eq {n : ℕ} (M : Mat n) : cubeVolume M = |M.det| := by
  unfold cubeVolume
  have h1 : M.mulVec '' Set.Icc (0 : Fin n → ℝ) 1 = (Matrix.toLin' M) '' Set.Icc 0 1 := rfl
  rw [h1, MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin', Real.volume_Icc_pi]
  simp

lemma orientedVolume_eq_det {n : ℕ} (M : Mat n) : orientedVolume M = M.det := by
  unfold orientedVolume
  rw [cubeVolume_eq]
  split_ifs with h
  · exact abs_of_nonneg h
  · rw [abs_of_neg (not_le.mp h), neg_neg]

end OMA.Kast317026

theorem OMA.solution : type_of% @OMA.S_mo_317026.main := by
  refine ⟨fun n E hP => ?_, fun n k E M weight _ hsum => ?_⟩
  · obtain ⟨q, m, c, h0, h1, hxv, hx, hd⟩ := OMA.Kast317026.chains_of_drawing E hP
    obtain ⟨M, hM, hdet⟩ := OMA.Kast317026.kast_of_chains n E q m c h0 h1 hxv hx hd
    exact ⟨M, hM, by rw [OMA.Kast317026.cubeVolume_eq]; exact hdet⟩
  · simp only [OMA.Kast317026.orientedVolume_eq_det]
    exact hsum

