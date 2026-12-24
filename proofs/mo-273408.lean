import OMAStatements.S_mo_273408
import Mathlib

/-!
# mo-273408: minimum size of a planar bipartite graph with `2^n` perfect matchings

Upper bound: disjoint unions of `K₃,₃ − e` (four perfect matchings, three vertices per side), plus a
square `K₂,₂` for odd `n` (and `K₁,₁` for `n = 0`), drawn with straight segments in disjoint
vertical strips.

Lower bound (without Bregman's theorem): for a crossing-free drawing, a Kasteleyn signing `M` of the
biadjacency matrix has `|det M| = #perfect matchings` (Part A-E, copied from our accepted proof
`proofs/mo-317026.lean`, which credits the Erdős 604 crossing-lemma development for Part A). Then
`det(M)² = det(M Mᵀ) ≤ (tr(M Mᵀ)/k)^k = (E/k)^k` by AM-GM on the eigenvalues of the Gram matrix, and
the bipartite Euler bound `E ≤ 2V = 4k` (Part G: the linear-algebraic Euler bound of
@JaviSoto's accepted proof `proofs/Erdos604.erdos_604.variants.average.R2.H1.lean`, adapted to
bipartite graphs: nonzero circulations then use at least four edges) gives `4^n ≤ 4^k`, so `n ≤ k`
and `2^(4n) ≤ 16^k ≤ 24^k`.
-/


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

/-- Local copy of the drawing format of the statement of mo-317026, used by the kit below. -/
abbrev Edges (n : ℕ) := Fin n → Fin n → Bool

/-- Points of the plane. -/
abbrev Point := ℝ × ℝ

/-- The parameter interval. -/
def interval : Set ℝ := Set.Icc 0 1

/-- Crossing-free drawing of a bipartite graph (format of mo-317026). -/
def HasPlanarDrawing {n : ℕ} (E : Edges n) : Prop :=
  ∃ pos : Fin n ⊕ Fin n → Point, Function.Injective pos ∧
    ∃ arc : Fin n → Fin n → ℝ → Point,
      (∀ i j, E i j = true →
        ContinuousOn (arc i j) interval ∧ Set.InjOn (arc i j) interval ∧
        arc i j 0 = pos (Sum.inl i) ∧ arc i j 1 = pos (Sum.inr j) ∧
        ∀ v, v ≠ Sum.inl i → v ≠ Sum.inr j → pos v ∉ (arc i j '' interval)) ∧
      (∀ i j k l, E i j = true → E k l = true → (i, j) ≠ (k, l) →
        Disjoint (arc i j '' Set.Ioo 0 1) (arc k l '' Set.Ioo 0 1))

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

/-! ## Part G: bipartite Euler bound (adapted from @JaviSoto, Erdős 604 R2.H1) -/


/- # Euler's edge bound for simple graphs drawn by arcs in the plane

Split each arc into two vertex branches and a middle connector. Rounding the compact pieces
together to a fine square grid preserves their intersections and connectedness. This realizes
the graph as a minor of a finite grid subgraph. Discrete integration identifies grid circulations
with the differences of face potentials, a property preserved by contracting connected branch
sets. Rank-nullity and counting the nonzero entries of face boundaries give `E ≤ 3V`.
Credit: @JaviSoto. -/

section

/- Discretization of compact connected drawings by connected subgraphs of the square lattice. -/

open Set Filter Topology

namespace OMA.Grid652

/-- Integer lattice with the four axis-aligned unit steps. -/
def squareGrid : SimpleGraph (ℤ × ℤ) where
  Adj v w := (v.1 = w.1 ∧ |v.2 - w.2| = 1) ∨ (v.2 = w.2 ∧ |v.1 - w.1| = 1)
  symm := ⟨by
    intro v w h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩
    · exact Or.inl ⟨h.symm, (abs_sub_comm _ _).trans k⟩
    · exact Or.inr ⟨h.symm, (abs_sub_comm _ _).trans k⟩⟩
  loopless := ⟨by intro v; simp⟩

noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋, ⌊p.2⌋)

/-- The nine grid vertices centered on the lower-left corner of the unit square containing p. -/
def pixel (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {v | |v.1 - (snap p).1| ≤ 1 ∧ |v.2 - (snap p).2| ≤ 1}

def raster (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) := {v | ∃ p ∈ K, v ∈ pixel p}

lemma snap_mem (p : ℝ × ℝ) : snap p ∈ pixel p := by simp [pixel]

lemma floor_close {a b : ℝ} (hab : |a - b| < 1) : |⌊a⌋ - ⌊b⌋| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
  have h₃ := Int.floor_le a
  have h₄ := Int.floor_le b
  have h₅ := Int.lt_floor_add_one a
  have h₆ := Int.lt_floor_add_one b
  have h₇ : (⌊a⌋ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
  have h₈ : (⌊b⌋ : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
  have h₉ : ⌊a⌋ < ⌊b⌋ + 2 := by exact_mod_cast h₇
  have h₁₀ : ⌊b⌋ < ⌊a⌋ + 2 := by exact_mod_cast h₈
  rw [abs_le]
  omega

lemma snap_mem_of_close {p q : ℝ × ℝ} (h : dist q p < 1) : snap q ∈ pixel p := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  exact ⟨floor_close h.1, floor_close h.2⟩

lemma pixel_reachable {S : Set (ℤ × ℤ)} {p : ℝ × ℝ} (hS : pixel p ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ pixel p) :
    (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨v, hS hv⟩ := by
  obtain ⟨hx,hy⟩ := hv
  let m : ℤ × ℤ := (v.1, (snap p).2)
  have hm : m ∈ pixel p := ⟨hx, by simp [m]⟩
  have h₁ : (squareGrid.induce S).Reachable ⟨snap p, hS (snap_mem p)⟩ ⟨m, hS hm⟩ := by
    by_cases h : v.1 = (snap p).1
    · have he : (⟨snap p, hS (snap_mem p)⟩ : S) = ⟨m, hS hm⟩ :=
        Subtype.ext (Prod.ext h.symm rfl)
      rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.induce_adj]
      apply Or.inr
      have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
      exact ⟨rfl, by rw [abs_sub_comm]; change |v.1 - (snap p).1| = 1; omega⟩
  apply h₁.trans
  by_cases h : v.2 = (snap p).2
  · have he : (⟨m, hS hm⟩ : S) = ⟨v, hS ⟨hx,hy⟩⟩ := Subtype.ext (Prod.ext rfl h.symm)
    rw [he]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj]
    apply Or.inl
    have hpos := abs_pos.mpr (sub_ne_zero.mpr h)
    exact ⟨rfl, by rw [abs_sub_comm]; change |v.2 - (snap p).2| = 1; omega⟩

lemma raster_preconnected {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) :
    (squareGrid.induce (raster K)).Preconnected := by
  let toVertex (p : K) : raster K := ⟨snap p.val, p.val, p.property, snap_mem _⟩
  have sameComponent (p q : K) (h : dist q.val p.val < 1) :
      (squareGrid.induce (raster K)).Reachable (toVertex p) (toVertex q) :=
    pixel_reachable (S := raster K) (p := p.val) (fun _ hv => ⟨p.val, p.property,hv⟩)
      (snap_mem_of_close h)
  intro a b
  obtain ⟨x,hx,hax⟩ := a.property
  obtain ⟨y,hy,hby⟩ := b.property
  let P (z : K) := (squareGrid.induce (raster K)).Reachable (toVertex ⟨x,hx⟩) (toVertex z)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have h := sameComponent z w hw
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hxy : P ⟨y,hy⟩ := (hl.apply_eq_of_preconnectedSpace ⟨y,hy⟩ ⟨x,hx⟩).symm ▸
    SimpleGraph.Reachable.refl _
  exact (pixel_reachable (S := raster K) (p := x) (fun _ hv => ⟨x,hx,hv⟩) hax).symm.trans
    (hxy.trans (pixel_reachable (S := raster K) (p := y) (fun _ hv => ⟨y,hy,hv⟩) hby))

lemma raster_finite {K : Set (ℝ × ℝ)} (hK : IsCompact K) : (raster K).Finite := by
  obtain ⟨lx,hlx⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨ly,hly⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨ux,hux⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨uy,huy⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊lx⌋ - 1, ⌊ly⌋ - 1) (⌊ux⌋ + 1, ⌊uy⌋ + 1)).subset
  rintro v ⟨p,hp,hx,hy⟩
  have ax' : ⌊lx⌋ ≤ ⌊p.1⌋ := Int.floor_mono (hlx ⟨p,hp,rfl⟩)
  have ay' : ⌊ly⌋ ≤ ⌊p.2⌋ := Int.floor_mono (hly ⟨p,hp,rfl⟩)
  have bx' : ⌊p.1⌋ ≤ ⌊ux⌋ := Int.floor_mono (hux ⟨p,hp,rfl⟩)
  have by'' : ⌊p.2⌋ ≤ ⌊uy⌋ := Int.floor_mono (huy ⟨p,hp,rfl⟩)
  change |v.1 - ⌊p.1⌋| ≤ 1 at hx
  change |v.2 - ⌊p.2⌋| ≤ 1 at hy
  rw [abs_le] at hx hy
  exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

noncomputable def scale (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1/h, p.2/h)

lemma scale_continuous (h : ℝ) : Continuous (scale h) :=
  (continuous_fst.div_const h).prodMk (continuous_snd.div_const h)

def rasterAt (h : ℝ) (K : Set (ℝ × ℝ)) := raster (scale h '' K)

private lemma pixel_error {z : ℤ} {p h : ℝ} (hh : 0 < h) (hz : |z - ⌊p/h⌋| ≤ 1) :
    |h * z - p| < 2*h := by
  have h₁ := Int.floor_le (p/h)
  have h₂ := Int.lt_floor_add_one (p/h)
  obtain ⟨hx,hy⟩ := abs_le.mp hz
  have hx' : (-1 : ℝ) ≤ z - (⌊p/h⌋ : ℤ) := by exact_mod_cast hx
  have hy' : (z : ℝ) - (⌊p/h⌋ : ℤ) ≤ 1 := by exact_mod_cast hy
  have h₃ := (le_div_iff₀ hh).mp h₁
  have h₄ := (div_lt_iff₀ hh).mp h₂
  rw [abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hx' hh.le,
    mul_le_mul_of_nonneg_right hy' hh.le]

lemma rasterAt_thickening {z : ℤ × ℤ} {h : ℝ} {K : Set (ℝ × ℝ)}
    (hh : 0 < h) (hz : z ∈ rasterAt h K) :
    (h * z.1, h * z.2) ∈ Metric.thickening (2*h) K := by
  obtain ⟨_,⟨p,hp,rfl⟩,hx,hy⟩ := hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨p,hp,?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨pixel_error hh hx, pixel_error hh hy⟩

lemma eventually_rasterAt_disjoint_iff {K L : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (rasterAt h K) (rasterAt h L) ↔ Disjoint K L := by
  by_cases hd : Disjoint K L
  · obtain ⟨r,hr,hsep⟩ := hd.exists_thickenings hK hL.isClosed
    have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < r/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hhr
    refine ⟨fun _ => hd,fun _ => Set.disjoint_left.mpr ?_⟩
    intro z hz hw
    have hlt : 2*h ≤ r := by linarith
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hz))
      (Metric.thickening_mono hlt _ (rasterAt_thickening hh hw))
  · filter_upwards with h
    refine ⟨fun hgrid => ?_, fun hdis => (hd hdis).elim⟩
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp hgrid
      (show snap (scale h p) ∈ rasterAt h K from ⟨_,⟨p,hp,rfl⟩,snap_mem _⟩)
      (show snap (scale h p) ∈ rasterAt h L from ⟨_,⟨p,hq,rfl⟩,snap_mem _⟩)

/-- A finite family of compact connected plane sets admits finite connected lattice models
    with exactly the same intersection relation, and the mesh may be chosen arbitrarily fine. -/
theorem finite_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (∀ i, (rasterAt h (K i)).Finite ∧ (squareGrid.induce (rasterAt h (K i))).Preconnected) ∧
      (∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j)) := by
  have pairs : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ i j, Disjoint (rasterAt h (K i)) (rasterAt h (K j)) ↔ Disjoint (K i) (K j) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_rasterAt_disjoint_iff (hc i) (hc j)
  filter_upwards [pairs] with h hh
  exact ⟨fun i => ⟨raster_finite ((hc i).image (scale_continuous h)),
    raster_preconnected ((hp i).image _ (scale_continuous h).continuousOn)⟩, hh⟩

open scoped EuclideanGeometry

def coords (p : (EuclideanSpace ℝ (Fin 2))) : ℝ × ℝ := (p 0, p 1)

lemma coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma coords_continuous : Continuous coords :=
  (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

/-- Joint rasterization for the formal conjecture's Euclidean-space model, including empty sets. -/
theorem plane_grid_realization {ι : Type*} [Finite ι] (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hc : ∀ i, IsCompact (K i)) (hp : ∀ i, IsPreconnected (K i)) :
    ∃ A : ι → Set (ℤ × ℤ),
      (∀ i, (A i).Finite ∧ (squareGrid.induce (A i)).Preconnected) ∧
      (∀ i j, Disjoint (A i) (A j) ↔ Disjoint (K i) (K j)) := by
  obtain ⟨h, h₁, h₂⟩ := (finite_grid_realization (fun i => coords '' K i)
    (fun i => (hc i).image coords_continuous)
    (fun i => (hp i).image _ coords_continuous.continuousOn)).exists
  exact ⟨_,h₁,fun i j => (h₂ i j).trans (Set.disjoint_image_iff coords_injective)⟩


end OMA.Grid652

/- Face potentials under deletion and contraction of finite directed networks. -/

open scoped BigOperators

namespace OMA.Grid652

variable {W V E J F : Type*}

noncomputable def atom (w : W) (u : W) : ℚ := by classical exact if w = u then 1 else 0

/-- Push a function of finite support forward, summing its coefficients over each fiber. -/
noncomputable def push [Fintype W] (f : W → V) : (W → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z := ∑ w, z w • atom (f w)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.smul_sum, mul_smul]

lemma push_atom [Fintype W] (f : W → V) (w : W) : push f (atom w) = atom (f w) := by
  classical
  change (∑ u, (if w = u then (1 : ℚ) else 0) • atom (f u)) = _
  simp [ite_smul]

lemma push_comp [Fintype W] [Fintype V] {U : Type*} (f : W → V) (g : V → U)
    (z : W → ℚ) : push g (push f z) = push (g ∘ f) z := by
  change push g (∑ w, z w • atom (f w)) = _
  simp only [map_sum, map_smul, push_atom]
  rfl

lemma push_id [Fintype W] (z : W → ℚ) : push id z = z := by
  classical
  ext w
  simp [push, atom]

noncomputable def net [Fintype E] (s t : E → V) : (E → ℚ) →ₗ[ℚ] (V → ℚ) :=
  push t - push s

lemma net_atom [Fintype E] (s t : E → V) (e : E) : net s t (atom e) = atom (t e) - atom (s e) := by
  simp [net, push_atom]

lemma net_push [Fintype W] [Fintype E] (s t : E → W) (π : W → V) (z : E → ℚ) :
    push π (net s t z) = net (π ∘ s) (π ∘ t) z := by simp [net, map_sub, push_comp]

lemma net_sum [Fintype E] [Fintype J] (s t : E ⊕ J → W) (z : E → ℚ) (w : J → ℚ) :
    net s t (Sum.elim z w) =
      net (s ∘ Sum.inl) (t ∘ Sum.inl) z + net (s ∘ Sum.inr) (t ∘ Sum.inr) w := by
  simp [net, push, Fintype.sum_sum_type]
  abel

/-- An exact dual means the divergence-free flows are exactly the edge differences of
    face potentials. The face on either side need not be different. -/
def ExactDual [Fintype E] (s t : E → V) (l r : E → F) : Prop :=
  ∀ z : E → ℚ, net s t z = 0 ↔ ∃ c : F → ℚ, ∀ e, z e = c (l e) - c (r e)

/-- Connectedness of a fiber is needed only to route the difference of two unit sources
    along its internal edges. The equivalence closure of edge endpoint pairs suffices. -/
lemma atom_sub_mem_range_of_joined [Fintype J] (s t : J → W) {a b : W}
    (h : Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) a b) :
    atom b - atom a ∈ LinearMap.range (net s t) := by
  induction h with
  | rel a b h =>
    obtain ⟨j,rfl,rfl⟩ := h
    exact ⟨atom j,net_atom s t j⟩
  | refl a => simp
  | symm a b _ ih => simpa using (LinearMap.range (net s t)).neg_mem ih
  | trans a b c _ _ ih₁ ih₂ =>
    convert (LinearMap.range (net s t)).add_mem ih₂ ih₁ using 1
    abel

lemma mem_internal_range [Fintype J] [Fintype W] [Fintype V] (s t : J → W)
    (π : W → V) (anchor : V → W)
    (joined : ∀ w, Relation.EqvGen (fun x y => ∃ j, s j = x ∧ t j = y) (anchor (π w)) w)
    {b : W → ℚ} (hb : push π b = 0) :
    b ∈ LinearMap.range (net s t) := by
  have h₁ : (∑ w, b w • (atom w - atom (anchor (π w)))) ∈ LinearMap.range (net s t) :=
    Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_sub_mem_range_of_joined s t (joined w))
  have h₂ : push (anchor ∘ π) b = 0 := by rw [← push_comp, hb, map_zero]
  simp only [smul_sub, Finset.sum_sub_distrib] at h₁
  change push id b - push (anchor ∘ π) b ∈ _ at h₁
  simpa [push_id, h₂] using h₁

/-- Contract connected internal branch sets by forgetting their edges in the dual. -/
theorem exactDual_contract [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (l r : E ⊕ J → F) (hD : ExactDual s t l r)
    (π : W → V) (anchor : V → W) (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w) :
    ExactDual (π ∘ s ∘ Sum.inl) (π ∘ t ∘ Sum.inl) (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  have collapsed (w : J → ℚ) : push π (net (s ∘ Sum.inr) (t ∘ Sum.inr) w) = 0 := by
    rw [net_push]
    have heq : π ∘ s ∘ Sum.inr = π ∘ t ∘ Sum.inr := funext internal
    simp [heq, net]
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := mem_internal_range (s ∘ Sum.inr) (t ∘ Sum.inr) π anchor joined
      (b := -net (s ∘ Sum.inl) (t ∘ Sum.inl) z) (by rw [map_neg, net_push, hz, neg_zero])
    have hfull : net s t (Sum.elim z w) = 0 := by rw [net_sum, hw, add_neg_cancel]
    obtain ⟨c,hc⟩ := (hD _).mp hfull
    exact ⟨c,fun e => hc (.inl e)⟩
  · rintro ⟨c,hc⟩
    let w (j : J) := c (l (.inr j)) - c (r (.inr j))
    have hfull : net s t (Sum.elim z w) = 0 :=
      (hD _).mpr ⟨c,fun e => by cases e with | inl e => exact hc e | inr j => rfl⟩
    have hh := congrArg (push π) hfull
    simpa only [net_sum, map_add, collapsed, add_zero, net_push, map_zero] using hh

abbrev GridPoint := ℤ × ℤ
abbrev GridEdge := GridPoint ⊕ GridPoint

/-- Each oriented edge is indexed by its head, with horizontal edges in the left summand. -/
def gridHead : GridEdge → GridPoint := Sum.elim id id
def gridTail : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1-1,p.2)) (fun p => (p.1,p.2-1))
def faceLeft : GridEdge → GridPoint :=
  Sum.elim id (fun p => (p.1+1,p.2))
def faceRight : GridEdge → GridPoint :=
  Sum.elim (fun p => (p.1,p.2+1)) id

/-- A discrete integral on all integer coordinates, based at zero. -/
def primitive (f : ℤ → ℚ) (x : ℤ) : ℚ :=
  x.inductionOn' 0 0 (fun i _ a => a + f i) (fun i _ a => a - f (i-1))

lemma primitive_zero (f : ℤ → ℚ) : primitive f 0 = 0 := Int.inductionOn'_self

lemma primitive_succ (f : ℤ → ℚ) (x : ℤ) : primitive f (x+1) = primitive f x + f x := by
  by_cases hx : 0 ≤ x
  · exact Int.inductionOn'_add_one hx
  · have he : primitive f (x+1-1) = primitive f (x+1) - f (x+1-1) :=
      Int.inductionOn'_sub_one (by omega : x+1 ≤ (0:ℤ))
    simp only [add_sub_cancel_right] at he
    linarith

lemma grid_integral (H V : ℤ → ℤ → ℚ)
    (hdiv : ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j) :
    ∃ c : GridPoint → ℚ, (∀ i j, H i j = c (i,j) - c (i,j+1)) ∧
      (∀ i j, V i j = c (i+1,j) - c (i,j)) := by
  let c (p : GridPoint) := primitive (fun i => V i p.2) p.1 - primitive (H 0) p.2
  have hv (i j : ℤ) : c (i+1,j) = c (i,j) + V i j := by simp [c, primitive_succ]; ring
  refine ⟨c,?_,fun i j => by rw [hv]; ring⟩
  intro i j
  have step (i : ℤ) :
      (H i j = c (i,j) - c (i,j+1)) ↔ (H (i+1) j = c (i+1,j) - c (i+1,j+1)) := by
    rw [hv, hv]
    constructor <;> intro hh <;> linarith [hdiv i j]
  refine Int.inductionOn' i 0 ?_ (fun n _ => (step n).mp) ?_
  · simp [c,primitive_zero,primitive_succ]
  · intro n _ ih
    apply (step (n-1)).mpr
    simpa using ih

lemma push_inj_apply [Fintype E] (f : E → W) (hf : Function.Injective f) (z : E → ℚ) (e : E) :
    push f z (f e) = z e := by
  classical
  simp [push, atom, hf.eq_iff, mul_ite]

lemma push_outside [Fintype E] (f : E → W) (z : E → ℚ) (w : W) (hw : w ∉ Set.range f) :
    push f z w = 0 := by
  classical
  have hn : ∀ e, f e ≠ w := fun e he => hw ⟨e,he⟩
  simp [push,atom,hn]

private lemma head_atom (e : GridEdge) (i j : ℤ) :
    atom (gridHead e) (i,j) = atom e (.inl (i,j)) + atom e (.inr (i,j)) := by
  classical
  cases e with
  | inl p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]
  | inr p => by_cases h : p = (i,j) <;> simp [gridHead,atom,h]

private lemma tail_atom (e : GridEdge) (i j : ℤ) :
    atom (gridTail e) (i,j) = atom e (.inl (i+1,j)) + atom e (.inr (i,j+1)) := by
  classical
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [gridTail,atom,Prod.mk.injEq,sub_eq_iff_eq_add]

lemma grid_net_apply [Fintype E] (key : E → GridEdge) (z : E → ℚ) (i j : ℤ) :
    net (gridTail ∘ key) (gridHead ∘ key) z (i,j) =
      (push key z (.inl (i,j)) + push key z (.inr (i,j))) -
      (push key z (.inl (i+1,j)) + push key z (.inr (i,j+1))) := by
  classical
  simp [net, push, head_atom, tail_atom, mul_add, Finset.sum_add_distrib]

def missing (key : E → GridEdge) (a b : GridPoint) : Prop :=
  ∃ d ∉ Set.range key, faceLeft d = a ∧ faceRight d = b

/-- Every finite subgraph of the infinite square lattice has an exact dual. Faces are
    obtained by identifying neighboring unit squares across all omitted grid edges. -/
theorem grid_exactDual [Fintype E] (key : E → GridEdge) (inj : Function.Injective key) :
    ExactDual (gridTail ∘ key) (gridHead ∘ key)
      (Quot.mk (missing key) ∘ faceLeft ∘ key) (Quot.mk (missing key) ∘ faceRight ∘ key) := by
  classical
  intro z
  let H (i j : ℤ) := push key z (.inl (i,j))
  let V (i j : ℤ) := push key z (.inr (i,j))
  have diviff : net (gridTail ∘ key) (gridHead ∘ key) z = 0 ↔
      ∀ i j, H (i+1) j + V i (j+1) = H i j + V i j := by
    constructor
    · intro hz i j
      have he := congrFun hz (i,j)
      rw [grid_net_apply] at he
      exact (sub_eq_zero.mp he).symm
    · intro he
      funext ⟨i,j⟩
      exact (grid_net_apply key z i j).trans (sub_eq_zero.mpr (he i j).symm)
  rw [diviff]
  constructor
  · intro hdiv
    obtain ⟨c,hH,hV⟩ := grid_integral H V hdiv
    have hgrad (e : GridEdge) : push key z e = c (faceLeft e) - c (faceRight e) := by
      rcases e with ⟨i,j⟩ | ⟨i,j⟩
      · exact hH i j
      · exact hV i j
    have compat : ∀ a b, missing key a b → c a = c b := by
      rintro _ _ ⟨e,he,rfl,rfl⟩
      exact sub_eq_zero.mp ((hgrad e).symm.trans (push_outside key z e he))
    exact ⟨Quot.lift c compat,fun e => (push_inj_apply key inj z e).symm.trans (hgrad (key e))⟩
  · rintro ⟨c,hc⟩
    let q := Quot.mk (missing key)
    have he (d : GridEdge) : push key z d = c (q (faceLeft d)) - c (q (faceRight d)) := by
      by_cases hd : d ∈ Set.range key
      · obtain ⟨e,rfl⟩ := hd
        exact (push_inj_apply key inj z e).trans (hc e)
      · have hq : q (faceLeft d) = q (faceRight d) := Quot.sound ⟨d,hd,rfl,rfl⟩
        simp [hq, push_outside key z d hd]
    intro i j
    dsimp only [H,V]
    rw [he,he,he,he]
    simp [faceLeft,faceRight]

end OMA.Grid652

/- A linear-algebraic Euler bound from the two faces on either side of an edge.
    Neither facial walks nor a choice of spanning trees are required. -/

open Set Matrix Module
open scoped BigOperators

namespace OMA.Grid652

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {k : Type*} [Field k]

omit [Fintype V] in
/-- A nonzero circulation on a finite simple graph uses at least three edges. Both the
    ordinary oriented incidence matrix and the unsigned matrix over ZMod 2 satisfy this. -/
lemma circulation_support_card [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    3 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e,he⟩ := hz
  have hem := hs.mpr he
  have hone : (S.erase e).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hem]
    change S.card < 3 at hcard
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [two]; decide : 0 < (edge e).card)
  obtain ⟨f,hf,_⟩ := another hem hv
  have sub : edge e ⊆ edge f := by
    intro w hw
    obtain ⟨g,hg,hwg⟩ := another hem hw
    exact (Finset.card_le_one.mp hone g hg f hf) ▸ hwg
  have heq : e = f := simple (Finset.eq_of_subset_of_card_le sub (by rw [two,two]))
  exact (Finset.mem_erase.mp hf).1 heq.symm

omit [Fintype V] in
/-- Bipartite variant (added for mo-273408): a nonzero circulation on a finite simple bipartite
    graph uses at least four edges, since three support edges with no vertex of support degree one
    form a triangle. -/
lemma circulation_support_card4 [DecidableEq k] (edge : E → Finset V)
    (two : ∀ e, (edge e).card = 2) (simple : Function.Injective edge)
    (col : V → Bool) (bip : ∀ e, ∀ v ∈ edge e, ∀ w ∈ edge e, v ≠ w → col v ≠ col w)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    {z : E → k} (hne : z ≠ 0) (hcycle : M.mulVec z = 0) :
    4 ≤ (Finset.univ.filter fun e => z e ≠ 0).card := by
  classical
  let S := Finset.univ.filter fun e => z e ≠ 0
  have hs {e : E} : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have another {e : E} (he : e ∈ S) {v : V} (hv : v ∈ edge e) :
      ∃ f ∈ S.erase e, v ∈ edge f := by
    by_contra! no
    have eq : (M.mulVec z) v = M v e * z e := by
      apply Finset.sum_eq_single e
      · intro f _ hfe
        by_cases hf : f ∈ S
        · have hvf := no f (Finset.mem_erase.mpr ⟨hfe,hf⟩)
          have hM : M v f = 0 := not_ne_iff.mp (fun hp => hvf ((suppM v f).mp hp))
          simp [hM]
        · have hz : z f = 0 := by simpa [S] using hf
          simp [hz]
      · simp
    have hzero : (M.mulVec z) v = 0 := congrFun hcycle v
    exact (mul_ne_zero ((suppM v e).mpr hv) (hs.mp he)) (eq.symm.trans hzero)
  by_contra! hcard
  have hz : ∃ e, z e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨e, he⟩ := hz
  have hem : e ∈ S := hs.mpr he
  obtain ⟨u, w, huw, hew⟩ := Finset.card_eq_two.mp (two e)
  have hu : u ∈ edge e := by rw [hew]; simp
  have hw : w ∈ edge e := by rw [hew]; simp
  obtain ⟨f, hf, huf⟩ := another hem hu
  obtain ⟨g, hg, hwg⟩ := another hem hw
  have hfe : f ≠ e := (Finset.mem_erase.mp hf).1
  have hge : g ≠ e := (Finset.mem_erase.mp hg).1
  have hfS : f ∈ S := (Finset.mem_erase.mp hf).2
  have hgS : g ∈ S := (Finset.mem_erase.mp hg).2
  have notboth : ∀ h : E, h ≠ e → u ∈ edge h → w ∈ edge h → False := by
    intro h hh hu' hw'
    have sub : edge e ⊆ edge h := by
      rw [hew]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu'
      · exact hw'
    exact hh (simple (Finset.eq_of_subset_of_card_le sub (by rw [two, two]))).symm
  have hwf : w ∉ edge f := fun h => notboth f hfe huf h
  have hug : u ∉ edge g := fun h => notboth g hge h hwg
  have hfg : f ≠ g := fun h => hug (h ▸ huf)
  obtain ⟨a, b, hab, hfab⟩ := Finset.card_eq_two.mp (two f)
  obtain ⟨x, hxu, hxf⟩ : ∃ x, x ≠ u ∧ x ∈ edge f := by
    by_cases hau : a = u
    · exact ⟨b, fun h => hab (hau.trans h.symm), by rw [hfab]; simp⟩
    · exact ⟨a, hau, by rw [hfab]; simp⟩
  have hxw : x ≠ w := fun h => hwf (h ▸ hxf)
  have hxe : x ∉ edge e := by
    rw [hew]
    simp [hxu, hxw]
  obtain ⟨h, hh, hxh⟩ := another hfS hxf
  have hhf : h ≠ f := (Finset.mem_erase.mp hh).1
  have hhS : h ∈ S := (Finset.mem_erase.mp hh).2
  have hhe : h ≠ e := fun hc => hxe (hc ▸ hxh)
  have hsub : ({e, f, g} : Finset E) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hem
    · exact hfS
    · exact hgS
  have hcard3 : ({e, f, g} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hfe.symm, hge.symm]),
      Finset.card_pair_eq_two_iff.mpr hfg]
  have hSle : S.card ≤ 3 := by
    change S.card < 4 at hcard
    omega
  have hSeq : ({e, f, g} : Finset E) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hSle)
  have hhg : h = g := by
    have hmem : h ∈ ({e, f, g} : Finset E) := hSeq ▸ hhS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1
    · exact absurd h1 hhe
    · exact absurd h1 hhf
    · exact h1
  have hxg : x ∈ edge g := hhg ▸ hxh
  have c1 := bip e u hu w hw huw
  have c2 := bip f u huf x hxf hxu.symm
  have c3 := bip g w hwg x hxg hxw.symm
  revert c1 c2 c3
  cases col u <;> cases col w <;> cases col x <;> simp

/-- A two-colouring that separates the ends of an edge separates any two distinct points of it. -/
lemma bip_pair {α : Type*} [DecidableEq α] (col : α → Bool) {a b : α} (h : col a ≠ col b) :
    ∀ v ∈ ({a, b} : Finset α), ∀ w ∈ ({a, b} : Finset α), v ≠ w → col v ≠ col w := by
  intro v hv w hw hvw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl hvw
  · exact h
  · exact fun e => h e.symm
  · exact absurd rfl hvw

/-- Boundary of one dual face. Its value on a primal edge is determined by the two
    adjacent faces, which may coincide. -/
noncomputable def faceBoundary (l r : E → F) (f : F) (e : E) : k := by
  classical exact (if l e = f then 1 else 0) - (if r e = f then 1 else 0)

/-- Euler's weak edge bound for graphs whose cycle space is generated by edge differences
    of face potentials and whose individual face boundaries have zero divergence. -/
theorem euler_of_face_potentials (edge : E → Finset V) (two : ∀ e, (edge e).card = 2)
    (simple : Function.Injective edge)
    (col : V → Bool) (bip : ∀ e, ∀ v ∈ edge e, ∀ w ∈ edge e, v ≠ w → col v ≠ col w)
    (M : Matrix V E k) (suppM : ∀ v e, M v e ≠ 0 ↔ v ∈ edge e)
    (l r : E → F) (hface : ∀ f, M.mulVec (faceBoundary l r f) = 0)
    (hfill : ∀ z : E → k, M.mulVec z = 0 → ∃ c : F → k, ∀ e, z e = c (l e) - c (r e)) :
    Fintype.card E ≤ 2 * Fintype.card V := by
  classical
  let B := faceBoundary (k := k) l r
  let A : Finset F := Finset.univ.filter fun f => B f ≠ 0
  have doubleCount : A.card • (4 : ℕ) ≤ (Finset.univ : Finset E).card • 2 := by
    apply Finset.card_nsmul_le_card_nsmul (fun f e => B f e ≠ 0)
    · intro f hf
      exact circulation_support_card4 edge two simple col bip M suppM
        (Finset.mem_filter.mp hf).2 (hface f)
    · intro e _
      apply le_trans (Finset.card_le_card (t := {l e,r e}) ?_) Finset.card_le_two
      intro f hf
      by_contra! hn
      have hz := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hz (by simp [B, faceBoundary, Ne.symm hn.1, Ne.symm hn.2])
  let column (f : A) := B f.val
  have hspan : LinearMap.ker M.mulVecLin ≤ Submodule.span k (Set.range column) := by
    intro z hz
    obtain ⟨c,hc⟩ := hfill z (by exact hz)
    have hcomb : z = ∑ f : F, c f • B f := by
      ext e
      rw [hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, faceBoundary,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      simp
    rw [hcomb]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : f ∈ A
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩)
    · have hzero : B f = 0 := by simpa [A] using hf
      simp [hzero]
  have hker := (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := k) column)
  have hrange := (LinearMap.range M.mulVecLin).finrank_le
  have htotal := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_pi, Fintype.card_coe] at hker hrange htotal
  have hcount : A.card * 4 ≤ Fintype.card E * 2 := by simpa using doubleCount
  omega

end OMA.Grid652

/- Every simple graph represented by disjoint connected branch sets in a finite square-grid
    subgraph has at most three times as many edges as vertices. -/

open Set Matrix Module

namespace OMA.Grid652

variable {W V E J F : Type*}

lemma exactDual_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (different : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (l r : E → F) (hD : ExactDual s t l r) :
    Fintype.card E ≤ 2 * Fintype.card V := by
  classical
  let D := Finset.univ.image l ∪ Finset.univ.image r
  let L (e : E) : D := ⟨l e,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let R (e : E) : D := ⟨r e,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M (v : V) (e : E) := atom (t e) v - atom (s e) v
  have eq (z : E → ℚ) : Matrix.mulVec M z = net s t z := by
    ext v
    simp [Matrix.mulVec,dotProduct,M,net,push,mul_comm,mul_sub,Finset.sum_sub_distrib]
  apply euler_of_face_potentials (fun e => ({s e,t e} : Finset V)) (fun e => by simp [different e])
    simple col (fun e => bip_pair col (bip e)) M _ L R
  · intro f
    rw [eq]
    apply (hD _).mpr
    refine ⟨fun p => atom p f.val,fun e => ?_⟩
    simp only [faceBoundary,atom]
    have h₁ : (L e = f) ↔ l e = f.val := Subtype.ext_iff
    have h₂ : (R e = f) ↔ r e = f.val := Subtype.ext_iff
    simp [h₁,h₂]
  · intro z hz
    obtain ⟨c,hc⟩ := (hD _).mp ((eq z).symm.trans hz)
    exact ⟨fun p => c p.val,hc⟩
  · intro v e
    by_cases h : s e = v
    · subst v
      simp [M,atom,(different e).symm]
    · by_cases h' : t e = v
      · subst v
        simp [M,atom,h]
      · simp [M,atom,h,h',Ne.symm h,Ne.symm h']

/-- Extending a finite network along an injective vertex map leaves its cycle space unchanged. -/
lemma injective_net [Fintype E] [Fintype W] (s t : E → W) (p : W → V)
    (hp : Function.Injective p) (z : E → ℚ) :
    net (p ∘ s) (p ∘ t) z = 0 ↔ net s t z = 0 := by
  rw [← net_push]
  refine ⟨fun h => funext fun w => ?_,fun h => by simp [h]⟩
  exact (push_inj_apply p hp _ w).symm.trans (congrFun h (p w))

/-- Exact planar edge bound for any simple grid minor: the finite network has one
    extra edge per desired graph edge and arbitrary connected internal branch edges. -/
theorem euler_grid_minor [DecidableEq V] [Fintype E] [Fintype J] [Fintype W] [Fintype V]
    (s t : E ⊕ J → W) (p : W → GridPoint) (hp : Function.Injective p)
    (key : E ⊕ J → GridEdge) (inj : Function.Injective key)
    (tail : gridTail ∘ key = p ∘ s) (head : gridHead ∘ key = p ∘ t)
    (π : W → V) (anchor : V → W)
    (internal : ∀ j : J, π (s (.inr j)) = π (t (.inr j)))
    (joined : ∀ w, Relation.EqvGen
      (fun x y => ∃ j : J, s (.inr j) = x ∧ t (.inr j) = y) (anchor (π w)) w)
    (different : ∀ e : E, π (s (.inl e)) ≠ π (t (.inl e)))
    (simple : Function.Injective (fun e : E => ({π (s (.inl e)),π (t (.inl e))} : Finset V)))
    (col : V → Bool) (bip : ∀ e : E, col (π (s (.inl e))) ≠ col (π (t (.inl e)))) :
    Fintype.card E ≤ 2 * Fintype.card V := by
  let l := Quot.mk (missing key) ∘ faceLeft ∘ key
  let r := Quot.mk (missing key) ∘ faceRight ∘ key
  have hD : ExactDual s t l r := by
    intro z
    have hD := grid_exactDual key inj z
    rw [tail,head,injective_net s t p hp] at hD
    exact hD
  exact exactDual_bound _ _ different simple col bip _ _ (exactDual_contract s t l r hD π anchor internal joined)

end OMA.Grid652

/- Turn a family of disjoint vertex patches and disjoint edge connectors into a grid minor. -/

open Set

namespace OMA.Grid652

variable {X V E : Type*}

/-- Follow a walk until it first touches the target, retaining its connected prefix. -/
lemma before_target (G : SimpleGraph X) {C T : Set X} {a b : C}
    (p : (G.induce C).Walk a b) (ha : a.val ∉ T) (hb : b.val ∈ T) :
    ∃ D : Set X, D ⊆ C ∧ a.val ∈ D ∧ Disjoint D T ∧ (G.induce D).Preconnected ∧
      ∃ x ∈ D, ∃ y ∈ T, G.Adj x y := by
  classical
  induction p with
  | nil => exact (ha hb).elim
  | @cons a u b au p ih =>
    by_cases hu : u.val ∈ T
    · refine ⟨{a.val},Set.singleton_subset_iff.mpr a.property,rfl,?_,?_,a.val,rfl,u.val,hu,au⟩
      · simpa using ha
      · intro x y
        have he : x = y := Subtype.ext (x.property.trans y.property.symm)
        rw [he]
    · obtain ⟨D,hDC,huD,hd,hc,tail⟩ := ih hu hb
      let S : Set X := {a.val,u.val}
      have aS : a.val ∈ S := by simp [S]
      have uS : u.val ∈ S := by simp [S]
      refine ⟨S ∪ D,Set.union_subset ?_ hDC, Or.inl aS,disjoint_union_left.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro x hx
        rcases hx with rfl | h
        · exact a.property
        · exact h ▸ u.property
      · intro I hS hT x hx
        rcases hS hx with he | he
        · exact ha (he ▸ hT hx)
        · exact hu (he ▸ hT hx)
      · exact (G.induce_union_connected (G.induce_pair_connected_of_adj au).preconnected hc
          ⟨u.val,uS,huD⟩).preconnected
      · obtain ⟨x,hx,y,hy,hxy⟩ := tail
        exact ⟨x,Or.inr hx,y,hy,hxy⟩

lemma patches_reach {G : SimpleGraph X} {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : (G.induce A).Reachable x y) :
    (G.induce B).Reachable ⟨x.val,h x.property⟩ ⟨y.val,h y.property⟩ := by
  exact p.map (⟨Set.inclusion h,fun {a b} ha => ha⟩ : G.induce A →g G.induce B)

/-- A bipartite incidence model whose connector patches meet only their two prescribed
    end patches can be refined to disjoint connected branch sets with a single adjacency
    for each edge. -/
theorem shrink_connectors [Finite E] (G : SimpleGraph X) (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (B : V → Set X) (C : E → Set X)
    (Bfin : ∀ v, (B v).Finite) (Cfin : ∀ e, (C e).Finite)
    (Bne : ∀ v, (B v).Nonempty) (Bconn : ∀ v, (G.induce (B v)).Preconnected)
    (Cconn : ∀ e, (G.induce (C e)).Preconnected)
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    ∃ R : V → Set X, (∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (G.induce (R v)).Preconnected) ∧
      (∀ v w, v ≠ w → Disjoint (R v) (R w)) ∧
      ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), G.Adj x y := by
  classical
  have expandBranch (e : E) : ∃ D : Set X, D ⊆ C e ∧ (D ∩ B (s e)).Nonempty ∧
      Disjoint D (B (t e)) ∧ (G.induce D).Preconnected ∧ ∃ x ∈ D, ∃ y ∈ B (t e), G.Adj x y := by
    obtain ⟨x,hx,hxs⟩ := Set.not_disjoint_iff.mp ((touch e (s e)).mpr (Or.inl rfl))
    obtain ⟨y,hy,hyt⟩ := Set.not_disjoint_iff.mp ((touch e (t e)).mpr (Or.inr rfl))
    have hxt := Set.disjoint_left.mp (BB _ _ (hne e)) hxs
    obtain ⟨p⟩ := Cconn e ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨D,hDC,hxD,hdt,hD,htouch⟩ := before_target G p hxt hyt
    exact ⟨D,hDC,⟨x,hxD,hxs⟩,hdt,hD,htouch⟩
  choose D sub inter avoid conn bridge using expandBranch
  let R (v : V) := B v ∪ ⋃ e : {e // s e = v}, D e.val
  have Bsub (v : V) : B v ⊆ R v := Set.subset_union_left
  have Dsub (e : E) : D e ⊆ R (s e) := fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,hx⟩)
  have avoid' (e : E) (v : V) (h : s e ≠ v) : Disjoint (D e) (B v) := by
    by_cases ht : t e = v
    · exact ht ▸ avoid e
    · apply Disjoint.mono_left (sub e)
      by_contra! hh
      exact ((touch e v).mp hh).elim h ht
  refine ⟨R,?_,?_,?_⟩
  · intro v
    refine ⟨(Bfin v).union (Set.finite_iUnion fun e => (Cfin e.val).subset (sub e.val)),
      (Bne v).mono (Bsub v),?_⟩
    obtain ⟨a,ha⟩ := Bne v
    have reaches (p : R v) : (G.induce (R v)).Reachable ⟨a,Bsub v ha⟩ p := by
      rcases p with ⟨p,hp | hp⟩
      · exact patches_reach (Bsub v) (Bconn v ⟨a,ha⟩ ⟨p,hp⟩)
      · obtain ⟨⟨e,rfl⟩,he⟩ := Set.mem_iUnion.mp hp
        obtain ⟨d,hd,hb⟩ := inter e
        exact (patches_reach (Bsub _) (Bconn _ ⟨a,ha⟩ ⟨d,hb⟩)).trans
          (patches_reach (Dsub e) (conn e ⟨d,hd⟩ ⟨p,he⟩))
    exact fun p q => (reaches p).symm.trans (reaches q)
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · exact Set.disjoint_left.mp (BB _ _ hvw) hx hy
    · obtain ⟨⟨e,he⟩,hy'⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (avoid' e v (he ▸ hvw.symm)) hy' hx
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (avoid' e w (he ▸ hvw)) hx' hy
    · obtain ⟨⟨e,he⟩,hx'⟩ := Set.mem_iUnion.mp hx
      obtain ⟨⟨f,hf⟩,hy'⟩ := Set.mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans ((congrArg s h).trans hf))
      exact Set.disjoint_left.mp (CC _ _ hef) (sub _ hx') (sub _ hy')
  · intro e
    obtain ⟨x,hx,y,hy,h⟩ := bridge e
    exact ⟨x,Dsub e hx,y,Bsub _ hy,h⟩

/-- An undirected grid adjacency has a canonical horizontal or vertical orientation. -/
lemma grid_arrow {x y : GridPoint} (h : squareGrid.Adj x y) :
    (∃ d, gridTail d = x ∧ gridHead d = y) ∨ (∃ d, gridTail d = y ∧ gridHead d = x) := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,m⟩ := y
  rcases h with ⟨h,hd⟩ | ⟨h,hd⟩
  · change i = k at h
    subst k
    change |j - m| = 1 at hd
    rcases abs_choice (j-m) with hab | hab
    · exact Or.inr ⟨.inr (i,j),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
    · exact Or.inl ⟨.inr (i,m),Prod.ext rfl (by dsimp [gridTail]; omega),rfl⟩
  · change j = m at h
    subst m
    change |i - k| = 1 at hd
    rcases abs_choice (i-k) with hab | hab
    · exact Or.inr ⟨.inl (i,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩
    · exact Or.inl ⟨.inl (k,j),Prod.ext (by dsimp [gridTail]; omega) rfl,rfl⟩

/-- Construct the finite grid minor from the branch-set formulation. The orientation of
    each selected bridge follows the canonical orientation of its lattice edge. -/
theorem grid_branch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (R : V → Set GridPoint)
    (Rprop : ∀ v, (R v).Finite ∧ (R v).Nonempty ∧ (squareGrid.induce (R v)).Preconnected)
    (Rdis : ∀ v w, v ≠ w → Disjoint (R v) (R w))
    (bridge : ∀ e, ∃ x ∈ R (s e), ∃ y ∈ R (t e), squareGrid.Adj x y) :
    Fintype.card E ≤ 2 * Fintype.card V := by
  classical
  let (v : V) : Fintype (R v) := (Rprop v).1.fintype
  let W := (v : V) × R v
  let pos (w : W) : GridPoint := w.2.val
  have posinj : Function.Injective pos := by
    rintro ⟨v,x⟩ ⟨w,y⟩ he
    have hvw : v = w := by
      by_contra h
      exact Set.disjoint_left.mp (Rdis _ _ h) x.property ((show x.val = y.val from he) ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext he)
  have chooseBridge (e : E) : ∃ (a b : W) (d : GridEdge),
      (a.1 = s e ∧ b.1 = t e ∨ a.1 = t e ∧ b.1 = s e) ∧
      gridTail d = pos a ∧ gridHead d = pos b := by
    obtain ⟨x,hx,y,hy,hxy⟩ := bridge e
    rcases grid_arrow hxy with ⟨d,hd1,hd2⟩ | ⟨d,hd1,hd2⟩
    · exact ⟨⟨_,x,hx⟩,⟨_,y,hy⟩,d,Or.inl ⟨rfl,rfl⟩,hd1,hd2⟩
    · exact ⟨⟨_,y,hy⟩,⟨_,x,hx⟩,d,Or.inr ⟨rfl,rfl⟩,hd1,hd2⟩
  choose a b d owners tail head using chooseBridge
  have pairEq (e : E) : ({(a e).1,(b e).1} : Finset V) = {s e,t e} := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · rw [ha,hb,Finset.pair_comm]
  have distinct (e : E) : (a e).1 ≠ (b e).1 := by
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa [ha,hb] using hne e
    · simpa [ha,hb] using (hne e).symm
  let J := {p : W × W // p.1.1 = p.2.1 ∧ ∃ k, gridTail k = pos p.1 ∧ gridHead k = pos p.2}
  have hJ (j : J) := j.property.2
  choose d' jt jh using hJ
  let src : E ⊕ J → W := Sum.elim a (fun j => j.val.1)
  let dst : E ⊕ J → W := Sum.elim b (fun j => j.val.2)
  let key : E ⊕ J → GridEdge := Sum.elim d d'
  have T (k : E ⊕ J) : gridTail (key k) = pos (src k) := by
    rcases k with e | j
    · exact tail e
    · exact jt j
  have H (k : E ⊕ J) : gridHead (key k) = pos (dst k) := by
    rcases k with e | j
    · exact head e
    · exact jh j
  have inj : Function.Injective key := by
    intro k k' he
    have hs := posinj ((T k).symm.trans ((congrArg gridTail he).trans (T k')))
    have ht := posinj ((H k).symm.trans ((congrArg gridHead he).trans (H k')))
    rcases k with e | j <;> rcases k' with f | i
    · apply congrArg Sum.inl
      apply simple
      exact (pairEq e).symm.trans ((congrArg₂ (fun x y : W => ({x.1,y.1} : Finset V)) hs ht).trans
        (pairEq f))
    · exfalso
      exact distinct e ((congrArg Sigma.fst hs).trans (i.property.1.trans (congrArg Sigma.fst ht).symm))
    · exfalso
      exact distinct f ((congrArg Sigma.fst hs).symm.trans (j.property.1.trans (congrArg Sigma.fst ht)))
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hs ht))
  let anchor (v : V) : W := ⟨v, Classical.choose (Rprop v).2.1, Classical.choose_spec (Rprop v).2.1⟩
  let rel (x y : W) := ∃ j : J, src (.inr j) = x ∧ dst (.inr j) = y
  have step {v : V} {x y : R v} (adj : (squareGrid.induce (R v)).Adj x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    rcases grid_arrow adj with h | h
    · exact .rel _ _ ⟨⟨(⟨v,x⟩,⟨v,y⟩),rfl,h⟩,rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ ⟨⟨(⟨v,y⟩,⟨v,x⟩),rfl,h⟩,rfl,rfl⟩)
  have joins {v : V} {x y : R v} (p : (squareGrid.induce (R v)).Walk x y) :
      Relation.EqvGen rel (⟨v,x⟩ : W) ⟨v,y⟩ := by
    induction p with
    | nil => exact .refl _
    | cons adj _ ih => exact .trans _ _ _ (step adj) ih
  have hbip (e : E) : col (src (.inl e)).1 ≠ col (dst (.inl e)).1 := by
    show col (a e).1 ≠ col (b e).1
    rcases owners e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha, hb]; exact bip e
    · rw [ha, hb]; exact fun h => bip e h.symm
  refine euler_grid_minor src dst pos posinj key inj (funext T) (funext H) Sigma.fst anchor
    (fun j => j.property.1) ?joined distinct ?simple col hbip
  case simple =>
    intro e f he
    exact simple ((pairEq e).symm.trans (he.trans (pairEq f)))
  case joined =>
    rintro ⟨v,w⟩
    obtain ⟨p⟩ := (Rprop v).2.2 (anchor v).2 w
    exact joins p

open scoped EuclideanGeometry

/-- The Euler edge bound directly in terms of disjoint compact connected Euclidean patches
    and disjoint compact connected edge corridors with the prescribed incidence relation. -/
theorem grid_patch_bound [DecidableEq V] [Fintype V] [Fintype E] (s t : E → V)
    (hne : ∀ e, s e ≠ t e) (simple : Function.Injective (fun e => ({s e,t e} : Finset V)))
    (col : V → Bool) (bip : ∀ e, col (s e) ≠ col (t e))
    (B : V → Set (EuclideanSpace ℝ (Fin 2))) (C : E → Set (EuclideanSpace ℝ (Fin 2)))
    (Bprop : ∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v))
    (Cprop : ∀ e, IsCompact (C e) ∧ IsPreconnected (C e))
    (BB : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (CC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (touch : ∀ e v, ¬Disjoint (C e) (B v) ↔ s e = v ∨ t e = v) :
    Fintype.card E ≤ 2 * Fintype.card V := by
  let K : V ⊕ E → Set (EuclideanSpace ℝ (Fin 2)) := Sum.elim B C
  obtain ⟨A,info,dis⟩ := plane_grid_realization K
    (fun i => by cases i with | inl v => exact (Bprop v).2.1 | inr e => exact (Cprop e).1)
    (fun i => by cases i with | inl v => exact (Bprop v).2.2 | inr e => exact (Cprop e).2)
  have nonempty (v : V) : (A (.inl v)).Nonempty := by
    by_contra! hn
    have hD := (dis (.inl v) (.inl v)).mp (by simp [hn])
    exact (Bprop v).1.ne_empty (disjoint_self.mp hD)
  obtain ⟨R,hR,hdis,hbridge⟩ := shrink_connectors squareGrid s t hne (A ∘ Sum.inl) (A ∘ Sum.inr)
    (fun v => (info (.inl v)).1) (fun e => (info (.inr e)).1) nonempty
    (fun v => (info (.inl v)).2) (fun e => (info (.inr e)).2)
    (fun v w h => (dis _ _).mpr (BB v w h)) (fun e f h => (dis _ _).mpr (CC e f h))
    (fun e v => (not_congr (dis (.inr e) (.inl v))).trans (touch e v))
  exact grid_branch_bound s t hne simple col bip R hR hdis hbridge

end OMA.Grid652

/- Splitting a finite plane drawing into disjoint vertex stars and the
middle thirds of its arcs, with exactly the original incidence relation. -/
namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

private noncomputable def loCut : unitInterval := ⟨1/3, by constructor <;> norm_num⟩
private noncomputable def hiCut : unitInterval := ⟨2/3, by constructor <;> norm_num⟩

private lemma cuts : (0 : unitInterval) < loCut ∧ loCut < hiCut ∧ hiCut < 1 := by
  change (0:ℝ) < 1/3 ∧ (1:ℝ)/3 < 2/3 ∧ (2:ℝ)/3 < 1
  norm_num

private structure DrawArc (Q : Finset (EuclideanSpace ℝ (Fin 2))) where
  src : Q
  dst : Q
  path : Path (src : (EuclideanSpace ℝ (Fin 2))) (dst : (EuclideanSpace ℝ (Fin 2)))
  inj : Function.Injective path
  vertex : ∀ (v : Q), (v : (EuclideanSpace ℝ (Fin 2))) ∈ range path → v = src ∨ v = dst

private def DrawArc.tip {Q} (d : DrawArc Q) : Bool → Q
  | false => d.src
  | true => d.dst

private def outerTimes : Bool → Set unitInterval
  | false => Icc 0 loCut
  | true => Icc hiCut 1

private def DrawArc.outer {Q} (d : DrawArc Q) (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  d.path '' outerTimes b

private def DrawArc.middle {Q} (d : DrawArc Q) : Set (EuclideanSpace ℝ (Fin 2)) :=
  d.path '' Icc loCut hiCut

private lemma DrawArc.outer_props {Q} (d : DrawArc Q) (b : Bool) :
    (d.tip b : (EuclideanSpace ℝ (Fin 2))) ∈ d.outer b ∧ IsCompact (d.outer b) ∧ IsPreconnected (d.outer b) := by
  cases b
  · exact ⟨⟨0, ⟨le_rfl, cuts.1.le⟩, d.path.source⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩
  · exact ⟨⟨1, ⟨cuts.2.2.le, le_rfl⟩, d.path.target⟩, isCompact_Icc.image d.path.continuous,
      isPreconnected_Icc.image _ d.path.continuous.continuousOn⟩

private lemma DrawArc.outer_vertex {Q} (d : DrawArc Q) (b : Bool) (v : Q)
    (h : (v : (EuclideanSpace ℝ (Fin 2))) ∈ d.outer b) : v = d.tip b := by
  obtain ⟨t, ht, hv⟩ := h
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · cases b
    · exact hx
    · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
      have hle : hiCut ≤ 0 := he ▸ ht.1
      exact ((cuts.1.trans cuts.2.1).not_ge hle).elim
  · cases b
    · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
      have hle : 1 ≤ loCut := he ▸ ht.2
      exact ((cuts.2.1.trans cuts.2.2).not_ge hle).elim
    · exact hy

private lemma DrawArc.middle_avoids {Q} (d : DrawArc Q) (v : Q) :
    (v : (EuclideanSpace ℝ (Fin 2))) ∉ d.middle := by
  rintro ⟨t, ht, hv⟩
  rcases d.vertex v ⟨t, hv⟩ with hx | hy
  · have he : t = 0 := d.inj (hv.trans ((congrArg Subtype.val hx).trans d.path.source.symm))
    exact cuts.1.not_ge (he ▸ ht.1)
  · have he : t = 1 := d.inj (hv.trans ((congrArg Subtype.val hy).trans d.path.target.symm))
    exact cuts.2.2.not_ge (he ▸ ht.2)

private lemma DrawArc.side_unique {Q} (d : DrawArc Q) {b c : Bool} {z : (EuclideanSpace ℝ (Fin 2))}
    (hb : z ∈ d.outer b) (hc : z ∈ d.outer c) : b = c := by
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, he⟩ := hc
  have := d.inj he
  subst u
  cases b <;> cases c
  · rfl
  · exact (cuts.2.1.not_ge (le_trans hu.1 ht.2)).elim
  · exact (cuts.2.1.not_ge (le_trans ht.1 hu.2)).elim
  · rfl

private lemma DrawArc.middle_meets {Q} (d : DrawArc Q) (b : Bool) :
    (d.middle ∩ d.outer b).Nonempty := by
  cases b
  · exact ⟨d.path loCut, ⟨loCut, ⟨le_rfl, cuts.2.1.le⟩, rfl⟩,
      ⟨loCut, ⟨cuts.1.le, le_rfl⟩, rfl⟩⟩
  · exact ⟨d.path hiCut, ⟨hiCut, ⟨cuts.2.1.le, le_rfl⟩, rfl⟩,
      ⟨hiCut, ⟨le_rfl, cuts.2.2.le⟩, rfl⟩⟩

/-- Each branch set consists of its vertex and the adjacent outer thirds. Each
connector is a middle third. The compact pieces can then be rasterized jointly. -/
theorem split_drawing (Q : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i)
    (hcross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q)) :
    ∃ (B : S → Set (EuclideanSpace ℝ (Fin 2))) (C : E → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ v, (B v).Nonempty ∧ IsCompact (B v) ∧ IsPreconnected (B v)) ∧
      (∀ e, IsCompact (C e) ∧ IsPreconnected (C e)) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ e v, ¬ Disjoint (C e) (B v) ↔ v.val ∈ edge e.val) := by
  classical
  have arcs (e : E) : ∃ d : DrawArc Q, edge e.val = {d.src,d.dst} ∧
      curve e.val = range d.path := by
    obtain ⟨x,y,_,hed,γ,hi,hγ,hv⟩ := hd e e.2
    refine ⟨⟨x,y,γ,hi,fun v h => ?_⟩, hed, hγ⟩
    simpa only [hed, Finset.mem_insert, Finset.mem_singleton] using hv v (hγ ▸ h)
  choose d ends full using arcs
  have crossing {e f : E} (hef : e ≠ f) {z : (EuclideanSpace ℝ (Fin 2))} (he : z ∈ range (d e).path)
      (hf : z ∈ range (d f).path) : ∃ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) = z := by
    have h := hcross e e.2 f f.2 (fun h => hef (Subtype.ext h))
      ⟨(full e).symm ▸ he, (full f).symm ▸ hf⟩
    exact ⟨h.choose,h.choose_spec.2⟩
  let tips (v : S) := {p : E × Bool // (d p.1).tip p.2 = v.val}
  let part (v : S) : Option (tips v) → Set (EuclideanSpace ℝ (Fin 2))
    | none => {(v.val : (EuclideanSpace ℝ (Fin 2)))}
    | some p => (d p.val.1).outer p.val.2
  let B (v : S) := ⋃ k, part v k
  have piece (v : S) (k : Option (tips v)) :
      (v.val : (EuclideanSpace ℝ (Fin 2))) ∈ part v k ∧ IsCompact (part v k) ∧ IsPreconnected (part v k) := by
    cases k with
    | none => exact ⟨mem_singleton _, isCompact_singleton, isPreconnected_singleton⟩
    | some p => simpa only [part, ← p.property] using (d p.val.1).outer_props p.val.2
  have memB {v : S} {z : (EuclideanSpace ℝ (Fin 2))} (h : z ∈ B v) :
      z = (v.val : (EuclideanSpace ℝ (Fin 2))) ∨ ∃ e b, (d e).tip b = v.val ∧ z ∈ (d e).outer b := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    cases k with
    | none => exact Or.inl hk
    | some p => exact Or.inr ⟨_,_,p.property,hk⟩
  have vertexB {v : S} (x : Q) (h : (x : (EuclideanSpace ℝ (Fin 2))) ∈ B v) : x = v.val := by
    rcases memB h with hx | ⟨e,b,ht,hx⟩
    · exact Subtype.ext hx
    · exact ((d e).outer_vertex b x hx).trans ht
  have wholeOuter {e : E} {b z} (h : z ∈ (d e).outer b) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  have wholeMiddle {e : E} {z} (h : z ∈ (d e).middle) : z ∈ range (d e).path :=
    ⟨h.choose, h.choose_spec.2⟩
  refine ⟨B,fun e => (d e).middle, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact ⟨⟨_,mem_iUnion.mpr ⟨none,(piece v none).1⟩⟩,
      isCompact_iUnion (fun k => (piece v k).2.1),
      isPreconnected_iUnion ⟨_,mem_iInter.mpr (fun k => (piece v k).1)⟩
        (fun k => (piece v k).2.2)⟩
  · exact fun e => ⟨isCompact_Icc.image (d e).path.continuous,
      isPreconnected_Icc.image _ (d e).path.continuous.continuousOn⟩
  · intro v w hne
    apply disjoint_left.mpr
    intro z hv hw
    apply hne
    apply Subtype.ext
    rcases memB hv with rfl | ⟨e,b,ht,he⟩
    · exact vertexB _ hw
    rcases memB hw with rfl | ⟨f,c,hu,hf⟩
    · exact (vertexB _ hv).symm
    by_cases h : e = f
    · subst f
      rw [← ht, ← hu, (d e).side_unique he hf]
    · obtain ⟨x,rfl⟩ := crossing h (wholeOuter he) (wholeOuter hf)
      exact (vertexB x hv).symm.trans (vertexB x hw)
  · intro e f hne
    apply disjoint_left.mpr
    intro z he hf
    obtain ⟨x,rfl⟩ := crossing hne (wholeMiddle he) (wholeMiddle hf)
    exact (d e).middle_avoids x he
  · intro e v
    constructor
    · intro hn
      obtain ⟨z, he, hv⟩ := not_disjoint_iff.mp hn
      rcases memB hv with rfl | ⟨f,b,ht,hf⟩
      · exact ((d e).middle_avoids _ he).elim
      by_cases h : e = f
      · subst f
        rw [ends, ← ht]
        cases b <;> simp [DrawArc.tip]
      · obtain ⟨x,rfl⟩ := crossing h (wholeMiddle he) (wholeOuter hf)
        exact ((d e).middle_avoids x he).elim
    · intro hv
      have side : ∃ b, (d e).tip b = v.val := by
        rw [ends, Finset.mem_insert, Finset.mem_singleton] at hv
        exact hv.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
      obtain ⟨b,hb⟩ := side
      obtain ⟨z,hz,hleg⟩ := (d e).middle_meets b
      exact not_disjoint_iff.mpr ⟨z,hz,mem_iUnion.mpr ⟨some (⟨(e,b),hb⟩ : tips v),hleg⟩⟩

end OMA.Grid652

namespace OMA.Grid652
open Set
open scoped EuclideanGeometry Classical

theorem plane_drawing_bound2 (Q : Finset (EuclideanSpace ℝ (Fin 2))) (S : Finset Q) (E : Finset ℕ)
    (edge : ℕ → Finset Q) (curve : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ i ∈ E, ∃ x y : Q, x ≠ y ∧ edge i = {x,y} ∧
      ∃ γ : Path (x : (EuclideanSpace ℝ (Fin 2))) (y : (EuclideanSpace ℝ (Fin 2))), Function.Injective γ ∧ curve i = range γ ∧
        ∀ v : Q, (v : (EuclideanSpace ℝ (Fin 2))) ∈ curve i → v ∈ edge i)
    (inside : ∀ i ∈ E, edge i ⊆ S) (inj : Set.InjOn edge (E : Set ℕ))
    (cross : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → curve i ∩ curve j ⊆
      Subtype.val '' ((edge i ∩ edge j : Finset Q) : Set Q))
    (col : Q → Bool) (bip : ∀ i ∈ E, ∀ x ∈ edge i, ∀ y ∈ edge i, x ≠ y → col x ≠ col y) :
    E.card ≤ 2 * S.card := by
  classical
  have ep (e : E) : ∃ s t : S, s ≠ t ∧ edge e.val = {s.val,t.val} := by
    obtain ⟨x,y,hne,hed,_⟩ := hd e e.2
    have hx := inside e e.2 (show x ∈ edge e.val by simp [hed])
    have hy := inside e e.2 (show y ∈ edge e.val by simp [hed])
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),hed⟩
  choose s t hne hed using ep
  have simple : Function.Injective (fun e => ({s e,t e} : Finset S)) := by
    intro e f h
    apply Subtype.ext
    apply inj e.2 f.2
    rw [hed e, hed f]
    simpa using congrArg (Finset.image (Subtype.val : S → Q)) h
  obtain ⟨B,C,hB,hC,hBB,hCC,ht⟩ := split_drawing Q S E edge curve hd cross
  have touch (e : E) (v : S) : ¬ Disjoint (C e) (B v) ↔ s e = v ∨ t e = v := by
    rw [ht, hed e, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.imp (fun h => Subtype.ext h.symm) (fun h => Subtype.ext h.symm)
    · exact fun h => h.imp (fun h => congrArg Subtype.val h.symm) (fun h => congrArg Subtype.val h.symm)
  have hbip (e : E) : col (s e).val ≠ col (t e).val :=
    bip e.val e.2 _ (by rw [hed e]; simp) _ (by rw [hed e]; simp)
      (fun h => hne e (Subtype.ext h))
  simpa using grid_patch_bound s t hne simple (fun v : S => col v.val) hbip B C hB hC hBB hCC touch

end OMA.Grid652

end


namespace OMA.P273408

open Matrix

/-- AM-GM in power form. -/
lemma prod_le_avg_pow {k : ℕ} (hk : 0 < k) (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / k) z
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun i _ => hz i)
  have hl : ∏ i, z i ^ ((1 : ℝ) / k) = (∏ i, z i) ^ ((1 : ℝ) / k) :=
    Real.finsetProd_rpow _ _ (fun i _ => hz i) _
  have hr : ∑ i, (1 : ℝ) / k * z i = (∑ i, z i) / k := by
    rw [← Finset.mul_sum]; ring
  rw [hl, hr] at h
  have hP : 0 ≤ ∏ i, z i := Finset.prod_nonneg (fun i _ => hz i)
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h k
  rwa [← Real.rpow_natCast ((∏ i, z i) ^ ((1 : ℝ) / k)), ← Real.rpow_mul hP,
    one_div_mul_cancel hkpos.ne', Real.rpow_one] at h2

/-- Hadamard-type bound through the Gram matrix: `det(M)² = det(M Mᵀ) ≤ (tr(M Mᵀ)/k)^k`. -/
lemma det_sq_le {k : ℕ} (hk : 0 < k) (M : Matrix (Fin k) (Fin k) ℝ) :
    M.det ^ 2 ≤ ((∑ i, ∑ j, M i j ^ 2) / k) ^ k := by
  have hG : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have hdet : (M * Mᴴ).det = M.det ^ 2 := by
    rw [det_mul, det_conjTranspose]
    simp [sq]
  have htr : (M * Mᴴ).trace = ∑ i, ∑ j, M i j ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [← hdet, hG.1.det_eq_prod_eigenvalues, ← htr, hG.1.trace_eq_sum_eigenvalues]
  simpa using prod_le_avg_pow hk _ (fun i => hG.eigenvalues_nonneg i)

/-- A signed adjacency matrix with at most `4k` nonzero entries has `det² ≤ 4^k`. -/
lemma signed_det_bound {k : ℕ} (hk : 0 < k) (B : Fin k → Fin k → Bool)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : ∀ i j, |M i j| = if B i j then 1 else 0) (N : ℕ)
    (hN : |M.det| = N)
    (hE : (Finset.univ.filter (fun ij : Fin k × Fin k => B ij.1 ij.2 = true)).card ≤ 4 * k) :
    N ^ 2 ≤ 4 ^ k := by
  have hsq : ∀ i j, M i j ^ 2 = if B i j = true then 1 else 0 := by
    intro i j
    rw [← sq_abs, hM]
    split_ifs <;> simp
  have hsum : ∑ i, ∑ j, M i j ^ 2 =
      ((Finset.univ.filter (fun ij : Fin k × Fin k => B ij.1 ij.2 = true)).card : ℝ) := by
    simp_rw [hsq]
    rw [Finset.card_filter, ← Fintype.sum_prod_type']
    push_cast
    rfl
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := det_sq_le hk M
  rw [hsum] at h1
  have hE' : ((Finset.univ.filter (fun ij : Fin k × Fin k => B ij.1 ij.2 = true)).card : ℝ) / k
      ≤ 4 := by
    rw [div_le_iff₀ hkpos]
    exact_mod_cast hE
  have h2 : M.det ^ 2 ≤ (4 : ℝ) ^ k :=
    h1.trans (pow_le_pow_left₀ (by positivity) hE' k)
  have h3 : ((N : ℝ)) ^ 2 = M.det ^ 2 := by rw [← hN, sq_abs]
  have h4 : ((N ^ 2 : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [h3]
    exact h2
  exact_mod_cast h4

/-- The exponent bound used for the minimal size. -/
lemma exp_le_of_matchings {k n : ℕ} (hk : 0 < k) (B : Fin k → Fin k → Bool)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : ∀ i j, |M i j| = if B i j then 1 else 0)
    (hN : |M.det| = ((2 ^ n : ℕ) : ℝ))
    (hE : (Finset.univ.filter (fun ij : Fin k × Fin k => B ij.1 ij.2 = true)).card ≤ 4 * k) :
    n ≤ k := by
  have h := signed_det_bound hk B M hM (2 ^ n) hN hE
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
  omega

end OMA.P273408


namespace OMA.P273408

open Set

/-- Planarity for arbitrary colour classes, with all drawing data in the strip `0 ≤ x ≤ W`. -/
def PlanarIn {α β : Type*} (A : α → β → Bool) (W : ℝ) : Prop :=
  ∃ (v : α ⊕ β → ℝ × ℝ) (p : {ij : α × β // A ij.1 ij.2 = true} → ℝ → ℝ × ℝ),
    Function.Injective v ∧
    (∀ e, ContinuousOn (p e) (Icc 0 1) ∧ InjOn (p e) (Icc 0 1) ∧
      p e 0 = v (.inl e.val.1) ∧ p e 1 = v (.inr e.val.2) ∧
      Disjoint (p e '' Ioo 0 1) (range v)) ∧
    (∀ e f, e ≠ f → Disjoint (p e '' Ioo 0 1) (p f '' Ioo 0 1)) ∧
    (∀ x, 0 ≤ (v x).1 ∧ (v x).1 ≤ W) ∧
    (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (p e t).1 ∧ (p e t).1 ≤ W)

/-- Relabelling both colour classes keeps a strip drawing. -/
theorem PlanarIn.relabel {α β α' β' : Type*} {A : α → β → Bool} {W : ℝ} (h : PlanarIn A W)
    (e1 : α ≃ α') (e2 : β ≃ β') : PlanarIn (fun i j => A (e1.symm i) (e2.symm j)) W := by
  obtain ⟨v, p, hv, hp, hd, hvW, hpW⟩ := h
  let g : {ij : α' × β' // A (e1.symm ij.1) (e2.symm ij.2) = true} →
      {ij : α × β // A ij.1 ij.2 = true} := fun e => ⟨(e1.symm e.1.1, e2.symm e.1.2), e.2⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨c, d⟩, hc⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := e1.symm.injective h1
    have h2' := e2.symm.injective h2
    subst h1' h2'
    rfl
  refine ⟨v ∘ Sum.map e1.symm e2.symm, fun e => p (g e),
    hv.comp (Sum.map_injective.mpr ⟨e1.symm.injective, e2.symm.injective⟩), fun e => ?_,
    fun e f hef => hd _ _ (fun h => hef (hg h)), fun x => hvW _, fun e => hpW _⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp (g e)
  exact ⟨h1, h2, h3, h4, h5.mono_right (Set.range_comp_subset_range _ _)⟩

/-- Disjoint union of two bipartite adjacency relations. -/
def unionG {α β α' β' : Type*} (A : α → β → Bool) (B : α' → β' → Bool) :
    α ⊕ α' → β ⊕ β' → Bool :=
  Sum.elim (fun i => Sum.elim (A i) (fun _ => false)) (fun i => Sum.elim (fun _ => false) (B i))

/-- Horizontal shift. -/
def shiftP (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + c, q.2)

lemma shiftP_injective (c : ℝ) : Function.Injective (shiftP c) := by
  intro a b h
  simp only [shiftP, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

lemma continuous_shiftP (c : ℝ) : Continuous (shiftP c) := by
  unfold shiftP; fun_prop

/-- Vertices of the union drawing. -/
def unionV {α β α' β' : Type*} (v : α ⊕ β → ℝ × ℝ) (u : α' ⊕ β' → ℝ × ℝ) (c : ℝ) :
    (α ⊕ α') ⊕ (β ⊕ β') → ℝ × ℝ
  | .inl (.inl i) => v (.inl i)
  | .inl (.inr i) => shiftP c (u (.inl i))
  | .inr (.inl j) => v (.inr j)
  | .inr (.inr j) => shiftP c (u (.inr j))

/-- Arcs of the union drawing. -/
def unionP {α β α' β' : Type*} {A : α → β → Bool} {B : α' → β' → Bool}
    (p : {ij : α × β // A ij.1 ij.2 = true} → ℝ → ℝ × ℝ)
    (q : {ij : α' × β' // B ij.1 ij.2 = true} → ℝ → ℝ × ℝ) (c : ℝ) :
    {ij : (α ⊕ α') × (β ⊕ β') // unionG A B ij.1 ij.2 = true} → ℝ → ℝ × ℝ
  | ⟨(.inl i, .inl j), h⟩ => p ⟨(i, j), h⟩
  | ⟨(.inr i, .inr j), h⟩ => fun t => shiftP c (q ⟨(i, j), h⟩ t)
  | ⟨(.inl _, .inr _), _⟩ => fun _ => 0
  | ⟨(.inr _, .inl _), _⟩ => fun _ => 0

/-- Every vertex of the union is on the left (an `A`-vertex) or on the right (a shifted
`B`-vertex). -/
lemma unionV_cases {α β α' β' : Type*} (v : α ⊕ β → ℝ × ℝ) (u : α' ⊕ β' → ℝ × ℝ) (c : ℝ)
    (x : (α ⊕ α') ⊕ (β ⊕ β')) :
    (∃ y, unionV v u c x = v y) ∨ (∃ y, unionV v u c x = shiftP c (u y)) := by
  rcases x with (i | i) | (j | j)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma sep_aux {W1 : ℝ} (z w : ℝ × ℝ) (hz : z.1 ≤ W1) (hw : 0 ≤ w.1) :
    z ≠ shiftP (W1 + 1) w := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [shiftP] at h1
  linarith

theorem PlanarIn.union {α β α' β' : Type*} {A : α → β → Bool} {B : α' → β' → Bool} {W1 W2 : ℝ}
    (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hA : PlanarIn A W1) (hB : PlanarIn B W2) :
    PlanarIn (unionG A B) (W1 + 1 + W2) := by
  obtain ⟨v, p, hv, hp, hd, hvW, hpW⟩ := hA
  obtain ⟨u, q, hu, hq, hdq, huW, hqW⟩ := hB
  refine ⟨unionV v u (W1 + 1), unionP p q (W1 + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases x with (i | i) | (j | j) <;> rcases y with (i' | i') | (j' | j') <;>
      simp only [unionV] at hxy
    all_goals first
      | exact absurd hxy (sep_aux _ _ (hvW _).2 (huW _).1)
      | exact absurd hxy.symm (sep_aux _ _ (hvW _).2 (huW _).1)
      | (have h := hv hxy; cases h <;> rfl)
      | (have h := hu (shiftP_injective _ hxy); cases h <;> rfl)
  · rintro ⟨⟨i | i, j | j⟩, h⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hp ⟨(i, j), h⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨x, hx⟩
      rcases unionV_cases v u (W1 + 1) x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact Set.disjoint_left.mp h5 ⟨t, ht, rfl⟩ ⟨y, hy.symm.trans hx⟩
      · exact sep_aux _ _ (hpW _ t (Set.Ioo_subset_Icc_self ht)).2 (huW y).1
          ((hy.symm.trans hx).symm)
    · exact (Bool.false_ne_true h).elim
    · exact (Bool.false_ne_true h).elim
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hq ⟨(i, j), h⟩
      refine ⟨(continuous_shiftP _).comp_continuousOn h1,
        (shiftP_injective _).comp_injOn h2, ?_, ?_, ?_⟩
      · show shiftP (W1 + 1) (q _ 0) = shiftP (W1 + 1) (u _)
        rw [h3]
      · show shiftP (W1 + 1) (q _ 1) = shiftP (W1 + 1) (u _)
        rw [h4]
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨x, hx⟩
      rcases unionV_cases v u (W1 + 1) x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact sep_aux _ _ (hvW y).2 (hqW _ t (Set.Ioo_subset_Icc_self ht)).1 (hy.symm.trans hx)
      · exact Set.disjoint_left.mp h5 ⟨t, ht, rfl⟩
          ⟨y, shiftP_injective _ (hy.symm.trans hx)⟩
  · rintro ⟨⟨i | i, j | j⟩, h⟩ ⟨⟨i' | i', j' | j'⟩, h'⟩ hef
    all_goals first
      | exact (Bool.false_ne_true h).elim
      | exact (Bool.false_ne_true h').elim
      | skip
    · have hne : (⟨(i, j), h⟩ : {ij : α × β // A ij.1 ij.2 = true}) ≠ ⟨(i', j'), h'⟩ := by
        intro heq
        apply hef
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val heq)
        rfl
      exact hd _ _ hne
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      exact sep_aux _ _ (hpW _ t (Set.Ioo_subset_Icc_self ht)).2
        (hqW _ s (Set.Ioo_subset_Icc_self hs)).1 hst.symm
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      exact sep_aux _ _ (hpW _ s (Set.Ioo_subset_Icc_self hs)).2
        (hqW _ t (Set.Ioo_subset_Icc_self ht)).1 hst
    · have hne : (⟨(i, j), h⟩ : {ij : α' × β' // B ij.1 ij.2 = true}) ≠ ⟨(i', j'), h'⟩ := by
        intro heq
        apply hef
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val heq)
        rfl
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      exact Set.disjoint_left.mp (hdq _ _ hne) ⟨t, ht, rfl⟩ ⟨s, hs, shiftP_injective _ hst⟩
  · rintro ((i | i) | (j | j))
    · simp only [unionV]
      constructor <;> linarith [(hvW (.inl i)).1, (hvW (.inl i)).2]
    · simp only [unionV, shiftP]
      constructor <;> linarith [(huW (.inl i)).1, (huW (.inl i)).2]
    · simp only [unionV]
      constructor <;> linarith [(hvW (.inr j)).1, (hvW (.inr j)).2]
    · simp only [unionV, shiftP]
      constructor <;> linarith [(huW (.inr j)).1, (huW (.inr j)).2]
  · rintro ⟨⟨i | i, j | j⟩, h⟩ t ht
    · simp only [unionP]
      constructor <;> linarith [(hpW ⟨(i, j), h⟩ t ht).1, (hpW ⟨(i, j), h⟩ t ht).2]
    · exact (Bool.false_ne_true h).elim
    · exact (Bool.false_ne_true h).elim
    · simp only [unionP, shiftP]
      constructor <;> linarith [(hqW ⟨(i, j), h⟩ t ht).1, (hqW ⟨(i, j), h⟩ t ht).2]

/-! ### Matchings -/

/-- Number of perfect matchings of a square bipartite adjacency relation. -/
noncomputable def matchingsG {α : Type*} (A : α → α → Bool) : ℕ :=
  Nat.card {σ : Equiv.Perm α // ∀ i, A i (σ i) = true}

theorem matchingsG_relabel {α α' : Type*} (A : α → α → Bool) (e : α ≃ α') :
    matchingsG (fun i j => A (e.symm i) (e.symm j)) = matchingsG A := by
  unfold matchingsG
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.permCongr e.symm) ?_)
  intro σ
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  constructor
  · intro h a
    simpa using h (e a)
  · intro h i
    simpa using h (e.symm i)

theorem matchingsG_union {α α' : Type*} [Finite α] [Finite α'] (A : α → α → Bool)
    (B : α' → α' → Bool) : matchingsG (unionG A B) = matchingsG A * matchingsG B := by
  unfold matchingsG
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨Equiv.Perm.sumCongr x.1.1 x.2.1, fun i => ?_⟩) ⟨?_, ?_⟩)
  · rcases i with i | i
    · simpa [unionG] using x.1.2 i
    · simpa [unionG] using x.2.2 i
  · rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ ⟨⟨σ', hσ'⟩, ⟨τ', hτ'⟩⟩ h
    simp only [Subtype.mk.injEq] at h
    have h1 : σ = σ' := by
      ext a
      have := congrArg (fun f : Equiv.Perm (α ⊕ α') => f (Sum.inl a)) h
      simpa using this
    have h2 : τ = τ' := by
      ext a
      have := congrArg (fun f : Equiv.Perm (α ⊕ α') => f (Sum.inr a)) h
      simpa using this
    subst h1 h2
    rfl
  · rintro ⟨π, hπ⟩
    have hmaps : Set.MapsTo π (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      have h := hπ (Sum.inl a)
      rcases hx : π (Sum.inl a) with b | b
      · exact ⟨b, rfl⟩
      · rw [hx] at h
        simp [unionG] at h
    obtain ⟨⟨σ, τ⟩, hst⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    have hst' : Equiv.Perm.sumCongr σ τ = π := by simpa using hst
    refine ⟨⟨⟨σ, fun i => ?_⟩, ⟨τ, fun i => ?_⟩⟩, Subtype.ext hst'⟩
    · have h := hπ (Sum.inl i)
      rw [← hst'] at h
      simpa [unionG] using h
    · have h := hπ (Sum.inr i)
      rw [← hst'] at h
      simpa [unionG] using h

/-- Disjoint union on `Fin` index types. -/
def unionFin {a b : ℕ} (A : Fin a → Fin a → Bool) (B : Fin b → Fin b → Bool) :
    Fin (a + b) → Fin (a + b) → Bool :=
  fun i j => unionG A B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

theorem matchingsG_unionFin {a b : ℕ} (A : Fin a → Fin a → Bool) (B : Fin b → Fin b → Bool) :
    matchingsG (unionFin A B) = matchingsG A * matchingsG B := by
  rw [← matchingsG_union]
  exact matchingsG_relabel (unionG A B) finSumFinEquiv

theorem PlanarIn.unionFin {a b : ℕ} {A : Fin a → Fin a → Bool} {B : Fin b → Fin b → Bool}
    {W1 W2 : ℝ} (hW1 : 0 ≤ W1) (hW2 : 0 ≤ W2) (hA : PlanarIn A W1) (hB : PlanarIn B W2) :
    PlanarIn (unionFin A B) (W1 + 1 + W2) :=
  (hA.union hW1 hW2 hB).relabel finSumFinEquiv finSumFinEquiv

/-! ### Straight-line drawings -/

/-- Affine segment from `a` to `b`. -/
def segP (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

theorem planarIn_of_segments {α β : Type*} (A : α → β → Bool) (v : α ⊕ β → ℝ × ℝ) (W : ℝ)
    (hv : Function.Injective v) (hvW : ∀ x, 0 ≤ (v x).1 ∧ (v x).1 ≤ W)
    (havoid : ∀ i j, A i j = true → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      segP (v (.inl i)) (v (.inr j)) t ≠ v x)
    (hdisj : ∀ i j i' j', A i j = true → A i' j' = true → (i, j) ≠ (i', j') →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
        segP (v (.inl i)) (v (.inr j)) t ≠ segP (v (.inl i')) (v (.inr j')) s) :
    PlanarIn A W := by
  refine ⟨v, fun e => segP (v (.inl e.val.1)) (v (.inr e.val.2)), hv,
    fun e => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hvW, ?_⟩
  · exact (by unfold segP; fun_prop : Continuous _).continuousOn
  · intro t _ s _ hts
    have hne : v (.inl e.val.1) ≠ v (.inr e.val.2) := fun h => by simpa using hv h
    simp only [segP, Prod.mk.injEq] at hts
    by_contra hst
    apply hne
    have hst' : t - s ≠ 0 := sub_ne_zero.mpr hst
    obtain ⟨h1, h2⟩ := hts
    refine Prod.ext ?_ ?_
    · have h3 : (t - s) * ((v (.inr e.val.2)).1 - (v (.inl e.val.1)).1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hst'
      · linarith
    · have h3 : (t - s) * ((v (.inr e.val.2)).2 - (v (.inl e.val.1)).2) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hst'
      · linarith
  · simp [segP]
  · apply Prod.ext <;> simp [segP]
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨x, hx⟩
    exact havoid _ _ e.2 t ht x hx.symm
  · intro e f hef
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    exact hdisj _ _ _ _ e.2 f.2 (fun h => hef (Subtype.ext h)) t ht s hs hst.symm
  · intro e t ht
    obtain ⟨a0, a1⟩ := hvW (.inl e.val.1)
    obtain ⟨b0, b1⟩ := hvW (.inr e.val.2)
    simp only [segP]
    constructor
    · nlinarith [mul_nonneg ht.1 b0, mul_nonneg (sub_nonneg.mpr ht.2) a0]
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr b1),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr a1)]

/-! ### The three building blocks -/

/-- `K₁,₁`: one perfect matching. -/
def K1 : Fin 1 → Fin 1 → Bool := fun _ _ => true
/-- `K₂,₂` (a square): two perfect matchings. -/
def C4 : Fin 2 → Fin 2 → Bool := fun _ _ => true
/-- `K₃,₃` minus the edge `(2,2)`: four perfect matchings. -/
def K3e : Fin 3 → Fin 3 → Bool := fun i j => decide (¬ (i = 2 ∧ j = 2))

lemma K1_match : matchingsG K1 = 1 := by
  rw [matchingsG, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma C4_match : matchingsG C4 = 2 := by
  rw [matchingsG, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma K3e_match : matchingsG K3e = 4 := by
  rw [matchingsG, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- Vertices of `K₁,₁`. -/
noncomputable def vK1 : Fin 1 ⊕ Fin 1 → ℝ × ℝ := Sum.elim (fun _ => (0, 1)) (fun _ => (0, 0))

lemma K1_planar : PlanarIn K1 0 := by
  apply planarIn_of_segments K1 vK1 0
  · intro x y h
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp_all [vK1, Prod.ext_iff]
  · intro x
    rcases x with i | i <;> simp [vK1]
  · intro i j _ t ht x heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    rcases x with k | k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (try norm_num [vK1, segP] at h1) <;> (try norm_num [vK1, segP] at h2) <;> linarith [ht.1, ht.2]
  · intro i j i' j' _ _ hne
    exact absurd (by fin_cases i; fin_cases j; fin_cases i'; fin_cases j'; rfl) hne

/-- Vertices of `K₂,₂`. -/
noncomputable def vC4 : Fin 2 ⊕ Fin 2 → ℝ × ℝ := Sum.elim ![(1, 1), (1, -1)] ![(0, 0), (2, 0)]

lemma C4_planar : PlanarIn C4 2 := by
  apply planarIn_of_segments C4 vC4 2
  · intro x y h
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp_all [vC4, Prod.ext_iff] <;> norm_num at h
  · intro x
    rcases x with i | i <;> fin_cases i <;> simp [vC4] <;> norm_num
  · intro i j _ t ht x heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    rcases x with k | k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (try norm_num [vC4, segP] at h1) <;> (try norm_num [vC4, segP] at h2) <;> linarith [ht.1, ht.2]
  · intro i j i' j' _ _ hne t ht s hs heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      (try norm_num [vC4, segP] at h1) <;> (try norm_num [vC4, segP] at h2) <;> (try simp at hne) <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- Vertices of `K₃,₃ − e`. -/
noncomputable def vK3 : Fin 3 ⊕ Fin 3 → ℝ × ℝ :=
  Sum.elim ![(1, 1), (1, -1), (1 / 2, 0)] ![(0, 0), (1, 0), (2, 0)]

lemma K3e_planar : PlanarIn K3e 2 := by
  apply planarIn_of_segments K3e vK3 2
  · intro x y h
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp_all [vK3, Prod.ext_iff] <;> norm_num at h
  · intro x
    rcases x with i | i <;> fin_cases i <;> simp [vK3] <;> norm_num
  · intro i j hij t ht x heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    rcases x with k | k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (try simp [K3e] at hij) <;> (try norm_num [vK3, segP] at h1) <;> (try norm_num [vK3, segP] at h2) <;> linarith [ht.1, ht.2]
  · intro i j i' j' hij hij' hne t ht s hs heq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      (try simp [K3e] at hij) <;> (try simp [K3e] at hij') <;> (try norm_num [vK3, segP] at h1) <;> (try norm_num [vK3, segP] at h2) <;> (try simp at hne) <;>
      linarith [ht.1, ht.2, hs.1, hs.2]

/-! ### The family realising `2^n` -/

theorem family : ∀ n : ℕ, ∃ m, 0 < m ∧ m ≤ max 1 ((3 * n + 1) / 2) ∧
    ∃ A : Fin m → Fin m → Bool, (∃ W, 0 ≤ W ∧ PlanarIn A W) ∧ matchingsG A = 2 ^ n
  | 0 => ⟨1, by norm_num, by norm_num, K1, ⟨0, le_rfl, K1_planar⟩, by rw [K1_match]; rfl⟩
  | 1 => ⟨2, by norm_num, by norm_num, C4, ⟨2, by norm_num, C4_planar⟩, by rw [C4_match]; rfl⟩
  | 2 => ⟨3, by norm_num, by norm_num, K3e, ⟨2, by norm_num, K3e_planar⟩, by rw [K3e_match]; rfl⟩
  | n + 3 => by
    obtain ⟨m, hm0, hmle, A, ⟨W, hW, hA⟩, hAM⟩ := family (n + 1)
    have h1 : 1 ≤ (3 * (n + 1) + 1) / 2 := by omega
    rw [max_eq_right h1] at hmle
    refine ⟨m + 3, by omega, le_max_of_le_right (by omega), unionFin A K3e,
      ⟨W + 1 + 2, by linarith, hA.unionFin hW (by norm_num) K3e_planar⟩, ?_⟩
    rw [matchingsG_unionFin, hAM, K3e_match]
    ring

end OMA.P273408

/-! ## Part L1: the bipartite Euler bound for the drawings of the statement -/

namespace OMA.P273408

open Set OMA.S_mo_273408

/-- A crossing-free drawing of a bipartite graph on `k + k` vertices has at most `4k` edges. -/
theorem edge_bound {k : ℕ} (B : Edges k) (hB : Planar B) :
    Fintype.card (Edge B) ≤ 4 * k := by
  classical
  obtain ⟨v, p, hv, hp, hd⟩ := hB
  have hE : Function.Injective OMA.Kast317026.toE := OMA.Kast317026.toE_inj
  set w : Fin k ⊕ Fin k → EuclideanSpace ℝ (Fin 2) := fun x => OMA.Kast317026.toE (v x) with hwdef
  have hw : Function.Injective w := hE.comp hv
  set Q : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image w with hQdef
  let qv : Fin k ⊕ Fin k → Q := fun x => ⟨w x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have hqv : Function.Injective qv := fun x y h => hw (congrArg Subtype.val h)
  have hQ : ∀ z : Q, ∃ x, qv x = z := by
    rintro ⟨z, hz⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, rfl⟩
  -- (F1) a point of an arc that is a vertex is one of its two ends
  have F1 : ∀ (e : Edge B), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, p e t = v x →
      x = .inl e.val.1 ∨ x = .inr e.val.2 := by
    intro e t ht x hx
    obtain ⟨_, _, h0, h1, h5⟩ := hp e
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      exact Or.inl (hv (hx.symm.trans h0))
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · subst h'
        exact Or.inr (hv (hx.symm.trans h1))
      · exact (Set.disjoint_left.mp h5 ⟨t, ⟨h, h'⟩, rfl⟩ ⟨x, hx.symm⟩).elim
  -- (F2) common points of two different arcs are vertices
  have F2 : ∀ (e f : Edge B), e ≠ f → ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      p e t = p f s → ∃ x, p e t = v x := by
    intro e f hef t ht s hs hts
    obtain ⟨_, _, he0, he1, he5⟩ := hp e
    obtain ⟨_, _, hf0, hf1, hf5⟩ := hp f
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact ⟨_, he0⟩
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'; exact ⟨_, he1⟩
    rcases eq_or_lt_of_le hs.1 with g | g
    · subst g
      exact (Set.disjoint_left.mp he5 ⟨t, ⟨h, h'⟩, rfl⟩ ⟨_, (hts.trans hf0).symm⟩).elim
    rcases eq_or_lt_of_le hs.2 with g' | g'
    · subst g'
      exact (Set.disjoint_left.mp he5 ⟨t, ⟨h, h'⟩, rfl⟩ ⟨_, (hts.trans hf1).symm⟩).elim
    exact (Set.disjoint_left.mp (hd e f hef) ⟨t, ⟨h, h'⟩, rfl⟩ ⟨s, ⟨g, g'⟩, hts.symm⟩).elim
  set N := Fintype.card (Edge B) with hNdef
  let eqv : Fin N ≃ Edge B := (Fintype.equivFin (Edge B)).symm
  let edge : ℕ → Finset Q := fun i =>
    if h : i < N then {qv (.inl (eqv ⟨i, h⟩).val.1), qv (.inr (eqv ⟨i, h⟩).val.2)} else ∅
  let curve : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun i =>
    if h : i < N then (fun t => OMA.Kast317026.toE (p (eqv ⟨i, h⟩) t)) '' Icc 0 1 else ∅
  have hedge : ∀ i (h : i < N), edge i =
      {qv (.inl (eqv ⟨i, h⟩).val.1), qv (.inr (eqv ⟨i, h⟩).val.2)} := by
    intro i h; simp only [edge, dif_pos h]
  have hcurve : ∀ i (h : i < N), curve i =
      (fun t => OMA.Kast317026.toE (p (eqv ⟨i, h⟩) t)) '' Icc 0 1 := by
    intro i h; simp only [curve, dif_pos h]
  have inl_ne : ∀ a b, qv (.inl a) ≠ qv (.inr b) := fun a b h => by simpa using hqv h
  -- an end of an arc lies in the edge
  have endmem : ∀ i (h : i < N) (x : Fin k ⊕ Fin k),
      (x = .inl (eqv ⟨i, h⟩).val.1 ∨ x = .inr (eqv ⟨i, h⟩).val.2) → qv x ∈ edge i := by
    intro i h x hx
    rw [hedge i h]
    rcases hx with rfl | rfl <;> simp
  let col : Q → Bool := fun z => decide (∃ a, qv (.inl a) = z)
  have hcolL : ∀ a, col (qv (.inl a)) = true := fun a => by simp [col]
  have hcolR : ∀ b, col (qv (.inr b)) = false := fun b => by
    simp only [col, decide_eq_false_iff_not, not_exists]
    exact fun a => inl_ne a b
  have hmain := OMA.Grid652.plane_drawing_bound2 Q Finset.univ (Finset.range N) edge curve
    (by
      intro i hi
      have h : i < N := Finset.mem_range.mp hi
      set e := eqv ⟨i, h⟩ with he
      obtain ⟨hc, hinj, h0, h1, _⟩ := hp e
      refine ⟨qv (.inl e.val.1), qv (.inr e.val.2), inl_ne _ _, hedge i h, ?_⟩
      have hcont : Continuous (fun t : unitInterval => OMA.Kast317026.toE (p e (t : ℝ))) :=
        OMA.Kast317026.continuous_toE.comp
          (hc.comp_continuous continuous_subtype_val (fun t => t.2))
      have hsrc : OMA.Kast317026.toE (p e ((0 : unitInterval) : ℝ)) =
          ((qv (.inl e.val.1) : Q) : EuclideanSpace ℝ (Fin 2)) := by
        show _ = OMA.Kast317026.toE (v (.inl e.val.1))
        rw [Set.Icc.coe_zero, h0]
      have htgt : OMA.Kast317026.toE (p e ((1 : unitInterval) : ℝ)) =
          ((qv (.inr e.val.2) : Q) : EuclideanSpace ℝ (Fin 2)) := by
        show _ = OMA.Kast317026.toE (v (.inr e.val.2))
        rw [Set.Icc.coe_one, h1]
      refine ⟨⟨⟨fun t : unitInterval => OMA.Kast317026.toE (p e (t : ℝ)), hcont⟩, hsrc, htgt⟩,
        ?_, ?_, ?_⟩
      · intro s t hst
        have hst' : OMA.Kast317026.toE (p e (s : ℝ)) = OMA.Kast317026.toE (p e (t : ℝ)) := hst
        exact Subtype.ext (hinj s.2 t.2 (hE hst'))
      · rw [hcurve i h]
        ext z
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, ht⟩, rfl⟩
        · rintro ⟨t, rfl⟩
          exact ⟨t, t.2, rfl⟩
      · intro z hz
        rw [hcurve i h] at hz
        obtain ⟨t, ht, hzt⟩ := hz
        obtain ⟨x, rfl⟩ := hQ z
        have hpx : p e t = v x := hE hzt
        exact endmem i h x (F1 e t ht x hpx))
    (fun i _ => Finset.subset_univ _)
    (by
      intro i hi j hj hij
      have h : i < N := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have h' : j < N := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      change edge i = edge j at hij
      rw [hedge i h, hedge j h'] at hij
      have ha : qv (.inl (eqv ⟨i, h⟩).val.1) ∈
          ({qv (.inl (eqv ⟨j, h'⟩).val.1), qv (.inr (eqv ⟨j, h'⟩).val.2)} : Finset Q) := by
        rw [← hij]; simp
      have hb : qv (.inr (eqv ⟨i, h⟩).val.2) ∈
          ({qv (.inl (eqv ⟨j, h'⟩).val.1), qv (.inr (eqv ⟨j, h'⟩).val.2)} : Finset Q) := by
        rw [← hij]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · exact absurd hb.symm (inl_ne _ _)
        · have e1 := hqv ha
          have e2 := hqv hb
          simp only [Sum.inl.injEq, Sum.inr.injEq] at e1 e2
          have : eqv ⟨i, h⟩ = eqv ⟨j, h'⟩ := Subtype.ext (Prod.ext e1 e2)
          have := congrArg Fin.val (eqv.injective this)
          simpa using this
      · exact absurd ha (inl_ne _ _))
    (by
      intro i hi j hj hij z hz
      have h : i < N := Finset.mem_range.mp hi
      have h' : j < N := Finset.mem_range.mp hj
      have hne : eqv ⟨i, h⟩ ≠ eqv ⟨j, h'⟩ := by
        intro heq
        exact hij (by simpa using congrArg Fin.val (eqv.injective heq))
      obtain ⟨hz1, hz2⟩ := hz
      rw [hcurve i h] at hz1
      rw [hcurve j h'] at hz2
      obtain ⟨t, ht, rfl⟩ := hz1
      obtain ⟨s, hs, hst⟩ := hz2
      have hts : p (eqv ⟨i, h⟩) t = p (eqv ⟨j, h'⟩) s := (hE hst).symm
      obtain ⟨x, hx⟩ := F2 _ _ hne t ht s hs hts
      refine ⟨qv x, ?_, ?_⟩
      · rw [Finset.coe_inter]
        exact ⟨endmem i h x (F1 _ t ht x hx), endmem j h' x (F1 _ s hs x (hts.symm.trans hx))⟩
      · show OMA.Kast317026.toE (v x) = OMA.Kast317026.toE (p (eqv ⟨i, h⟩) t)
        rw [hx])
    col
    (by
      intro i hi x hx y hy hxy
      have h : i < N := Finset.mem_range.mp hi
      rw [hedge i h] at hx hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rw [hcolL, hcolR]; decide
      · rw [hcolL, hcolR]; decide
      · exact absurd rfl hxy)
  have hcardQ : (Finset.univ : Finset Q).card = k + k := by
    rw [Finset.card_univ, Fintype.card_coe, hQdef, Finset.card_image_of_injective _ hw,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rw [Finset.card_range, hcardQ] at hmain
  omega

end OMA.P273408

/-! ## Part L2: the lower bound `n ≤ k` and the assembly -/

namespace OMA.P273408

open Set OMA.S_mo_273408

/-- The drawing of the statement is a planar drawing in the format of the Kasteleyn kit. -/
theorem planar_to_hpd {k : ℕ} (B : Edges k) (hB : Planar B) :
    OMA.Kast317026.HasPlanarDrawing B := by
  classical
  obtain ⟨v, p, hv, hp, hd⟩ := hB
  refine ⟨v, hv, fun i j => if h : B i j = true then p ⟨(i, j), h⟩ else fun _ => 0, ?_, ?_⟩
  · intro i j h
    simp only [dif_pos h]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp ⟨(i, j), h⟩
    refine ⟨h1, h2, h3, h4, fun x hx1 hx2 hxmem => ?_⟩
    obtain ⟨t, ht, hpt⟩ := hxmem
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    rcases eq_or_lt_of_le ht'.1 with h0 | h0
    · subst h0
      exact hx1 (hv (hpt.symm.trans h3))
    · rcases eq_or_lt_of_le ht'.2 with h1' | h1'
      · subst h1'
        exact hx2 (hv (hpt.symm.trans h4))
      · exact Set.disjoint_left.mp h5 ⟨t, ⟨h0, h1'⟩, rfl⟩ ⟨x, hpt.symm⟩
  · intro i j k' l hij hkl hne
    simp only [dif_pos hij, dif_pos hkl]
    exact hd _ _ (fun h => hne (by simpa using congrArg Subtype.val h))

/-- A strip drawing is a drawing in the sense of the statement. -/
theorem planar_of_planarIn {m : ℕ} {A : Edges m} {W : ℝ} (hA : PlanarIn A W) : Planar A := by
  obtain ⟨v, p, h1, h2, h3, _, _⟩ := hA
  exact ⟨v, p, h1, h2, h3⟩

/-- Lower bound: a planar bipartite graph on `k + k` vertices with `2^n` perfect matchings has
`n ≤ k` (Kasteleyn signing, Gram/AM-GM bound and the bipartite Euler bound). -/
theorem lower {k n : ℕ} (hk : 0 < k) (B : Edges k) (hB : Planar B)
    (hM : matchings B = 2 ^ n) : n ≤ k := by
  obtain ⟨q, m, c, h0, h1, hxv, hx, hd⟩ :=
    OMA.Kast317026.chains_of_drawing B (planar_to_hpd B hB)
  obtain ⟨M, hMs, hdet⟩ := OMA.Kast317026.kast_of_chains k B q m c h0 h1 hxv hx hd
  have hE := edge_bound B hB
  rw [Fintype.card_subtype] at hE
  refine exp_le_of_matchings hk B M hMs ?_ hE
  rw [hdet, show Nat.card {σ : Equiv.Perm (Fin k) // ∀ i, B i (σ i) = true} = 2 ^ n from hM]

end OMA.P273408

theorem OMA.solution : type_of% @OMA.S_mo_273408.main := by
  intro n
  classical
  have hex : ∃ k, 0 < k ∧ ∃ B : OMA.S_mo_273408.Edges k,
      OMA.S_mo_273408.Planar B ∧ OMA.S_mo_273408.matchings B = 2 ^ n := by
    obtain ⟨m, hm0, _, A, ⟨W, _, hA⟩, hAM⟩ := OMA.P273408.family n
    exact ⟨m, hm0, A, OMA.P273408.planar_of_planarIn hA, hAM⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hB => Nat.find_min' hex ⟨hk, hB⟩, ?_, ?_⟩
  · obtain ⟨hm0, B, hBP, hBM⟩ := Nat.find_spec hex
    have hle := OMA.P273408.lower hm0 B hBP hBM
    calc 2 ^ (4 * n) = 16 ^ n := by rw [pow_mul]; norm_num
      _ ≤ 16 ^ Nat.find hex := Nat.pow_le_pow_right (by norm_num) hle
      _ ≤ 24 ^ Nat.find hex := Nat.pow_le_pow_left (by norm_num) _
  · obtain ⟨m, hm0, hmle, A, ⟨W, _, hA⟩, hAM⟩ := OMA.P273408.family n
    exact (Nat.find_min' hex ⟨hm0, A, OMA.P273408.planar_of_planarIn hA, hAM⟩).trans hmle
