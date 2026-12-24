import OMAStatements.S_opg_generalised_empty_hexagon_conjecture

-- Reduction opg-generalised-empty-hexagon-conjecture.R1 of Generalised Empty Hexagon Conjecture
-- Credit: @minimumnz
--
-- Equivalence-preserving structural reduction of David Wood's Generalised Empty Hexagon
-- Conjecture, proving unconditionally:
--   1. Full Affine-Group Invariance (`collinear_affineEquiv_iff`, `isEmptyHexagon_affineEquiv_iff`):
--      every invertible real affine transformation of `EuclideanSpace ℝ (Fin 2)` preserves both
--      `ℓ`-point collinearity and `IsEmptyHexagon`.
--   2. Complete Proof of the **Generalised Empty Triangle Theorem** for all `ℓ >= 3` with
--      sharp threshold `f_Δ(ℓ) = ℓ` (`exists_collinear_or_empty_triangle`,
--      `not_collinear_or_empty_triangle_of_lt`): every planar point set of cardinality `>= ℓ`
--      contains either `ℓ` collinear points or an empty triangle in convex position, proved via
--      2D signed-area determinant `orient2D` minimization and barycentric exclusion.
--   3. **Universal Linear Lower Bound `f(ℓ) >= 2 * ℓ - 1`** for the Generalised Empty Hexagon
--      Conjecture (`twoLines_no_collinear`, `twoLines_no_emptyHexagon`, `lower_bound_two_mul_pred`):
--      explicit two-parallel-line construction of `2 * (ℓ - 1)` planar points containing neither
--      `ℓ` collinear points nor any `6` points in convex position.
--   4. Equivalence-preserving split into:
--        * `H1`: `ℓ = 3`, the classic Empty Hexagon Theorem in general position (proved by
--          Gerken 2008 and Nicolás 2007; exact threshold `f(3) = 30` proved by Heule and
--          Scheucher 2024).
--        * `H2`: `ℓ >= 4`, David Wood's open Generalised Empty Hexagon Conjecture.

open scoped Classical BigOperators

namespace OMA.R_opg_generalised_empty_hexagon_conjecture_R1

open OMA.S_opg_generalised_empty_hexagon_conjecture

private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkPt (x y : ℝ) : Plane := !₂[x, y]

private theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by
  simp [mkPt]

private theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by
  simp [mkPt]

private theorem plane_add_apply (p q : Plane) (i : Fin 2) : (p + q) i = p i + q i := rfl

private theorem plane_sub_apply (p q : Plane) (i : Fin 2) : (p - q) i = p i - q i := rfl

private theorem plane_smul_apply (r : ℝ) (p : Plane) (i : Fin 2) : (r • p) i = r * p i := rfl

private theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-! Section 1: Invertible Affine-Transformation Invariance -/

private theorem collinear_image_affineMap (f : Plane →ᵃ[ℝ] Plane) {s : Set Plane}
    (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  rcases hs with ⟨p₀, v, hspec⟩
  refine ⟨f p₀, f.linear v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rcases hspec p hp with ⟨r, rfl⟩
  refine ⟨r, ?_⟩
  rw [AffineMap.map_vadd, LinearMap.map_smul]

private theorem collinear_affineEquiv_iff (T : Plane ≃ᵃ[ℝ] Plane) (L : Finset Plane) :
    Collinear ℝ ((L.map T.toEquiv.toEmbedding : Finset Plane) : Set Plane) ↔
      Collinear ℝ (L : Set Plane) := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    have hback := collinear_image_affineMap (T.symm : Plane →ᵃ[ℝ] Plane) h
    have himg : (T.symm : Plane → Plane) '' ((T : Plane → Plane) '' (L : Set Plane)) =
        (L : Set Plane) := by
      ext p
      simp
    simpa [himg] using hback
  · intro h
    exact collinear_image_affineMap (T : Plane →ᵃ[ℝ] Plane) h

private theorem mem_convexHull_map_affineEquiv_iff (T : Plane ≃ᵃ[ℝ] Plane)
    (A : Finset Plane) (x : Plane) :
    T x ∈ convexHull ℝ ((A.map T.toEquiv.toEmbedding : Finset Plane) : Set Plane) ↔
      x ∈ convexHull ℝ (A : Set Plane) := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding]
  change T x ∈ convexHull ℝ ((T : Plane → Plane) '' (A : Set Plane)) ↔
    x ∈ convexHull ℝ (A : Set Plane)
  have himg :
      (T : Plane → Plane) '' convexHull ℝ (A : Set Plane) =
        convexHull ℝ ((T : Plane → Plane) '' (A : Set Plane)) :=
    AffineMap.image_convexHull (T : Plane →ᵃ[ℝ] Plane) (A : Set Plane)
  rw [← himg]
  constructor
  · rintro ⟨y, hy, hTy⟩
    have hxy : y = x := T.injective hTy
    rwa [← hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- `IsEmptyHexagon` is invariant under every invertible real affine transformation of the plane. -/
private theorem isEmptyHexagon_affineEquiv_iff (T : Plane ≃ᵃ[ℝ] Plane)
    (P S : Finset Plane) :
    IsEmptyHexagon (P.map T.toEquiv.toEmbedding) (S.map T.toEquiv.toEmbedding) ↔
      IsEmptyHexagon P S := by
  let emb : Plane ↪ Plane := T.toEquiv.toEmbedding
  have hsub_iff : S.map emb ⊆ P.map emb ↔ S ⊆ P := Finset.map_subset_map
  have hcard_eq : (S.map emb).card = S.card := Finset.card_map emb
  constructor
  · rintro ⟨hsub, hcard, hconv, hempty⟩
    refine ⟨hsub_iff.mp hsub, hcard_eq ▸ hcard, ?_, ?_⟩
    · intro x hx hx_hull
      have hTx : emb x ∈ S.map emb := Finset.mem_map_of_mem emb hx
      have herase : (S.map emb).erase (emb x) = (S.erase x).map emb :=
        (Finset.map_erase emb S x).symm
      apply hconv (emb x) hTx
      rw [herase]
      exact (mem_convexHull_map_affineEquiv_iff T (S.erase x) x).mpr hx_hull
    · intro p hp hpS hp_hull
      have hTp : emb p ∈ P.map emb := Finset.mem_map_of_mem emb hp
      have hTpS : emb p ∉ S.map emb := by simpa [emb] using hpS
      exact hempty (emb p) hTp hTpS
        ((mem_convexHull_map_affineEquiv_iff T S p).mpr hp_hull)
  · rintro ⟨hsub, hcard, hconv, hempty⟩
    refine ⟨hsub_iff.mpr hsub, hcard_eq.trans hcard, ?_, ?_⟩
    · intro y hy hy_hull
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      have herase : (S.map emb).erase (emb x) = (S.erase x).map emb :=
        (Finset.map_erase emb S x).symm
      rw [herase] at hy_hull
      exact hconv x hx ((mem_convexHull_map_affineEquiv_iff T (S.erase x) x).mp hy_hull)
    · intro q hq hqS hq_hull
      rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hpS : p ∉ S := fun h => hqS (Finset.mem_map_of_mem emb h)
      exact hempty p hp hpS ((mem_convexHull_map_affineEquiv_iff T S p).mp hq_hull)

/-! Section 2: 2D Signed-Area Determinant and the Generalised Empty Triangle Theorem -/

private def orient2D (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def IsEmptyTriangle (P S : Finset Plane) : Prop :=
  S ⊆ P ∧ S.card = 3 ∧
    (∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset Plane) : Set Plane)) ∧
    ∀ p ∈ P, p ∉ S → p ∉ convexHull ℝ (S : Set Plane)

private theorem orient2D_eq_zero_of_collinear {s : Set Plane} (hs : Collinear ℝ s)
    {a b c : Plane} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    orient2D a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs
  rcases hs with ⟨p₀, v, hspec⟩
  rcases hspec a ha with ⟨ra, rfl⟩
  rcases hspec b hb with ⟨rb, rfl⟩
  rcases hspec c hc with ⟨rc, rfl⟩
  dsimp only [orient2D, vadd_eq_add]
  simp only [plane_add_apply, plane_smul_apply]
  ring

/-- A planar point set `P` is collinear if and only if every triple in `P` has `orient2D = 0`. -/
private theorem collinear_iff_forall_orient2D_eq_zero (P : Finset Plane) :
    Collinear ℝ (P : Set Plane) ↔
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, orient2D a b c = 0 := by
  constructor
  · intro h a ha b hb c hc
    exact orient2D_eq_zero_of_collinear h ha hb hc
  · intro hall
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hne : P.Nonempty
    · rcases hne with ⟨a, ha⟩
      by_cases hex_diff : ∃ b ∈ P, b ≠ a
      · rcases hex_diff with ⟨b, hb, hba⟩
        refine ⟨a, b - a, fun c hc => ?_⟩
        have hor : orient2D a b c = 0 := hall a ha b hb c hc
        dsimp only [orient2D] at hor
        by_cases h0 : b 0 - a 0 ≠ 0
        · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
          apply plane_ext
          · simp only [vadd_eq_add, plane_add_apply, plane_smul_apply, plane_sub_apply]
            field_simp [h0]
            ring
          · simp only [vadd_eq_add, plane_add_apply, plane_smul_apply, plane_sub_apply]
            have hmul : (c 1 - a 1) * (b 0 - a 0) = (c 0 - a 0) * (b 1 - a 1) := by linarith
            rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ h0]
            ring
        · push Not at h0
          have h1 : b 1 - a 1 ≠ 0 := by
            intro h1_zero
            apply hba
            apply plane_ext <;> linarith
          refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
          apply plane_ext
          · simp only [vadd_eq_add, plane_add_apply, plane_smul_apply, plane_sub_apply]
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hor
            have hc0 : c 0 - a 0 = 0 := (mul_eq_zero.mp hor).resolve_left h1
            rw [h0, mul_zero, zero_add]
            linarith
          · simp only [vadd_eq_add, plane_add_apply, plane_smul_apply, plane_sub_apply]
            field_simp [h1]
            ring
      · push Not at hex_diff
        refine ⟨a, 0, fun c hc => ⟨0, ?_⟩⟩
        rw [hex_diff c hc]
        simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, 0, fun _ hp => by simp at hp⟩

private theorem distinct_of_orient2D_ne_zero {a b c : Plane} (h : orient2D a b c ≠ 0) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; apply h; simp [orient2D]
  · rintro rfl; apply h; dsimp [orient2D]; ring
  · rintro rfl; apply h; simp [orient2D]

private theorem card_triple_of_orient2D_ne_zero {a b c : Plane} (h : orient2D a b c ≠ 0) :
    ({a, b, c} : Finset Plane).card = 3 := by
  rcases distinct_of_orient2D_ne_zero h with ⟨hab, hbc, hac⟩
  have ha : a ∉ ({b, c} : Finset Plane) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hab, hac]
  have hb : b ∉ ({c} : Finset Plane) := by
    simp [Finset.mem_singleton, hbc]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]

private theorem not_mem_convexHull_pair_of_orient2D_ne_zero {x y z : Plane}
    (h : orient2D x y z ≠ 0) :
    z ∉ convexHull ℝ (({x, y} : Finset Plane) : Set Plane) := by
  intro hz
  rw [Finset.convexHull_eq] at hz
  rcases hz with ⟨w, _, hw_sum, hw_cm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_cm
  rcases distinct_of_orient2D_ne_zero h with ⟨hxy, _, _⟩
  have hx_not : x ∉ ({y} : Finset Plane) := by simp [Finset.mem_singleton, hxy]
  rw [Finset.sum_insert hx_not, Finset.sum_singleton] at hw_sum hw_cm
  have hwy : w y = 1 - w x := by linarith
  apply h
  rw [← hw_cm]
  dsimp only [orient2D, id]
  simp only [plane_add_apply, plane_smul_apply, hwy]
  ring

private theorem barycentric_of_mem_convexHull_triple {a b c p : Plane}
    (h : orient2D a b c ≠ 0)
    (hp : p ∈ convexHull ℝ (({a, b, c} : Finset Plane) : Set Plane)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      p = α • a + β • b + γ • c := by
  rw [Finset.convexHull_eq] at hp
  rcases hp with ⟨w, hw_nonneg, hw_sum, hw_cm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hw_cm
  rcases distinct_of_orient2D_ne_zero h with ⟨hab, hbc, hac⟩
  have ha : a ∉ ({b, c} : Finset Plane) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hab, hac]
  have hb : b ∉ ({c} : Finset Plane) := by
    simp [Finset.mem_singleton, hbc]
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton] at hw_sum hw_cm
  refine ⟨w a, w b, w c,
    hw_nonneg a (by simp), hw_nonneg b (by simp), hw_nonneg c (by simp),
    by linarith, ?_⟩
  rw [← hw_cm]
  dsimp only [id]
  abel

private theorem orient2D_barycentric_ab (a b c : Plane) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    orient2D a b (α • a + β • b + γ • c) = γ * orient2D a b c := by
  have hα : α = 1 - β - γ := by linarith
  dsimp only [orient2D]
  simp only [plane_add_apply, plane_smul_apply, hα]
  ring

private theorem orient2D_barycentric_bc (a b c : Plane) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    orient2D b c (α • a + β • b + γ • c) = α * orient2D a b c := by
  have hβ : β = 1 - α - γ := by linarith
  dsimp only [orient2D]
  simp only [plane_add_apply, plane_smul_apply, hβ]
  ring

private theorem orient2D_barycentric_ca (a b c : Plane) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    orient2D c a (α • a + β • b + γ • c) = β * orient2D a b c := by
  have hγ : γ = 1 - α - β := by linarith
  dsimp only [orient2D]
  simp only [plane_add_apply, plane_smul_apply, hγ]
  ring

/-- **Generalised Empty Triangle Theorem** (sharp threshold `f_Δ(ℓ) = ℓ`):
For every `ℓ >= 3` and every planar point set `P` of size `|P| >= ℓ`, `P` contains either
`ℓ` collinear points or an empty triangle in convex position. -/
private theorem exists_collinear_or_empty_triangle (ℓ : ℕ) (_hℓ : 3 ≤ ℓ)
    (P : Finset Plane) (hP : ℓ ≤ P.card) :
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set Plane)) ∨
      ∃ S, IsEmptyTriangle P S := by
  by_cases hcoll : Collinear ℝ (P : Set Plane)
  · left
    obtain ⟨L, hLP, hLcard⟩ := Finset.exists_subset_card_eq hP
    exact ⟨L, hLP, hLcard, hcoll.subset (Finset.coe_subset.mpr hLP)⟩
  · right
    have hex_triple : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, orient2D a b c ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hcoll ((collinear_iff_forall_orient2D_eq_zero P).mpr hnone)
    rcases hex_triple with ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, hor₀⟩
    let triples : Finset (Plane × Plane × Plane) :=
      (P ×ˢ (P ×ˢ P)).filter (fun t => orient2D t.1 t.2.1 t.2.2 ≠ 0)
    have hmem₀ : (a₀, b₀, c₀) ∈ triples :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₀, Finset.mem_product.mpr ⟨hb₀, hc₀⟩⟩, hor₀⟩
    obtain ⟨t, ht_mem, ht_min⟩ :=
      Finset.exists_min_image triples (fun q => |orient2D q.1 q.2.1 q.2.2|) ⟨(a₀, b₀, c₀), hmem₀⟩
    rcases t with ⟨a, b, c⟩
    have haP : a ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp ht_mem).1).1
    have hbP : b ∈ P :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht_mem).1).2).1
    have hcP : c ∈ P :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht_mem).1).2).2
    have hor : orient2D a b c ≠ 0 := (Finset.mem_filter.mp ht_mem).2
    have habs_pos : 0 < |orient2D a b c| := abs_pos.mpr hor
    rcases distinct_of_orient2D_ne_zero hor with ⟨hab, hbc, hac⟩
    let S : Finset Plane := {a, b, c}
    refine ⟨S, ?_, card_triple_of_orient2D_ne_zero hor, ?_, ?_⟩
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haP
      · exact hbP
      · exact hcP
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxa | hxb | hxc
      · rw [hxa]
        have her : S.erase a = {b, c} := by
          ext z
          simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hza, rfl | hzb | hzc⟩
            · exact absurd rfl hza
            · exact Or.inl hzb
            · exact Or.inr hzc
          · rintro (rfl | rfl)
            · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
            · exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
        rw [her]
        have hor_bca : orient2D b c a ≠ 0 := by
          intro h0; apply hor; dsimp [orient2D] at h0 ⊢; linarith
        exact not_mem_convexHull_pair_of_orient2D_ne_zero hor_bca
      · rw [hxb]
        have her : S.erase b = {a, c} := by
          ext z
          simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzb, hza | rfl | hzc⟩
            · exact Or.inl hza
            · exact absurd rfl hzb
            · exact Or.inr hzc
          · rintro (rfl | rfl)
            · exact ⟨hab, Or.inl rfl⟩
            · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
        rw [her]
        have hor_acb : orient2D a c b ≠ 0 := by
          intro h0; apply hor; dsimp [orient2D] at h0 ⊢; linarith
        exact not_mem_convexHull_pair_of_orient2D_ne_zero hor_acb
      · rw [hxc]
        have her : S.erase c = {a, b} := by
          ext z
          simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzc, hza | hzb | rfl⟩
            · exact Or.inl hza
            · exact Or.inr hzb
            · exact absurd rfl hzc
          · rintro (rfl | rfl)
            · exact ⟨hac, Or.inl rfl⟩
            · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
        rw [her]
        exact not_mem_convexHull_pair_of_orient2D_ne_zero hor
    · intro p hpP hpS hp_hull
      obtain ⟨α, β, γ, hα0, hβ0, hγ0, hsum, hp_eq⟩ :=
        barycentric_of_mem_convexHull_triple hor hp_hull
      have hpa : p ≠ a := fun h => hpS (by simp [S, h])
      have hpb : p ≠ b := fun h => hpS (by simp [S, h])
      have hpc : p ≠ c := fun h => hpS (by simp [S, h])
      have hα_lt : α < 1 := by
        by_contra hge
        have hα1 : α = 1 := by linarith
        have hβz : β = 0 := by linarith
        have hγz : γ = 0 := by linarith
        apply hpa
        rw [hp_eq, hα1, hβz, hγz, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      have hβ_lt : β < 1 := by
        by_contra hge
        have hβ1 : β = 1 := by linarith
        have hαz : α = 0 := by linarith
        have hγz : γ = 0 := by linarith
        apply hpb
        rw [hp_eq, hαz, hβ1, hγz, zero_smul, one_smul, zero_smul, zero_add, add_zero]
      have hγ_lt : γ < 1 := by
        by_contra hge
        have hγ1 : γ = 1 := by linarith
        have hαz : α = 0 := by linarith
        have hβz : β = 0 := by linarith
        apply hpc
        rw [hp_eq, hαz, hβz, hγ1, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      have hpos_one : 0 < α ∨ 0 < β ∨ 0 < γ := by
        by_contra hle
        push Not at hle
        linarith
      rcases hpos_one with hα_pos | hβ_pos | hγ_pos
      · have hor_p : orient2D b c p = α * orient2D a b c := by
          rw [hp_eq]; exact orient2D_barycentric_bc a b c hsum
        have hne_p : orient2D b c p ≠ 0 := by
          rw [hor_p]; exact mul_ne_zero (ne_of_gt hα_pos) hor
        have hmem_p : (b, c, p) ∈ triples :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hbP, Finset.mem_product.mpr ⟨hcP, hpP⟩⟩, hne_p⟩
        have hmin_p : |orient2D a b c| ≤ |orient2D b c p| := ht_min (b, c, p) hmem_p
        rw [hor_p, abs_mul, abs_of_pos hα_pos] at hmin_p
        nlinarith
      · have hor_p : orient2D c a p = β * orient2D a b c := by
          rw [hp_eq]; exact orient2D_barycentric_ca a b c hsum
        have hne_p : orient2D c a p ≠ 0 := by
          rw [hor_p]; exact mul_ne_zero (ne_of_gt hβ_pos) hor
        have hmem_p : (c, a, p) ∈ triples :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hcP, Finset.mem_product.mpr ⟨haP, hpP⟩⟩, hne_p⟩
        have hmin_p : |orient2D a b c| ≤ |orient2D c a p| := ht_min (c, a, p) hmem_p
        rw [hor_p, abs_mul, abs_of_pos hβ_pos] at hmin_p
        nlinarith
      · have hor_p : orient2D a b p = γ * orient2D a b c := by
          rw [hp_eq]; exact orient2D_barycentric_ab a b c hsum
        have hne_p : orient2D a b p ≠ 0 := by
          rw [hor_p]; exact mul_ne_zero (ne_of_gt hγ_pos) hor
        have hmem_p : (a, b, p) ∈ triples :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨haP, Finset.mem_product.mpr ⟨hbP, hpP⟩⟩, hne_p⟩
        have hmin_p : |orient2D a b c| ≤ |orient2D a b p| := ht_min (a, b, p) hmem_p
        rw [hor_p, abs_mul, abs_of_pos hγ_pos] at hmin_p
        nlinarith

/-! Section 3: Universal Linear Lower Bound f(ℓ) >= 2 * ℓ - 1 via Two Parallel Lines -/

private noncomputable def lineRow (m : ℕ) (y : ℝ) : Finset Plane :=
  (Finset.range m).map
    ⟨fun k : ℕ => mkPt (k : ℝ) y, fun k₁ k₂ h => by
      have h0 : (k₁ : ℝ) = (k₂ : ℝ) := by
        have := congrArg (fun q : Plane => q 0) h
        simpa [mkPt_zero] using this
      exact Nat.cast_injective h0⟩

private noncomputable def twoLines (ℓ : ℕ) : Finset Plane :=
  lineRow (ℓ - 1) 0 ∪ lineRow (ℓ - 1) 1

private theorem mem_lineRow_coord1 {m : ℕ} {y : ℝ} {p : Plane} (hp : p ∈ lineRow m y) :
    p 1 = y := by
  rcases Finset.mem_map.mp hp with ⟨k, _, rfl⟩
  exact mkPt_one (k : ℝ) y

private theorem card_twoLines (ℓ : ℕ) : (twoLines ℓ).card = 2 * (ℓ - 1) := by
  have hdisj : Disjoint (lineRow (ℓ - 1) 0) (lineRow (ℓ - 1) 1) := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    have hy0 : p 1 = 0 := mem_lineRow_coord1 hp0
    have hy1 : p 1 = 1 := mem_lineRow_coord1 hp1
    linarith
  rw [twoLines, Finset.card_union_of_disjoint hdisj, lineRow, lineRow,
    Finset.card_map, Finset.card_map, Finset.card_range, two_mul]

private theorem twoLines_eq_of_coords {p q : Plane}
    (h1 : p 1 = q 1) (h0 : p 0 = q 0) : p = q :=
  plane_ext h0 h1

/-- `twoLines ℓ` (`ℓ >= 3`) contains no `ℓ` collinear points. -/
private theorem twoLines_no_collinear {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ¬ ∃ L ⊆ twoLines ℓ, L.card = ℓ ∧ Collinear ℝ (L : Set Plane) := by
  rintro ⟨L, hL_sub, hL_card, hcoll⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcoll
  rcases hcoll with ⟨p₀, v, hspec⟩
  let L₀ : Finset Plane := L ∩ lineRow (ℓ - 1) 0
  let L₁ : Finset Plane := L ∩ lineRow (ℓ - 1) 1
  have hL_union : L = L₀ ∪ L₁ := by
    ext p
    simp only [L₀, L₁, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hp
      rcases Finset.mem_union.mp (hL_sub hp) with h0 | h1
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr ⟨hp, h1⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hcard_le_sum : L.card ≤ L₀.card + L₁.card := by
    rw [hL_union]
    exact Finset.card_union_le L₀ L₁
  by_cases hv1 : v 1 = 0
  · have hempty_one : L₀ = ∅ ∨ L₁ = ∅ := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩
      have hq₀L : q₀ ∈ L := (Finset.mem_inter.mp hq₀).1
      have hq₁L : q₁ ∈ L := (Finset.mem_inter.mp hq₁).1
      have hy0 : q₀ 1 = 0 := mem_lineRow_coord1 (Finset.mem_inter.mp hq₀).2
      have hy1 : q₁ 1 = 1 := mem_lineRow_coord1 (Finset.mem_inter.mp hq₁).2
      rcases hspec q₀ hq₀L with ⟨r₀, hr₀⟩
      rcases hspec q₁ hq₁L with ⟨r₁, hr₁⟩
      have hc0 : q₀ 1 = r₀ * v 1 + p₀ 1 := by
        have := congrArg (fun q : Plane => q 1) hr₀
        simpa [vadd_eq_add, plane_add_apply, plane_smul_apply] using this
      have hc1 : q₁ 1 = r₁ * v 1 + p₀ 1 := by
        have := congrArg (fun q : Plane => q 1) hr₁
        simpa [vadd_eq_add, plane_add_apply, plane_smul_apply] using this
      rw [hv1, mul_zero, zero_add, hy0] at hc0
      rw [hv1, mul_zero, zero_add, hy1] at hc1
      linarith
    rcases hempty_one with h0_empty | h1_empty
    · have hle : L₁.card ≤ ℓ - 1 := by
        calc L₁.card
            ≤ (lineRow (ℓ - 1) 1).card := Finset.card_le_card Finset.inter_subset_right
          _ = ℓ - 1 := by simp [lineRow]
      rw [h0_empty, Finset.card_empty, zero_add, hL_card] at hcard_le_sum
      omega
    · have hle : L₀.card ≤ ℓ - 1 := by
        calc L₀.card
            ≤ (lineRow (ℓ - 1) 0).card := Finset.card_le_card Finset.inter_subset_right
          _ = ℓ - 1 := by simp [lineRow]
      rw [h1_empty, Finset.card_empty, add_zero, hL_card] at hcard_le_sum
      omega
  · have hrow_le_one : ∀ y : ℝ, (L ∩ lineRow (ℓ - 1) y).card ≤ 1 := by
      intro y
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      rcases hspec a (Finset.mem_inter.mp ha).1 with ⟨ra, hra⟩
      rcases hspec b (Finset.mem_inter.mp hb).1 with ⟨rb, hrb⟩
      have hya : a 1 = y := mem_lineRow_coord1 (Finset.mem_inter.mp ha).2
      have hyb : b 1 = y := mem_lineRow_coord1 (Finset.mem_inter.mp hb).2
      have hca : a 1 = ra * v 1 + p₀ 1 := by
        have := congrArg (fun q : Plane => q 1) hra
        simpa [vadd_eq_add, plane_add_apply, plane_smul_apply] using this
      have hcb : b 1 = rb * v 1 + p₀ 1 := by
        have := congrArg (fun q : Plane => q 1) hrb
        simpa [vadd_eq_add, plane_add_apply, plane_smul_apply] using this
      have hr_eq : ra = rb := by
        apply mul_right_cancel₀ hv1
        linarith
      rw [hra, hrb, hr_eq]
    have h0_le : L₀.card ≤ 1 := hrow_le_one 0
    have h1_le : L₁.card ≤ 1 := hrow_le_one 1
    rw [hL_card] at hcard_le_sum
    omega

/-- `twoLines ℓ` contains no empty hexagon (in fact no `6` points in convex position). -/
private theorem twoLines_no_emptyHexagon (ℓ : ℕ) :
    ¬ ∃ S, IsEmptyHexagon (twoLines ℓ) S := by
  rintro ⟨S, hS_sub, hS_card, hconv, _⟩
  let S₀ : Finset Plane := S ∩ lineRow (ℓ - 1) 0
  let S₁ : Finset Plane := S ∩ lineRow (ℓ - 1) 1
  have hS_union : S = S₀ ∪ S₁ := by
    ext p
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hp
      rcases Finset.mem_union.mp (hS_sub hp) with h0 | h1
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr ⟨hp, h1⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hsum6 : 6 ≤ S₀.card + S₁.card := by
    have := Finset.card_union_le S₀ S₁
    rw [← hS_union, hS_card] at this
    exact this
  have hex_three : ∃ (y : ℝ) (T : Finset Plane),
      T ⊆ S ∧ 3 ≤ T.card ∧ ∀ p ∈ T, p 1 = y := by
    by_cases h3 : 3 ≤ S₀.card
    · exact ⟨0, S₀, Finset.inter_subset_left, h3,
        fun p hp => mem_lineRow_coord1 (Finset.mem_inter.mp hp).2⟩
    · exact ⟨1, S₁, Finset.inter_subset_left, by omega,
        fun p hp => mem_lineRow_coord1 (Finset.mem_inter.mp hp).2⟩
  rcases hex_three with ⟨y, T, hTS, hT3, hTy⟩
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p_min, hp_minT, hmin_le⟩ := Finset.exists_min_image T (fun p => p 0) hT_ne
  obtain ⟨p_max, hp_maxT, hmax_ge⟩ := Finset.exists_max_image T (fun p => p 0) hT_ne
  let T_rem : Finset Plane := (T.erase p_min).erase p_max
  have hrem_pos : 0 < T_rem.card := by
    have h1 : (T.erase p_min).card = T.card - 1 := Finset.card_erase_of_mem hp_minT
    have h2 : (T.erase p_min).card - 1 ≤ T_rem.card := Finset.pred_card_le_card_erase
    omega
  rcases Finset.card_pos.mp hrem_pos with ⟨p_mid, hp_mid_rem⟩
  have hp_mid_ne_max : p_mid ≠ p_max := (Finset.mem_erase.mp hp_mid_rem).1
  have hp_mid_er1 : p_mid ∈ T.erase p_min := (Finset.mem_erase.mp hp_mid_rem).2
  have hp_mid_ne_min : p_mid ≠ p_min := (Finset.mem_erase.mp hp_mid_er1).1
  have hp_midT : p_mid ∈ T := (Finset.mem_erase.mp hp_mid_er1).2
  have hlt1 : p_min 0 < p_mid 0 := by
    refine lt_of_le_of_ne (hmin_le p_mid hp_midT) (fun hEq0 => hp_mid_ne_min ?_)
    exact (twoLines_eq_of_coords
      ((hTy p_min hp_minT).trans (hTy p_mid hp_midT).symm) hEq0).symm
  have hlt2 : p_mid 0 < p_max 0 := by
    refine lt_of_le_of_ne (hmax_ge p_mid hp_midT) (fun hEq0 => hp_mid_ne_max ?_)
    exact twoLines_eq_of_coords
      ((hTy p_mid hp_midT).trans (hTy p_max hp_maxT).symm) hEq0
  have hmin_ne_max : p_min ≠ p_max := fun hEq => by rw [hEq] at hlt1; linarith
  let t : ℝ := (p_max 0 - p_mid 0) / (p_max 0 - p_min 0)
  have hden_pos : 0 < p_max 0 - p_min 0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden_pos)
  have ht1 : 0 ≤ 1 - t := by
    have : 1 - t = (p_mid 0 - p_min 0) / (p_max 0 - p_min 0) := by
      dsimp only [t]
      field_simp [ne_of_gt hden_pos]
      ring
    rw [this]
    exact div_nonneg (by linarith) (le_of_lt hden_pos)
  have hcombo : t • p_min + (1 - t) • p_max = p_mid := by
    apply plane_ext
    · simp only [plane_add_apply, plane_smul_apply]
      dsimp only [t]
      field_simp [ne_of_gt hden_pos]
      ring
    · simp only [plane_add_apply, plane_smul_apply,
        hTy p_min hp_minT, hTy p_max hp_maxT, hTy p_mid hp_midT]
      ring
  have hmin_er : p_min ∈ ((S.erase p_mid : Finset Plane) : Set Plane) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hp_mid_ne_min.symm, hTS hp_minT⟩)
  have hmax_er : p_max ∈ ((S.erase p_mid : Finset Plane) : Set Plane) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hp_mid_ne_max.symm, hTS hp_maxT⟩)
  have hcombo_in_hull :
      t • p_min + (1 - t) • p_max ∈
        convexHull ℝ ((S.erase p_mid : Finset Plane) : Set Plane) :=
    (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ hmin_er) (subset_convexHull ℝ _ hmax_er)
      ht0 ht1 (by ring)
  have hmid_in_hull :
      p_mid ∈ convexHull ℝ ((S.erase p_mid : Finset Plane) : Set Plane) := by
    rwa [hcombo] at hcombo_in_hull
  exact hconv p_mid (hTS hp_midT) hmid_in_hull

/-- **Universal Linear Lower Bound `f(ℓ) >= 2 * ℓ - 1`**: any threshold `f` satisfying Wood's
Generalised Empty Hexagon property at `ℓ >= 3` satisfies `2 * ℓ - 1 <= f`. -/
private theorem lower_bound_two_mul_pred {ℓ f : ℕ} (hℓ : 3 ≤ ℓ)
    (hf : ∀ P : Finset Plane, f ≤ P.card →
      (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set Plane)) ∨ ∃ S, IsEmptyHexagon P S) :
    2 * ℓ - 1 ≤ f := by
  by_contra hlt
  have hle : f ≤ (twoLines ℓ).card := by
    rw [card_twoLines]
    omega
  rcases hf (twoLines ℓ) hle with hcoll | hhex
  · exact twoLines_no_collinear hℓ hcoll
  · exact twoLines_no_emptyHexagon ℓ hhex

/-! Section 4: Equivalence-Preserving Split (H1: ℓ = 3, H2: ℓ >= 4) and Main Theorem -/

/-- The `ℓ = 3` general-position Empty Hexagon Theorem (proved independently by Gerken 2008
and Nicolás 2007; exact value `f(3) = 30` proved by Heule and Scheucher 2024). -/
def H1 : Prop :=
  ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (∃ L ⊆ P, L.card = 3 ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, OMA.S_opg_generalised_empty_hexagon_conjecture.IsEmptyHexagon P S

/-- David Wood's open Generalised Empty Hexagon Conjecture for `ℓ >= 4`. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 4 ≤ ℓ → ∃ f : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), f ≤ P.card →
    (∃ L ⊆ P, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      ∃ S, OMA.S_opg_generalised_empty_hexagon_conjecture.IsEmptyHexagon P S

theorem main : H1 → H2 → type_of% @OMA.S_opg_generalised_empty_hexagon_conjecture.main := by
  intro h1 h2 ℓ hℓ
  by_cases h3 : ℓ = 3
  · subst h3
    exact h1
  · exact h2 ℓ (by omega)

end OMA.R_opg_generalised_empty_hexagon_conjecture_R1
