import OMAReductions.R_mo_466455_R1_H2_R2

-- Step mo-466455.R1.H2.R2.H2: hypothesis H2 of reduction mo-466455.R1.H2.R2
-- Recover common labelled facets of two 3D convex polyhedra with the same edge graph
-- in the parallelogram-faced case via elementary 3D convex geometry.

namespace OMA.Sol466455R1H2R2H2

open OMA.S_mo_466455
open scoped BigOperators

/-! ### Section 1: Basic Convex Hull, Supporting Planes, and Linear Algebra Helpers -/

lemma edge_symm {n : ℕ} {z : Fin n → Space} {i j : Fin n} (h : Edge z i j) : Edge z j i := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨u, b, hu, hface⟩
  refine ⟨u, b, hu, fun k => ?_⟩
  simpa [Finset.pair_comm] using hface k

lemma range_fin2 (u v : Space) : ({u, v} : Set Space) = Set.range ![u, v] := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

lemma inner_le_of_mem_convexHull {n : ℕ} {z : Fin n → Space} {u : Space} {b : ℝ}
    (h : ∀ i, inner ℝ u (z i) ≤ b) {x : Space} (hx : x ∈ convexHull ℝ (Set.range z)) :
    inner ℝ u x ≤ b := by
  have hconv : Convex ℝ {y : Space | inner ℝ u y ≤ b} := by
    intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ hsum
    change inner ℝ u y₁ ≤ b at hy₁
    change inner ℝ u y₂ ≤ b at hy₂
    change inner ℝ u (a₁ • y₁ + a₂ • y₂) ≤ b
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hy₁ ha₁
    have h2 := mul_le_mul_of_nonneg_left hy₂ ha₂
    have h3 : a₁ * b + a₂ * b = b := by rw [← add_mul, hsum, one_mul]
    linarith
  have hsub : Set.range z ⊆ {y : Space | inner ℝ u y ≤ b} := by
    rintro _ ⟨i, rfl⟩
    exact h i
  exact convexHull_min hsub hconv hx

lemma inner_lt_of_mem_convexHull_set {s : Set Space} {u : Space} {b : ℝ}
    (h : ∀ y ∈ s, inner ℝ u y < b) {x : Space} (hx : x ∈ convexHull ℝ s) :
    inner ℝ u x < b := by
  have hconv : Convex ℝ {y : Space | inner ℝ u y < b} := by
    intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ hsum
    change inner ℝ u y₁ < b at hy₁
    change inner ℝ u y₂ < b at hy₂
    change inner ℝ u (a₁ • y₁ + a₂ • y₂) < b
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases eq_or_lt_of_le ha₁ with rfl | h1
    · have ha₂1 : a₂ = 1 := by linarith
      rw [ha₂1]
      linarith
    · have hm1 := mul_lt_mul_of_pos_left hy₁ h1
      have hm2 := mul_le_mul_of_nonneg_left hy₂.le ha₂
      have hm3 : a₁ * b + a₂ * b = b := by rw [← add_mul, hsum, one_mul]
      linarith
  exact convexHull_min h hconv hx

lemma mem_convexHull_triple {a b c : Space} {t₁ t₂ t₃ : ℝ}
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) (hsum : t₁ + t₂ + t₃ = 1) :
    t₁ • a + t₂ • b + t₃ • c ∈ convexHull ℝ ({a, b, c} : Set Space) := by
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set Space) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set Space) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set Space) := subset_convexHull ℝ _ (by simp)
  by_cases h23 : t₂ + t₃ = 0
  · have ht₂ : t₂ = 0 := by linarith
    have ht₃ : t₃ = 0 := by linarith
    have ht₁ : t₁ = 1 := by linarith
    simpa [ht₁, ht₂, ht₃] using ha
  · have hpos : 0 < t₂ + t₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
    have hq : (t₂ / (t₂ + t₃)) • b + (t₃ / (t₂ + t₃)) • c ∈
        convexHull ℝ ({a, b, c} : Set Space) :=
      convex_convexHull ℝ _ hb hc (div_nonneg h₂ hpos.le) (div_nonneg h₃ hpos.le)
        (by field_simp)
    have hp := convex_convexHull ℝ _ ha hq h₁ hpos.le (by linarith)
    have heq : t₁ • a + (t₂ + t₃) • ((t₂ / (t₂ + t₃)) • b + (t₃ / (t₂ + t₃)) • c) =
        t₁ • a + t₂ • b + t₃ • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne',
        add_assoc]
    rwa [heq] at hp

lemma not_const_on_vertices {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {u : Space} (hu : u ≠ 0) (b : ℝ) : ∃ i : Fin n, inner ℝ u (z i) ≠ b := by
  by_contra hall
  push Not at hall
  have htop : affineSpan ℝ (Set.range z) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hz.2.1
  have hvtop : vectorSpan ℝ (Set.range z) = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  have hle : vectorSpan ℝ (Set.range z) ≤ (Submodule.span ℝ ({u} : Set Space))ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨p, hp, q, hq, rfl⟩
    rcases hp with ⟨i, rfl⟩
    rcases hq with ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only
    rw [vsub_eq_sub, inner_sub_right, hall i, hall j, sub_self]
  have hu_mem : u ∈ (Submodule.span ℝ ({u} : Set Space))ᗮ := by
    apply hle
    rw [hvtop]
    trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu_mem
  exact hu (inner_self_eq_zero.mp hu_mem)

lemma not_mem_convexHull_image {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    z i ∉ convexHull ℝ (z '' (S : Set (Fin n))) := by
  intro hmem
  have hsub : convexHull ℝ (z '' (S : Set (Fin n))) ⊆ convexHull ℝ (Set.range z) :=
    convexHull_mono (Set.image_subset_range _ _)
  have hext_all : z i ∈ (convexHull ℝ (Set.range z)).extremePoints ℝ := by
    rw [hz.2.2]
    exact ⟨i, rfl⟩
  have hext_sub : z i ∈ (convexHull ℝ (z '' (S : Set (Fin n)))).extremePoints ℝ := by
    refine ⟨hmem, fun x hx y hy hseg => hext_all.2 (hsub hx) (hsub hy) hseg⟩
  have hin : z i ∈ z '' (S : Set (Fin n)) := extremePoints_convexHull_subset hext_sub
  rcases hin with ⟨j, hj, hji⟩
  exact hi (hz.1 hji ▸ hj)

lemma not_openSegment_vertices {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {i j k : Fin n} (hki : k ≠ i) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (heq : z k = (1 - t) • z i + t • z j) : False := by
  have hext : z k ∈ (convexHull ℝ (Set.range z)).extremePoints ℝ := by
    rw [hz.2.2]
    exact ⟨k, rfl⟩
  have hi : z i ∈ convexHull ℝ (Set.range z) := subset_convexHull ℝ _ ⟨i, rfl⟩
  have hj : z j ∈ convexHull ℝ (Set.range z) := subset_convexHull ℝ _ ⟨j, rfl⟩
  have hseg : z k ∈ openSegment ℝ (z i) (z j) := ⟨1 - t, t, by linarith, ht0, by linarith, heq.symm⟩
  exact hki (hz.1 (hext.2 hi hj hseg).symm)

lemma exists_strict_exposing {n : ℕ} {z : Fin n → Space} (hz : HasVertices z) (i : Fin n) :
    ∃ u : Space, ∀ j : Fin n, j ≠ i → inner ℝ u (z j - z i) < 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.erase i
  let K : Set Space := convexHull ℝ (z '' (S : Set (Fin n)))
  have hconv : Convex ℝ K := convex_convexHull ℝ _
  have hcomp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (S.finite_toSet.image z)
  have hclosed : IsClosed K := hcomp.isClosed
  have hnotmem : z i ∉ K := not_mem_convexHull_image hz (Finset.notMem_erase i Finset.univ)
  obtain ⟨f, t, hft, hgt⟩ := geometric_hahn_banach_point_closed hconv hclosed hnotmem
  let u : Space := (InnerProductSpace.toDual ℝ Space).symm (-f)
  refine ⟨u, fun j hj => ?_⟩
  have hjS : z j ∈ K :=
    subset_convexHull ℝ _ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
  have h1 : inner ℝ u (z j - z i) = -(f (z j) - f (z i)) := by
    simp only [u, InnerProductSpace.toDual_symm_apply, map_sub, neg_apply]
    ring
  rw [h1]
  linarith [hgt (z j) hjS]

lemma finrank_space : Module.finrank ℝ Space = 3 := by
  simp [Space]

lemma exists_orthogonal_to_pair (u v : Space) :
    ∃ w : Space, w ≠ 0 ∧ inner ℝ w u = 0 ∧ inner ℝ w v = 0 := by
  let W : Submodule ℝ Space := Submodule.span ℝ ({u, v} : Set Space)
  have hW : Module.finrank ℝ W ≤ 2 := by
    have h1 : Module.finrank ℝ W ≤ ({u, v} : Set Space).toFinset.card :=
      finrank_span_le_card ({u, v} : Set Space)
    have h2 : ({u, v} : Set Space).toFinset.card ≤ 2 := by
      calc ({u, v} : Set Space).toFinset.card
          ≤ ({u, v} : Finset Space).card := by
            apply Finset.card_le_card
            intro x hx
            simp at hx ⊢
            exact hx
        _ ≤ 2 := Finset.card_le_two
    exact h1.trans h2
  have horth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_space]
  have hpos : 0 < Module.finrank ℝ Wᗮ := by omega
  have hne_bot : Wᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨w, hw_ne, ?_, ?_⟩
  · rw [real_inner_comm]
    exact hw_mem u (Submodule.subset_span (by simp))
  · rw [real_inner_comm]
    exact hw_mem v (Submodule.subset_span (by simp))

lemma finrank_orthogonal_span_singleton {u : Space} (hu : u ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({u} : Set Space))ᗮ = 2 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set Space)) = 1 :=
    finrank_span_singleton hu
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set Space))
  rw [finrank_space, h1] at h2
  omega

lemma finrank_orthogonal_span_pair {u v : Space} (hli : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set Space))ᗮ = 1 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set Space)) = 2 := by
    rw [range_fin2 u v, finrank_span_eq_card hli]
    simp
  have h2 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u, v} : Set Space))
  rw [finrank_space, h1] at h2
  omega

lemma edge_linearIndependent {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {i j k : Fin n} (he : Edge z i j) (hki : k ≠ i) (hkj : k ≠ j) :
    LinearIndependent ℝ ![z j - z i, z k - z i] := by
  rcases he with ⟨hij, u, b, _, hface⟩
  have hia : inner ℝ u (z i) = b := (hface i).2.mp (by simp)
  have hjb : inner ℝ u (z j) = b := (hface j).2.mp (by simp)
  have hkc : inner ℝ u (z k) < b :=
    lt_of_le_of_ne (hface k).1 (fun eq => by
      have hk := (hface k).2.mpr eq
      simp [hki, hkj] at hk)
  rw [linearIndependent_fin2]
  change z k - z i ≠ 0 ∧ ∀ t : ℝ, t • (z k - z i) ≠ z j - z i
  refine ⟨?_, fun t ht => ?_⟩
  · intro h0
    have h1 := congrArg (fun x => inner ℝ u x) h0
    rw [inner_sub_right, inner_zero_right, hia] at h1
    linarith
  · have h1 := congrArg (fun x => inner ℝ u x) ht
    rw [real_inner_smul_right, inner_sub_right, inner_sub_right, hia, hjb] at h1
    have ht0 : t = 0 := by nlinarith only [h1, hkc]
    rw [ht0, zero_smul] at ht
    exact hij (hz.1 (sub_eq_zero.mp ht.symm)).symm

lemma reflTransGen_cross {α : Type*} {R : α → α → Prop} {P : α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) (hx : P x) (hy : ¬ P y) :
    ∃ p q, R p q ∧ P p ∧ ¬ P q := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ hbc ih =>
    by_cases hb : P b
    · exact ⟨b, c, hbc, hb, hy⟩
    · exact ih hb

lemma reflTransGen_symm {α : Type*} {R : α → α → Prop} (hsym : ∀ a b, R a b → R b a)
    {x y : α} (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.trans (.single (hsym _ _ hbc)) ih

lemma reflTransGen_mono {α : Type*} {R S : α → α → Prop} (hRS : ∀ a b, R a b → S a b)
    {x y : α} (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen S x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.trans ih (.single (hRS _ _ hbc))

/-! ### Section 2: Face Extreme-Ray Edge, Simplex Descent, and Connectedness of G \ F -/

lemma exists_edge_in_face {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {F : Finset (Fin n)} (hF : Face z F) {i : Fin n} (hi : i ∈ F)
    (hM : (F.erase i).Nonempty) :
    ∃ k ∈ F.erase i, Edge z i k := by
  classical
  rcases hF with ⟨u₁, b₁, hu₁, hface₁⟩
  have hib₁ : inner ℝ u₁ (z i) = b₁ := (hface₁ i).2.mp hi
  obtain ⟨u₀, hu₀⟩ := exists_strict_exposing hz i
  have ⟨k₀, hk₀⟩ := hM
  obtain ⟨w₁, hw₁_ne, hw₁_u₁, hw₁_k₀⟩ := exists_orthogonal_to_pair u₁ (z k₀ - z i)
  let M : Finset (Fin n) := F.erase i
  let p : Fin n → ℝ := fun k => inner ℝ w₁ (z k - z i) / (-inner ℝ u₀ (z k - z i))
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := Finset.exists_max_image M p hM
  let lam : ℝ := p kstar
  let w₂ : Space := w₁ + lam • u₀
  have hden_pos : ∀ k ∈ M, 0 < -inner ℝ u₀ (z k - z i) := fun k hk =>
    neg_pos.mpr (hu₀ k (Finset.ne_of_mem_erase hk))
  have hw₂_le : ∀ k ∈ M, inner ℝ w₂ (z k - z i) ≤ 0 := by
    intro k hk
    have hd : 0 < -inner ℝ u₀ (z k - z i) := hden_pos k hk
    have hpk : p k ≤ lam := hkstar_max k hk
    have h1 : inner ℝ w₁ (z k - z i) ≤ lam * (-inner ℝ u₀ (z k - z i)) :=
      (div_le_iff₀ hd).mp hpk
    simp only [w₂, inner_add_left, real_inner_smul_left]
    linarith
  have hw₂_kstar : inner ℝ w₂ (z kstar - z i) = 0 := by
    have hd : (-inner ℝ u₀ (z kstar - z i)) ≠ 0 := (hden_pos kstar hkstar_mem).ne'
    simp only [w₂, inner_add_left, real_inner_smul_left, lam, p]
    have hmul := div_mul_cancel₀ (inner ℝ w₁ (z kstar - z i)) hd
    linarith
  have hw₂_not_mul : ∀ c : ℝ, w₂ ≠ c • u₁ := by
    intro c hc
    have hk₀_F : k₀ ∈ F := Finset.mem_of_mem_erase hk₀
    have hu₁_k₀ : inner ℝ u₁ (z k₀ - z i) = 0 := by
      rw [inner_sub_right, (hface₁ k₀).2.mp hk₀_F, hib₁, sub_self]
    have hval : inner ℝ w₂ (z k₀ - z i) = 0 := by
      rw [hc, real_inner_smul_left, hu₁_k₀, mul_zero]
    have hval' : inner ℝ w₂ (z k₀ - z i) = lam * inner ℝ u₀ (z k₀ - z i) := by
      simp only [w₂, inner_add_left, real_inner_smul_left, hw₁_k₀, zero_add]
    have hlam0 : lam = 0 := by
      have hd := hu₀ k₀ (Finset.ne_of_mem_erase hk₀)
      nlinarith only [hval, hval', hd]
    have hw₁_eq : w₁ = c • u₁ := by
      simpa [w₂, hlam0] using hc
    have hw₁_self : inner ℝ w₁ w₁ = 0 := by
      conv_rhs => rw [← mul_zero c]
      calc inner ℝ w₁ w₁ = inner ℝ w₁ (c • u₁) := by rw [← hw₁_eq]
        _ = c * inner ℝ w₁ u₁ := real_inner_smul_right _ _ _
        _ = c * 0 := by rw [hw₁_u₁]
    exact hw₁_ne (inner_self_eq_zero.mp hw₁_self)
  have hli_u₁w₂ : LinearIndependent ℝ ![u₁, w₂] := by
    rw [linearIndependent_fin2]
    change w₂ ≠ 0 ∧ ∀ t : ℝ, t • w₂ ≠ u₁
    refine ⟨?_, fun t ht => ?_⟩
    · intro h0
      exact hw₂_not_mul 0 (by simpa using h0)
    · by_cases ht0 : t = 0
      · rw [ht0, zero_smul] at ht
        exact hu₁ ht.symm
      · exact hw₂_not_mul (t⁻¹) (by
          have := congrArg (fun x : Space => t⁻¹ • x) ht
          simpa [smul_smul, inv_mul_cancel₀ ht0] using this)
  have hstrict_M : ∀ k ∈ M, k ≠ kstar → inner ℝ w₂ (z k - z i) < 0 := by
    intro k hk hne
    apply lt_of_le_of_ne (hw₂_le k hk)
    intro heq
    let L : Submodule ℝ Space := (Submodule.span ℝ ({u₁, w₂} : Set Space))ᗮ
    have hL1 : Module.finrank ℝ L = 1 := finrank_orthogonal_span_pair hli_u₁w₂
    have hmem_L : ∀ m ∈ M, inner ℝ w₂ (z m - z i) = 0 → z m - z i ∈ L := by
      intro m hm hwm
      rw [Submodule.mem_orthogonal]
      intro x hx
      rw [Submodule.mem_span_pair] at hx
      rcases hx with ⟨a, b, rfl⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hwm, mul_zero, add_zero]
      rw [inner_sub_right, (hface₁ m).2.mp (Finset.mem_of_mem_erase hm), hib₁, sub_self, mul_zero]
    have hkL : z k - z i ∈ L := hmem_L k hk heq
    have hksL : z kstar - z i ∈ L := hmem_L kstar hkstar_mem hw₂_kstar
    have hks_ne : (⟨z kstar - z i, hksL⟩ : L) ≠ 0 := by
      intro h0
      have hsub : z kstar - z i = 0 := congrArg Subtype.val h0
      exact Finset.ne_of_mem_erase hkstar_mem (hz.1 (sub_eq_zero.mp hsub))
    have hspan_top : Submodule.span ℝ ({(⟨z kstar - z i, hksL⟩ : L)} : Set L) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hks_ne, hL1]
    have hmem_span : (⟨z k - z i, hkL⟩ : L) ∈
        Submodule.span ℝ ({(⟨z kstar - z i, hksL⟩ : L)} : Set L) := by
      rw [hspan_top]
      trivial
    rw [Submodule.mem_span_singleton] at hmem_span
    rcases hmem_span with ⟨t, ht⟩
    have ht_eq : t • (z kstar - z i) = z k - z i := congrArg Subtype.val ht
    have ht_pos : 0 < t := by
      have h1 := congrArg (fun x => inner ℝ u₀ x) ht_eq
      rw [real_inner_smul_right] at h1
      have h2 := hu₀ k (Finset.ne_of_mem_erase hk)
      have h3 := hu₀ kstar (Finset.ne_of_mem_erase hkstar_mem)
      nlinarith only [h1, h2, h3]
    rcases lt_trichotomy t 1 with htlt | rfl | htgt
    · have hzk : z k = (1 - t) • z i + t • z kstar := by
        linear_combination (norm := module) ht_eq.symm
      exact not_openSegment_vertices hz (Finset.ne_of_mem_erase hk) ht_pos htlt hzk
    · rw [one_smul] at ht_eq
      have hzk : z k = z kstar := by linear_combination (norm := module) ht_eq.symm
      exact hne (hz.1 hzk)
    · have hinv0 : 0 < t⁻¹ := inv_pos.mpr ht_pos
      have hinv1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ htgt
      have hzks : z kstar = (1 - t⁻¹) • z i + t⁻¹ • z k := by
        have h1 := congrArg (fun x : Space => t⁻¹ • x) ht_eq
        simp only [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at h1
        linear_combination (norm := module) h1
      exact not_openSegment_vertices hz (Finset.ne_of_mem_erase hkstar_mem) hinv0 hinv1 hzks
  -- Choose R > 0 large enough so u₂ = R • u₁ + w₂ is strictly negative outside F
  let Out : Finset (Fin n) := Finset.univ.filter (fun j => j ∉ F)
  have hR_ex : ∃ R : ℝ, 0 < R ∧
      ∀ j ∈ Out, R * inner ℝ u₁ (z j - z i) + inner ℝ w₂ (z j - z i) < 0 := by
    by_cases hOut : Out.Nonempty
    · let g : Fin n → ℝ := fun j => inner ℝ w₂ (z j - z i) / (-inner ℝ u₁ (z j - z i))
      obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Out g hOut
      refine ⟨max (g jmax) 0 + 1, by linarith [le_max_right (g jmax) 0], fun j hj => ?_⟩
      have hjF : j ∉ F := (Finset.mem_filter.mp hj).2
      have hlt : inner ℝ u₁ (z j) < b₁ :=
        lt_of_le_of_ne (hface₁ j).1 (fun eq => hjF ((hface₁ j).2.mpr eq))
      have hneg : 0 < -inner ℝ u₁ (z j - z i) := by
        rw [inner_sub_right, hib₁]
        linarith
      have hgj : g j ≤ g jmax := hjmax j hj
      have hRgt : g j < max (g jmax) 0 + 1 := by linarith [le_max_left (g jmax) 0]
      have hmul : inner ℝ w₂ (z j - z i) < (max (g jmax) 0 + 1) * (-inner ℝ u₁ (z j - z i)) :=
        (div_lt_iff₀ hneg).mp hRgt
      linarith
    · refine ⟨1, one_pos, fun j hj => False.elim (hOut ⟨j, hj⟩)⟩
  obtain ⟨R, _, hR⟩ := hR_ex
  let u₂ : Space := R • u₁ + w₂
  refine ⟨kstar, hkstar_mem, (Finset.ne_of_mem_erase hkstar_mem).symm, u₂, inner ℝ u₂ (z i), ?_, fun j => ?_⟩
  · intro h0
    have : w₂ = (-R) • u₁ := by linear_combination (norm := module) h0
    exact hw₂_not_mul (-R) this
  · have hdiff : inner ℝ u₂ (z j) - inner ℝ u₂ (z i) =
        R * inner ℝ u₁ (z j - z i) + inner ℝ w₂ (z j - z i) := by
      rw [← inner_sub_right]
      simp only [u₂, inner_add_left, real_inner_smul_left]
    by_cases hji : j = i
    · rw [hji]
      exact ⟨le_rfl, iff_of_true (by simp) rfl⟩
    · by_cases hjks : j = kstar
      · rw [hjks] at hdiff ⊢
        have hu1 : inner ℝ u₁ (z kstar - z i) = 0 := by
          rw [inner_sub_right, (hface₁ kstar).2.mp (Finset.mem_of_mem_erase hkstar_mem), hib₁, sub_self]
        rw [hu1, mul_zero, zero_add, hw₂_kstar] at hdiff
        have heq : inner ℝ u₂ (z kstar) = inner ℝ u₂ (z i) := by linarith
        exact ⟨heq.le, iff_of_true (by simp) heq⟩
      · have hlt : inner ℝ u₂ (z j) < inner ℝ u₂ (z i) := by
          by_cases hjF : j ∈ F
          · have hjM : j ∈ M := Finset.mem_erase.mpr ⟨hji, hjF⟩
            have hu1 : inner ℝ u₁ (z j - z i) = 0 := by
              rw [inner_sub_right, (hface₁ j).2.mp hjF, hib₁, sub_self]
            have hw2 : inner ℝ w₂ (z j - z i) < 0 := hstrict_M j hjM hjks
            rw [hu1, mul_zero, zero_add] at hdiff
            linarith
          · have hjOut : j ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjF⟩
            linarith [hdiff, hR j hjOut]
        refine ⟨hlt.le, ?_⟩
        constructor
        · intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact absurd rfl hji
          · exact absurd rfl hjks
        · intro heq
          linarith

lemma simplex_descent {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    (ℓ : Space) {i j₀ : Fin n} (hdec : inner ℝ ℓ (z j₀) < inner ℝ ℓ (z i)) :
    ∃ k : Fin n, Edge z i k ∧ inner ℝ ℓ (z k) < inner ℝ ℓ (z i) := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_strict_exposing hz i
  obtain ⟨e, he_ne, he_orth, _⟩ := exists_orthogonal_to_pair ℓ ℓ
  have hu₀'_ex : ∃ u₀' : Space, (∀ j, j ≠ i → inner ℝ u₀' (z j - z i) < 0) ∧
      ∀ c : ℝ, u₀' ≠ c • ℓ := by
    by_cases h0 : inner ℝ u₀ e = 0
    · let S_ne : Finset (Fin n) := Finset.univ.erase i
      have hSne : S_ne.Nonempty := ⟨j₀, Finset.mem_erase.mpr ⟨by rintro rfl; linarith, Finset.mem_univ j₀⟩⟩
      let gap : Fin n → ℝ := fun j => (-inner ℝ u₀ (z j - z i)) / (|inner ℝ e (z j - z i)| + 1)
      obtain ⟨jmin, hjmin_mem, hjmin⟩ := Finset.exists_min_image S_ne gap hSne
      have hgap_pos : 0 < gap jmin := by
        apply div_pos
        · exact neg_pos.mpr (hu₀ jmin (Finset.ne_of_mem_erase hjmin_mem))
        · linarith [abs_nonneg (inner ℝ e (z jmin - z i))]
      let eps : ℝ := gap jmin / 2
      have heps : 0 < eps := half_pos hgap_pos
      refine ⟨u₀ + eps • e, fun j hj => ?_, fun c hc => ?_⟩
      · have hjS : j ∈ S_ne := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        have hg : gap jmin ≤ gap j := hjmin j hjS
        have hden : 0 < |inner ℝ e (z j - z i)| + 1 := by
          linarith [abs_nonneg (inner ℝ e (z j - z i))]
        have h1 : eps * (|inner ℝ e (z j - z i)| + 1) < -inner ℝ u₀ (z j - z i) := by
          have h2 : gap jmin * (|inner ℝ e (z j - z i)| + 1) ≤ -inner ℝ u₀ (z j - z i) :=
            (le_div_iff₀ hden).mp hg
          dsimp only [eps]
          nlinarith only [h2, hgap_pos, hden]
        have h2 : eps * inner ℝ e (z j - z i) ≤ eps * (|inner ℝ e (z j - z i)| + 1) := by
          nlinarith only [heps, le_abs_self (inner ℝ e (z j - z i))]
        rw [inner_add_left, real_inner_smul_left]
        linarith
      · have h1 := congrArg (fun x => inner ℝ x e) hc
        rw [inner_add_left, real_inner_smul_left, h0, zero_add, real_inner_smul_left,
          real_inner_comm e ℓ, he_orth, mul_zero] at h1
        have hself : 0 < inner ℝ e e :=
          lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr he_ne))
        nlinarith only [h1, heps, hself]
    · refine ⟨u₀, hu₀, fun c hc => ?_⟩
      have h1 := congrArg (fun x => inner ℝ x e) hc
      rw [real_inner_smul_left, real_inner_comm e ℓ, he_orth, mul_zero] at h1
      exact h0 h1
  obtain ⟨u₀', hu₀', hnotmul⟩ := hu₀'_ex
  let S : Finset (Fin n) := Finset.univ.filter (fun j => inner ℝ ℓ (z j) < inner ℝ ℓ (z i))
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hdec⟩⟩
  let ratio : Fin n → ℝ := fun j => (-inner ℝ u₀' (z j - z i)) / (-inner ℝ ℓ (z j - z i))
  obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := Finset.exists_min_image S ratio hS
  have hS_pos : ∀ j ∈ S, 0 < -inner ℝ ℓ (z j - z i) := by
    intro j hj
    have hlt := (Finset.mem_filter.mp hj).2
    rw [inner_sub_right]
    linarith
  have hS_ne : ∀ j ∈ S, j ≠ i := by
    intro j hj hji
    subst hji
    exact lt_irrefl _ (Finset.mem_filter.mp hj).2
  let tstar : ℝ := ratio jstar
  have htstar_pos : 0 < tstar := by
    apply div_pos
    · exact neg_pos.mpr (hu₀' jstar (hS_ne jstar hjstar_mem))
    · exact hS_pos jstar hjstar_mem
  let u₁ : Space := u₀' + tstar • (-ℓ)
  let M : Finset (Fin n) := S.filter (fun j => ratio j = tstar)
  let F₁ : Finset (Fin n) := insert i M
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have : u₀' = tstar • ℓ := by
      simp only [u₁, smul_neg] at h0
      linear_combination (norm := module) h0
    exact hnotmul tstar this
  have hface₁ : Face z F₁ := by
    refine ⟨u₁, inner ℝ u₁ (z i), hu₁_ne, fun j => ?_⟩
    have hdiff : inner ℝ u₁ (z j) - inner ℝ u₁ (z i) =
        inner ℝ u₀' (z j - z i) + tstar * (-inner ℝ ℓ (z j - z i)) := by
      rw [← inner_sub_right]
      simp only [u₁, inner_add_left, real_inner_smul_left, inner_neg_left]
    by_cases hji : j = i
    · rw [hji]
      exact ⟨le_rfl, iff_of_true (by simp [F₁]) rfl⟩
    · by_cases hjS : j ∈ S
      · have hd : 0 < -inner ℝ ℓ (z j - z i) := hS_pos j hjS
        have hle : tstar ≤ ratio j := hjstar_min j hjS
        have hmul : tstar * (-inner ℝ ℓ (z j - z i)) ≤ -inner ℝ u₀' (z j - z i) :=
          (le_div_iff₀ hd).mp hle
        refine ⟨by linarith [hdiff, hmul], ?_⟩
        constructor
        · intro hmem
          simp only [F₁, Finset.mem_insert, hji, false_or, M, Finset.mem_filter] at hmem
          have heq : tstar * (-inner ℝ ℓ (z j - z i)) = -inner ℝ u₀' (z j - z i) := by
            rw [← hmem.2]
            exact div_mul_cancel₀ _ hd.ne'
          linarith [hdiff, heq]
        · intro heq
          have h1 : tstar * (-inner ℝ ℓ (z j - z i)) = -inner ℝ u₀' (z j - z i) := by linarith
          have hrat : ratio j = tstar := (div_eq_iff hd.ne').mpr h1.symm
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjS, hrat⟩)
      · have hge : inner ℝ ℓ (z i) ≤ inner ℝ ℓ (z j) := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
          exact hjS
        have hneg1 : inner ℝ u₀' (z j - z i) < 0 := hu₀' j hji
        have hneg2 : -inner ℝ ℓ (z j - z i) ≤ 0 := by rw [inner_sub_right]; linarith
        have hlt : inner ℝ u₁ (z j) < inner ℝ u₁ (z i) := by
          nlinarith only [hdiff, hneg1, hneg2, htstar_pos]
        refine ⟨hlt.le, ?_⟩
        constructor
        · intro hmem
          simp only [F₁, Finset.mem_insert, hji, false_or, M, Finset.mem_filter] at hmem
          exact absurd hmem.1 hjS
        · intro heq
          linarith
  have hiM : i ∉ M := fun h => hS_ne i (Finset.mem_filter.mp h).1 rfl
  have hFer : F₁.erase i = M := Finset.erase_insert hiM
  have hMne : (F₁.erase i).Nonempty := by
    rw [hFer]
    exact ⟨jstar, Finset.mem_filter.mpr ⟨hjstar_mem, rfl⟩⟩
  obtain ⟨k, hk, hedge⟩ := exists_edge_in_face hz hface₁ (Finset.mem_insert_self i M) hMne
  rw [hFer] at hk
  exact ⟨k, hedge, (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩

lemma connected_compl_face {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {F : Finset (Fin n)} (hF : Face z F) :
    ∀ x y : Fin n, x ∉ F → y ∉ F →
      Relation.ReflTransGen (fun p q => p ∉ F ∧ q ∉ F ∧ Edge z p q) x y := by
  classical
  rcases hF with ⟨uF, bF, huF, hface⟩
  have hOut_ne : (Finset.univ.filter (fun i => i ∉ F)).Nonempty := by
    obtain ⟨i, hi⟩ := not_const_on_vertices hz huF bF
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hmem => hi ((hface i).2.mp hmem)⟩⟩
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => inner ℝ uF (z i))
    (by obtain ⟨i, _⟩ := hOut_ne; exact ⟨i, Finset.mem_univ i⟩)
  have hj₀_notF : j₀ ∉ F := by
    obtain ⟨i, hi⟩ := hOut_ne
    have hi_notF : i ∉ F := (Finset.mem_filter.mp hi).2
    have hlt : inner ℝ uF (z i) < bF :=
      lt_of_le_of_ne (hface i).1 (fun eq => hi_notF ((hface i).2.mpr eq))
    have hle := hj₀_min i (Finset.mem_univ i)
    intro hmem
    have := (hface j₀).2.mp hmem
    linarith
  obtain ⟨u₀, hu₀⟩ := exists_strict_exposing hz j₀
  let Pairs : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => inner ℝ uF (z p.1) < inner ℝ uF (z p.2))
  have heps_ex : ∃ eps : ℝ, 0 < eps ∧
      ∀ x y : Fin n, inner ℝ uF (z x) < inner ℝ uF (z y) →
        inner ℝ (uF - eps • u₀) (z x) < inner ℝ (uF - eps • u₀) (z y) := by
    by_cases hP : Pairs.Nonempty
    · let g : Fin n × Fin n → ℝ :=
        fun p => (inner ℝ uF (z p.2) - inner ℝ uF (z p.1)) /
          (|inner ℝ u₀ (z p.2) - inner ℝ u₀ (z p.1)| + 1)
      obtain ⟨pmin, hpmin_mem, hpmin⟩ := Finset.exists_min_image Pairs g hP
      have hpos : 0 < g pmin := by
        apply div_pos
        · have h := (Finset.mem_filter.mp hpmin_mem).2
          linarith
        · linarith [abs_nonneg (inner ℝ u₀ (z pmin.2) - inner ℝ u₀ (z pmin.1))]
      refine ⟨g pmin / 2, half_pos hpos, fun x y hxy => ?_⟩
      have hmem : (x, y) ∈ Pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_univ y⟩, hxy⟩
      have hle : g pmin ≤ g (x, y) := hpmin (x, y) hmem
      have hden : 0 < |inner ℝ u₀ (z y) - inner ℝ u₀ (z x)| + 1 := by
        linarith [abs_nonneg (inner ℝ u₀ (z y) - inner ℝ u₀ (z x))]
      have h1 : g pmin * (|inner ℝ u₀ (z y) - inner ℝ u₀ (z x)| + 1) ≤
          inner ℝ uF (z y) - inner ℝ uF (z x) := (le_div_iff₀ hden).mp hle
      have h2 : (g pmin / 2) * (inner ℝ u₀ (z y) - inner ℝ u₀ (z x)) <
          inner ℝ uF (z y) - inner ℝ uF (z x) := by
        have h3 : inner ℝ u₀ (z y) - inner ℝ u₀ (z x) ≤
            |inner ℝ u₀ (z y) - inner ℝ u₀ (z x)| + 1 := by
          linarith [le_abs_self (inner ℝ u₀ (z y) - inner ℝ u₀ (z x))]
        nlinarith only [h1, h3, hpos, hden]
      simp only [inner_sub_left, real_inner_smul_left]
      linarith
    · refine ⟨1, one_pos, fun x y hxy => False.elim (hP ⟨(x, y),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_univ y⟩, hxy⟩⟩)⟩
  obtain ⟨eps, heps, hpres⟩ := heps_ex
  let ℓ : Space := uF - eps • u₀
  have hout_lt_in : ∀ x y : Fin n, x ∉ F → y ∈ F → inner ℝ ℓ (z x) < inner ℝ ℓ (z y) := by
    intro x y hx hy
    have hlt : inner ℝ uF (z x) < inner ℝ uF (z y) := by
      rw [(hface y).2.mp hy]
      exact lt_of_le_of_ne (hface x).1 (fun eq => hx ((hface x).2.mpr eq))
    exact hpres x y hlt
  have hj₀_unique : ∀ k : Fin n, k ≠ j₀ → inner ℝ ℓ (z j₀) < inner ℝ ℓ (z k) := by
    intro k hk
    have hle := hj₀_min k (Finset.mem_univ k)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hpres j₀ k hlt
    · have hsub := hu₀ k hk
      rw [inner_sub_right] at hsub
      simp only [ℓ, inner_sub_left, real_inner_smul_left]
      nlinarith only [heq, hsub, heps]
  let R : Fin n → Fin n → Prop := fun p q => p ∉ F ∧ q ∉ F ∧ Edge z p q
  have hreach : ∀ (m : ℕ) (x : Fin n), x ∉ F →
      (Finset.univ.filter (fun k => inner ℝ ℓ (z k) < inner ℝ ℓ (z x))).card ≤ m →
      Relation.ReflTransGen R x j₀ := by
    intro m
    induction m with
    | zero =>
      intro x hx hcard
      by_cases hxj : x = j₀
      · subst hxj; exact .refl
      · exfalso
        have hmem : j₀ ∈ Finset.univ.filter (fun k => inner ℝ ℓ (z k) < inner ℝ ℓ (z x)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_unique x hxj⟩
        have hpos : 0 < (Finset.univ.filter (fun k => inner ℝ ℓ (z k) < inner ℝ ℓ (z x))).card :=
          Finset.card_pos.mpr ⟨j₀, hmem⟩
        omega
    | succ m ih =>
      intro x hx hcard
      by_cases hxj : x = j₀
      · subst hxj; exact .refl
      · obtain ⟨k, hedge, hdec⟩ := simplex_descent hz ℓ (hj₀_unique x hxj)
        have hk_notF : k ∉ F := by
          intro hkF
          linarith [hout_lt_in x k hx hkF]
        have hss : Finset.univ.filter (fun r => inner ℝ ℓ (z r) < inner ℝ ℓ (z k)) ⊂
            Finset.univ.filter (fun r => inner ℝ ℓ (z r) < inner ℝ ℓ (z x)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            linarith
          · have hkmem : k ∈ Finset.univ.filter (fun r => inner ℝ ℓ (z r) < inner ℝ ℓ (z x)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdec⟩
            rw [← heq] at hkmem
            exact lt_irrefl _ (Finset.mem_filter.mp hkmem).2
        have hcard' : (Finset.univ.filter (fun r => inner ℝ ℓ (z r) < inner ℝ ℓ (z k))).card ≤ m := by
          have := Finset.card_lt_card hss
          omega
        exact Relation.ReflTransGen.trans (.single ⟨hx, hk_notF, hedge⟩) (ih k hk_notF hcard')
  intro x y hx hy
  have hx0 := hreach n x hx (by
    calc (Finset.univ.filter (fun k => inner ℝ ℓ (z k) < inner ℝ ℓ (z x))).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp)
  have hy0 := hreach n y hy (by
    calc (Finset.univ.filter (fun k => inner ℝ ℓ (z k) < inner ℝ ℓ (z y))).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp)
  have hsym : ∀ p q, R p q → R q p := fun p q ⟨hp, hq, he⟩ => ⟨hq, hp, edge_symm he⟩
  exact Relation.ReflTransGen.trans hx0 (reflTransGen_symm hsym hy0)

/-! ### Section 3: Parallelogram Facets and Induced Non-Separating 4-Cycles -/

lemma parallelogram_props {n : ℕ} {v : Fin n → Space} (hv : HasVertices v)
    {a b c d : Fin n} (hab : Edge v a b) (hbc : Edge v b c) (hcd : Edge v c d) (hda : Edge v d a)
    (hsum : v a + v c = v b + v d) :
    a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧ a ≠ c ∧ b ≠ d ∧ ¬ Edge v a c ∧ ¬ Edge v b d := by
  have h_ab : a ≠ b := hab.1
  have h_bc : b ≠ c := hbc.1
  have h_cd : c ≠ d := hcd.1
  have h_da : d ≠ a := hda.1
  have h_ac : a ≠ c := by
    intro hac
    subst hac
    have hmid : v a = (1 - (1 / 2 : ℝ)) • v b + (1 / 2 : ℝ) • v d := by
      have : (2 : ℝ) • v a = v b + v d := by
        rw [two_smul]
        exact hsum
      linear_combination (norm := module) (1 / 2 : ℝ) • this
    exact not_openSegment_vertices hv h_ab (by norm_num) (by norm_num) hmid
  have h_bd : b ≠ d := by
    intro hbd
    subst hbd
    have hmid : v b = (1 - (1 / 2 : ℝ)) • v a + (1 / 2 : ℝ) • v c := by
      have : (2 : ℝ) • v b = v a + v c := by
        rw [two_smul]
        exact hsum.symm
      linear_combination (norm := module) (1 / 2 : ℝ) • this
    exact not_openSegment_vertices hv h_ab.symm (by norm_num) (by norm_num) hmid
  have h_nac : ¬ Edge v a c := by
    rintro ⟨_, u, b₀, _, hface⟩
    have ha : inner ℝ u (v a) = b₀ := (hface a).2.mp (by simp)
    have hc : inner ℝ u (v c) = b₀ := (hface c).2.mp (by simp)
    have hb : inner ℝ u (v b) < b₀ :=
      lt_of_le_of_ne (hface b).1 (fun eq => by
        have := (hface b).2.mpr eq
        simp [h_ab.symm, h_bc] at this)
    have hd : inner ℝ u (v d) < b₀ :=
      lt_of_le_of_ne (hface d).1 (fun eq => by
        have := (hface d).2.mpr eq
        simp [h_da, h_cd.symm] at this)
    have h1 := congrArg (fun x => inner ℝ u x) hsum
    rw [inner_add_right, inner_add_right] at h1
    linarith
  have h_nbd : ¬ Edge v b d := by
    rintro ⟨_, u, b₀, _, hface⟩
    have hb : inner ℝ u (v b) = b₀ := (hface b).2.mp (by simp)
    have hd : inner ℝ u (v d) = b₀ := (hface d).2.mp (by simp)
    have ha : inner ℝ u (v a) < b₀ :=
      lt_of_le_of_ne (hface a).1 (fun eq => by
        have := (hface a).2.mpr eq
        simp [h_ab, h_da.symm] at this)
    have hc : inner ℝ u (v c) < b₀ :=
      lt_of_le_of_ne (hface c).1 (fun eq => by
        have := (hface c).2.mpr eq
        simp [h_bc.symm, h_cd] at this)
    have h1 := congrArg (fun x => inner ℝ u x) hsum
    rw [inner_add_right, inner_add_right] at h1
    linarith
  exact ⟨h_ab, h_bc, h_cd, h_da, h_ac, h_bd, h_nac, h_nbd⟩

lemma induced_nonsep_4cycle_coplanar {n : ℕ} {w : Fin n → Space} (hw : HasVertices w)
    {a b c d : Fin n}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hcd_ne : c ≠ d) (hda_ne : d ≠ a)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d)
    (hab : Edge w a b) (hbc : Edge w b c) (hcd : Edge w c d) (hda : Edge w d a)
    (hconn : ∀ x y : Fin n, x ∉ ({a, b, c, d} : Finset (Fin n)) →
      y ∉ ({a, b, c, d} : Finset (Fin n)) →
      Relation.ReflTransGen
        (fun p q => p ∉ ({a, b, c, d} : Finset (Fin n)) ∧
          q ∉ ({a, b, c, d} : Finset (Fin n)) ∧ Edge w p q) x y)
    (hcop : w d - w a ∈ Submodule.span ℝ ({w b - w a, w c - w a} : Set Space)) :
    Facet w {a, b, c, d} := by
  classical
  let f : Finset (Fin n) := {a, b, c, d}
  have hli_abc : LinearIndependent ℝ ![w b - w a, w c - w a] :=
    edge_linearIndependent hw hab hac_ne.symm hbc_ne.symm
  obtain ⟨u, hu_ne, hu_b, hu_c⟩ := exists_orthogonal_to_pair (w b - w a) (w c - w a)
  let b₀ : ℝ := inner ℝ u (w a)
  have hua : inner ℝ u (w a) = b₀ := rfl
  have hub : inner ℝ u (w b) = b₀ := by
    have : inner ℝ u (w b) - inner ℝ u (w a) = 0 := by rw [← inner_sub_right]; exact hu_b
    linarith
  have huc : inner ℝ u (w c) = b₀ := by
    have : inner ℝ u (w c) - inner ℝ u (w a) = 0 := by rw [← inner_sub_right]; exact hu_c
    linarith
  have hud : inner ℝ u (w d) = b₀ := by
    rw [Submodule.mem_span_pair] at hcop
    rcases hcop with ⟨r₁, r₂, hr⟩
    have h1 : inner ℝ u (w d - w a) = 0 := by
      rw [← hr, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu_b, hu_c]
      ring
    rw [inner_sub_right] at h1
    linarith
  have hplane_span : Submodule.span ℝ ({w b - w a, w c - w a} : Set Space) =
      (Submodule.span ℝ ({u} : Set Space))ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro x (rfl | rfl) <;>
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      · exact hu_b
      · exact hu_c
    · rw [finrank_orthogonal_span_singleton hu_ne, range_fin2, finrank_span_eq_card hli_abc]
      simp
  rcases hab.2 with ⟨u_ab, b_ab, _, hf_ab⟩
  rcases hbc.2 with ⟨u_bc, b_bc, _, hf_bc⟩
  rcases hcd.2 with ⟨u_cd, b_cd, _, hf_cd⟩
  rcases hda.2 with ⟨u_da, b_da, _, hf_da⟩
  have lt_of_not_mem {U : Space} {B : ℝ} {S : Finset (Fin n)}
      (hf : ∀ i, inner ℝ U (w i) ≤ B ∧ (i ∈ S ↔ inner ℝ U (w i) = B)) {k : Fin n} (hk : k ∉ S) :
      inner ℝ U (w k) < B :=
    lt_of_le_of_ne (hf k).1 (fun eq => hk ((hf k).2.mpr eq))
  have hab_a : inner ℝ u_ab (w a) = b_ab := (hf_ab a).2.mp (by simp)
  have hab_b : inner ℝ u_ab (w b) = b_ab := (hf_ab b).2.mp (by simp)
  have hab_c : inner ℝ u_ab (w c) < b_ab := lt_of_not_mem hf_ab (by simp [hac_ne.symm, hbc_ne.symm])
  have hab_d : inner ℝ u_ab (w d) < b_ab := lt_of_not_mem hf_ab (by simp [hda_ne, hbd_ne.symm])
  have hbc_b : inner ℝ u_bc (w b) = b_bc := (hf_bc b).2.mp (by simp)
  have hbc_c : inner ℝ u_bc (w c) = b_bc := (hf_bc c).2.mp (by simp)
  have hbc_a : inner ℝ u_bc (w a) < b_bc := lt_of_not_mem hf_bc (by simp [hab_ne, hac_ne])
  have hbc_d : inner ℝ u_bc (w d) < b_bc := lt_of_not_mem hf_bc (by simp [hbd_ne.symm, hcd_ne.symm])
  have hcd_c : inner ℝ u_cd (w c) = b_cd := (hf_cd c).2.mp (by simp)
  have hcd_d : inner ℝ u_cd (w d) = b_cd := (hf_cd d).2.mp (by simp)
  have hcd_a : inner ℝ u_cd (w a) < b_cd := lt_of_not_mem hf_cd (by simp [hac_ne, hda_ne.symm])
  have hcd_b : inner ℝ u_cd (w b) < b_cd := lt_of_not_mem hf_cd (by simp [hbc_ne, hbd_ne])
  have hda_d : inner ℝ u_da (w d) = b_da := (hf_da d).2.mp (by simp)
  have hda_a : inner ℝ u_da (w a) = b_da := (hf_da a).2.mp (by simp)
  have hda_b : inner ℝ u_da (w b) < b_da := lt_of_not_mem hf_da (by simp [hbd_ne, hab_ne.symm])
  have hda_c : inner ℝ u_da (w c) < b_da := lt_of_not_mem hf_da (by simp [hcd_ne, hac_ne.symm])
  let e₁ : Space := w c - w a
  let e₂ : Space := w d - w b
  have hli_diag : LinearIndependent ℝ ![e₁, e₂] := by
    rw [linearIndependent_fin2]
    change e₂ ≠ 0 ∧ ∀ t : ℝ, t • e₂ ≠ e₁
    refine ⟨?_, fun t ht => ?_⟩
    · intro h0
      have := congrArg (fun x => inner ℝ u_ab x) h0
      rw [inner_sub_right, inner_zero_right, hab_b] at this
      linarith
    · have h1 := congrArg (fun x => inner ℝ u_ab x) ht
      have h2 := congrArg (fun x => inner ℝ u_bc x) ht
      simp only [e₁, e₂, real_inner_smul_right, inner_sub_right, hab_a, hab_b, hbc_b, hbc_c] at h1 h2
      rcases le_or_gt 0 t with h | h
      · nlinarith only [h, h2, hbc_a, hbc_d]
      · nlinarith only [h, h1, hab_c, hab_d]
  have hdiag_span : Submodule.span ℝ ({e₁, e₂} : Set Space) =
      (Submodule.span ℝ ({u} : Set Space))ᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro x (rfl | rfl) <;>
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right]
      · linarith [huc, hua]
      · linarith [hud, hub]
    · rw [finrank_orthogonal_span_singleton hu_ne, range_fin2, finrank_span_eq_card hli_diag]
      simp
  have hba_orth : w b - w a ∈ (Submodule.span ℝ ({u} : Set Space))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu_b
  rw [← hdiag_span, Submodule.mem_span_pair] at hba_orth
  rcases hba_orth with ⟨t, neg_s, hba_eq⟩
  let s : ℝ := -neg_s
  let m : Space := (1 - t) • w a + t • w c
  have hm_bd : m = (1 - s) • w b + s • w d := by
    have h1 : t • (w c - w a) - s • (w d - w b) = w b - w a := by
      simpa [e₁, e₂, s] using hba_eq
    dsimp only [m]
    linear_combination (norm := module) h1
  have ht_s : t * (inner ℝ u_ab (w c) - b_ab) = s * (inner ℝ u_ab (w d) - b_ab) := by
    have h1 := congrArg (fun x => inner ℝ u_ab x) hm_bd
    simp only [m, inner_add_right, real_inner_smul_right, hab_a, hab_b] at h1
    linarith
  have ht_1ms : t * (inner ℝ u_da (w c) - b_da) = (1 - s) * (inner ℝ u_da (w b) - b_da) := by
    have h1 := congrArg (fun x => inner ℝ u_da x) hm_bd
    simp only [m, inner_add_right, real_inner_smul_right, hda_a, hda_d] at h1
    linarith
  have h1mt_s : (1 - t) * (inner ℝ u_bc (w a) - b_bc) = s * (inner ℝ u_bc (w d) - b_bc) := by
    have h1 := congrArg (fun x => inner ℝ u_bc x) hm_bd
    simp only [m, inner_add_right, real_inner_smul_right, hbc_b, hbc_c] at h1
    linarith
  have ht0 : 0 < t := by
    by_contra hle
    push Not at hle
    have hs0 : s ≤ 0 := by nlinarith only [hle, ht_s, hab_c, hab_d]
    have h1ms0 : 1 - s ≤ 0 := by nlinarith only [hle, ht_1ms, hda_c, hda_b]
    linarith
  have hs0 : 0 < s := by nlinarith only [ht0, ht_s, hab_c, hab_d]
  have hs1 : s < 1 := by nlinarith only [ht0, ht_1ms, hda_c, hda_b]
  have ht1 : t < 1 := by nlinarith only [hs0, h1mt_s, hbc_a, hbc_d]
  have hm_ab : inner ℝ u_ab m < b_ab := by
    simp only [m, inner_add_right, real_inner_smul_right, hab_a]
    nlinarith only [ht0, hab_c]
  have hm_bc : inner ℝ u_bc m < b_bc := by
    rw [hm_bd]
    simp only [inner_add_right, real_inner_smul_right, hbc_b]
    nlinarith only [hs0, hbc_d]
  have hm_cd : inner ℝ u_cd m < b_cd := by
    simp only [m, inner_add_right, real_inner_smul_right, hcd_c]
    nlinarith only [ht1, hcd_a]
  have hm_da : inner ℝ u_da m < b_da := by
    rw [hm_bd]
    simp only [inner_add_right, real_inner_smul_right, hda_d]
    nlinarith only [hs1, hda_b]
  have hm_conv : m ∈ convexHull ℝ (w '' (f : Set (Fin n))) := by
    have ha : w a ∈ convexHull ℝ (w '' (f : Set (Fin n))) :=
      subset_convexHull ℝ _ ⟨a, by simp [f], rfl⟩
    have hc : w c ∈ convexHull ℝ (w '' (f : Set (Fin n))) :=
      subset_convexHull ℝ _ ⟨c, by simp [f], rfl⟩
    exact convex_convexHull ℝ _ ha hc (by linarith) ht0.le (by linarith)
  have hwa_conv : w a ∈ convexHull ℝ (w '' (f : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨a, by simp [f], rfl⟩
  have hwb_conv : w b ∈ convexHull ℝ (w '' (f : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨b, by simp [f], rfl⟩
  have hwc_conv : w c ∈ convexHull ℝ (w '' (f : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨c, by simp [f], rfl⟩
  have hwd_conv : w d ∈ convexHull ℝ (w '' (f : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨d, by simp [f], rfl⟩
  have h_tri_mem : ∀ p q : Space,
      p ∈ convexHull ℝ (w '' (f : Set (Fin n))) →
      q ∈ convexHull ℝ (w '' (f : Set (Fin n))) →
      ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → c₁ + c₂ ≤ 1 →
      (1 - c₁ - c₂) • m + c₁ • p + c₂ • q ∈ convexHull ℝ (w '' (f : Set (Fin n))) := by
    intro p q hp hq c₁ c₂ hc₁ hc₂ hsum
    have hsub : convexHull ℝ ({m, p, q} : Set Space) ⊆ convexHull ℝ (w '' (f : Set (Fin n))) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro x (rfl | rfl | rfl) <;> assumption
    exact hsub (mem_convexHull_triple (by linarith) hc₁ hc₂ (by linarith))
  have h_encl : ∀ x ∈ convexHull ℝ (Set.range w), inner ℝ u x = b₀ →
      x ∈ convexHull ℝ (w '' (f : Set (Fin n))) := by
    intro x hx hux
    have hxm_orth : x - m ∈ (Submodule.span ℝ ({u} : Set Space))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hux]
      simp only [m, inner_add_right, real_inner_smul_right, hua, huc]
      ring
    rw [← hdiag_span, Submodule.mem_span_pair] at hxm_orth
    rcases hxm_orth with ⟨α, β, hαβ⟩
    have hx_ab : inner ℝ u_ab x ≤ b_ab := inner_le_of_mem_convexHull (fun i => (hf_ab i).1) hx
    have hx_bc : inner ℝ u_bc x ≤ b_bc := inner_le_of_mem_convexHull (fun i => (hf_bc i).1) hx
    have hx_cd : inner ℝ u_cd x ≤ b_cd := inner_le_of_mem_convexHull (fun i => (hf_cd i).1) hx
    have hx_da : inner ℝ u_da x ≤ b_da := inner_le_of_mem_convexHull (fun i => (hf_da i).1) hx
    have hma : w a - m = (-t) • e₁ := by
      dsimp only [m, e₁]; linear_combination (norm := module)
    have hmc : w c - m = (1 - t) • e₁ := by
      dsimp only [m, e₁]; linear_combination (norm := module)
    have hmb : w b - m = (-s) • e₂ := by
      rw [hm_bd]; dsimp only [e₂]; linear_combination (norm := module)
    have hmd : w d - m = (1 - s) • e₂ := by
      rw [hm_bd]; dsimp only [e₂]; linear_combination (norm := module)
    rcases le_or_gt α 0 with hα | hα <;> rcases le_or_gt β 0 with hβ | hβ
    · let c₁ : ℝ := -α / t
      let c₂ : ℝ := -β / s
      have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) ht0.le
      have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) hs0.le
      have hx_eq : x = (1 - c₁ - c₂) • m + c₁ • w a + c₂ • w b := by
        have h1 : c₁ • (w a - m) = α • e₁ := by
          rw [hma, smul_smul]; congr 1; dsimp [c₁]; field_simp [ht0.ne']
        have h2 : c₂ • (w b - m) = β • e₂ := by
          rw [hmb, smul_smul]; congr 1; dsimp [c₂]; field_simp [hs0.ne']
        linear_combination (norm := module) hαβ.symm + h1.symm + h2.symm
      have hsum : c₁ + c₂ ≤ 1 := by
        have hval := congrArg (fun y => inner ℝ u_ab y) hx_eq
        simp only [inner_add_right, real_inner_smul_right, hab_a, hab_b] at hval
        nlinarith only [hval, hx_ab, hm_ab]
      rw [hx_eq]
      exact h_tri_mem (w a) (w b) hwa_conv hwb_conv c₁ c₂ hc₁ hc₂ hsum
    · let c₁ : ℝ := -α / t
      let c₂ : ℝ := β / (1 - s)
      have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) ht0.le
      have hc₂ : 0 ≤ c₂ := div_nonneg hβ.le (by linarith)
      have hx_eq : x = (1 - c₁ - c₂) • m + c₁ • w a + c₂ • w d := by
        have h1 : c₁ • (w a - m) = α • e₁ := by
          rw [hma, smul_smul]; congr 1; dsimp [c₁]; field_simp [ht0.ne']
        have h2 : c₂ • (w d - m) = β • e₂ := by
          rw [hmd, smul_smul]; congr 1; dsimp [c₂]; field_simp [(sub_pos.mpr hs1).ne']
        linear_combination (norm := module) hαβ.symm + h1.symm + h2.symm
      have hsum : c₁ + c₂ ≤ 1 := by
        have hval := congrArg (fun y => inner ℝ u_da y) hx_eq
        simp only [inner_add_right, real_inner_smul_right, hda_a, hda_d] at hval
        nlinarith only [hval, hx_da, hm_da]
      rw [hx_eq]
      exact h_tri_mem (w a) (w d) hwa_conv hwd_conv c₁ c₂ hc₁ hc₂ hsum
    · let c₁ : ℝ := α / (1 - t)
      let c₂ : ℝ := -β / s
      have hc₁ : 0 ≤ c₁ := div_nonneg hα.le (by linarith)
      have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) hs0.le
      have hx_eq : x = (1 - c₁ - c₂) • m + c₁ • w c + c₂ • w b := by
        have h1 : c₁ • (w c - m) = α • e₁ := by
          rw [hmc, smul_smul]; congr 1; dsimp [c₁]; field_simp [(sub_pos.mpr ht1).ne']
        have h2 : c₂ • (w b - m) = β • e₂ := by
          rw [hmb, smul_smul]; congr 1; dsimp [c₂]; field_simp [hs0.ne']
        linear_combination (norm := module) hαβ.symm + h1.symm + h2.symm
      have hsum : c₁ + c₂ ≤ 1 := by
        have hval := congrArg (fun y => inner ℝ u_bc y) hx_eq
        simp only [inner_add_right, real_inner_smul_right, hbc_c, hbc_b] at hval
        nlinarith only [hval, hx_bc, hm_bc]
      rw [hx_eq]
      exact h_tri_mem (w c) (w b) hwc_conv hwb_conv c₁ c₂ hc₁ hc₂ hsum
    · let c₁ : ℝ := α / (1 - t)
      let c₂ : ℝ := β / (1 - s)
      have hc₁ : 0 ≤ c₁ := div_nonneg hα.le (by linarith)
      have hc₂ : 0 ≤ c₂ := div_nonneg hβ.le (by linarith)
      have hx_eq : x = (1 - c₁ - c₂) • m + c₁ • w c + c₂ • w d := by
        have h1 : c₁ • (w c - m) = α • e₁ := by
          rw [hmc, smul_smul]; congr 1; dsimp [c₁]; field_simp [(sub_pos.mpr ht1).ne']
        have h2 : c₂ • (w d - m) = β • e₂ := by
          rw [hmd, smul_smul]; congr 1; dsimp [c₂]; field_simp [(sub_pos.mpr hs1).ne']
        linear_combination (norm := module) hαβ.symm + h1.symm + h2.symm
      have hsum : c₁ + c₂ ≤ 1 := by
        have hval := congrArg (fun y => inner ℝ u_cd y) hx_eq
        simp only [inner_add_right, real_inner_smul_right, hcd_c, hcd_d] at hval
        nlinarith only [hval, hx_cd, hm_cd]
      rw [hx_eq]
      exact h_tri_mem (w c) (w d) hwc_conv hwd_conv c₁ c₂ hc₁ hc₂ hsum
  have hnot_on_plane : ∀ i : Fin n, i ∉ f → inner ℝ u (w i) ≠ b₀ := by
    intro i hi heq
    exact not_mem_convexHull_image hw hi (h_encl (w i) (subset_convexHull ℝ _ ⟨i, rfl⟩) heq)
  have hfinrank : Module.finrank ℝ (affineSpan ℝ (w '' (f : Set (Fin n)))).direction = 2 := by
    have hdir_le : (affineSpan ℝ (w '' (f : Set (Fin n)))).direction ≤
        (Submodule.span ℝ ({u} : Set Space))ᗮ := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro x ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only
      rw [vsub_eq_sub, inner_sub_right]
      have hval : ∀ k ∈ f, inner ℝ u (w k) = b₀ := by
        intro k hk
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> assumption
      rw [hval i hi, hval j hj, sub_self]
    have hdir_ge : Submodule.span ℝ ({w b - w a, w c - w a} : Set Space) ≤
        (affineSpan ℝ (w '' (f : Set (Fin n)))).direction := by
      rw [Submodule.span_le]
      have hmem : ∀ k ∈ f, w k ∈ affineSpan ℝ (w '' (f : Set (Fin n))) := fun k hk =>
        subset_affineSpan ℝ _ ⟨k, hk, rfl⟩
      rintro x (rfl | rfl)
      · exact AffineSubspace.vsub_mem_direction (hmem b (by simp [f])) (hmem a (by simp [f]))
      · exact AffineSubspace.vsub_mem_direction (hmem c (by simp [f])) (hmem a (by simp [f]))
    have h1 := Submodule.finrank_mono hdir_ge
    have h2 := Submodule.finrank_mono hdir_le
    rw [hplane_span, finrank_orthogonal_span_singleton hu_ne] at h1
    rw [finrank_orthogonal_span_singleton hu_ne] at h2
    omega
  by_cases hall_le : ∀ i : Fin n, inner ℝ u (w i) ≤ b₀
  · refine ⟨⟨u, b₀, hu_ne, fun i => ⟨hall_le i, ?_⟩⟩, hfinrank⟩
    constructor
    · intro hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    · intro heq
      by_contra hni
      exact hnot_on_plane i hni heq
  · by_cases hall_ge : ∀ i : Fin n, b₀ ≤ inner ℝ u (w i)
    · refine ⟨⟨-u, -b₀, neg_ne_zero.mpr hu_ne, fun i => ?_⟩, hfinrank⟩
      refine ⟨by rw [inner_neg_left]; linarith [hall_ge i], ?_⟩
      constructor
      · intro hi
        rw [inner_neg_left]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> linarith [hua, hub, huc, hud]
      · intro heq
        rw [inner_neg_left] at heq
        by_contra hni
        exact hnot_on_plane i hni (by linarith)
    · exfalso
      push Not at hall_le hall_ge
      obtain ⟨x, hx⟩ := hall_le
      obtain ⟨y, hy⟩ := hall_ge
      have hx_notf : x ∉ f := by
        intro hmem
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> linarith
      have hy_notf : y ∉ f := by
        intro hmem
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> linarith
      have hwalk := hconn x y hx_notf hy_notf
      obtain ⟨p, q, ⟨hp_notf, hq_notf, hpq⟩, hp_gt, hq_ng⟩ :=
        reflTransGen_cross (P := fun r => b₀ < inner ℝ u (w r)) hwalk hx (by linarith)
      have hq_lt : inner ℝ u (w q) < b₀ :=
        lt_of_le_of_ne (not_lt.mp hq_ng) (hnot_on_plane q hq_notf)
      let lam : ℝ := (inner ℝ u (w p) - b₀) / (inner ℝ u (w p) - inner ℝ u (w q))
      have hden : 0 < inner ℝ u (w p) - inner ℝ u (w q) := by linarith
      have hlam0 : 0 < lam := div_pos (by linarith) hden
      have hlam1 : lam < 1 := (div_lt_one hden).mpr (by linarith)
      let z : Space := (1 - lam) • w p + lam • w q
      have hz_Q : z ∈ convexHull ℝ (Set.range w) :=
        convex_convexHull ℝ (Set.range w) (subset_convexHull ℝ (Set.range w) ⟨p, rfl⟩)
          (subset_convexHull ℝ (Set.range w) ⟨q, rfl⟩) (by linarith) hlam0.le (by linarith)
      have hz_plane : inner ℝ u z = b₀ := by
        simp only [z, inner_add_right, real_inner_smul_right, lam]
        field_simp [hden.ne']
        ring
      have hz_conv : z ∈ convexHull ℝ (w '' (f : Set (Fin n))) := h_encl z hz_Q hz_plane
      rcases hpq.2 with ⟨u_pq, b_pq, _, hf_pq⟩
      have hlt_f : ∀ y ∈ w '' (f : Set (Fin n)), inner ℝ u_pq y < b_pq := by
        rintro _ ⟨k, hk, rfl⟩
        apply lt_of_le_of_ne (hf_pq k).1
        intro heq
        have hk_pq := (hf_pq k).2.mpr heq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk_pq
        rcases hk_pq with rfl | rfl
        · exact hp_notf hk
        · exact hq_notf hk
      have hz_lt : inner ℝ u_pq z < b_pq := inner_lt_of_mem_convexHull_set hlt_f hz_conv
      have hz_eq : inner ℝ u_pq z = b_pq := by
        simp only [z, inner_add_right, real_inner_smul_right,
          (hf_pq p).2.mp (by simp), (hf_pq q).2.mp (by simp)]
        ring
      linarith

lemma induced_nonsep_4cycle_noncoplanar {n : ℕ} {w : Fin n → Space} (hw : HasVertices w)
    {a b c d : Fin n}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hcd_ne : c ≠ d) (hda_ne : d ≠ a)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d)
    (hab : Edge w a b) (hbc : Edge w b c) (hcd : Edge w c d) (hda : Edge w d a)
    (hnac : ¬ Edge w a c) (hnbd : ¬ Edge w b d)
    (hconn : ∀ x y : Fin n, x ∉ ({a, b, c, d} : Finset (Fin n)) →
      y ∉ ({a, b, c, d} : Finset (Fin n)) →
      Relation.ReflTransGen
        (fun p q => p ∉ ({a, b, c, d} : Finset (Fin n)) ∧
          q ∉ ({a, b, c, d} : Finset (Fin n)) ∧ Edge w p q) x y)
    (hcop : w d - w a ∉ Submodule.span ℝ ({w b - w a, w c - w a} : Set Space)) :
    False := by
  classical
  let f : Finset (Fin n) := {a, b, c, d}
  have hli_abc : LinearIndependent ℝ ![w b - w a, w c - w a] :=
    edge_linearIndependent hw hab hac_ne.symm hbc_ne.symm
  have hli3 : LinearIndependent ℝ ![w b - w a, w d - w a, w c - w a] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (w b - w a) + g 1 • (w d - w a) + g 2 • (w c - w a) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hcop
      have hrew : w d - w a = (-(g 0 / g 1)) • (w b - w a) + (-(g 2 / g 1)) • (w c - w a) := by
        have h2 := congrArg (fun x : Space => (g 1)⁻¹ • x) hg'
        simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at h2
        linear_combination (norm := module) h2
      rw [hrew]
      exact Submodule.mem_span_pair.mpr ⟨-(g 0 / g 1), -(g 2 / g 1), rfl⟩
    rw [hg1, zero_smul, add_zero] at hg'
    have hg02 : ∀ k : Fin 2, ![g 0, g 2] k = 0 := by
      apply (Fintype.linearIndependent_iff.mp hli_abc)
      simpa [Fin.sum_univ_two] using hg'
    intro i
    fin_cases i
    · exact hg02 0
    · exact hg1
    · exact hg02 1
  let bas : Module.Basis (Fin 3) ℝ Space :=
    basisOfLinearIndependentOfCardEqFinrank hli3 (by simp)
  have hbas0 : bas 0 = w b - w a := by simp [bas]
  have hbas1 : bas 1 = w d - w a := by simp [bas]
  have hbas2 : bas 2 = w c - w a := by simp [bas]
  let uA : Space := (InnerProductSpace.toDual ℝ Space).symm (bas.coord 0).toContinuousLinearMap
  let uB : Space := (InnerProductSpace.toDual ℝ Space).symm (bas.coord 1).toContinuousLinearMap
  let uC : Space := (InnerProductSpace.toDual ℝ Space).symm (bas.coord 2).toContinuousLinearMap
  let A : Space → ℝ := fun x => inner ℝ uA (x - w a)
  let B : Space → ℝ := fun x => inner ℝ uB (x - w a)
  let C : Space → ℝ := fun x => inner ℝ uC (x - w a)
  have hA_eq : ∀ x, A x = bas.coord 0 (x - w a) := fun x => by
    simp [A, uA, InnerProductSpace.toDual_symm_apply]
  have hB_eq : ∀ x, B x = bas.coord 1 (x - w a) := fun x => by
    simp [B, uB, InnerProductSpace.toDual_symm_apply]
  have hC_eq : ∀ x, C x = bas.coord 2 (x - w a) := fun x => by
    simp [C, uC, InnerProductSpace.toDual_symm_apply]
  have hdecomp : ∀ x : Space,
      x = (1 - A x - B x - C x) • w a + A x • w b + B x • w d + C x • w c := by
    intro x
    have hsum := bas.sum_repr (x - w a)
    rw [Fin.sum_univ_three] at hsum
    have h0 : (bas.repr (x - w a)) 0 = A x := (hA_eq x).symm
    have h1 : (bas.repr (x - w a)) 1 = B x := (hB_eq x).symm
    have h2 : (bas.repr (x - w a)) 2 = C x := (hC_eq x).symm
    rw [h0, h1, h2, hbas0, hbas1, hbas2] at hsum
    linear_combination (norm := module) hsum.symm
  have hAa : A (w a) = 0 := by simp [A]
  have hBa : B (w a) = 0 := by simp [B]
  have hAb : A (w b) = 1 := by rw [hA_eq, ← hbas0]; simp
  have hBb : B (w b) = 0 := by rw [hB_eq, ← hbas0]; simp
  have hAd : A (w d) = 0 := by rw [hA_eq, ← hbas1]; simp
  have hBd : B (w d) = 1 := by rw [hB_eq, ← hbas1]; simp
  have hAc : A (w c) = 0 := by rw [hA_eq, ← hbas2]; simp
  have hBc : B (w c) = 0 := by rw [hB_eq, ← hbas2]; simp
  have hA_comb : ∀ (t : ℝ) (p q : Space), A ((1 - t) • p + t • q) = (1 - t) * A p + t * A q := by
    intro t p q
    have hrew : (1 - t) • p + t • q - w a = (1 - t) • (p - w a) + t • (q - w a) := by
      linear_combination (norm := module)
    simp only [A, hrew, inner_add_right, real_inner_smul_right]
  have hB_comb : ∀ (t : ℝ) (p q : Space), B ((1 - t) • p + t • q) = (1 - t) * B p + t * B q := by
    intro t p q
    have hrew : (1 - t) • p + t • q - w a = (1 - t) • (p - w a) + t • (q - w a) := by
      linear_combination (norm := module)
    simp only [B, hrew, inner_add_right, real_inner_smul_right]
  rcases hab.2 with ⟨u_ab, b_ab, _, hf_ab⟩
  rcases hbc.2 with ⟨u_bc, b_bc, _, hf_bc⟩
  rcases hcd.2 with ⟨u_cd, b_cd, _, hf_cd⟩
  rcases hda.2 with ⟨u_da, b_da, _, hf_da⟩
  have hHb : ∀ x ∈ convexHull ℝ (Set.range w), B x = 0 → 0 ≤ A x →
      0 ≤ C x ∧ A x + C x ≤ 1 ∧ x ∈ convexHull ℝ (w '' (f : Set (Fin n))) := by
    intro x hx hBx hAx
    have hx_eq : x = (1 - A x - C x) • w a + A x • w b + C x • w c := by
      have := hdecomp x
      rw [hBx, zero_smul, sub_zero, add_zero] at this
      exact this
    have hab_a : inner ℝ u_ab (w a) = b_ab := (hf_ab a).2.mp (by simp)
    have hab_b : inner ℝ u_ab (w b) = b_ab := (hf_ab b).2.mp (by simp)
    have hab_c : inner ℝ u_ab (w c) < b_ab :=
      lt_of_le_of_ne (hf_ab c).1 (fun eq => by
        have := (hf_ab c).2.mpr eq; simp [hac_ne.symm, hbc_ne.symm] at this)
    have hx_ab : inner ℝ u_ab x ≤ b_ab := inner_le_of_mem_convexHull (fun i => (hf_ab i).1) hx
    have hCx : 0 ≤ C x := by
      have hval := congrArg (fun y => inner ℝ u_ab y) hx_eq
      simp only [inner_add_right, real_inner_smul_right, hab_a, hab_b] at hval
      nlinarith only [hval, hx_ab, hab_c]
    have hbc_b : inner ℝ u_bc (w b) = b_bc := (hf_bc b).2.mp (by simp)
    have hbc_c : inner ℝ u_bc (w c) = b_bc := (hf_bc c).2.mp (by simp)
    have hbc_a : inner ℝ u_bc (w a) < b_bc :=
      lt_of_le_of_ne (hf_bc a).1 (fun eq => by
        have := (hf_bc a).2.mpr eq; simp [hab_ne, hac_ne] at this)
    have hx_bc : inner ℝ u_bc x ≤ b_bc := inner_le_of_mem_convexHull (fun i => (hf_bc i).1) hx
    have hAC : A x + C x ≤ 1 := by
      have hval := congrArg (fun y => inner ℝ u_bc y) hx_eq
      simp only [inner_add_right, real_inner_smul_right, hbc_b, hbc_c] at hval
      nlinarith only [hval, hx_bc, hbc_a]
    refine ⟨hCx, hAC, ?_⟩
    have hsub : convexHull ℝ ({w a, w b, w c} : Set Space) ⊆ convexHull ℝ (w '' (f : Set (Fin n))) := by
      apply convexHull_mono
      rintro y (rfl | rfl | rfl)
      · exact ⟨a, by simp [f], rfl⟩
      · exact ⟨b, by simp [f], rfl⟩
      · exact ⟨c, by simp [f], rfl⟩
    rw [hx_eq]
    exact hsub (mem_convexHull_triple (by linarith) hAx hCx (by linarith))
  have hHd : ∀ x ∈ convexHull ℝ (Set.range w), A x = 0 → 0 ≤ B x →
      0 ≤ C x ∧ B x + C x ≤ 1 ∧ x ∈ convexHull ℝ (w '' (f : Set (Fin n))) := by
    intro x hx hAx hBx
    have hx_eq : x = (1 - B x - C x) • w a + B x • w d + C x • w c := by
      have := hdecomp x
      rw [hAx, zero_smul, sub_zero, add_zero] at this
      exact this
    have hda_d : inner ℝ u_da (w d) = b_da := (hf_da d).2.mp (by simp)
    have hda_a : inner ℝ u_da (w a) = b_da := (hf_da a).2.mp (by simp)
    have hda_c : inner ℝ u_da (w c) < b_da :=
      lt_of_le_of_ne (hf_da c).1 (fun eq => by
        have := (hf_da c).2.mpr eq; simp [hcd_ne, hac_ne.symm] at this)
    have hx_da : inner ℝ u_da x ≤ b_da := inner_le_of_mem_convexHull (fun i => (hf_da i).1) hx
    have hCx : 0 ≤ C x := by
      have hval := congrArg (fun y => inner ℝ u_da y) hx_eq
      simp only [inner_add_right, real_inner_smul_right, hda_a, hda_d] at hval
      nlinarith only [hval, hx_da, hda_c]
    have hcd_c : inner ℝ u_cd (w c) = b_cd := (hf_cd c).2.mp (by simp)
    have hcd_d : inner ℝ u_cd (w d) = b_cd := (hf_cd d).2.mp (by simp)
    have hcd_a : inner ℝ u_cd (w a) < b_cd :=
      lt_of_le_of_ne (hf_cd a).1 (fun eq => by
        have := (hf_cd a).2.mpr eq; simp [hac_ne, hda_ne.symm] at this)
    have hx_cd : inner ℝ u_cd x ≤ b_cd := inner_le_of_mem_convexHull (fun i => (hf_cd i).1) hx
    have hBC : B x + C x ≤ 1 := by
      have hval := congrArg (fun y => inner ℝ u_cd y) hx_eq
      simp only [inner_add_right, real_inner_smul_right, hcd_c, hcd_d] at hval
      nlinarith only [hval, hx_cd, hcd_a]
    refine ⟨hCx, hBC, ?_⟩
    have hsub : convexHull ℝ ({w a, w d, w c} : Set Space) ⊆ convexHull ℝ (w '' (f : Set (Fin n))) := by
      apply convexHull_mono
      rintro y (rfl | rfl | rfl)
      · exact ⟨a, by simp [f], rfl⟩
      · exact ⟨d, by simp [f], rfl⟩
      · exact ⟨c, by simp [f], rfl⟩
    rw [hx_eq]
    exact hsub (mem_convexHull_triple (by linarith) hBx hCx (by linarith))
  have hpart : ∀ i : Fin n, i ∉ f →
      (0 < A (w i) ∧ 0 < B (w i)) ∨ (A (w i) < 0 ∨ B (w i) < 0) := by
    intro i hi
    by_contra hneither
    push Not at hneither
    have hA0 : 0 ≤ A (w i) := hneither.2.1
    have hB0 : 0 ≤ B (w i) := hneither.2.2
    have hwi_Q : w i ∈ convexHull ℝ (Set.range w) := subset_convexHull ℝ _ ⟨i, rfl⟩
    rcases eq_or_lt_of_le hA0 with hAe | hAp
    · exact not_mem_convexHull_image hw hi (hHd (w i) hwi_Q hAe.symm hB0).2.2
    · have hBe : B (w i) = 0 := le_antisymm (hneither.1 hAp) hB0
      exact not_mem_convexHull_image hw hi (hHb (w i) hwi_Q hBe hA0).2.2
  have hex_minus : ∃ y : Fin n, y ∉ f ∧ (A (w y) < 0 ∨ B (w y) < 0) := by
    by_contra hno
    push Not at hno
    have hall_ge : ∀ i : Fin n, 0 ≤ A (w i) ∧ 0 ≤ B (w i) := by
      intro i
      by_cases hif : i ∈ f
      · simp only [f, Finset.mem_insert, Finset.mem_singleton] at hif
        rcases hif with rfl | rfl | rfl | rfl <;> simp [hAa, hBa, hAb, hBb, hAc, hBc, hAd, hBd]
      · exact hno i hif
    apply hnac
    refine ⟨hac_ne, -(uA + uB), inner ℝ (-(uA + uB)) (w a), ?_, fun i => ?_⟩
    · intro h0
      have h1 := congrArg (fun x => inner ℝ x (w b - w a)) h0
      rw [inner_zero_left, inner_neg_left, inner_add_left] at h1
      change -(A (w b) + B (w b)) = 0 at h1
      linarith [hAb, hBb]
    · have hdiff : inner ℝ (-(uA + uB)) (w i) - inner ℝ (-(uA + uB)) (w a) =
          -(A (w i) + B (w i)) := by
        rw [← inner_sub_right, inner_neg_left, inner_add_left]
      have hsum0 : 0 ≤ A (w i) + B (w i) := by linarith [(hall_ge i).1, (hall_ge i).2]
      refine ⟨by linarith, ?_⟩
      constructor
      · intro hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> linarith [hAa, hBa, hAc, hBc]
      · intro heq
        have hAi : A (w i) = 0 := by linarith [(hall_ge i).1, (hall_ge i).2]
        have hBi : B (w i) = 0 := by linarith [(hall_ge i).1, (hall_ge i).2]
        have hHb_i := hHb (w i) (subset_convexHull ℝ _ ⟨i, rfl⟩) hBi (by linarith)
        have hwi_eq : w i = (1 - C (w i)) • w a + C (w i) • w c := by
          have := hdecomp (w i)
          rw [hAi, hBi] at this
          simpa using this
        have hCi0 : 0 ≤ C (w i) := hHb_i.1
        have hCi1 : C (w i) ≤ 1 := by linarith [hHb_i.2.1]
        rcases eq_or_lt_of_le hCi0 with hC0 | hCp
        · rw [← hC0, sub_zero, one_smul, zero_smul, add_zero] at hwi_eq
          simp [hw.1 hwi_eq]
        · rcases eq_or_lt_of_le hCi1 with hC1 | hClt
          · rw [hC1, sub_self, zero_smul, one_smul, zero_add] at hwi_eq
            simp [hw.1 hwi_eq]
          · by_cases hia : i = a
            · simp [hia]
            · exact False.elim (not_openSegment_vertices hw hia hCp hClt hwi_eq)
  have hex_plus : ∃ x : Fin n, x ∉ f ∧ 0 < A (w x) ∧ 0 < B (w x) := by
    by_contra hno
    push Not at hno
    have hlt_one : ∀ i : Fin n, i ∉ ({b, d} : Finset (Fin n)) → A (w i) + B (w i) < 1 := by
      intro i hi
      by_cases hif : i ∈ f
      · simp only [f, Finset.mem_insert, Finset.mem_singleton] at hif
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hif with rfl | rfl | rfl | rfl
        · linarith [hAa, hBa]
        · exact absurd rfl hi.1
        · linarith [hAc, hBc]
        · exact absurd rfl hi.2
      · by_contra hge
        push Not at hge
        have hwi_minus : A (w i) < 0 ∨ B (w i) < 0 := by
          rcases hpart i hif with ⟨hAp, hBp⟩ | hm
          · exact False.elim (not_lt.mpr (hno i hif hAp) hBp)
          · exact hm
        rcases hwi_minus with hAn | hBn
        · let t : ℝ := 1 / (1 - A (w i))
          have ht0 : 0 < t := div_pos one_pos (by linarith)
          have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let z : Space := (1 - t) • w b + t • w i
          have hz_Q : z ∈ convexHull ℝ (Set.range w) :=
            convex_convexHull ℝ (Set.range w) (subset_convexHull ℝ (Set.range w) ⟨b, rfl⟩)
              (subset_convexHull ℝ (Set.range w) ⟨i, rfl⟩) (by linarith) ht0.le (by linarith)
          have hAz : A z = 0 := by
            rw [hA_comb, hAb]
            dsimp only [t]
            field_simp [(show 1 - A (w i) ≠ 0 by linarith)]
            ring
          have hBz_ge : 1 ≤ B z := by
            rw [hB_comb, hBb, mul_zero, zero_add]
            dsimp only [t]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
            linarith
          have hHd_z := hHd z hz_Q hAz (by linarith)
          have hBz_eq : B z = 1 := by linarith [hHd_z.1, hHd_z.2.1]
          have hCz_eq : C z = 0 := by linarith [hHd_z.1, hHd_z.2.1]
          have hz_wd : w d = z := by
            have h1 := hdecomp z
            rw [hAz, hBz_eq, hCz_eq] at h1
            simpa using h1.symm
          exact not_openSegment_vertices hw hbd_ne.symm ht0 ht1 hz_wd
        · let t : ℝ := 1 / (1 - B (w i))
          have ht0 : 0 < t := div_pos one_pos (by linarith)
          have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let z : Space := (1 - t) • w d + t • w i
          have hz_Q : z ∈ convexHull ℝ (Set.range w) :=
            convex_convexHull ℝ (Set.range w) (subset_convexHull ℝ (Set.range w) ⟨d, rfl⟩)
              (subset_convexHull ℝ (Set.range w) ⟨i, rfl⟩) (by linarith) ht0.le (by linarith)
          have hBz : B z = 0 := by
            rw [hB_comb, hBd]
            dsimp only [t]
            field_simp [(show 1 - B (w i) ≠ 0 by linarith)]
            ring
          have hAz_ge : 1 ≤ A z := by
            rw [hA_comb, hAd, mul_zero, zero_add]
            dsimp only [t]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
            linarith
          have hHb_z := hHb z hz_Q hBz (by linarith)
          have hAz_eq : A z = 1 := by linarith [hHb_z.1, hHb_z.2.1]
          have hCz_eq : C z = 0 := by linarith [hHb_z.1, hHb_z.2.1]
          have hz_wb : w b = z := by
            have h1 := hdecomp z
            rw [hAz_eq, hBz, hCz_eq] at h1
            simpa using h1.symm
          exact not_openSegment_vertices hw hbd_ne ht0 ht1 hz_wb
    apply hnbd
    refine ⟨hbd_ne, uA + uB, inner ℝ (uA + uB) (w a) + 1, ?_, fun i => ?_⟩
    · intro h0
      have h1 := congrArg (fun x => inner ℝ x (w b - w a)) h0
      rw [inner_zero_left, inner_add_left] at h1
      change A (w b) + B (w b) = 0 at h1
      linarith [hAb, hBb]
    · have hval : inner ℝ (uA + uB) (w i) = inner ℝ (uA + uB) (w a) + (A (w i) + B (w i)) := by
        have : inner ℝ (uA + uB) (w i - w a) = A (w i) + B (w i) := by
          rw [inner_add_left]
        rw [inner_sub_right] at this
        linarith
      by_cases hi : i ∈ ({b, d} : Finset (Fin n))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        have h1 : A (w i) + B (w i) = 1 := by
          rcases hi with rfl | rfl <;> linarith [hAb, hBb, hAd, hBd]
        exact ⟨by linarith, iff_of_true (by simp [hi]) (by linarith)⟩
      · have hlt := hlt_one i hi
        exact ⟨by linarith, ⟨fun hm => absurd hm hi, fun heq => by linarith⟩⟩
  obtain ⟨x, hx_notf, hx_A, hx_B⟩ := hex_plus
  obtain ⟨y, hy_notf, hy_minus⟩ := hex_minus
  have hwalk := hconn x y hx_notf hy_notf
  have hy_np : ¬ (0 < A (w y) ∧ 0 < B (w y)) := by
    rintro ⟨h1, h2⟩
    rcases hy_minus with h | h <;> linarith
  obtain ⟨p, q, ⟨hp_notf, hq_notf, hpq⟩, ⟨hpA, hpB⟩, hq_np⟩ :=
    reflTransGen_cross (P := fun r => 0 < A (w r) ∧ 0 < B (w r)) hwalk ⟨hx_A, hx_B⟩ hy_np
  have hq_minus : A (w q) < 0 ∨ B (w q) < 0 := by
    rcases hpart q hq_notf with hp | hm
    · exact absurd hp hq_np
    · exact hm
  have hhit : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ((1 - t) • w p + t • w q) ∈ convexHull ℝ (w '' (f : Set (Fin n))) := by
    have hseg_Q : ∀ t : ℝ, 0 < t → t < 1 →
        ((1 - t) • w p + t • w q) ∈ convexHull ℝ (Set.range w) := fun t ht0 ht1 =>
      convex_convexHull ℝ (Set.range w) (subset_convexHull ℝ (Set.range w) ⟨p, rfl⟩)
        (subset_convexHull ℝ (Set.range w) ⟨q, rfl⟩) (by linarith) ht0.le (by linarith)
    by_cases hAq : A (w q) < 0
    · by_cases hBq : B (w q) < 0
      · let tA : ℝ := A (w p) / (A (w p) - A (w q))
        let tB : ℝ := B (w p) / (B (w p) - B (w q))
        have hdA : 0 < A (w p) - A (w q) := by linarith
        have hdB : 0 < B (w p) - B (w q) := by linarith
        rcases le_or_gt tA tB with hle | hgt
        · have ht0 : 0 < tA := div_pos hpA hdA
          have ht1 : tA < 1 := (div_lt_one hdA).mpr (by linarith)
          refine ⟨tA, ht0, ht1, (hHd _ (hseg_Q tA ht0 ht1) ?_ ?_).2.2⟩
          · rw [hA_comb]; dsimp only [tA]; field_simp [hdA.ne']; ring
          · rw [hB_comb]
            have h1 : tA * (B (w p) - B (w q)) ≤ B (w p) := (le_div_iff₀ hdB).mp hle
            linarith
        · have ht0 : 0 < tB := div_pos hpB hdB
          have ht1 : tB < 1 := (div_lt_one hdB).mpr (by linarith)
          refine ⟨tB, ht0, ht1, (hHb _ (hseg_Q tB ht0 ht1) ?_ ?_).2.2⟩
          · rw [hB_comb]; dsimp only [tB]; field_simp [hdB.ne']; ring
          · rw [hA_comb]
            have h1 : tB * (A (w p) - A (w q)) ≤ A (w p) := (le_div_iff₀ hdA).mp hgt.le
            linarith
      · push Not at hBq
        let tA : ℝ := A (w p) / (A (w p) - A (w q))
        have hdA : 0 < A (w p) - A (w q) := by linarith
        have ht0 : 0 < tA := div_pos hpA hdA
        have ht1 : tA < 1 := (div_lt_one hdA).mpr (by linarith)
        refine ⟨tA, ht0, ht1, (hHd _ (hseg_Q tA ht0 ht1) ?_ ?_).2.2⟩
        · rw [hA_comb]; dsimp only [tA]; field_simp [hdA.ne']; ring
        · rw [hB_comb]; nlinarith only [ht0, ht1, hpB, hBq]
    · have hBq : B (w q) < 0 := hq_minus.resolve_left hAq
      push Not at hAq
      let tB : ℝ := B (w p) / (B (w p) - B (w q))
      have hdB : 0 < B (w p) - B (w q) := by linarith
      have ht0 : 0 < tB := div_pos hpB hdB
      have ht1 : tB < 1 := (div_lt_one hdB).mpr (by linarith)
      refine ⟨tB, ht0, ht1, (hHb _ (hseg_Q tB ht0 ht1) ?_ ?_).2.2⟩
      · rw [hB_comb]; dsimp only [tB]; field_simp [hdB.ne']; ring
      · rw [hA_comb]; nlinarith only [ht0, ht1, hpA, hAq]
  obtain ⟨t, _, _, hz_conv⟩ := hhit
  rcases hpq.2 with ⟨u_pq, b_pq, _, hf_pq⟩
  have hlt_f : ∀ r ∈ w '' (f : Set (Fin n)), inner ℝ u_pq r < b_pq := by
    rintro _ ⟨k, hk, rfl⟩
    apply lt_of_le_of_ne (hf_pq k).1
    intro heq
    have hk_pq := (hf_pq k).2.mpr heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_pq
    rcases hk_pq with rfl | rfl
    · exact hp_notf hk
    · exact hq_notf hk
  have hz_lt : inner ℝ u_pq ((1 - t) • w p + t • w q) < b_pq :=
    inner_lt_of_mem_convexHull_set hlt_f hz_conv
  have hz_eq : inner ℝ u_pq ((1 - t) • w p + t • w q) = b_pq := by
    simp only [inner_add_right, real_inner_smul_right,
      (hf_pq p).2.mp (by simp), (hf_pq q).2.mp (by simp)]
    ring
  linarith

lemma induced_nonsep_4cycle_is_facet {n : ℕ} {w : Fin n → Space} (hw : HasVertices w)
    {a b c d : Fin n}
    (hab_ne : a ≠ b) (hbc_ne : b ≠ c) (hcd_ne : c ≠ d) (hda_ne : d ≠ a)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d)
    (hab : Edge w a b) (hbc : Edge w b c) (hcd : Edge w c d) (hda : Edge w d a)
    (hnac : ¬ Edge w a c) (hnbd : ¬ Edge w b d)
    (hconn : ∀ x y : Fin n, x ∉ ({a, b, c, d} : Finset (Fin n)) →
      y ∉ ({a, b, c, d} : Finset (Fin n)) →
      Relation.ReflTransGen
        (fun p q => p ∉ ({a, b, c, d} : Finset (Fin n)) ∧
          q ∉ ({a, b, c, d} : Finset (Fin n)) ∧ Edge w p q) x y) :
    Facet w {a, b, c, d} := by
  by_cases hcop : w d - w a ∈ Submodule.span ℝ ({w b - w a, w c - w a} : Set Space)
  · exact induced_nonsep_4cycle_coplanar hw hab_ne hbc_ne hcd_ne hda_ne hac_ne hbd_ne
      hab hbc hcd hda hconn hcop
  · exact False.elim (induced_nonsep_4cycle_noncoplanar hw hab_ne hbc_ne hcd_ne hda_ne hac_ne hbd_ne
      hab hbc hcd hda hnac hnbd hconn hcop)

/-! ### Section 4: Every Edge Lies in Exactly Two Facets, and Every Facet Contains an Edge -/

lemma facet_has_edge {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {F : Finset (Fin n)} (hF : Facet z F) :
    ∃ i j : Fin n, i ∈ F ∧ j ∈ F ∧ Edge z i j := by
  classical
  have hcard : 2 ≤ F.card := by
    by_contra hlt
    push Not at hlt
    have hle1 : F.card ≤ 1 := by omega
    have h0 : Module.finrank ℝ (affineSpan ℝ (z '' (F : Set (Fin n)))).direction = 0 := by
      rcases F.eq_empty_or_nonempty with hEmp | ⟨i, hi⟩
      · simp [hEmp]
      · have hF_eq : F = {i} := by
          ext j
          simp only [Finset.mem_singleton]
          exact ⟨fun hj => Finset.card_le_one.mp hle1 j hj i hi, fun h => h ▸ hi⟩
        rw [hF_eq]
        simp [direction_affineSpan]
    have h2 := hF.2
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have hM : (F.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    omega
  obtain ⟨k, hk, he⟩ := exists_edge_in_face hz hF.1 hi hM
  exact ⟨i, k, hi, Finset.mem_of_mem_erase hk, he⟩

lemma edge_two_facets {n : ℕ} {z : Fin n → Space} (hz : HasVertices z)
    {i j : Fin n} (he : Edge z i j) :
    ∃ F₁ F₂ : Finset (Fin n), F₁ ≠ F₂ ∧
      Facet z F₁ ∧ i ∈ F₁ ∧ j ∈ F₁ ∧
      Facet z F₂ ∧ i ∈ F₂ ∧ j ∈ F₂ ∧
      ∀ F, Facet z F → i ∈ F → j ∈ F → F = F₁ ∨ F = F₂ := by
  classical
  rcases he with ⟨hij, u₀, b₀, hu₀_ne, hf₀⟩
  let d : Space := z j - z i
  have hd_ne : d ≠ 0 := fun h => hij (hz.1 (sub_eq_zero.mp h)).symm
  have hi_b₀ : inner ℝ u₀ (z i) = b₀ := (hf₀ i).2.mp (by simp)
  have hj_b₀ : inner ℝ u₀ (z j) = b₀ := (hf₀ j).2.mp (by simp)
  have hu₀_d : inner ℝ u₀ d = 0 := by
    rw [inner_sub_right, hj_b₀, hi_b₀, sub_self]
  obtain ⟨v₀, hv₀_ne, hv₀_d, hv₀_u₀⟩ := exists_orthogonal_to_pair d u₀
  have hd_u₀ : inner ℝ d u₀ = 0 := by rw [real_inner_comm]; exact hu₀_d
  have hd_v₀ : inner ℝ d v₀ = 0 := by rw [real_inner_comm]; exact hv₀_d
  have hu₀_v₀ : inner ℝ u₀ v₀ = 0 := by rw [real_inner_comm]; exact hv₀_u₀
  have hdd : 0 < inner ℝ d d :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hd_ne))
  have huu : 0 < inner ℝ u₀ u₀ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hu₀_ne))
  have hvv : 0 < inner ℝ v₀ v₀ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hv₀_ne))
  have hli3 : LinearIndependent ℝ ![d, u₀, v₀] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • d + g 1 • u₀ + g 2 • v₀ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have h0 : g 0 = 0 := by
      have h := congrArg (fun x => inner ℝ x d) hg'
      rw [inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hu₀_d, hv₀_d] at h
      nlinarith only [h, hdd]
    have h1 : g 1 = 0 := by
      have h := congrArg (fun x => inner ℝ x u₀) hg'
      rw [inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hd_u₀, hv₀_u₀] at h
      nlinarith only [h, huu]
    have h2 : g 2 = 0 := by
      have h := congrArg (fun x => inner ℝ x v₀) hg'
      rw [inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hd_v₀, hu₀_v₀] at h
      nlinarith only [h, hvv]
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  let bas : Module.Basis (Fin 3) ℝ Space :=
    basisOfLinearIndependentOfCardEqFinrank hli3 (by simp)
  have hdecomp_orth : ∀ u : Space, inner ℝ u d = 0 → ∃ α β : ℝ, u = α • u₀ + β • v₀ := by
    intro u hud
    have hsum := bas.sum_repr u
    rw [Fin.sum_univ_three] at hsum
    have hb0 : bas 0 = d := by simp [bas]
    have hb1 : bas 1 = u₀ := by simp [bas]
    have hb2 : bas 2 = v₀ := by simp [bas]
    rw [hb0, hb1, hb2] at hsum
    have hc0 : (bas.repr u) 0 = 0 := by
      have h := congrArg (fun x => inner ℝ x d) hsum
      rw [hud, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hu₀_d, hv₀_d] at h
      nlinarith only [h, hdd]
    rw [hc0, zero_smul, zero_add] at hsum
    exact ⟨(bas.repr u) 1, (bas.repr u) 2, hsum.symm⟩
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := not_const_on_vertices hz hu₀_ne b₀
    have hki : k ≠ i := fun h => hk (h ▸ hi_b₀)
    have hkj : k ≠ j := fun h => hk (h ▸ hj_b₀)
    exact ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩⟩
  have hS_neg : ∀ k ∈ S, inner ℝ u₀ (z k - z i) < 0 := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hlt : inner ℝ u₀ (z k) < b₀ :=
      lt_of_le_of_ne (hf₀ k).1 (fun eq => by
        have := (hf₀ k).2.mpr eq; simp [hki, hkj] at this)
    rw [inner_sub_right, hi_b₀]
    linarith
  let slope : Fin n → ℝ := fun k => inner ℝ v₀ (z k - z i) / (-inner ℝ u₀ (z k - z i))
  obtain ⟨kmax, hkmax_mem, hkmax⟩ := Finset.exists_max_image S slope hS_ne
  obtain ⟨kmin, hkmin_mem, hkmin⟩ := Finset.exists_min_image S slope hS_ne
  let lmax : ℝ := slope kmax
  let lmin : ℝ := slope kmin
  let u₁ : Space := v₀ + lmax • u₀
  let u₂ : Space := -v₀ + (-lmin) • u₀
  let F₁ : Finset (Fin n) := insert i (insert j (S.filter (fun k => slope k = lmax)))
  let F₂ : Finset (Fin n) := insert i (insert j (S.filter (fun k => slope k = lmin)))
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have h := congrArg (fun x => inner ℝ x v₀) h0
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, hu₀_v₀] at h
    nlinarith only [h, hvv]
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    have h := congrArg (fun x => inner ℝ x v₀) h0
    rw [inner_zero_left, inner_add_left, inner_neg_left, real_inner_smul_left, hu₀_v₀] at h
    nlinarith only [h, hvv]
  have hu₁_d : inner ℝ u₁ d = 0 := by
    simp only [u₁, inner_add_left, real_inner_smul_left, hv₀_d, hu₀_d]; ring
  have hu₂_d : inner ℝ u₂ d = 0 := by
    simp only [u₂, inner_add_left, inner_neg_left, real_inner_smul_left, hv₀_d, hu₀_d]; ring
  have hdiff₁ : ∀ k ∈ S, inner ℝ u₁ (z k) - inner ℝ u₁ (z i) =
      (-inner ℝ u₀ (z k - z i)) * (slope k - lmax) := by
    intro k hkS
    have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
    have hmul : (-inner ℝ u₀ (z k - z i)) * slope k = inner ℝ v₀ (z k - z i) := by
      dsimp only [slope]
      exact mul_div_cancel₀ _ hpos.ne'
    rw [← inner_sub_right]
    simp only [u₁, inner_add_left, real_inner_smul_left]
    linarith
  have hdiff₂ : ∀ k ∈ S, inner ℝ u₂ (z k) - inner ℝ u₂ (z i) =
      (-inner ℝ u₀ (z k - z i)) * (lmin - slope k) := by
    intro k hkS
    have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
    have hmul : (-inner ℝ u₀ (z k - z i)) * slope k = inner ℝ v₀ (z k - z i) := by
      dsimp only [slope]
      exact mul_div_cancel₀ _ hpos.ne'
    rw [← inner_sub_right]
    simp only [u₂, inner_add_left, inner_neg_left, real_inner_smul_left]
    linarith
  have hspec₁ : ∀ k, inner ℝ u₁ (z k) ≤ inner ℝ u₁ (z i) ∧
      (k ∈ F₁ ↔ inner ℝ u₁ (z k) = inner ℝ u₁ (z i)) := by
    intro k
    by_cases hki : k = i
    · rw [hki]; exact ⟨le_rfl, iff_of_true (by simp [F₁]) rfl⟩
    · by_cases hkj : k = j
      · rw [hkj]
        have heq : inner ℝ u₁ (z j) = inner ℝ u₁ (z i) := by
          have := hu₁_d; dsimp only [d] at this; rw [inner_sub_right] at this; linarith
        exact ⟨heq.le, iff_of_true (by simp [F₁]) heq⟩
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
        have hd1 := hdiff₁ k hkS
        have hle : slope k ≤ lmax := hkmax k hkS
        refine ⟨by nlinarith only [hd1, hpos, hle], ?_⟩
        constructor
        · intro hm
          simp only [F₁, Finset.mem_insert, hki, hkj, false_or, Finset.mem_filter] at hm
          rw [hm.2, sub_self, mul_zero] at hd1
          linarith
        · intro heq
          have hsl : slope k = lmax := by nlinarith only [hd1, hpos, heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hkS, hsl⟩))
  have hspec₂ : ∀ k, inner ℝ u₂ (z k) ≤ inner ℝ u₂ (z i) ∧
      (k ∈ F₂ ↔ inner ℝ u₂ (z k) = inner ℝ u₂ (z i)) := by
    intro k
    by_cases hki : k = i
    · rw [hki]; exact ⟨le_rfl, iff_of_true (by simp [F₂]) rfl⟩
    · by_cases hkj : k = j
      · rw [hkj]
        have heq : inner ℝ u₂ (z j) = inner ℝ u₂ (z i) := by
          have := hu₂_d; dsimp only [d] at this; rw [inner_sub_right] at this; linarith
        exact ⟨heq.le, iff_of_true (by simp [F₂]) heq⟩
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
        have hd2 := hdiff₂ k hkS
        have hle : lmin ≤ slope k := hkmin k hkS
        refine ⟨by nlinarith only [hd2, hpos, hle], ?_⟩
        constructor
        · intro hm
          simp only [F₂, Finset.mem_insert, hki, hkj, false_or, Finset.mem_filter] at hm
          rw [hm.2, sub_self, mul_zero] at hd2
          linarith
        · intro heq
          have hsl : slope k = lmin := by nlinarith only [hd2, hpos, heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hkS, hsl⟩))
  have hfinrank_face : ∀ (F : Finset (Fin n)) (u : Space) (b : ℝ), u ≠ 0 →
      (∀ k, inner ℝ u (z k) ≤ b ∧ (k ∈ F ↔ inner ℝ u (z k) = b)) →
      i ∈ F → j ∈ F → (∃ k ∈ S, k ∈ F) →
      Module.finrank ℝ (affineSpan ℝ (z '' (F : Set (Fin n)))).direction = 2 := by
    intro F u b hu hf hiF hjF ⟨k, hkS, hkF⟩
    have hkj : k ≠ j := Finset.ne_of_mem_erase hkS
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkS)
    have hli := edge_linearIndependent hz ⟨hij, u₀, b₀, hu₀_ne, hf₀⟩ hki hkj
    have hle1 : Submodule.span ℝ ({z j - z i, z k - z i} : Set Space) ≤
        (affineSpan ℝ (z '' (F : Set (Fin n)))).direction := by
      rw [Submodule.span_le]
      have hmem : ∀ r ∈ F, z r ∈ affineSpan ℝ (z '' (F : Set (Fin n))) := fun r hr =>
        subset_affineSpan ℝ _ ⟨r, hr, rfl⟩
      rintro x (rfl | rfl)
      · exact AffineSubspace.vsub_mem_direction (hmem j hjF) (hmem i hiF)
      · exact AffineSubspace.vsub_mem_direction (hmem k hkF) (hmem i hiF)
    have hle2 : (affineSpan ℝ (z '' (F : Set (Fin n)))).direction ≤
        (Submodule.span ℝ ({u} : Set Space))ᗮ := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro x ⟨_, ⟨r₁, hr₁, rfl⟩, _, ⟨r₂, hr₂, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only
      rw [vsub_eq_sub, inner_sub_right, (hf r₁).2.mp hr₁, (hf r₂).2.mp hr₂, sub_self]
    have hge : 2 ≤ Module.finrank ℝ (affineSpan ℝ (z '' (F : Set (Fin n)))).direction := by
      have h1 := Submodule.finrank_mono hle1
      rw [range_fin2, finrank_span_eq_card hli] at h1
      simpa using h1
    have hle : Module.finrank ℝ (affineSpan ℝ (z '' (F : Set (Fin n)))).direction ≤ 2 := by
      have h1 := Submodule.finrank_mono hle2
      rwa [finrank_orthogonal_span_singleton hu] at h1
    omega
  have hFac₁ : Facet z F₁ :=
    ⟨⟨u₁, inner ℝ u₁ (z i), hu₁_ne, hspec₁⟩,
     hfinrank_face F₁ u₁ (inner ℝ u₁ (z i)) hu₁_ne hspec₁ (by simp [F₁]) (by simp [F₁])
       ⟨kmax, hkmax_mem, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
         (Finset.mem_filter.mpr ⟨hkmax_mem, rfl⟩))⟩⟩
  have hFac₂ : Facet z F₂ :=
    ⟨⟨u₂, inner ℝ u₂ (z i), hu₂_ne, hspec₂⟩,
     hfinrank_face F₂ u₂ (inner ℝ u₂ (z i)) hu₂_ne hspec₂ (by simp [F₂]) (by simp [F₂])
       ⟨kmin, hkmin_mem, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
         (Finset.mem_filter.mpr ⟨hkmin_mem, rfl⟩))⟩⟩
  have hFne : F₁ ≠ F₂ := by
    intro heq
    have hkmax_F₂ : kmax ∈ F₂ := heq ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hkmax_mem, rfl⟩))
    have hki : kmax ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkmax_mem)
    have hkj : kmax ≠ j := Finset.ne_of_mem_erase hkmax_mem
    simp only [F₂, Finset.mem_insert, hki, hkj, false_or, Finset.mem_filter] at hkmax_F₂
    have hl_eq : lmax = lmin := hkmax_F₂.2
    obtain ⟨k, hk⟩ := not_const_on_vertices hz hu₁_ne (inner ℝ u₁ (z i))
    apply hk
    by_cases h1 : k = i
    · rw [h1]
    · by_cases h2 : k = j
      · rw [h2]
        have := hu₁_d; dsimp only [d] at this; rw [inner_sub_right] at this; linarith
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ k⟩⟩
        have hsl : slope k = lmax := le_antisymm (hkmax k hkS) (hl_eq ▸ hkmin k hkS)
        have hd1 := hdiff₁ k hkS
        rw [hsl, sub_self, mul_zero] at hd1
        linarith
  refine ⟨F₁, F₂, hFne, hFac₁, by simp [F₁], by simp [F₁], hFac₂, by simp [F₂], by simp [F₂], ?_⟩
  intro F hFac hiF hjF
  rcases hFac with ⟨⟨u, b, hu_ne, hf⟩, hrank⟩
  have hui : inner ℝ u (z i) = b := (hf i).2.mp hiF
  have huj : inner ℝ u (z j) = b := (hf j).2.mp hjF
  have hud : inner ℝ u d = 0 := by
    dsimp only [d]; rw [inner_sub_right, huj, hui, sub_self]
  obtain ⟨α, β, rfl⟩ := hdecomp_orth u hud
  have hex_S : ∃ k₀ ∈ S, k₀ ∈ F := by
    by_contra hno
    push Not at hno
    have hsub : F ⊆ {i, j} := by
      intro k hk
      by_contra hnij
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnij
      exact hno k (Finset.mem_erase.mpr ⟨hnij.2, Finset.mem_erase.mpr ⟨hnij.1, Finset.mem_univ k⟩⟩) hk
    have hle_span : (affineSpan ℝ (z '' (F : Set (Fin n)))).direction ≤
        Submodule.span ℝ ({d} : Set Space) := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro x ⟨_, ⟨r₁, hr₁, rfl⟩, _, ⟨r₂, hr₂, rfl⟩, rfl⟩
      have hr1 := hsub hr₁
      have hr2 := hsub hr₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr1 hr2
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      dsimp only
      rw [vsub_eq_sub]
      rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by dsimp [d]; rw [neg_one_smul, neg_sub]⟩
      · exact ⟨1, by dsimp [d]; rw [one_smul]⟩
      · exact ⟨0, by simp⟩
    have hle1 : Module.finrank ℝ (affineSpan ℝ (z '' (F : Set (Fin n)))).direction ≤ 1 := by
      have h1 := Submodule.finrank_mono hle_span
      rwa [finrank_span_singleton hd_ne] at h1
    omega
  obtain ⟨k₀, hk₀S, hk₀F⟩ := hex_S
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    subst hβ0
    rw [zero_smul, add_zero] at hu_ne hf hui
    have hα0 : α ≠ 0 := fun h => hu_ne (by simp [h])
    have hval := (hf k₀).2.mp hk₀F
    have hdiff : inner ℝ (α • u₀) (z k₀ - z i) = 0 := by
      rw [inner_sub_right, hval, hui, sub_self]
    rw [real_inner_smul_left] at hdiff
    have hneg := hS_neg k₀ hk₀S
    rcases mul_eq_zero.mp hdiff with h | h
    · exact hα0 h
    · linarith
  have hlin_comb : ∀ k ∈ S, inner ℝ (α • u₀ + β • v₀) (z k - z i) =
      (-inner ℝ u₀ (z k - z i)) * (β * slope k - α) := by
    intro k hkS
    have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
    have hmul : (-inner ℝ u₀ (z k - z i)) * slope k = inner ℝ v₀ (z k - z i) := by
      dsimp only [slope]
      exact mul_div_cancel₀ _ hpos.ne'
    simp only [inner_add_left, real_inner_smul_left]
    rw [← hmul]
    ring
  rcases lt_or_gt_of_ne hβ_ne with hβ_lt | hβ_gt
  · right
    have h_le : ∀ k ∈ S, β * slope k - α ≤ 0 := by
      intro k hkS
      have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
      have hle : inner ℝ (α • u₀ + β • v₀) (z k - z i) ≤ 0 := by
        rw [inner_sub_right, hui]; linarith [(hf k).1]
      have hl := hlin_comb k hkS
      nlinarith only [hpos, hle, hl]
    have h_eq0 : β * slope k₀ - α = 0 := by
      have hpos : 0 < -inner ℝ u₀ (z k₀ - z i) := neg_pos.mpr (hS_neg k₀ hk₀S)
      have heq : inner ℝ (α • u₀ + β • v₀) (z k₀ - z i) = 0 := by
        rw [inner_sub_right, (hf k₀).2.mp hk₀F, hui, sub_self]
      have hl := hlin_comb k₀ hk₀S
      nlinarith only [hpos, heq, hl]
    have hα_eq : α = β * lmin := by
      have h1 := h_le kmin hkmin_mem
      have h2 : lmin ≤ slope k₀ := hkmin k₀ hk₀S
      nlinarith only [h1, h2, h_eq0, hβ_lt]
    ext k
    by_cases hki : k = i
    · rw [hki]; simp [F₂, hiF]
    · by_cases hkj : k = j
      · rw [hkj]; simp [F₂, hjF]
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
        have h1 : inner ℝ (α • u₀ + β • v₀) (z k) - b =
            (-inner ℝ u₀ (z k - z i)) * (β * (slope k - lmin)) := by
          have hl := hlin_comb k hkS
          rw [inner_sub_right, hui] at hl
          rw [hl, hα_eq]
          ring
        rw [(hf k).2]
        simp only [F₂, Finset.mem_insert, hki, hkj, false_or, Finset.mem_filter, hkS, true_and]
        constructor
        · intro heq
          rw [heq, sub_self] at h1
          rcases mul_eq_zero.mp h1.symm with h | h
          · linarith
          · rcases mul_eq_zero.mp h with h | h <;> linarith
        · intro heq
          rw [heq, sub_self, mul_zero, mul_zero] at h1
          linarith
  · left
    have h_le : ∀ k ∈ S, β * slope k - α ≤ 0 := by
      intro k hkS
      have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
      have hle : inner ℝ (α • u₀ + β • v₀) (z k - z i) ≤ 0 := by
        rw [inner_sub_right, hui]; linarith [(hf k).1]
      have hl := hlin_comb k hkS
      nlinarith only [hpos, hle, hl]
    have h_eq0 : β * slope k₀ - α = 0 := by
      have hpos : 0 < -inner ℝ u₀ (z k₀ - z i) := neg_pos.mpr (hS_neg k₀ hk₀S)
      have heq : inner ℝ (α • u₀ + β • v₀) (z k₀ - z i) = 0 := by
        rw [inner_sub_right, (hf k₀).2.mp hk₀F, hui, sub_self]
      have hl := hlin_comb k₀ hk₀S
      nlinarith only [hpos, heq, hl]
    have hα_eq : α = β * lmax := by
      have h1 := h_le kmax hkmax_mem
      have h2 : slope k₀ ≤ lmax := hkmax k₀ hk₀S
      nlinarith only [h1, h2, h_eq0, hβ_gt]
    ext k
    by_cases hki : k = i
    · rw [hki]; simp [F₁, hiF]
    · by_cases hkj : k = j
      · rw [hkj]; simp [F₁, hjF]
      · have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
        have hpos : 0 < -inner ℝ u₀ (z k - z i) := neg_pos.mpr (hS_neg k hkS)
        have h1 : inner ℝ (α • u₀ + β • v₀) (z k) - b =
            (-inner ℝ u₀ (z k - z i)) * (β * (slope k - lmax)) := by
          have hl := hlin_comb k hkS
          rw [inner_sub_right, hui] at hl
          rw [hl, hα_eq]
          ring
        rw [(hf k).2]
        simp only [F₁, Finset.mem_insert, hki, hkj, false_or, Finset.mem_filter, hkS, true_and]
        constructor
        · intro heq
          rw [heq, sub_self] at h1
          rcases mul_eq_zero.mp h1.symm with h | h
          · linarith
          · rcases mul_eq_zero.mp h with h | h <;> linarith
        · intro heq
          rw [heq, sub_self, mul_zero, mul_zero] at h1
          linarith

end OMA.Sol466455R1H2R2H2

open OMA.S_mo_466455 OMA.Sol466455R1H2R2H2 in
theorem OMA.solution : OMA.R_mo_466455_R1_H2_R2.H2 := by
  intro n v w _ hv hw hedges hpara
  have h_vw : ∀ f, Facet v f → Facet w f := by
    intro f hf
    obtain ⟨a, b, c, d, rfl, hab, hbc, hcd, hda, hsum⟩ := hpara f hf
    obtain ⟨hab_ne, hbc_ne, hcd_ne, hda_ne, hac_ne, hbd_ne, hnac, hnbd⟩ :=
      parallelogram_props hv hab hbc hcd hda hsum
    have hconn_v := connected_compl_face hv hf.1
    have hconn_w : ∀ x y : Fin n, x ∉ ({a, b, c, d} : Finset (Fin n)) →
        y ∉ ({a, b, c, d} : Finset (Fin n)) →
        Relation.ReflTransGen
          (fun p q => p ∉ ({a, b, c, d} : Finset (Fin n)) ∧
            q ∉ ({a, b, c, d} : Finset (Fin n)) ∧ Edge w p q) x y := by
      intro x y hx hy
      exact reflTransGen_mono (fun p q ⟨hp, hq, he⟩ => ⟨hp, hq, (hedges p q).mp he⟩)
        (hconn_v x y hx hy)
    exact induced_nonsep_4cycle_is_facet hw hab_ne hbc_ne hcd_ne hda_ne hac_ne hbd_ne
      ((hedges a b).mp hab) ((hedges b c).mp hbc) ((hedges c d).mp hcd) ((hedges d a).mp hda)
      (fun h => hnac ((hedges a c).mpr h)) (fun h => hnbd ((hedges b d).mpr h)) hconn_w
  have h_wv : ∀ f, Facet w f → Facet v f := by
    intro f hf
    obtain ⟨i, j, hi, hj, he_w⟩ := facet_has_edge hw hf
    have he_v : Edge v i j := (hedges i j).mpr he_w
    obtain ⟨F₁, F₂, hFne, hF₁_v, hi₁, hj₁, hF₂_v, hi₂, hj₂, _⟩ := edge_two_facets hv he_v
    obtain ⟨G₁, G₂, _, _, _, _, _, _, _, hG_uniq⟩ := edge_two_facets hw he_w
    have hF₁_w : Facet w F₁ := h_vw F₁ hF₁_v
    have hF₂_w : Facet w F₂ := h_vw F₂ hF₂_v
    rcases hG_uniq F₁ hF₁_w hi₁ hj₁ with rfl | rfl <;>
      rcases hG_uniq F₂ hF₂_w hi₂ hj₂ with rfl | rfl
    · exact absurd rfl hFne
    · rcases hG_uniq f hf hi hj with rfl | rfl
      · exact hF₁_v
      · exact hF₂_v
    · rcases hG_uniq f hf hi hj with rfl | rfl
      · exact hF₂_v
      · exact hF₁_v
    · exact absurd rfl hFne
  exact fun f => ⟨h_vw f, h_wv f⟩
