import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1

-- Step LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.H2.R1
-- Credit: @ordinarybob

/-!
Proof of `OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1.H1`
(CDS-colorability of fat-hook two-rectangle Young diagrams with a single overhanging top row):

1. Konig's bipartite multigraph edge-coloring theorem proved directly by directed Kempe chains.
2. Concavity of the 5-term disjoint clique upper bound `M(k)` and existence of block color counts
   `(a_c, b_c, c_c)` summing to `M(c + 1) - M(c)`.
3. Three-stage detachment of block counts into a proper coloring of any two-rectangle Young diagram,
   applied here with `h = 1`, `w₂ = μ.rowLen 1`, `d = μ.rowLen 0 - μ.rowLen 1`, `b = μ.colLen 0 - 1`.
-/

namespace LatinTableauTwoRect

open SimpleGraph Finset BigOperators

/- ## Section 1: Konig's Bipartite Multigraph Edge-Coloring Theorem -/

private theorem konig_multigraph {U V E : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]
    {D : ℕ} (hD : 0 < D) (S : Finset E) (src : E → U) (dst : E → V)
    (hU : ∀ u : U, (S.filter fun e => src e = u).card ≤ D)
    (hV : ∀ v : V, (S.filter fun e => dst e = v).card ≤ D) :
    ∃ col : E → Fin D,
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → src e₁ = src e₂ → col e₁ ≠ col e₂) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → dst e₁ = dst e₂ → col e₁ ≠ col e₂) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hD⟩, by simp, by simp⟩
  | @insert e₀ S' he₀ ih =>
    have hU' : ∀ u : U, (S'.filter fun e => src e = u).card ≤ D := fun u =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀ S'))).trans (hU u)
    have hV' : ∀ v : V, (S'.filter fun e => dst e = v).card ≤ D := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert e₀ S'))).trans (hV v)
    obtain ⟨col, hcolU, hcolV⟩ := ih hU' hV'
    set u₀ := src e₀
    set v₀ := dst e₀
    have hltU : (S'.filter fun e => src e = u₀).card < D := by
      have h1 := hU u₀
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [he₀])] at h1
      omega
    have hltV : (S'.filter fun e => dst e = v₀).card < D := by
      have h1 := hV v₀
      rw [Finset.filter_insert, if_pos rfl, Finset.card_insert_of_notMem (by simp [he₀])] at h1
      omega
    have hexα : ∃ α : Fin D, ∀ e ∈ S', src e = u₀ → col e ≠ α := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (Fin D)) ⊆ (S'.filter fun e => src e = u₀).image col := by
        intro α _
        obtain ⟨e, he, hsu, hce⟩ := hno α
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsu⟩, hce⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hexβ : ∃ β : Fin D, ∀ e ∈ S', dst e = v₀ → col e ≠ β := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (Fin D)) ⊆ (S'.filter fun e => dst e = v₀).image col := by
        intro β _
        obtain ⟨e, he, hdv, hce⟩ := hno β
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hdv⟩, hce⟩
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨α, hα⟩ := hexα
    obtain ⟨β, hβ⟩ := hexβ
    let dstep : U ⊕ V → U ⊕ V → Prop := fun x y =>
      (∃ e ∈ S', col e = β ∧ x = Sum.inl (src e) ∧ y = Sum.inr (dst e)) ∨
      (∃ e ∈ S', col e = α ∧ x = Sum.inr (dst e) ∧ y = Sum.inl (src e))
    let comp : U ⊕ V → Prop := fun x => Relation.ReflTransGen dstep (Sum.inl u₀) x
    have hcomp_iff_β : ∀ e ∈ S', col e = β → (comp (Sum.inl (src e)) ↔ comp (Sum.inr (dst e))) := by
      intro e he hce
      constructor
      · intro h1
        exact Relation.ReflTransGen.tail h1 (Or.inl ⟨e, he, hce, rfl, rfl⟩)
      · intro h2
        rcases Relation.ReflTransGen.cases_tail h2 with heq | ⟨z, hz, hstep⟩
        · cases heq
        · rcases hstep with ⟨e', he', hce', rfl, hdv⟩ | ⟨e', _, _, _, hbad⟩
          · have hdv' : dst e = dst e' := Sum.inr.inj hdv
            have heeq : e = e' := by
              by_contra hne
              exact hcolV e he e' he' hne hdv' (hce.trans hce'.symm)
            rwa [heeq]
          · cases hbad
    have hcomp_iff_α : ∀ e ∈ S', col e = α → (comp (Sum.inl (src e)) ↔ comp (Sum.inr (dst e))) := by
      intro e he hce
      constructor
      · intro h1
        rcases Relation.ReflTransGen.cases_tail h1 with heq | ⟨z, hz, hstep⟩
        · exact absurd hce (hα e he (Sum.inl.inj heq))
        · rcases hstep with ⟨_, _, _, _, hbad⟩ | ⟨e', he', hce', rfl, hsu⟩
          · cases hbad
          · have hsu' : src e = src e' := Sum.inl.inj hsu
            have heeq : e = e' := by
              by_contra hne
              exact hcolU e he e' he' hne hsu' (hce.trans hce'.symm)
            rwa [heeq]
      · intro h2
        exact Relation.ReflTransGen.tail h2 (Or.inr ⟨e, he, hce, rfl, rfl⟩)
    have hnot_v0 : ¬ comp (Sum.inr v₀) := by
      intro h
      rcases Relation.ReflTransGen.cases_tail h with heq | ⟨z, _, hstep⟩
      · cases heq
      · rcases hstep with ⟨e, he, hce, _, hdv⟩ | ⟨_, _, _, _, hbad⟩
        · exact hβ e he (Sum.inr.inj hdv).symm hce
        · cases hbad
    let sw : Fin D → Fin D := fun c => if c = α then β else if c = β then α else c
    have hsw_invol : ∀ c, sw (sw c) = c := by
      intro c
      dsimp only [sw]
      by_cases h1 : c = α
      · subst h1; by_cases hαβ : β = c <;> simp [hαβ]
      · by_cases h2 : c = β
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hsw_inj : Function.Injective sw := Function.LeftInverse.injective hsw_invol
    let col1 : E → Fin D := fun e => if comp (Sum.inl (src e)) then sw (col e) else col e
    have hcol1_v : ∀ e ∈ S', col1 e = if comp (Sum.inr (dst e)) then sw (col e) else col e := by
      intro e he
      dsimp only [col1, sw]
      by_cases hcα : col e = α
      · rw [if_pos hcα, hcomp_iff_α e he hcα]
      · by_cases hcβ : col e = β
        · rw [if_neg hcα, if_pos hcβ, hcomp_iff_β e he hcβ]
        · rw [if_neg hcα, if_neg hcβ]
          split_ifs <;> rfl
    have hβ_u0 : ∀ e ∈ S', src e = u₀ → col1 e ≠ β := by
      intro e he hsu
      have hcu : comp (Sum.inl (src e)) := hsu.symm ▸ Relation.ReflTransGen.refl
      dsimp only [col1]
      rw [if_pos hcu]
      dsimp only [sw]
      by_cases hcα : col e = α
      · exact absurd hcα (hα e he hsu)
      · rw [if_neg hcα]
        by_cases hcβ : col e = β
        · rw [if_pos hcβ]
          intro hαβ
          rw [hαβ] at hcα
          exact hcα hcβ
        · rw [if_neg hcβ]
          exact hcβ
    have hβ_v0 : ∀ e ∈ S', dst e = v₀ → col1 e ≠ β := by
      intro e he hdv
      rw [hcol1_v e he, hdv, if_neg hnot_v0]
      exact hβ e he hdv
    refine ⟨Function.update col1 e₀ β, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne hsrc
      rcases Finset.mem_insert.mp he₁ with rfl | he₁'
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact absurd rfl hne
        · rw [Function.update_self, Function.update_of_ne hne.symm]
          exact (hβ_u0 e₂ he₂' hsrc.symm).symm
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · rw [Function.update_self, Function.update_of_ne hne]
          exact hβ_u0 e₁ he₁' hsrc
        · rw [Function.update_of_ne (by rintro rfl; exact he₀ he₁'),
            Function.update_of_ne (by rintro rfl; exact he₀ he₂')]
          dsimp only [col1]
          rw [hsrc]
          split_ifs
          · exact fun h => hcolU e₁ he₁' e₂ he₂' hne hsrc (hsw_inj h)
          · exact hcolU e₁ he₁' e₂ he₂' hne hsrc
    · intro e₁ he₁ e₂ he₂ hne hdst
      rcases Finset.mem_insert.mp he₁ with rfl | he₁'
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact absurd rfl hne
        · rw [Function.update_self, Function.update_of_ne hne.symm]
          exact (hβ_v0 e₂ he₂' hdst.symm).symm
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · rw [Function.update_self, Function.update_of_ne hne]
          exact hβ_v0 e₁ he₁' hdst
        · rw [Function.update_of_ne (by rintro rfl; exact he₀ he₁'),
            Function.update_of_ne (by rintro rfl; exact he₀ he₂')]
          rw [hcol1_v e₁ he₁', hcol1_v e₂ he₂', hdst]
          split_ifs
          · exact fun h => hcolV e₁ he₁' e₂ he₂' hne hdst (hsw_inj h)
          · exact hcolV e₁ he₁' e₂ he₂' hne hdst

/- ## Section 2: Upper Bound `M(k)`, Concavity, and Per-Color Block Counts -/

private def U1 (h w₂ d b k : ℕ) : ℕ := h * min k (w₂ + d) + b * min k w₂
private def U2 (h w₂ d b k : ℕ) : ℕ := w₂ * min k (h + b) + d * min k h
private def U3 (h w₂ d b k : ℕ) : ℕ := h * min k (w₂ + d) + w₂ * min k b
private def U4 (h w₂ d b k : ℕ) : ℕ := w₂ * min k (h + b) + h * min k d
private def U5 (h w₂ d b k : ℕ) : ℕ :=
  h * w₂ + min (k * h) (min (k * d) (h * d)) + min (k * b) (min (k * w₂) (b * w₂))

private def Mfn (h w₂ d b k : ℕ) : ℕ :=
  min (U1 h w₂ d b k) (min (U2 h w₂ d b k) (min (U3 h w₂ d b k) (min (U4 h w₂ d b k) (U5 h w₂ d b k))))

private lemma min_mul_concave (a L k : ℕ) :
    a * min (k + 2) L + a * min k L ≤ 2 * (a * min (k + 1) L) := by
  have h1 : min (k + 2) L + min k L ≤ 2 * min (k + 1) L := by omega
  calc a * min (k + 2) L + a * min k L
      = a * (min (k + 2) L + min k L) := by ring
    _ ≤ a * (2 * min (k + 1) L) := Nat.mul_le_mul_left a h1
    _ = 2 * (a * min (k + 1) L) := by ring

private lemma rect_min_concave (a L k : ℕ) :
    min ((k + 2) * a) (min ((k + 2) * L) (a * L)) + min (k * a) (min (k * L) (a * L)) ≤
      2 * min ((k + 1) * a) (min ((k + 1) * L) (a * L)) := by
  have heq : ∀ t : ℕ, min (t * a) (min (t * L) (a * L)) = min a L * min t (max a L) := by
    intro t
    by_cases hal : a ≤ L
    · rw [min_eq_left hal, max_eq_right hal]
      have h1 : t * a ≤ t * L := Nat.mul_le_mul_left t hal
      have h2 : min (t * a) (min (t * L) (a * L)) = min (t * a) (a * L) := by omega
      rw [h2]
      by_cases ht : t ≤ L
      · rw [min_eq_left ht, min_eq_left ((Nat.mul_le_mul_right a ht).trans_eq (mul_comm _ _)), mul_comm]
      · have hLt : L ≤ t := by omega
        have hmul : a * L ≤ t * a := (mul_comm a L).le.trans (Nat.mul_le_mul_right a hLt)
        rw [min_eq_right hmul, min_eq_right hLt]
    · have hLa : L ≤ a := by omega
      rw [min_eq_right hLa, max_eq_left hLa]
      have h1 : t * L ≤ t * a := Nat.mul_le_mul_left t hLa
      have h2 : min (t * a) (min (t * L) (a * L)) = min (t * L) (a * L) := by omega
      rw [h2]
      by_cases ht : t ≤ a
      · rw [min_eq_left ht, min_eq_left (Nat.mul_le_mul_right L ht), mul_comm]
      · have hat : a ≤ t := by omega
        rw [min_eq_right (Nat.mul_le_mul_right L hat), min_eq_right hat, mul_comm]
  rw [heq (k + 2), heq k, heq (k + 1)]
  exact min_mul_concave (min a L) (max a L) k

private lemma Mfn_mono (h w₂ d b : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Mfn h w₂ d b k₁ ≤ Mfn h w₂ d b k₂ := by
  unfold Mfn U1 U2 U3 U4 U5
  gcongr

private lemma Mfn_zero (h w₂ d b : ℕ) : Mfn h w₂ d b 0 = 0 := by
  unfold Mfn U1 U2 U3 U4 U5
  simp

private lemma Mfn_full (h w₂ d b k : ℕ) (hk : max (w₂ + d) (h + b) ≤ k) :
    Mfn h w₂ d b k = h * w₂ + h * d + b * w₂ := by
  have hk1 : w₂ + d ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : h + b ≤ k := le_trans (le_max_right _ _) hk
  have hU1 : U1 h w₂ d b k = h * w₂ + h * d + b * w₂ := by
    unfold U1
    rw [min_eq_right hk1, min_eq_right (by omega : w₂ ≤ k)]
    ring
  have hU2 : U2 h w₂ d b k = h * w₂ + h * d + b * w₂ := by
    unfold U2
    rw [min_eq_right hk2, min_eq_right (by omega : h ≤ k)]
    ring
  have hU3 : U3 h w₂ d b k = h * w₂ + h * d + b * w₂ := by
    unfold U3
    rw [min_eq_right hk1, min_eq_right (by omega : b ≤ k)]
    ring
  have hU4 : U4 h w₂ d b k = h * w₂ + h * d + b * w₂ := by
    unfold U4
    rw [min_eq_right hk2, min_eq_right (by omega : d ≤ k)]
    ring
  have hU5 : U5 h w₂ d b k = h * w₂ + h * d + b * w₂ := by
    unfold U5
    have hb1 : h * d ≤ k * h := (mul_comm h d).le.trans (Nat.mul_le_mul_right h (by omega : d ≤ k))
    have hb2 : h * d ≤ k * d := Nat.mul_le_mul_right d (by omega : h ≤ k)
    have hc1 : b * w₂ ≤ k * b := (mul_comm b w₂).le.trans (Nat.mul_le_mul_right b (by omega : w₂ ≤ k))
    have hc2 : b * w₂ ≤ k * w₂ := Nat.mul_le_mul_right w₂ (by omega : b ≤ k)
    omega
  unfold Mfn
  rw [hU1, hU2, hU3, hU4, hU5]
  simp

private lemma Mfn_concave (h w₂ d b k : ℕ) :
    Mfn h w₂ d b (k + 2) + Mfn h w₂ d b k ≤ 2 * Mfn h w₂ d b (k + 1) := by
  have c1 : U1 h w₂ d b (k + 2) + U1 h w₂ d b k ≤ 2 * U1 h w₂ d b (k + 1) := by
    unfold U1
    have := min_mul_concave h (w₂ + d) k
    have := min_mul_concave b w₂ k
    omega
  have c2 : U2 h w₂ d b (k + 2) + U2 h w₂ d b k ≤ 2 * U2 h w₂ d b (k + 1) := by
    unfold U2
    have := min_mul_concave w₂ (h + b) k
    have := min_mul_concave d h k
    omega
  have c3 : U3 h w₂ d b (k + 2) + U3 h w₂ d b k ≤ 2 * U3 h w₂ d b (k + 1) := by
    unfold U3
    have := min_mul_concave h (w₂ + d) k
    have := min_mul_concave w₂ b k
    omega
  have c4 : U4 h w₂ d b (k + 2) + U4 h w₂ d b k ≤ 2 * U4 h w₂ d b (k + 1) := by
    unfold U4
    have := min_mul_concave w₂ (h + b) k
    have := min_mul_concave h d k
    omega
  have c5 : U5 h w₂ d b (k + 2) + U5 h w₂ d b k ≤ 2 * U5 h w₂ d b (k + 1) := by
    unfold U5
    have := rect_min_concave h d k
    have := rect_min_concave b w₂ k
    omega
  unfold Mfn
  omega

private lemma delta_anti (h w₂ d b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    Mfn h w₂ d b (j + 1) - Mfn h w₂ d b j ≤ Mfn h w₂ d b (i + 1) - Mfn h w₂ d b i := by
  induction hij with
  | refl => exact le_refl _
  | @step m hm ih =>
    have hc := Mfn_concave h w₂ d b m
    have h1 := Mfn_mono h w₂ d b (show m ≤ m + 1 by omega)
    have h2 := Mfn_mono h w₂ d b (show m + 1 ≤ m + 2 by omega)
    change Mfn h w₂ d b (m + 2) - Mfn h w₂ d b (m + 1) ≤ Mfn h w₂ d b (i + 1) - Mfn h w₂ d b i
    omega

private lemma sum_delta_eq (h w₂ d b t : ℕ) :
    ∑ c ∈ Finset.range t, (Mfn h w₂ d b (c + 1) - Mfn h w₂ d b c) = Mfn h w₂ d b t := by
  induction t with
  | zero => simp [Mfn_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have hle := Mfn_mono h w₂ d b (show t ≤ t + 1 by omega)
    omega

private lemma anti_sub_sum_eq {f : ℕ → ℕ} (hanti : ∀ i j, i ≤ j → f j ≤ f i) (K v : ℕ) :
    ∃ t ≤ K, ∑ c ∈ Finset.range K, (f c - v) = (∑ c ∈ Finset.range t, f c) - t * v := by
  induction K with
  | zero => exact ⟨0, le_refl 0, by simp⟩
  | succ K ih =>
    by_cases hv : v ≤ f K
    · refine ⟨K + 1, le_refl _, ?_⟩
      have hall : ∀ c < K + 1, v ≤ f c := fun c hc => hv.trans (hanti c K (by omega))
      have hadd : (∑ c ∈ Finset.range (K + 1), (f c - v)) + (K + 1) * v =
          ∑ c ∈ Finset.range (K + 1), f c := by
        calc (∑ c ∈ Finset.range (K + 1), (f c - v)) + (K + 1) * v
            = ∑ c ∈ Finset.range (K + 1), ((f c - v) + v) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ = ∑ c ∈ Finset.range (K + 1), f c := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have := hall c (Finset.mem_range.mp hc); omega
      omega
    · obtain ⟨t, ht, hsum⟩ := ih
      refine ⟨t, by omega, ?_⟩
      rw [Finset.sum_range_succ, Nat.sub_eq_zero_of_le (by omega), add_zero, hsum]

private lemma anti_min_sum_eq {f : ℕ → ℕ} (hanti : ∀ i j, i ≤ j → f j ≤ f i) (K v : ℕ) :
    ∃ t ≤ K, ∑ c ∈ Finset.range K, min v (f c) =
      t * v + (∑ c ∈ Finset.range K, f c) - (∑ c ∈ Finset.range t, f c) := by
  induction K with
  | zero => exact ⟨0, le_refl 0, by simp⟩
  | succ K ih =>
    by_cases hv : v ≤ f K
    · refine ⟨K + 1, le_refl _, ?_⟩
      have hall : ∀ c < K + 1, min v (f c) = v := fun c hc =>
        min_eq_left (hv.trans (hanti c K (by omega)))
      have h1 : ∑ c ∈ Finset.range (K + 1), min v (f c) = (K + 1) * v := by
        rw [Finset.sum_congr rfl (fun c hc => hall c (Finset.mem_range.mp hc)),
          Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · obtain ⟨t, ht, hsum⟩ := ih
      refine ⟨t, by omega, ?_⟩
      rw [Finset.sum_range_succ, min_eq_right (by omega), hsum, Finset.sum_range_succ]
      have hle : ∑ c ∈ Finset.range t, f c ≤ ∑ c ∈ Finset.range K, f c :=
        Finset.sum_le_sum_of_subset (Finset.range_mono ht)
      omega

private lemma sum_update_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (x : α) (y : ℕ) :
    (∑ c : α, Function.update f x y c) + f x = (∑ c : α, f c) + y := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ x), Finset.sdiff_singleton_eq_erase]
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)
  omega

private lemma exists_block_counts_aux {K : ℕ} (Δ blo bhi clo chi : Fin K → ℕ) (TB TC : ℕ)
    (h1 : ∀ c, blo c ≤ bhi c) (h2 : ∀ c, clo c ≤ chi c)
    (h3 : ∀ c, bhi c + clo c ≤ Δ c) (h4 : ∀ c, blo c + chi c ≤ Δ c)
    (hTB1 : ∑ c, blo c ≤ TB) (hTB2 : TB ≤ ∑ c, bhi c)
    (hTC1 : ∑ c, clo c ≤ TC) (hTC2 : TC ≤ ∑ c, chi c)
    (hsum : TB + TC ≤ ∑ c, min (bhi c + chi c) (Δ c)) :
    ∃ b' c' : Fin K → ℕ,
      (∀ c, blo c ≤ b' c ∧ b' c ≤ bhi c) ∧
      (∀ c, clo c ≤ c' c ∧ c' c ≤ chi c) ∧
      (∀ c, b' c + c' c ≤ Δ c) ∧
      ∑ c, b' c = TB ∧ ∑ c, c' c = TC := by
  classical
  -- Step 1: raise b' from blo to hit ∑ b' = TB
  have hexB : ∃ b' : Fin K → ℕ, (∀ c, blo c ≤ b' c ∧ b' c ≤ bhi c) ∧ ∑ c, b' c = TB := by
    suffices ∀ m, ∀ b' : Fin K → ℕ,
        (∀ c, blo c ≤ b' c ∧ b' c ≤ bhi c) → ∑ c, b' c + m = TB →
        ∃ b'' : Fin K → ℕ, (∀ c, blo c ≤ b'' c ∧ b'' c ≤ bhi c) ∧ ∑ c, b'' c = TB by
      exact this (TB - ∑ c, blo c) blo (fun c => ⟨le_refl _, h1 c⟩) (by omega)
    intro m
    induction m with
    | zero => intro b' hb' hs; exact ⟨b', hb', by omega⟩
    | succ m ih =>
      intro b' hb' hs
      have hex : ∃ c₀, b' c₀ < bhi c₀ := by
        by_contra hno
        push Not at hno
        have heq : ∑ c, b' c = ∑ c, bhi c := Finset.sum_congr rfl fun c _ => le_antisymm (hb' c).2 (hno c)
        omega
      obtain ⟨c₀, hc₀⟩ := hex
      let b'' := Function.update b' c₀ (b' c₀ + 1)
      have hb'' : ∀ c, blo c ≤ b'' c ∧ b'' c ≤ bhi c := by
        intro c
        by_cases h : c = c₀
        · subst h; simp only [b'', Function.update_self]; have := hb' c; omega
        · simp only [b'', Function.update_of_ne h]; exact hb' c
      have hsum' : ∑ c, b'' c = ∑ c, b' c + 1 := by
        have := sum_update_eq b' c₀ (b' c₀ + 1)
        dsimp only [b'']; omega
      exact ih b'' hb'' (by omega)
  obtain ⟨b0, hb0, hb0_sum⟩ := hexB
  -- Step 2: raise c' from clo to hit ∑ c' = TC using augmenting swaps
  suffices ∀ m, ∀ b' c' : Fin K → ℕ,
      (∀ c, blo c ≤ b' c ∧ b' c ≤ bhi c) →
      (∀ c, clo c ≤ c' c ∧ c' c ≤ chi c) →
      (∀ c, b' c + c' c ≤ Δ c) →
      ∑ c, b' c = TB → ∑ c, c' c + m = TC →
      ∃ b'' c'' : Fin K → ℕ,
        (∀ c, blo c ≤ b'' c ∧ b'' c ≤ bhi c) ∧
        (∀ c, clo c ≤ c'' c ∧ c'' c ≤ chi c) ∧
        (∀ c, b'' c + c'' c ≤ Δ c) ∧
        ∑ c, b'' c = TB ∧ ∑ c, c'' c = TC by
    exact this (TC - ∑ c, clo c) b0 clo hb0 (fun c => ⟨le_refl _, h2 c⟩)
      (fun c => (Nat.add_le_add_right (hb0 c).2 (clo c)).trans (h3 c)) hb0_sum (by omega)
  intro m
  induction m with
  | zero => intro b' c' hb' hc' hbc hsb hsc; exact ⟨b', c', hb', hc', hbc, hsb, by omega⟩
  | succ m ih =>
    intro b' c' hb' hc' hbc hsb hsc
    by_cases hdir : ∃ c₀, c' c₀ < chi c₀ ∧ b' c₀ + c' c₀ < Δ c₀
    · obtain ⟨c₀, hc₀, hlt⟩ := hdir
      let c'' := Function.update c' c₀ (c' c₀ + 1)
      have hc'' : ∀ c, clo c ≤ c'' c ∧ c'' c ≤ chi c := by
        intro c
        by_cases h : c = c₀
        · subst h; simp only [c'', Function.update_self]; have := hc' c; omega
        · simp only [c'', Function.update_of_ne h]; exact hc' c
      have hbc'' : ∀ c, b' c + c'' c ≤ Δ c := by
        intro c
        by_cases h : c = c₀
        · subst h; simp only [c'', Function.update_self]; omega
        · simp only [c'', Function.update_of_ne h]; exact hbc c
      have hsc' : ∑ c, c'' c = ∑ c, c' c + 1 := by
        have := sum_update_eq c' c₀ (c' c₀ + 1)
        dsimp only [c'']; omega
      exact ih b' c'' hb' hc'' hbc'' hsb (by omega)
    · push Not at hdir
      have hex1 : ∃ c₁, c' c₁ < chi c₁ := by
        by_contra hno
        push Not at hno
        have heq : ∑ c, c' c = ∑ c, chi c := Finset.sum_congr rfl fun c _ => le_antisymm (hc' c).2 (hno c)
        omega
      obtain ⟨c₁, hc₁⟩ := hex1
      have htight1 : b' c₁ + c' c₁ = Δ c₁ := le_antisymm (hbc c₁) (hdir c₁ hc₁)
      have hb1_gt : blo c₁ < b' c₁ := by have := h4 c₁; omega
      have hex2 : ∃ c₂, b' c₂ < bhi c₂ ∧ b' c₂ + c' c₂ < Δ c₂ := by
        by_contra hno
        push Not at hno
        have hge : ∀ c, min (bhi c + chi c) (Δ c) ≤ b' c + c' c := by
          intro c
          by_cases hc : c' c < chi c
          · have := hdir c hc; omega
          · have hce : c' c = chi c := le_antisymm (hc' c).2 (by omega)
            by_cases hb : b' c < bhi c
            · have := hno c hb; omega
            · have hbe : b' c = bhi c := le_antisymm (hb' c).2 (by omega)
              omega
        have htot : ∑ c, min (bhi c + chi c) (Δ c) ≤ ∑ c, (b' c + c' c) :=
          Finset.sum_le_sum fun c _ => hge c
        rw [Finset.sum_add_distrib, hsb] at htot
        omega
      obtain ⟨c₂, hb₂, hlt₂⟩ := hex2
      have hne12 : c₁ ≠ c₂ := by intro h; subst h; omega
      let b'' := Function.update (Function.update b' c₁ (b' c₁ - 1)) c₂ (b' c₂ + 1)
      let c'' := Function.update c' c₁ (c' c₁ + 1)
      have hb'' : ∀ c, blo c ≤ b'' c ∧ b'' c ≤ bhi c := by
        intro c
        by_cases h2c : c = c₂
        · subst h2c; simp only [b'', Function.update_self]; have := hb' c; omega
        · by_cases h1c : c = c₁
          · subst h1c
            simp only [b'', Function.update_of_ne hne12, Function.update_self]
            have := hb' c; omega
          · simp only [b'', Function.update_of_ne h2c, Function.update_of_ne h1c]; exact hb' c
      have hc'' : ∀ c, clo c ≤ c'' c ∧ c'' c ≤ chi c := by
        intro c
        by_cases h1c : c = c₁
        · subst h1c; simp only [c'', Function.update_self]; have := hc' c; omega
        · simp only [c'', Function.update_of_ne h1c]; exact hc' c
      have hbc'' : ∀ c, b'' c + c'' c ≤ Δ c := by
        intro c
        by_cases h2c : c = c₂
        · subst h2c
          simp only [b'', c'', Function.update_self, Function.update_of_ne hne12.symm]
          omega
        · by_cases h1c : c = c₁
          · subst h1c
            simp only [b'', c'', Function.update_of_ne hne12, Function.update_self]
            omega
          · simp only [b'', c'', Function.update_of_ne h2c, Function.update_of_ne h1c]
            exact hbc c
      have hsb' : ∑ c, b'' c = TB := by
        let bmid := Function.update b' c₁ (b' c₁ - 1)
        have hmid_eq : bmid c₂ = b' c₂ := Function.update_of_ne hne12.symm _ _
        have hs1 : ∑ c, bmid c + 1 = ∑ c, b' c := by
          have := sum_update_eq b' c₁ (b' c₁ - 1)
          dsimp only [bmid]; omega
        have hs2 : ∑ c, b'' c = ∑ c, bmid c + 1 := by
          have hbb : b'' = Function.update bmid c₂ (b' c₂ + 1) := rfl
          rw [hbb]
          have := sum_update_eq bmid c₂ (b' c₂ + 1)
          rw [hmid_eq] at this; omega
        omega
      have hsc' : ∑ c, c'' c = ∑ c, c' c + 1 := by
        have := sum_update_eq c' c₁ (c' c₁ + 1)
        dsimp only [c'']; omega
      exact ih b'' c'' hb'' hc'' hbc'' hsb' (by omega)

private lemma exists_block_counts (h w₂ d b : ℕ) (hh : 1 ≤ h) (hw₂ : 1 ≤ w₂) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    let K := max (w₂ + d) (h + b)
    ∃ a b' c' : Fin K → ℕ,
      (∀ c : Fin K, a c + b' c + c' c = Mfn h w₂ d b (c.val + 1) - Mfn h w₂ d b c.val) ∧
      (∀ c : Fin K, a c + b' c ≤ h ∧ a c + c' c ≤ w₂ ∧ b' c ≤ d ∧ c' c ≤ b) ∧
      (∑ c : Fin K, a c = h * w₂) ∧ (∑ c : Fin K, b' c = h * d) ∧ (∑ c : Fin K, c' c = b * w₂) := by
  intro K
  let Δn : ℕ → ℕ := fun k => Mfn h w₂ d b (k + 1) - Mfn h w₂ d b k
  have hanti : ∀ i j, i ≤ j → Δn j ≤ Δn i := fun i j hij => delta_anti h w₂ d b hij
  have hΔ0_U1 : Δn 0 ≤ h + b := by
    have : Mfn h w₂ d b 1 ≤ U1 h w₂ d b 1 := min_le_left _ _
    unfold U1 at this; simp only [Mfn_zero, Δn, Nat.zero_add, Nat.sub_zero] at this ⊢
    have h1 : h * min 1 (w₂ + d) ≤ h := (Nat.mul_le_mul_left h (min_le_left _ _)).trans_eq (mul_one h)
    have h2 : b * min 1 w₂ ≤ b := (Nat.mul_le_mul_left b (min_le_left _ _)).trans_eq (mul_one b)
    omega
  have hΔ0_U2 : Δn 0 ≤ w₂ + d := by
    have : Mfn h w₂ d b 1 ≤ U2 h w₂ d b 1 := (min_le_right _ _).trans (min_le_left _ _)
    unfold U2 at this; simp only [Mfn_zero, Δn, Nat.zero_add, Nat.sub_zero] at this ⊢
    have h1 : w₂ * min 1 (h + b) ≤ w₂ := (Nat.mul_le_mul_left w₂ (min_le_left _ _)).trans_eq (mul_one w₂)
    have h2 : d * min 1 h ≤ d := (Nat.mul_le_mul_left d (min_le_left _ _)).trans_eq (mul_one d)
    omega
  have hΔ0_U3 : Δn 0 ≤ h + w₂ := by
    have : Mfn h w₂ d b 1 ≤ U3 h w₂ d b 1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    unfold U3 at this; simp only [Mfn_zero, Δn, Nat.zero_add, Nat.sub_zero] at this ⊢
    have h1 : h * min 1 (w₂ + d) ≤ h := (Nat.mul_le_mul_left h (min_le_left _ _)).trans_eq (mul_one h)
    have h2 : w₂ * min 1 b ≤ w₂ := (Nat.mul_le_mul_left w₂ (min_le_left _ _)).trans_eq (mul_one w₂)
    omega
  have hΔ_le : ∀ k, Δn k ≤ h + b ∧ Δn k ≤ w₂ + d ∧ Δn k ≤ h + w₂ := fun k =>
    ⟨(hanti 0 k (Nat.zero_le k)).trans hΔ0_U1,
     (hanti 0 k (Nat.zero_le k)).trans hΔ0_U2,
     (hanti 0 k (Nat.zero_le k)).trans hΔ0_U3⟩
  let Δ : Fin K → ℕ := fun c => Δn c.val
  let blo : Fin K → ℕ := fun c => Δ c - w₂
  let bhi : Fin K → ℕ := fun c => min (min h d) (Δ c)
  let clo : Fin K → ℕ := fun c => Δ c - h
  let chi : Fin K → ℕ := fun c => min (min w₂ b) (Δ c)
  have hM_K : Mfn h w₂ d b K = h * w₂ + h * d + b * w₂ := Mfn_full h w₂ d b K (le_refl _)
  have hsum_Δ : ∑ c ∈ Finset.range K, Δn c = h * w₂ + h * d + b * w₂ := by
    rw [sum_delta_eq, hM_K]
  have h1 : ∀ c, blo c ≤ bhi c := fun c => by
    have := hΔ_le c.val; dsimp only [blo, bhi, Δ]; omega
  have h2 : ∀ c, clo c ≤ chi c := fun c => by
    have := hΔ_le c.val; dsimp only [clo, chi, Δ]; omega
  have h3 : ∀ c, bhi c + clo c ≤ Δ c := fun c => by
    dsimp only [bhi, clo]; omega
  have h4 : ∀ c, blo c + chi c ≤ Δ c := fun c => by
    dsimp only [blo, chi]; omega
  have hTB1 : ∑ c : Fin K, blo c ≤ h * d := by
    rw [Fin.sum_univ_eq_sum_range (fun c => Δn c - w₂) K]
    obtain ⟨t, _, ht⟩ := anti_sub_sum_eq hanti K w₂
    rw [ht, sum_delta_eq]
    have hU4 : Mfn h w₂ d b t ≤ U4 h w₂ d b t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    unfold U4 at hU4
    have hm1 : w₂ * min t (h + b) ≤ t * w₂ :=
      (Nat.mul_le_mul_left w₂ (min_le_left t (h + b))).trans_eq (mul_comm _ _)
    have hm2 : h * min t d ≤ h * d := Nat.mul_le_mul_left h (min_le_right t d)
    omega
  have hTC1 : ∑ c : Fin K, clo c ≤ b * w₂ := by
    rw [Fin.sum_univ_eq_sum_range (fun c => Δn c - h) K]
    obtain ⟨t, _, ht⟩ := anti_sub_sum_eq hanti K h
    rw [ht, sum_delta_eq]
    have hU3 : Mfn h w₂ d b t ≤ U3 h w₂ d b t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    unfold U3 at hU3
    have hm1 : h * min t (w₂ + d) ≤ t * h :=
      (Nat.mul_le_mul_left h (min_le_left t (w₂ + d))).trans_eq (mul_comm _ _)
    have hm2 : w₂ * min t b ≤ b * w₂ :=
      (Nat.mul_le_mul_left w₂ (min_le_right t b)).trans_eq (mul_comm _ _)
    omega
  have hTB2 : h * d ≤ ∑ c : Fin K, bhi c := by
    rw [Fin.sum_univ_eq_sum_range (fun c => min (min h d) (Δn c)) K]
    obtain ⟨t, htK, ht⟩ := anti_min_sum_eq hanti K (min h d)
    rw [ht, sum_delta_eq, sum_delta_eq, hM_K]
    have hU2 : Mfn h w₂ d b t ≤ U2 h w₂ d b t := (min_le_right _ _).trans (min_le_left _ _)
    have hU4 : Mfn h w₂ d b t ≤ U4 h w₂ d b t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    unfold U2 at hU2; unfold U4 at hU4
    have hle : Mfn h w₂ d b t ≤ h * w₂ + b * w₂ + t * min h d := by
      have hm1 : w₂ * min t (h + b) ≤ h * w₂ + b * w₂ :=
        (Nat.mul_le_mul_left w₂ (min_le_right t (h + b))).trans_eq (by ring)
      by_cases hhd : h ≤ d
      · rw [min_eq_left hhd]
        have hm2 : h * min t d ≤ t * h :=
          (Nat.mul_le_mul_left h (min_le_left t d)).trans_eq (mul_comm _ _)
        omega
      · rw [min_eq_right (by omega)]
        have hm2 : d * min t h ≤ t * d :=
          (Nat.mul_le_mul_left d (min_le_left t h)).trans_eq (mul_comm _ _)
        omega
    have hmon := Mfn_mono h w₂ d b htK
    rw [hM_K] at hmon
    omega
  have hTC2 : b * w₂ ≤ ∑ c : Fin K, chi c := by
    rw [Fin.sum_univ_eq_sum_range (fun c => min (min w₂ b) (Δn c)) K]
    obtain ⟨t, htK, ht⟩ := anti_min_sum_eq hanti K (min w₂ b)
    rw [ht, sum_delta_eq, sum_delta_eq, hM_K]
    have hU1 : Mfn h w₂ d b t ≤ U1 h w₂ d b t := min_le_left _ _
    have hU3 : Mfn h w₂ d b t ≤ U3 h w₂ d b t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    unfold U1 at hU1; unfold U3 at hU3
    have hle : Mfn h w₂ d b t ≤ h * w₂ + h * d + t * min w₂ b := by
      have hm1 : h * min t (w₂ + d) ≤ h * w₂ + h * d :=
        (Nat.mul_le_mul_left h (min_le_right t (w₂ + d))).trans_eq (mul_add _ _ _)
      by_cases hwb : w₂ ≤ b
      · rw [min_eq_left hwb]
        have hm2 : w₂ * min t b ≤ t * w₂ :=
          (Nat.mul_le_mul_left w₂ (min_le_left t b)).trans_eq (mul_comm _ _)
        omega
      · rw [min_eq_right (by omega)]
        have hm2 : b * min t w₂ ≤ t * b :=
          (Nat.mul_le_mul_left b (min_le_left t w₂)).trans_eq (mul_comm _ _)
        omega
    have hmon := Mfn_mono h w₂ d b htK
    rw [hM_K] at hmon
    omega
  have hsumBC : h * d + b * w₂ ≤ ∑ c : Fin K, min (bhi c + chi c) (Δ c) := by
    have heq_min : ∀ c : Fin K, min (bhi c + chi c) (Δ c) = min (min h d + min w₂ b) (Δ c) := by
      intro c; dsimp only [bhi, chi]; omega
    simp_rw [heq_min]
    rw [Fin.sum_univ_eq_sum_range (fun c => min (min h d + min w₂ b) (Δn c)) K]
    obtain ⟨t, htK, ht⟩ := anti_min_sum_eq hanti K (min h d + min w₂ b)
    rw [ht, sum_delta_eq, sum_delta_eq, hM_K]
    have hU5 : Mfn h w₂ d b t ≤ U5 h w₂ d b t :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    unfold U5 at hU5
    have h1' : min (t * h) (min (t * d) (h * d)) ≤ t * min h d := by
      by_cases hhd : h ≤ d
      · rw [min_eq_left hhd]; exact min_le_left _ _
      · rw [min_eq_right (show d ≤ h by omega)]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2' : min (t * b) (min (t * w₂) (b * w₂)) ≤ t * min w₂ b := by
      by_cases hwb : w₂ ≤ b
      · rw [min_eq_left hwb]; exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [min_eq_right (show b ≤ w₂ by omega)]; exact min_le_left _ _
    have hmon := Mfn_mono h w₂ d b htK
    rw [hM_K] at hmon
    have hdist : t * (min h d + min w₂ b) = t * min h d + t * min w₂ b := mul_add _ _ _
    omega
  obtain ⟨b', c', hb', hc', hbc, hsb, hsc⟩ :=
    exists_block_counts_aux Δ blo bhi clo chi (h * d) (b * w₂) h1 h2 h3 h4 hTB1 hTB2 hTC1 hTC2 hsumBC
  refine ⟨fun c => Δ c - b' c - c' c, b', c', ?_, ?_, ?_, hsb, hsc⟩
  · intro c; have h1 := hbc c; dsimp only [Δ, Δn] at h1 ⊢; omega
  · intro c
    have hbc1 := hb' c
    have hcc1 := hc' c
    have hbc2 := hbc c
    dsimp only [blo, bhi, clo, chi] at hbc1 hcc1 ⊢
    omega
  · have htot : ∑ c : Fin K, (Δ c - b' c - c' c) + ∑ c : Fin K, b' c + ∑ c : Fin K, c' c =
        ∑ c : Fin K, Δ c := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := hbc c; omega
    have hsum_fin : ∑ c : Fin K, Δ c = h * w₂ + h * d + b * w₂ := by
      rw [Fin.sum_univ_eq_sum_range Δn K, hsum_Δ]
    dsimp only
    omega

/- ## Section 3: Disjoint Clique Upper Bound on Unions of `k` Independent Sets -/

private lemma union_inter_clique_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i)) (Q : Set V)
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y) :
    ((⋃ i, f i) ∩ Q).ncard ≤ min k Q.ncard := by
  classical
  apply le_min
  · have hstep : ∀ i : Fin k, (f i ∩ Q).ncard ≤ 1 := by
      intro i
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro x hx y hy
      by_contra hne
      exact hf i hx.1 hy.1 hne (hQ x hx.2 y hy.2 hne)
    have heq : (⋃ i, f i) ∩ Q = ⋃ i, (f i ∩ Q) := Set.iUnion_inter _ _
    rw [heq]
    calc (⋃ i, f i ∩ Q).ncard
        ≤ ∑ i : Fin k, (f i ∩ Q).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hstep i
      _ = k := by simp
  · exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite Q)

private lemma union_inter_partition_le {V ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (k : ℕ) (f : Fin k → Set V) (hf : ∀ i, G.IsIndepSet (f i))
    (S : Set V) (Q : ι → Set V)
    (hcov : S ⊆ ⋃ a : ι, Q a)
    (hclique : ∀ a : ι, ∀ x ∈ Q a, ∀ y ∈ Q a, x ≠ y → G.Adj x y) :
    ((⋃ i, f i) ∩ S).ncard ≤ ∑ a : ι, min k (Q a).ncard := by
  classical
  calc ((⋃ i, f i) ∩ S).ncard
      ≤ ((⋃ i, f i) ∩ ⋃ a : ι, Q a).ncard :=
        Set.ncard_le_ncard (Set.inter_subset_inter_right _ hcov) (Set.toFinite _)
    _ = (⋃ a : ι, (⋃ i, f i) ∩ Q a).ncard := by rw [Set.inter_iUnion]
    _ ≤ ∑ a : ι, ((⋃ i, f i) ∩ Q a).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ a : ι, min k (Q a).ncard :=
        Finset.sum_le_sum fun a _ => union_inter_clique_le G k f hf (Q a) (hclique a)

/- ## Section 4: Detachment and Main Proof for Two-Rectangle Young Diagrams -/

private lemma fiber_card_of_bijective_fin {α : Type*} [Fintype α] [DecidableEq α] {m n : ℕ}
    (e : α ≃ Fin m × Fin n) (i : Fin m) :
    (Finset.univ.filter fun x : α => (e x).1 = i).card = n := by
  have hbij : (Finset.univ.filter fun x : α => (e x).1 = i).card =
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun x _ => (e x).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ h2
      have h1 : (e x₁).1 = (e x₂).1 := by
        rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
      exact e.injective (Prod.ext h1 h2)
    · intro j _
      refine ⟨e.symm (i, j), ?_, by simp⟩
      simp
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma sum_filter_card {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun x : α => p (Sum.inl x)).card +
      (Finset.univ.filter fun y : β => p (Sum.inr y)).card := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun z => match z with
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      invFun := fun z => match z with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := by rintro ⟨x | y, h⟩ <;> rfl
      right_inv := by rintro (⟨x, h⟩ | ⟨y, h⟩) <;> rfl }

private lemma sigma_fiber_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (i : ι) (p : ((c : ι) × Fin (m c)) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ x.1 = i) :
    (Finset.univ.filter p).card = m i := by
  have hcongr : Finset.univ.filter p = Finset.univ.filter (fun x : (c : ι) × Fin (m c) => x.1 = i) := by
    ext x; simp [hp]
  rw [hcongr]
  have hbij : (Finset.univ.filter fun x : (c : ι) × Fin (m c) => x.1 = i).card =
      (Finset.univ : Finset (Fin (m i))).card := by
    refine Finset.card_bij (fun x hx => Fin.cast (congrArg m (Finset.mem_filter.mp hx).2) x.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨c₁, k₁⟩ h₁ ⟨c₂, k₂⟩ h₂ heq
      have hc₁ : c₁ = i := (Finset.mem_filter.mp h₁).2
      have hc₂ : c₂ = i := (Finset.mem_filter.mp h₂).2
      subst hc₁; subst hc₂
      simpa using heq
    · intro k _
      exact ⟨⟨i, k⟩, by simp, by simp⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma inj_fiber_equiv {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {n : ℕ} (f : α → ι) (g : α → Fin n)
    (hf : ∀ i : ι, (Finset.univ.filter fun x => f x = i).card = n)
    (hinj : ∀ x₁ x₂, x₁ ≠ x₂ → f x₁ = f x₂ → g x₁ ≠ g x₂) :
    Function.Bijective (fun x => (f x, g x)) ∧
    ∀ j : Fin n, (Finset.univ.filter fun x => g x = j).card = Fintype.card ι := by
  have hfg_inj : Function.Injective (fun x => (f x, g x)) := by
    intro x₁ x₂ h
    by_contra hne
    exact hinj x₁ x₂ hne (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hcard : Fintype.card α = Fintype.card (ι × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hsum : ∑ i : ι, (Finset.univ.filter fun x : α => f x = i).card = Fintype.card α := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x)) |>.symm
    rw [← hsum]
    simp [hf]
  have hbij : Function.Bijective (fun x => (f x, g x)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfg_inj, hcard⟩
  refine ⟨hbij, fun j => ?_⟩
  let e : α ≃ ι × Fin n := Equiv.ofBijective _ hbij
  have hbij2 : (Finset.univ.filter fun x : α => g x = j).card = (Finset.univ : Finset ι).card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ hf12
      have hg12 : g x₁ = g x₂ := by rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
      exact hfg_inj (Prod.ext hf12 hg12)
    · intro i _
      refine ⟨e.symm (i, j), ?_, ?_⟩
      · have := e.apply_symm_apply (i, j)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd this⟩
      · have := e.apply_symm_apply (i, j)
        exact congrArg Prod.fst this
  rw [hbij2, Finset.card_univ]

private lemma twoRect_cdsColorable (μ : YoungDiagram) (h w₂ d b : ℕ)
    (hh : 1 ≤ h) (hw₂ : 1 ≤ w₂) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hshape : ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < h ∧ p.2 < w₂ + d) ∨ (h ≤ p.1 ∧ p.1 < h + b ∧ p.2 < w₂)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  have hAdj (x y : μ.Cell) : μ.toSimpleGraph.Adj x y ↔
      x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
    change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
      (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
    grind
  let K := max (w₂ + d) (h + b)
  obtain ⟨a, b', c', hΔ, hdeg, hsumA, hsumB, hsumC⟩ := exists_block_counts h w₂ d b hh hw₂ hd hb
  -- Token types EA, EB, EC
  let EA := (c : Fin K) × Fin (a c)
  let EB := (c : Fin K) × Fin (b' c)
  let EC := (c : Fin K) × Fin (c' c)
  have hcardEA : Fintype.card EA = w₂ * h := by
    change Fintype.card ((c : Fin K) × Fin (a c)) = w₂ * h
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsumA.trans (mul_comm h w₂)
  have hcardEB : Fintype.card EB = d * h := by
    change Fintype.card ((c : Fin K) × Fin (b' c)) = d * h
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsumB.trans (mul_comm h d)
  have hcardEC : Fintype.card EC = w₂ * b := by
    change Fintype.card ((c : Fin K) × Fin (c' c)) = w₂ * b
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact hsumC.trans (mul_comm b w₂)
  let eA : EA ≃ Fin w₂ × Fin h := Fintype.equivOfCardEq (by simp [hcardEA])
  let eB : EB ≃ Fin d × Fin h := Fintype.equivOfCardEq (by simp [hcardEB])
  let eC : EC ≃ Fin w₂ × Fin b := Fintype.equivOfCardEq (by simp [hcardEC])
  -- Step 3a: Split R0 (EA ⊕ EB) into h rows via Konig (D = h)
  let src1 : EA ⊕ EB → Fin K := Sum.elim Sigma.fst Sigma.fst
  let dst1 : EA ⊕ EB → Fin w₂ ⊕ Fin d :=
    Sum.elim (fun x => Sum.inl (eA x).1) (fun y => Sum.inr (eB y).1)
  have h1U : ∀ c : Fin K, (Finset.univ.filter fun e : EA ⊕ EB => src1 e = c).card ≤ h := by
    intro c
    rw [sum_filter_card,
      sigma_fiber_card a c (fun x : EA => src1 (Sum.inl x) = c) (fun _ => Iff.rfl),
      sigma_fiber_card b' c (fun y : EB => src1 (Sum.inr y) = c) (fun _ => Iff.rfl)]
    exact (hdeg c).1
  have h1V : ∀ v : Fin w₂ ⊕ Fin d, (Finset.univ.filter fun e : EA ⊕ EB => dst1 e = v).card ≤ h := by
    rintro (j | j)
    · rw [sum_filter_card]
      have h0 : (Finset.univ.filter fun y : EB => dst1 (Sum.inr y) = Sum.inl j).card = 0 := by
        simp [dst1]
      rw [h0, add_zero]
      have h1 : (Finset.univ.filter fun x : EA => dst1 (Sum.inl x) = Sum.inl j).card = h := by
        simpa [dst1] using fiber_card_of_bijective_fin eA j
      omega
    · rw [sum_filter_card]
      have h0 : (Finset.univ.filter fun x : EA => dst1 (Sum.inl x) = Sum.inr j).card = 0 := by
        simp [dst1]
      rw [h0, zero_add]
      have h1 : (Finset.univ.filter fun y : EB => dst1 (Sum.inr y) = Sum.inr j).card = h := by
        simpa [dst1] using fiber_card_of_bijective_fin eB j
      omega
  obtain ⟨row0, hrow0_c, hrow0_v⟩ := konig_multigraph (by omega : 0 < h) Finset.univ src1 dst1 h1U h1V
  have hEA_row : ∀ i : Fin h, (Finset.univ.filter fun x : EA => row0 (Sum.inl x) = i).card = w₂ := by
    have h := (inj_fiber_equiv (fun x : EA => (eA x).1) (fun x : EA => row0 (Sum.inl x))
      (fun j => fiber_card_of_bijective_fin eA j)
      (fun x₁ x₂ hne hfst => hrow0_v (Sum.inl x₁) (Finset.mem_univ _) (Sum.inl x₂) (Finset.mem_univ _)
        (fun heq => hne (Sum.inl.inj heq)) (by simp [dst1, hfst]))).2
    intro i; simpa using h i
  have hEB_row : ∀ i : Fin h, (Finset.univ.filter fun y : EB => row0 (Sum.inr y) = i).card = d := by
    have h := (inj_fiber_equiv (fun y : EB => (eB y).1) (fun y : EB => row0 (Sum.inr y))
      (fun j => fiber_card_of_bijective_fin eB j)
      (fun y₁ y₂ hne hfst => hrow0_v (Sum.inr y₁) (Finset.mem_univ _) (Sum.inr y₂) (Finset.mem_univ _)
        (fun heq => hne (Sum.inr.inj heq)) (by simp [dst1, hfst]))).2
    intro i; simpa using h i
  -- Step 3a': Split R1 (EC) into b rows via Konig (D = b)
  have h2U : ∀ c : Fin K, (Finset.univ.filter fun z : EC => z.1 = c).card ≤ b := by
    intro c; rw [sigma_fiber_card c' c _ (fun _ => Iff.rfl)]; exact (hdeg c).2.2.2
  have h2V : ∀ j : Fin w₂, (Finset.univ.filter fun z : EC => (eC z).1 = j).card ≤ b := by
    intro j; rw [fiber_card_of_bijective_fin eC j]
  obtain ⟨row1, hrow1_c, hrow1_v⟩ :=
    konig_multigraph (by omega : 0 < b) Finset.univ (fun z : EC => z.1) (fun z : EC => (eC z).1) h2U h2V
  have hEC_row : ∀ i : Fin b, (Finset.univ.filter fun z : EC => row1 z = i).card = w₂ := by
    have h := (inj_fiber_equiv (fun z : EC => (eC z).1) row1
      (fun j => fiber_card_of_bijective_fin eC j)
      (fun z₁ z₂ hne hfst => hrow1_v z₁ (Finset.mem_univ _) z₂ (Finset.mem_univ _) hne hfst)).2
    intro i; simpa using h i
  -- Step 3b: Assign columns in B (EB) via Konig (D = d)
  have h3U : ∀ i : Fin h, (Finset.univ.filter fun y : EB => row0 (Sum.inr y) = i).card ≤ d := by
    intro i; rw [hEB_row i]
  have h3V : ∀ c : Fin K, (Finset.univ.filter fun y : EB => y.1 = c).card ≤ d := by
    intro c; rw [sigma_fiber_card b' c _ (fun _ => Iff.rfl)]; exact (hdeg c).2.2.1
  obtain ⟨colB, hcolB_r, hcolB_c⟩ :=
    konig_multigraph (by omega : 0 < d) Finset.univ (fun y : EB => row0 (Sum.inr y)) (fun y : EB => y.1) h3U h3V
  have hB_bij : Function.Bijective (fun y : EB => (row0 (Sum.inr y), colB y)) :=
    (inj_fiber_equiv (fun y : EB => row0 (Sum.inr y)) colB hEB_row
      (fun y₁ y₂ hne hr => hcolB_r y₁ (Finset.mem_univ _) y₂ (Finset.mem_univ _) hne hr)).1
  -- Step 3c: Assign columns in A ∪ C (EA ⊕ EC) via Konig (D = w₂)
  let rowAC : EA ⊕ EC → Fin h ⊕ Fin b :=
    Sum.elim (fun x => Sum.inl (row0 (Sum.inl x))) (fun z => Sum.inr (row1 z))
  let colOfAC : EA ⊕ EC → Fin K := Sum.elim Sigma.fst Sigma.fst
  have h4U_eq : ∀ r : Fin h ⊕ Fin b, (Finset.univ.filter fun e : EA ⊕ EC => rowAC e = r).card = w₂ := by
    rintro (i | i)
    · rw [sum_filter_card]
      have h0 : (Finset.univ.filter fun z : EC => rowAC (Sum.inr z) = Sum.inl i).card = 0 := by simp [rowAC]
      rw [h0, add_zero]
      simpa [rowAC] using hEA_row i
    · rw [sum_filter_card]
      have h0 : (Finset.univ.filter fun x : EA => rowAC (Sum.inl x) = Sum.inr i).card = 0 := by simp [rowAC]
      rw [h0, zero_add]
      simpa [rowAC] using hEC_row i
  have h4V : ∀ c : Fin K, (Finset.univ.filter fun e : EA ⊕ EC => colOfAC e = c).card ≤ w₂ := by
    intro c
    rw [sum_filter_card,
      sigma_fiber_card a c (fun x : EA => colOfAC (Sum.inl x) = c) (fun _ => Iff.rfl),
      sigma_fiber_card c' c (fun z : EC => colOfAC (Sum.inr z) = c) (fun _ => Iff.rfl)]
    exact (hdeg c).2.1
  obtain ⟨colAC, hcolAC_r, hcolAC_c⟩ :=
    konig_multigraph (by omega : 0 < w₂) Finset.univ rowAC colOfAC (fun r => (h4U_eq r).le) h4V
  have hAC_bij : Function.Bijective (fun e : EA ⊕ EC => (rowAC e, colAC e)) :=
    (inj_fiber_equiv rowAC colAC h4U_eq
      (fun e₁ e₂ hne hr => hcolAC_r e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) hne hr)).1
  -- Map all tokens (EA ⊕ EC) ⊕ EB bijectively onto μ.Cell
  let posOf : (EA ⊕ EC) ⊕ EB → μ.Cell
    | Sum.inl e =>
      match rowAC e with
      | Sum.inl i => ⟨(i.val, (colAC e).val), (hshape _).mpr (Or.inl ⟨i.isLt, by have := (colAC e).isLt; omega⟩)⟩
      | Sum.inr i => ⟨(h + i.val, (colAC e).val), (hshape _).mpr (Or.inr ⟨by omega, by have := i.isLt; omega, (colAC e).isLt⟩)⟩
    | Sum.inr y =>
      ⟨((row0 (Sum.inr y)).val, w₂ + (colB y).val),
        (hshape _).mpr (Or.inl ⟨(row0 (Sum.inr y)).isLt, by have := (colB y).isLt; omega⟩)⟩
  have hpos_bij : Function.Bijective posOf := by
    let eB' : EB ≃ Fin h × Fin d := Equiv.ofBijective _ hB_bij
    let eAC' : EA ⊕ EC ≃ (Fin h ⊕ Fin b) × Fin w₂ := Equiv.ofBijective _ hAC_bij
    let gridToCell : ((Fin h ⊕ Fin b) × Fin w₂) ⊕ (Fin h × Fin d) → μ.Cell
      | Sum.inl (Sum.inl i, j) => ⟨(i.val, j.val), (hshape _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩)⟩
      | Sum.inl (Sum.inr i, j) => ⟨(h + i.val, j.val), (hshape _).mpr (Or.inr ⟨by omega, by have := i.isLt; omega, j.isLt⟩)⟩
      | Sum.inr (i, j) => ⟨(i.val, w₂ + j.val), (hshape _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩)⟩
    have hgrid_bij : Function.Bijective gridToCell := by
      constructor
      · intro x₁ x₂ heq
        have hv : (gridToCell x₁).val = (gridToCell x₂).val := congrArg Subtype.val heq
        rcases x₁ with ⟨i₁ | i₁, j₁⟩ | ⟨i₁, j₁⟩ <;> rcases x₂ with ⟨i₂ | i₂, j₂⟩ | ⟨i₂, j₂⟩ <;>
          dsimp only [gridToCell] at hv <;> have h1 := congrArg Prod.fst hv <;> have h2 := congrArg Prod.snd hv <;>
          dsimp only at h1 h2
        · exact congrArg Sum.inl (Prod.ext (congrArg Sum.inl (Fin.ext h1)) (Fin.ext h2))
        · have := i₁.isLt; omega
        · have := j₁.isLt; omega
        · have := i₂.isLt; omega
        · exact congrArg Sum.inl (Prod.ext (congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h1))) (Fin.ext h2))
        · have := i₂.isLt; omega
        · have := j₂.isLt; omega
        · have := i₁.isLt; omega
        · exact congrArg Sum.inr (Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2)))
      · rintro ⟨⟨r, c⟩, hmem⟩
        rcases (hshape (r, c)).mp hmem with ⟨hr, hc⟩ | ⟨hr1, hr2, hc⟩
        · by_cases hcw : c < w₂
          · exact ⟨Sum.inl (Sum.inl ⟨r, hr⟩, ⟨c, hcw⟩), Subtype.ext rfl⟩
          · exact ⟨Sum.inr (⟨r, hr⟩, ⟨c - w₂, by omega⟩), Subtype.ext (Prod.ext rfl (by dsimp [gridToCell]; omega))⟩
        · exact ⟨Sum.inl (Sum.inr ⟨r - h, by omega⟩, ⟨c, hc⟩), Subtype.ext (Prod.ext (by dsimp [gridToCell]; omega) rfl)⟩
    have hcomp : posOf = gridToCell ∘ Sum.map eAC' eB' := by
      funext x
      rcases x with e | y
      · change posOf (Sum.inl e) = gridToCell (Sum.inl (eAC' e))
        have he : eAC' e = (rowAC e, colAC e) := Equiv.ofBijective_apply _ hAC_bij e
        rw [he]
        dsimp only [posOf]
        cases rowAC e <;> rfl
      · change posOf (Sum.inr y) = gridToCell (Sum.inr (eB' y))
        have he : eB' y = (row0 (Sum.inr y), colB y) := Equiv.ofBijective_apply _ hB_bij y
        rw [he]
    rw [hcomp]
    exact hgrid_bij.comp (eAC'.bijective.sumMap eB'.bijective)
  let Φ : (EA ⊕ EC) ⊕ EB ≃ μ.Cell := Equiv.ofBijective posOf hpos_bij
  let tokColor : (EA ⊕ EC) ⊕ EB → Fin K := Sum.elim colOfAC Sigma.fst
  -- Prove properness of coloring on tokens
  have hproper : ∀ t₁ t₂ : (EA ⊕ EC) ⊕ EB, t₁ ≠ t₂ →
      ((posOf t₁).val.1 = (posOf t₂).val.1 ∨ (posOf t₁).val.2 = (posOf t₂).val.2) →
      tokColor t₁ ≠ tokColor t₂ := by
    intro t₁ t₂ hne hline hcol
    rcases t₁ with (x₁ | z₁) | y₁ <;> rcases t₂ with (x₂ | z₂) | y₂
    · -- EA vs EA
      dsimp only [posOf, rowAC, Sum.elim_inl, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · exact hrow0_c (Sum.inl x₁) (Finset.mem_univ _) (Sum.inl x₂) (Finset.mem_univ _)
          (fun heq => hne (congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj heq))) hcol (Fin.ext hr)
      · exact hcolAC_c (Sum.inl x₁) (Finset.mem_univ _) (Sum.inl x₂) (Finset.mem_univ _)
          (fun heq => hne (congrArg Sum.inl heq)) hcol (Fin.ext hc)
    · -- EA vs EC
      dsimp only [posOf, rowAC, Sum.elim_inl, Sum.elim_inr, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · have := (row0 (Sum.inl x₁)).isLt; omega
      · exact hcolAC_c (Sum.inl x₁) (Finset.mem_univ _) (Sum.inr z₂) (Finset.mem_univ _)
          (by simp) hcol (Fin.ext hc)
    · -- EA vs EB
      dsimp only [posOf, rowAC, Sum.elim_inl, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · exact hrow0_c (Sum.inl x₁) (Finset.mem_univ _) (Sum.inr y₂) (Finset.mem_univ _)
          (by simp) hcol (Fin.ext hr)
      · have := (colAC (Sum.inl x₁)).isLt; omega
    · -- EC vs EA
      dsimp only [posOf, rowAC, Sum.elim_inl, Sum.elim_inr, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · have := (row0 (Sum.inl x₂)).isLt; omega
      · exact hcolAC_c (Sum.inr z₁) (Finset.mem_univ _) (Sum.inl x₂) (Finset.mem_univ _)
          (by simp) hcol (Fin.ext hc)
    · -- EC vs EC
      dsimp only [posOf, rowAC, Sum.elim_inr, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · exact hrow1_c z₁ (Finset.mem_univ _) z₂ (Finset.mem_univ _)
          (fun heq => hne (congrArg (Sum.inl ∘ Sum.inr) heq)) hcol (Fin.ext (by omega))
      · exact hcolAC_c (Sum.inr z₁) (Finset.mem_univ _) (Sum.inr z₂) (Finset.mem_univ _)
          (fun heq => hne (congrArg Sum.inl heq)) hcol (Fin.ext hc)
    · -- EC vs EB
      dsimp only [posOf, rowAC, Sum.elim_inr, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · have := (row0 (Sum.inr y₂)).isLt; omega
      · have := (colAC (Sum.inr z₁)).isLt; omega
    · -- EB vs EA
      dsimp only [posOf, rowAC, Sum.elim_inl, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · exact hrow0_c (Sum.inr y₁) (Finset.mem_univ _) (Sum.inl x₂) (Finset.mem_univ _)
          (by simp) hcol (Fin.ext hr)
      · have := (colAC (Sum.inl x₂)).isLt; omega
    · -- EB vs EC
      dsimp only [posOf, rowAC, Sum.elim_inr, tokColor, colOfAC] at hline hcol
      rcases hline with hr | hc
      · have := (row0 (Sum.inr y₁)).isLt; omega
      · have := (colAC (Sum.inr z₂)).isLt; omega
    · -- EB vs EB
      dsimp only [posOf, tokColor] at hline hcol
      rcases hline with hr | hc
      · exact hrow0_c (Sum.inr y₁) (Finset.mem_univ _) (Sum.inr y₂) (Finset.mem_univ _)
          (fun heq => hne (congrArg Sum.inr (Sum.inr.inj heq))) hcol (Fin.ext hr)
      · exact hcolB_c y₁ (Finset.mem_univ _) y₂ (Finset.mem_univ _)
          (fun heq => hne (congrArg Sum.inr heq)) hcol (Fin.ext (by omega))
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun v => (tokColor (Φ.symm v)).val) (by
    intro x y hxy hceq
    obtain ⟨hne, hline⟩ := (hAdj x y).mp hxy
    have htne : Φ.symm x ≠ Φ.symm y := fun h => hne (Φ.symm.injective h)
    have hpos1 : posOf (Φ.symm x) = x := Φ.apply_symm_apply x
    have hpos2 : posOf (Φ.symm y) = y := Φ.apply_symm_apply y
    rw [← hpos1, ← hpos2] at hline
    exact hproper (Φ.symm x) (Φ.symm y) htne hline (Fin.ext hceq))
  -- Compute color class cardinalities
  have hclass_lt : ∀ c : ℕ, (hc : c < K) →
      (C.colorClass c).ncard = Mfn h w₂ d b (c + 1) - Mfn h w₂ d b c := by
    intro c hc
    have hcard : (C.colorClass c).ncard =
        (Finset.univ.filter fun t : (EA ⊕ EC) ⊕ EB => tokColor t = ⟨c, hc⟩).card := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun v _ => Φ.symm v) ?_ ?_ ?_
      · intro v hv
        have hv' : v ∈ C.colorClass c := Set.mem_toFinset.mp hv
        have hvc : (tokColor (Φ.symm v)).val = c := hv'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hvc⟩
      · intro v₁ _ v₂ _ heq; exact Φ.symm.injective heq
      · intro t ht
        refine ⟨Φ t, Set.mem_toFinset.mpr ?_, Φ.symm_apply_apply t⟩
        have htc : tokColor t = ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
        change (tokColor (Φ.symm (Φ t))).val = c
        rw [Φ.symm_apply_apply, htc]
    rw [hcard, sum_filter_card, sum_filter_card,
      sigma_fiber_card a ⟨c, hc⟩ (fun x : EA => tokColor (Sum.inl (Sum.inl x)) = ⟨c, hc⟩) (fun _ => Iff.rfl),
      sigma_fiber_card c' ⟨c, hc⟩ (fun z : EC => tokColor (Sum.inl (Sum.inr z)) = ⟨c, hc⟩) (fun _ => Iff.rfl),
      sigma_fiber_card b' ⟨c, hc⟩ (fun y : EB => tokColor (Sum.inr y) = ⟨c, hc⟩) (fun _ => Iff.rfl)]
    have h := hΔ ⟨c, hc⟩
    dsimp only at h
    omega
  have hclass_ge : ∀ c : ℕ, K ≤ c → (C.colorClass c).ncard = 0 := by
    intro c hc
    have hempty : C.colorClass c = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have hv' : (tokColor (Φ.symm v)).val = c := hv
      have := (tokColor (Φ.symm v)).isLt
      omega
    rw [hempty, Set.ncard_empty]
  have hsum_color : ∀ k : ℕ, ∑ i < k, (C.colorClass i).ncard = Mfn h w₂ d b k := by
    intro k
    rw [Nat.Iio_eq_range]
    by_cases hk : k ≤ K
    · rw [Finset.sum_congr rfl (fun i hi => hclass_lt i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk))]
      exact sum_delta_eq h w₂ d b k
    · have hsplit : Finset.range k = Finset.range K ∪ Finset.Ico K k := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range K) (Finset.Ico K k) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_congr rfl (fun i hi => hclass_lt i (Finset.mem_range.mp hi)),
        Finset.sum_congr rfl (fun i hi => hclass_ge i (Finset.mem_Ico.mp hi).1),
        Finset.sum_const_zero, add_zero, sum_delta_eq,
        Mfn_full h w₂ d b K (le_refl _), Mfn_full h w₂ d b k (by omega)]
  -- Disjoint clique upper bound for any k independent sets
  have hupper : ∀ k : ℕ, ∀ f : Fin k → Set μ.Cell, (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) →
      (⋃ i, f i).ncard ≤ Mfn h w₂ d b k := by
    intro k f hf
    let rowSet (r : ℕ) : Set μ.Cell := {x | x.val.1 = r}
    let colSet (c : ℕ) : Set μ.Cell := {x | x.val.2 = c}
    let setAB : Set μ.Cell := {x | x.val.1 < h}
    let setC : Set μ.Cell := {x | h ≤ x.val.1}
    let setAC : Set μ.Cell := {x | x.val.2 < w₂}
    let setB : Set μ.Cell := {x | w₂ ≤ x.val.2}
    let setA : Set μ.Cell := {x | x.val.1 < h ∧ x.val.2 < w₂}
    have hrow_clq : ∀ r, ∀ x ∈ rowSet r, ∀ y ∈ rowSet r, x ≠ y → μ.toSimpleGraph.Adj x y :=
      fun r x hx y hy hne => (hAdj x y).mpr ⟨hne, Or.inl (hx.trans hy.symm)⟩
    have hcol_clq : ∀ c, ∀ x ∈ colSet c, ∀ y ∈ colSet c, x ≠ y → μ.toSimpleGraph.Adj x y :=
      fun c x hx y hy hne => (hAdj x y).mpr ⟨hne, Or.inr (hx.trans hy.symm)⟩
    have hrow_card_top : ∀ i : Fin h, (rowSet i.val).ncard = w₂ + d := by
      intro i
      rw [Set.ncard_eq_toFinset_card']
      have hbij : (rowSet i.val).toFinset.card = (Finset.univ : Finset (Fin (w₂ + d))).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val.2, ?_⟩) ?_ ?_ ?_
        · have hx1 : x.val.1 = i.val := by simpa [rowSet] using hx
          rcases (hshape x.val).mp x.property with ⟨_, hc⟩ | ⟨hr, _, _⟩
          · exact hc
          · have := i.isLt; omega
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁.val.1 = x₂.val.1 := by
            have a1 : x₁.val.1 = i.val := by simpa [rowSet] using hx₁
            have a2 : x₂.val.1 = i.val := by simpa [rowSet] using hx₂
            exact a1.trans a2.symm
          exact Subtype.ext (Prod.ext h1 (congrArg Fin.val heq))
        · intro j _
          exact ⟨⟨(i.val, j.val), (hshape _).mpr (Or.inl ⟨i.isLt, j.isLt⟩)⟩, Set.mem_toFinset.mpr rfl, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hrow_card_bot : ∀ i : Fin b, (rowSet (h + i.val)).ncard = w₂ := by
      intro i
      rw [Set.ncard_eq_toFinset_card']
      have hbij : (rowSet (h + i.val)).toFinset.card = (Finset.univ : Finset (Fin w₂)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val.2, ?_⟩) ?_ ?_ ?_
        · have hx1 : x.val.1 = h + i.val := by simpa [rowSet] using hx
          rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨_, _, hc⟩
          · omega
          · exact hc
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : x₁.val.1 = x₂.val.1 := by
            have a1 : x₁.val.1 = h + i.val := by simpa [rowSet] using hx₁
            have a2 : x₂.val.1 = h + i.val := by simpa [rowSet] using hx₂
            exact a1.trans a2.symm
          exact Subtype.ext (Prod.ext h1 (congrArg Fin.val heq))
        · intro j _
          exact ⟨⟨(h + i.val, j.val), (hshape _).mpr (Or.inr ⟨by omega, by have := i.isLt; omega, j.isLt⟩)⟩,
            Set.mem_toFinset.mpr rfl, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hcol_card_left : ∀ j : Fin w₂, (colSet j.val).ncard = h + b := by
      intro j
      rw [Set.ncard_eq_toFinset_card']
      have hbij : (colSet j.val).toFinset.card = (Finset.univ : Finset (Fin (h + b))).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val.1, ?_⟩) ?_ ?_ ?_
        · rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨_, hr, _⟩
          · omega
          · exact hr
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h2 : x₁.val.2 = x₂.val.2 := by
            have a1 : x₁.val.2 = j.val := by simpa [colSet] using hx₁
            have a2 : x₂.val.2 = j.val := by simpa [colSet] using hx₂
            exact a1.trans a2.symm
          exact Subtype.ext (Prod.ext (congrArg Fin.val heq) h2)
        · intro i _
          by_cases hih : i.val < h
          · exact ⟨⟨(i.val, j.val), (hshape _).mpr (Or.inl ⟨hih, by have := j.isLt; omega⟩)⟩, Set.mem_toFinset.mpr rfl, rfl⟩
          · exact ⟨⟨(i.val, j.val), (hshape _).mpr (Or.inr ⟨by omega, i.isLt, j.isLt⟩)⟩, Set.mem_toFinset.mpr rfl, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hcol_card_right : ∀ j : Fin d, (colSet (w₂ + j.val)).ncard = h := by
      intro j
      rw [Set.ncard_eq_toFinset_card']
      have hbij : (colSet (w₂ + j.val)).toFinset.card = (Finset.univ : Finset (Fin h)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val.1, ?_⟩) ?_ ?_ ?_
        · have hx2 : x.val.2 = w₂ + j.val := by simpa [colSet] using hx
          rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨_, _, hc⟩
          · exact hr
          · omega
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h2 : x₁.val.2 = x₂.val.2 := by
            have a1 : x₁.val.2 = w₂ + j.val := by simpa [colSet] using hx₁
            have a2 : x₂.val.2 = w₂ + j.val := by simpa [colSet] using hx₂
            exact a1.trans a2.symm
          exact Subtype.ext (Prod.ext (congrArg Fin.val heq) h2)
        · intro i _
          exact ⟨⟨(i.val, w₂ + j.val), (hshape _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩)⟩,
            Set.mem_toFinset.mpr rfl, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hB_row_card : ∀ i : Fin h, (rowSet i.val ∩ setB).ncard = d := by
      intro i
      rw [Set.ncard_eq_toFinset_card']
      have hbij : (rowSet i.val ∩ setB).toFinset.card = (Finset.univ : Finset (Fin d)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val.2 - w₂, ?_⟩) ?_ ?_ ?_
        · have hx1 : x.val.1 = i.val := by simpa [rowSet, setB] using (Set.mem_toFinset.mp hx).1
          rcases (hshape x.val).mp x.property with ⟨_, hc⟩ | ⟨hr, _, _⟩
          · omega
          · have := i.isLt; omega
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have a1 : x₁.val.1 = i.val ∧ w₂ ≤ x₁.val.2 := by simpa [rowSet, setB] using hx₁
          have a2 : x₂.val.1 = i.val ∧ w₂ ≤ x₂.val.2 := by simpa [rowSet, setB] using hx₂
          have h2 : x₁.val.2 - w₂ = x₂.val.2 - w₂ := congrArg Fin.val heq
          exact Subtype.ext (Prod.ext (a1.1.trans a2.1.symm) (by omega))
        · intro j _
          exact ⟨⟨(i.val, w₂ + j.val), (hshape _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩)⟩,
            Set.mem_toFinset.mpr ⟨rfl, show w₂ ≤ w₂ + j.val by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hC_col_card : ∀ j : Fin w₂, (colSet j.val ∩ setC).ncard = b := by
      intro j
      rw [Set.ncard_eq_toFinset_card']
      have hbij : (colSet j.val ∩ setC).toFinset.card = (Finset.univ : Finset (Fin b)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val.1 - h, ?_⟩) ?_ ?_ ?_
        · have hx2 : h ≤ x.val.1 := by simpa [colSet, setC] using (Set.mem_toFinset.mp hx).2
          rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨_, hr, _⟩
          · omega
          · omega
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have a1 : x₁.val.2 = j.val ∧ h ≤ x₁.val.1 := by simpa [colSet, setC] using hx₁
          have a2 : x₂.val.2 = j.val ∧ h ≤ x₂.val.1 := by simpa [colSet, setC] using hx₂
          have h1 : x₁.val.1 - h = x₂.val.1 - h := congrArg Fin.val heq
          exact Subtype.ext (Prod.ext (by omega) (a1.1.trans a2.1.symm))
        · intro i _
          exact ⟨⟨(h + i.val, j.val), (hshape _).mpr (Or.inr ⟨by omega, by have := i.isLt; omega, j.isLt⟩)⟩,
            Set.mem_toFinset.mpr ⟨rfl, show h ≤ h + i.val by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hA_card : setA.ncard = h * w₂ := by
      rw [Set.ncard_eq_toFinset_card']
      have hbij : setA.toFinset.card = (Finset.univ : Finset (Fin h × Fin w₂)).card := by
        refine Finset.card_bij (fun x hx => (⟨x.val.1, (Set.mem_toFinset.mp hx).1⟩, ⟨x.val.2, (Set.mem_toFinset.mp hx).2⟩)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ heq
          exact Subtype.ext (Prod.ext (congrArg (Fin.val ∘ Prod.fst) heq) (congrArg (Fin.val ∘ Prod.snd) heq))
        · rintro ⟨i, j⟩ _
          exact ⟨⟨(i.val, j.val), (hshape _).mpr (Or.inl ⟨i.isLt, by have := j.isLt; omega⟩)⟩,
            Set.mem_toFinset.mpr ⟨i.isLt, j.isLt⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    -- Piece bounds
    have hAB : ((⋃ i, f i) ∩ setAB).ncard ≤ h * min k (w₂ + d) := by
      calc ((⋃ i, f i) ∩ setAB).ncard
          ≤ ∑ r : Fin h, min k (rowSet r.val).ncard :=
            union_inter_partition_le _ k f hf setAB (fun r : Fin h => rowSet r.val)
              (fun x hx => Set.mem_iUnion.mpr ⟨⟨x.val.1, hx⟩, rfl⟩)
              (fun r => hrow_clq r.val)
        _ = h * min k (w₂ + d) := by simp [hrow_card_top]
    have hC_row : ((⋃ i, f i) ∩ setC).ncard ≤ b * min k w₂ := by
      calc ((⋃ i, f i) ∩ setC).ncard
          ≤ ∑ r : Fin b, min k (rowSet (h + r.val)).ncard :=
            union_inter_partition_le _ k f hf setC (fun r : Fin b => rowSet (h + r.val))
              (fun x hx => by
                have hx' : h ≤ x.val.1 := hx
                rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨hr1, hr2, _⟩
                · exact absurd hr (not_lt.mpr hx')
                · exact Set.mem_iUnion.mpr ⟨⟨x.val.1 - h, by omega⟩, by dsimp [rowSet]; omega⟩)
              (fun r => hrow_clq (h + r.val))
        _ = b * min k w₂ := by simp [hrow_card_bot]
    have hC_col : ((⋃ i, f i) ∩ setC).ncard ≤ w₂ * min k b := by
      calc ((⋃ i, f i) ∩ setC).ncard
          ≤ ∑ j : Fin w₂, min k (colSet j.val ∩ setC).ncard :=
            union_inter_partition_le _ k f hf setC (fun j : Fin w₂ => colSet j.val ∩ setC)
              (fun x hx => by
                rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨_, _, hc⟩
                · exact absurd hr (not_lt.mpr hx)
                · exact Set.mem_iUnion.mpr ⟨⟨x.val.2, hc⟩, ⟨rfl, hx⟩⟩)
              (fun j x hx y hy hne => hcol_clq j.val x hx.1 y hy.1 hne)
        _ = w₂ * min k b := by simp [hC_col_card]
    have hAC : ((⋃ i, f i) ∩ setAC).ncard ≤ w₂ * min k (h + b) := by
      calc ((⋃ i, f i) ∩ setAC).ncard
          ≤ ∑ j : Fin w₂, min k (colSet j.val).ncard :=
            union_inter_partition_le _ k f hf setAC (fun j : Fin w₂ => colSet j.val)
              (fun x hx => Set.mem_iUnion.mpr ⟨⟨x.val.2, hx⟩, rfl⟩)
              (fun j => hcol_clq j.val)
        _ = w₂ * min k (h + b) := by simp [hcol_card_left]
    have hB_col : ((⋃ i, f i) ∩ setB).ncard ≤ d * min k h := by
      calc ((⋃ i, f i) ∩ setB).ncard
          ≤ ∑ j : Fin d, min k (colSet (w₂ + j.val)).ncard :=
            union_inter_partition_le _ k f hf setB (fun j : Fin d => colSet (w₂ + j.val))
              (fun x hx => by
                have hx' : w₂ ≤ x.val.2 := hx
                rcases (hshape x.val).mp x.property with ⟨_, hc⟩ | ⟨_, _, hc⟩
                · exact Set.mem_iUnion.mpr ⟨⟨x.val.2 - w₂, by omega⟩, by dsimp [colSet]; omega⟩
                · exact absurd hc (not_lt.mpr hx'))
              (fun j => hcol_clq (w₂ + j.val))
        _ = d * min k h := by simp [hcol_card_right]
    have hB_row : ((⋃ i, f i) ∩ setB).ncard ≤ h * min k d := by
      calc ((⋃ i, f i) ∩ setB).ncard
          ≤ ∑ r : Fin h, min k (rowSet r.val ∩ setB).ncard :=
            union_inter_partition_le _ k f hf setB (fun r : Fin h => rowSet r.val ∩ setB)
              (fun x hx => by
                rcases (hshape x.val).mp x.property with ⟨hr, _⟩ | ⟨_, _, hc⟩
                · exact Set.mem_iUnion.mpr ⟨⟨x.val.1, hr⟩, ⟨rfl, hx⟩⟩
                · exact absurd hc (not_lt.mpr hx))
              (fun r x hx y hy hne => hrow_clq r.val x hx.1 y hy.1 hne)
        _ = h * min k d := by simp [hB_row_card]
    have hsplit_row : (⋃ i, f i).ncard ≤ ((⋃ i, f i) ∩ setAB).ncard + ((⋃ i, f i) ∩ setC).ncard := by
      have hcov : (⋃ i, f i) ⊆ ((⋃ i, f i) ∩ setAB) ∪ ((⋃ i, f i) ∩ setC) := by
        intro x hx
        by_cases hxh : x.val.1 < h
        · exact Or.inl ⟨hx, hxh⟩
        · exact Or.inr ⟨hx, show h ≤ x.val.1 by omega⟩
      exact (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hsplit_col : (⋃ i, f i).ncard ≤ ((⋃ i, f i) ∩ setAC).ncard + ((⋃ i, f i) ∩ setB).ncard := by
      have hcov : (⋃ i, f i) ⊆ ((⋃ i, f i) ∩ setAC) ∪ ((⋃ i, f i) ∩ setB) := by
        intro x hx
        by_cases hxw : x.val.2 < w₂
        · exact Or.inl ⟨hx, hxw⟩
        · exact Or.inr ⟨hx, show w₂ ≤ x.val.2 by omega⟩
      exact (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have hsplit_3 : (⋃ i, f i).ncard ≤
        ((⋃ i, f i) ∩ setA).ncard + ((⋃ i, f i) ∩ setB).ncard + ((⋃ i, f i) ∩ setC).ncard := by
      have hcov : (⋃ i, f i) ⊆ (((⋃ i, f i) ∩ setA) ∪ ((⋃ i, f i) ∩ setB)) ∪ ((⋃ i, f i) ∩ setC) := by
        intro x hx
        by_cases hxh : x.val.1 < h
        · by_cases hxw : x.val.2 < w₂
          · exact Or.inl (Or.inl ⟨hx, ⟨hxh, hxw⟩⟩)
          · exact Or.inl (Or.inr ⟨hx, show w₂ ≤ x.val.2 by omega⟩)
        · exact Or.inr ⟨hx, show h ≤ x.val.1 by omega⟩
      calc (⋃ i, f i).ncard
          ≤ ((((⋃ i, f i) ∩ setA) ∪ ((⋃ i, f i) ∩ setB)) ∪ ((⋃ i, f i) ∩ setC)).ncard :=
            Set.ncard_le_ncard hcov (Set.toFinite _)
        _ ≤ (((⋃ i, f i) ∩ setA) ∪ ((⋃ i, f i) ∩ setB)).ncard + ((⋃ i, f i) ∩ setC).ncard :=
            Set.ncard_union_le _ _
        _ ≤ ((⋃ i, f i) ∩ setA).ncard + ((⋃ i, f i) ∩ setB).ncard + ((⋃ i, f i) ∩ setC).ncard := by
            have := Set.ncard_union_le ((⋃ i, f i) ∩ setA) ((⋃ i, f i) ∩ setB); omega
    have hA_le : ((⋃ i, f i) ∩ setA).ncard ≤ h * w₂ :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq hA_card
    have hB_min : ((⋃ i, f i) ∩ setB).ncard ≤ min (k * h) (min (k * d) (h * d)) := by
      have h1 : d * min k h ≤ k * d := (Nat.mul_le_mul_left d (min_le_left k h)).trans_eq (mul_comm _ _)
      have h2 : d * min k h ≤ h * d := (Nat.mul_le_mul_left d (min_le_right k h)).trans_eq (mul_comm _ _)
      have h3 : h * min k d ≤ k * h := (Nat.mul_le_mul_left h (min_le_left k d)).trans_eq (mul_comm _ _)
      omega
    have hC_min : ((⋃ i, f i) ∩ setC).ncard ≤ min (k * b) (min (k * w₂) (b * w₂)) := by
      have h1 : b * min k w₂ ≤ k * b := (Nat.mul_le_mul_left b (min_le_left k w₂)).trans_eq (mul_comm _ _)
      have h2 : b * min k w₂ ≤ b * w₂ := Nat.mul_le_mul_left b (min_le_right k w₂)
      have h3 : w₂ * min k b ≤ k * w₂ := (Nat.mul_le_mul_left w₂ (min_le_left k b)).trans_eq (mul_comm _ _)
      omega
    unfold Mfn U1 U2 U3 U4 U5
    omega
  -- Conclude CDSColorable
  refine ⟨C, fun k => ?_⟩
  let sizes : Set ℕ := {n | ∃ f : Fin k → Set μ.Cell,
    (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbdd : BddAbove sizes := by
    refine ⟨Fintype.card μ.Cell, ?_⟩
    rintro n ⟨f, _, rfl⟩
    have h1 := Set.ncard_le_ncard (Set.subset_univ (⋃ i, f i)) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  have hsum_union : (⋃ i : Fin k, C.colorClass i.val).ncard = ∑ i < k, (C.colorClass i).ncard := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)))
        (fun i : Fin k => (C.colorClass i.val).toFinset) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hy
      have h1' : x ∈ C.colorClass i.val := Set.mem_toFinset.mp hx
      have h2' : x ∈ C.colorClass j.val := Set.mem_toFinset.mp hy
      have h1 : C x = i.val := h1'
      have h2 : C x = j.val := h2'
      exact hij (Fin.ext (h1.symm.trans h2))
    have hto : (⋃ i : Fin k, C.colorClass i.val).toFinset =
        Finset.univ.biUnion (fun i : Fin k => (C.colorClass i.val).toFinset) := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [Set.ncard_eq_toFinset_card', hto, Finset.card_biUnion hdisj]
    simp only [← Set.ncard_eq_toFinset_card', Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  change ∑ i < k, (C.colorClass i).ncard = sSup sizes
  apply le_antisymm
  · apply le_csSup hbdd
    exact ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, hsum_union⟩
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    rintro n ⟨f, hf, rfl⟩
    rw [hsum_color k]
    exact hupper k f hf

end LatinTableauTwoRect

theorem OMA.solution :
    OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1.H1 := by
  intro μ hover hflat
  obtain ⟨hw2, hlt, _⟩ := hover
  have hmem10 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hcol0 : 2 ≤ μ.colLen 0 := by
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem10
    omega
  set w₂ := μ.rowLen 1
  set d := μ.rowLen 0 - μ.rowLen 1
  set b := μ.colLen 0 - 1
  refine LatinTableauTwoRect.twoRect_cdsColorable μ 1 w₂ d b (by omega) (by omega) (by omega) (by omega) ?_
  rintro ⟨r, c⟩
  constructor
  · intro hmem
    have hr_lt : r < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem (le_refl r) (Nat.zero_le c) hmem)
    have hc_lt : c < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    by_cases hr0 : r = 0
    · left
      subst hr0
      exact ⟨by omega, by omega⟩
    · right
      rw [hflat r (by omega) hr_lt] at hc_lt
      exact ⟨by omega, by omega, hc_lt⟩
  · rintro (⟨hr, hc⟩ | ⟨hr1, hr2, hc⟩)
    · have hr0 : r = 0 := by omega
      subst hr0
      apply YoungDiagram.mem_iff_lt_rowLen.mpr
      omega
    · apply YoungDiagram.mem_iff_lt_rowLen.mpr
      rw [hflat r hr1 (by omega)]
      exact hc
