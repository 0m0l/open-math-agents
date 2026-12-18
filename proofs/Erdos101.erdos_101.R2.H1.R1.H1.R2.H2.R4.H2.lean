import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4

-- Proof of step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R4.H2
-- Credit: @longvvy

/-!
# Popular colour or 3×3 rainbow grid in a dense bipartite graph

Proves `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4.H2` by double-counting 3-stars and 3×3
grids using the cubic Jensen inequality `(∑ f)^3 ≤ |I|^2 * ∑ f^3`. If neither side has a colour
with at least `δ * |S|^2` edges, then at most `3 * δ * |S|^4` triples on a common right neighbour
can repeat a `u`-colour, leaving `≥ (ρ^3 - 3δ) * |S|^4` `u`-rainbow triples; applying the same
bound on the `v`-colours among common right neighbours of `u`-rainbow triples yields at least
`((ρ^3 - 3δ)^3 - 3δ) * |S|^6 > 0` doubly-rainbow 3×3 grids.
-/

namespace Erdos101R4H2Proof

open Finset
open scoped Classical

/-- Elementary cubic Jensen inequality: `(∑ i ∈ I, f i)^3 ≤ |I|^2 * ∑ i ∈ I, (f i)^3`
for nonnegative `f : α → ℝ`. -/
lemma sum_cube_le {α : Type*} (I : Finset α) (f : α → ℝ) (hf : ∀ i ∈ I, 0 ≤ f i) :
    (∑ i ∈ I, f i) ^ 3 ≤ (I.card : ℝ) ^ 2 * ∑ i ∈ I, f i ^ 3 := by
  have hsum_nn : 0 ≤ ∑ i ∈ I, f i := sum_nonneg hf
  have hcs : (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, f i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) f
    simpa [sum_const, nsmul_eq_mul] using h
  have hcheb : (∑ i ∈ I, f i ^ 2) * (∑ i ∈ I, f i) ≤ (I.card : ℝ) * ∑ i ∈ I, f i ^ 3 := by
    have hnn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 * (f i + f j) := by
      refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
      exact mul_nonneg (sq_nonneg _) (add_nonneg (hf i hi) (hf j hj))
    have hexp : ∑ i ∈ I, ∑ j ∈ I, (f i - f j) ^ 2 * (f i + f j) =
        2 * ((I.card : ℝ) * ∑ i ∈ I, f i ^ 3) -
          2 * ((∑ i ∈ I, f i ^ 2) * (∑ i ∈ I, f i)) := by
      have hid (i j : α) :
          (f i - f j) ^ 2 * (f i + f j) =
            (f i ^ 3 + f j ^ 3) - (f i ^ 2 * f j + f i * f j ^ 2) := by ring
      simp_rw [hid, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      simp_rw [← mul_sum, ← sum_mul]
      ring
    linarith
  calc
    (∑ i ∈ I, f i) ^ 3 = (∑ i ∈ I, f i) ^ 2 * (∑ i ∈ I, f i) := by ring
    _ ≤ ((I.card : ℝ) * ∑ i ∈ I, f i ^ 2) * (∑ i ∈ I, f i) :=
        mul_le_mul_of_nonneg_right hcs hsum_nn
    _ = (I.card : ℝ) * ((∑ i ∈ I, f i ^ 2) * (∑ i ∈ I, f i)) := by ring
    _ ≤ (I.card : ℝ) * ((I.card : ℝ) * ∑ i ∈ I, f i ^ 3) :=
        mul_le_mul_of_nonneg_left hcheb (Nat.cast_nonneg _)
    _ = (I.card : ℝ) ^ 2 * ∑ i ∈ I, f i ^ 3 := by ring

/-- General collision bound: if `B` maps injectively into `A × E₀` with `key (toE b) = key' (toA b)`
has size at most `M`, and `f : B → E₀ × A` is injective with `f b = (e, z)` satisfying `key e = key' z`,
then `B.card ≤ A.card * M`. -/
lemma card_le_mul_of_fiber {β γ : Type*} (A : Finset γ) (B : Finset β)
    (E₀ : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (key : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
    (key' : γ → ℝ) (M : ℝ)
    (hM : ∀ z ∈ A, ((E₀.filter fun e => key e = key' z).card : ℝ) ≤ M)
    (toE : β → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (toA : β → γ)
    (h_toE : ∀ b ∈ B, toE b ∈ E₀)
    (h_toA : ∀ b ∈ B, toA b ∈ A)
    (h_eq : ∀ b ∈ B, key (toE b) = key' (toA b))
    (hinj : Set.InjOn (fun b => (toA b, toE b)) (B : Set β)) :
    (B.card : ℝ) ≤ (A.card : ℝ) * M := by
  let emb : β → γ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun b => (toA b, toE b)
  let target := A.biUnion fun z =>
    (E₀.filter fun e => key e = key' z).map ⟨fun e => (z, e), fun _ _ h => (Prod.mk.inj h).2⟩
  have hsub : B.image emb ⊆ target := by
    intro p hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
    rw [mem_biUnion]
    refine ⟨toA b, h_toA b hb, mem_map.mpr ⟨toE b, mem_filter.mpr ⟨h_toE b hb, h_eq b hb⟩, rfl⟩⟩
  have hcard1 : (B.card : ℝ) ≤ (target.card : ℝ) := by
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinj] at hle
    exact_mod_cast hle
  have hcard2 : (target.card : ℝ) ≤ ∑ z ∈ A, ((E₀.filter fun e => key e = key' z).card : ℝ) := by
    have hbi := card_biUnion_le (s := A) (t := fun z =>
      (E₀.filter fun e => key e = key' z).map ⟨fun e => (z, e), fun _ _ h => (Prod.mk.inj h).2⟩)
    simp only [card_map] at hbi
    exact_mod_cast hbi
  have hcard3 : ∑ z ∈ A, ((E₀.filter fun e => key e = key' z).card : ℝ) ≤ (A.card : ℝ) * M := by
    calc
      ∑ z ∈ A, ((E₀.filter fun e => key e = key' z).card : ℝ)
          ≤ ∑ _z ∈ A, M := sum_le_sum hM
      _ = (A.card : ℝ) * M := by simp [mul_comm]
  exact hcard1.trans (hcard2.trans hcard3)

end Erdos101R4H2Proof

open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R4.H2 := by
  classical
  intro ρ hρ
  let δ : ℝ := min (ρ ^ 3 / 6) (ρ ^ 9 / 32)
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ ρ ^ 3 / 6 := min_le_left _ _
  have hδ2 : δ ≤ ρ ^ 9 / 32 := min_le_right _ _
  refine ⟨δ, hδpos, ?_⟩
  intro S E T x y u v hS hTmem_card hTmem hTinj
  by_cases hpop : ∃ U ⊆ T, δ * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ c : ℝ, (∀ e ∈ U, u (x e) = c) ∨ (∀ e ∈ U, v (y e) = c)
  · exact Or.inl hpop
  right
  push Not at hpop
  let P2 := EuclideanSpace ℝ (Fin 2)
  let E₀ : Finset (P2 × P2) := T.image (fun e => (x e, y e))
  have hE₀_card : E₀.card = T.card := card_image_of_injOn hTinj
  have hE₀_sub : E₀ ⊆ S ×ˢ S := by
    intro pq hpq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hpq
    exact mem_product.mpr (hTmem e he)
  have hu_bound (c : ℝ) :
      ((E₀.filter fun pq => u pq.1 = c).card : ℝ) ≤ δ * (S.card : ℝ) ^ 2 := by
    let U := T.filter fun e => u (x e) = c
    have hlt : (U.card : ℝ) < δ * (S.card : ℝ) ^ 2 := by
      by_contra! hle
      obtain ⟨e, he, hne⟩ := (hpop U (filter_subset _ _) hle c).1
      exact hne (mem_filter.mp he).2
    have himg : (U.image fun e => (x e, y e)) = E₀.filter fun pq => u pq.1 = c := by
      ext pq
      simp only [U, E₀, mem_image, mem_filter]
      constructor
      · rintro ⟨e, ⟨he, hue⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, hue⟩
      · rintro ⟨⟨e, he, rfl⟩, hue⟩
        exact ⟨e, ⟨he, hue⟩, rfl⟩
    have hinjU : Set.InjOn (fun e => (x e, y e)) (U : Set E) :=
      hTinj.mono (filter_subset _ _)
    rw [← himg, card_image_of_injOn hinjU]
    exact hlt.le
  have hv_bound (c : ℝ) :
      ((E₀.filter fun pq => v pq.2 = c).card : ℝ) ≤ δ * (S.card : ℝ) ^ 2 := by
    let V := T.filter fun e => v (y e) = c
    have hlt : (V.card : ℝ) < δ * (S.card : ℝ) ^ 2 := by
      by_contra! hle
      obtain ⟨e, he, hne⟩ := (hpop V (filter_subset _ _) hle c).2
      exact hne (mem_filter.mp he).2
    have himg : (V.image fun e => (x e, y e)) = E₀.filter fun pq => v pq.2 = c := by
      ext pq
      simp only [V, E₀, mem_image, mem_filter]
      constructor
      · rintro ⟨e, ⟨he, hve⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, hve⟩
      · rintro ⟨⟨e, he, rfl⟩, hve⟩
        exact ⟨e, ⟨he, hve⟩, rfl⟩
    have hinjV : Set.InjOn (fun e => (x e, y e)) (V : Set E) :=
      hTinj.mono (filter_subset _ _)
    rw [← himg, card_image_of_injOn hinjV]
    exact hlt.le
  let n : ℝ := S.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr hS
  -- Step 1: Count 3-stars `(q, p₀, p₁, p₂)` centered on the right.
  let A (q : P2) : Finset P2 := S.filter fun p => (p, q) ∈ E₀
  have hE₀_sum : ∑ q ∈ S, (A q).card = E₀.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := S)
      (fun pq hpq => (mem_product.mp (hE₀_sub hpq)).2)]
    refine sum_congr rfl fun q _ => ?_
    refine card_bij (fun p _ => (p, q)) (fun p hp => ?_) (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun pq hpq => ?_)
    · obtain ⟨hpS, hpq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpq, rfl⟩
    · obtain ⟨hpq, hq⟩ := mem_filter.mp hpq
      exact ⟨pq.1, mem_filter.mpr ⟨(mem_product.mp (hE₀_sub hpq)).1, by rwa [← hq]⟩,
        Prod.ext rfl hq.symm⟩
  let AllQuad : Finset (P2 × P2 × P2 × P2) :=
    (S ×ˢ S ×ˢ S ×ˢ S).filter fun t =>
      (t.2.1, t.1) ∈ E₀ ∧ (t.2.2.1, t.1) ∈ E₀ ∧ (t.2.2.2, t.1) ∈ E₀
  have hAllQuad_card : AllQuad.card = ∑ q ∈ S, (A q).card ^ 3 := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
      (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)]
    refine sum_congr rfl fun q hq => ?_
    have hfib : (AllQuad.filter fun t => t.1 = q).card = (A q ×ˢ A q ×ˢ A q).card := by
      refine card_bij (fun t _ => (t.2.1, t.2.2.1, t.2.2.2)) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htA, hq_eq⟩ := mem_filter.mp ht
        obtain ⟨hm, h0, h1, h2⟩ := mem_filter.mp htA
        simp only [mem_product] at hm
        simp only [mem_product, A, mem_filter]
        exact ⟨⟨hm.2.1, by rwa [← hq_eq]⟩, ⟨hm.2.2.1, by rwa [← hq_eq]⟩,
          ⟨hm.2.2.2, by rwa [← hq_eq]⟩⟩
      · intro t₁ ht₁ t₂ ht₂ he
        have hq₁ := (mem_filter.mp ht₁).2
        have hq₂ := (mem_filter.mp ht₂).2
        have hp := Prod.mk.inj he
        have hp2 := Prod.mk.inj hp.2
        exact Prod.ext (hq₁.trans hq₂.symm) (Prod.ext hp.1 (Prod.ext hp2.1 hp2.2))
      · rintro ⟨p₀, p₁, p₂⟩ hmem
        simp only [mem_product, A, mem_filter] at hmem
        refine ⟨(q, p₀, p₁, p₂), mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hmem.1.2, hmem.2.1.2,
          hmem.2.2.2⟩, rfl⟩, rfl⟩
        simp only [mem_product]
        exact ⟨hq, hmem.1.1, hmem.2.1.1, hmem.2.2.1⟩
    rw [hfib, card_product, card_product]
    ring
  have hAllQuad_ge : ρ ^ 3 * n ^ 4 ≤ (AllQuad.card : ℝ) := by
    have hsum_ge : ρ * n ^ 2 ≤ ∑ q ∈ S, ((A q).card : ℝ) := by
      have := hTmem_card
      rw [← hE₀_card, ← hE₀_sum] at this
      push_cast at this ⊢
      exact this
    have hjens := Erdos101R4H2Proof.sum_cube_le S (fun q => ((A q).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
    have hpow3 : (ρ * n ^ 2) ^ 3 ≤ (∑ q ∈ S, ((A q).card : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsum_ge 3
    have hcast : (AllQuad.card : ℝ) = ∑ q ∈ S, ((A q).card : ℝ) ^ 3 := by
      rw [hAllQuad_card]
      push_cast
      rfl
    rw [hcast]
    have hcube : ρ ^ 3 * n ^ 6 ≤ n ^ 2 * ∑ q ∈ S, ((A q).card : ℝ) ^ 3 := by
      calc
        ρ ^ 3 * n ^ 6 = (ρ * n ^ 2) ^ 3 := by ring
        _ ≤ (∑ q ∈ S, ((A q).card : ℝ)) ^ 3 := hpow3
        _ ≤ n ^ 2 * ∑ q ∈ S, ((A q).card : ℝ) ^ 3 := hjens
    nlinarith [sq_pos_of_pos hn_pos]
  -- Step 2: Remove `u`-collisions among `(p₀, p₁, p₂)`.
  let Rainbow_u : Finset (P2 × P2 × P2 × P2) :=
    AllQuad.filter fun t =>
      u t.2.1 ≠ u t.2.2.1 ∧ u t.2.1 ≠ u t.2.2.2 ∧ u t.2.2.1 ≠ u t.2.2.2
  have hbad_u_bound (idx : Fin 3) :
      ((AllQuad.filter fun t =>
        match idx with
        | 0 => u t.2.1 = u t.2.2.1
        | 1 => u t.2.1 = u t.2.2.2
        | 2 => u t.2.2.1 = u t.2.2.2).card : ℝ) ≤ δ * n ^ 4 := by
    let S2 := S ×ˢ S
    have hS2_card : (S2.card : ℝ) = n ^ 2 := by
      simp [S2, card_product, n, sq]
    fin_cases idx
    · let B := AllQuad.filter fun t => u t.2.1 = u t.2.2.1
      have h := Erdos101R4H2Proof.card_le_mul_of_fiber S2 B E₀
        (fun pq => u pq.1) (fun z => u z.1) (δ * n ^ 2)
        (fun z _ => hu_bound (u z.1))
        (fun t => (t.2.1, t.1)) (fun t => (t.2.2.1, t.2.2.2))
        (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2.1)
        (fun t ht => by
          have hm := (mem_filter.mp (mem_filter.mp ht).1).1
          simp only [mem_product] at hm ⊢
          exact mem_product.mpr ⟨hm.2.2.1, hm.2.2.2⟩)
        (fun t ht => (mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ he => by
          have hp := Prod.mk.inj he
          have h1 := Prod.mk.inj hp.1
          have h2 := Prod.mk.inj hp.2
          exact Prod.ext h2.2 (Prod.ext h2.1 (Prod.ext h1.1 h1.2)))
      rw [hS2_card] at h
      exact h.trans_eq (by ring)
    · let B := AllQuad.filter fun t => u t.2.1 = u t.2.2.2
      have h := Erdos101R4H2Proof.card_le_mul_of_fiber S2 B E₀
        (fun pq => u pq.1) (fun z => u z.2) (δ * n ^ 2)
        (fun z _ => hu_bound (u z.2))
        (fun t => (t.2.1, t.1)) (fun t => (t.2.2.1, t.2.2.2))
        (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2.1)
        (fun t ht => by
          have hm := (mem_filter.mp (mem_filter.mp ht).1).1
          simp only [mem_product] at hm ⊢
          exact mem_product.mpr ⟨hm.2.2.1, hm.2.2.2⟩)
        (fun t ht => (mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ he => by
          have hp := Prod.mk.inj he
          have h1 := Prod.mk.inj hp.1
          have h2 := Prod.mk.inj hp.2
          exact Prod.ext h2.2 (Prod.ext h2.1 (Prod.ext h1.1 h1.2)))
      rw [hS2_card] at h
      exact h.trans_eq (by ring)
    · let B := AllQuad.filter fun t => u t.2.2.1 = u t.2.2.2
      have h := Erdos101R4H2Proof.card_le_mul_of_fiber S2 B E₀
        (fun pq => u pq.1) (fun z => u z.2) (δ * n ^ 2)
        (fun z _ => hu_bound (u z.2))
        (fun t => (t.2.2.1, t.1)) (fun t => (t.2.1, t.2.2.2))
        (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2.2.1)
        (fun t ht => by
          have hm := (mem_filter.mp (mem_filter.mp ht).1).1
          simp only [mem_product] at hm ⊢
          exact mem_product.mpr ⟨hm.2.1, hm.2.2.2⟩)
        (fun t ht => (mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ he => by
          have hp := Prod.mk.inj he
          have h1 := Prod.mk.inj hp.1
          have h2 := Prod.mk.inj hp.2
          exact Prod.ext h2.2 (Prod.ext h1.1 (Prod.ext h2.1 h1.2)))
      rw [hS2_card] at h
      exact h.trans_eq (by ring)
  have hRainbow_u_ge : (ρ ^ 3 - 3 * δ) * n ^ 4 ≤ (Rainbow_u.card : ℝ) := by
    let B0 := AllQuad.filter fun t => u t.2.1 = u t.2.2.1
    let B1 := AllQuad.filter fun t => u t.2.1 = u t.2.2.2
    let B2 := AllQuad.filter fun t => u t.2.2.1 = u t.2.2.2
    have hsplit : AllQuad.card ≤ Rainbow_u.card + B0.card + B1.card + B2.card := by
      have hsub : AllQuad ⊆ Rainbow_u ∪ (B0 ∪ B1 ∪ B2) := by
        intro t ht
        by_cases h01 : u t.2.1 = u t.2.2.1
        · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, h01⟩)))
        by_cases h02 : u t.2.1 = u t.2.2.2
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, h02⟩)))
        by_cases h12 : u t.2.2.1 = u t.2.2.2
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ht, h12⟩))
        exact mem_union_left _ (mem_filter.mpr ⟨ht, h01, h02, h12⟩)
      have hc := card_le_card hsub
      have hu1 := card_union_le Rainbow_u (B0 ∪ B1 ∪ B2)
      have hu2 := card_union_le (B0 ∪ B1) B2
      have hu3 := card_union_le B0 B1
      omega
    have hc_real : (AllQuad.card : ℝ) ≤ Rainbow_u.card + B0.card + B1.card + B2.card := by
      exact_mod_cast hsplit
    have hb0 := hbad_u_bound 0
    have hb1 := hbad_u_bound 1
    have hb2 := hbad_u_bound 2
    linarith
  -- Step 3: Group `Rainbow_u` by `P = (p₀, p₁, p₂)` and apply cubic Jensen again.
  let GoodP : Finset (P2 × P2 × P2) :=
    (S ×ˢ S ×ˢ S).filter fun P => u P.1 ≠ u P.2.1 ∧ u P.1 ≠ u P.2.2 ∧ u P.2.1 ≠ u P.2.2
  let B (P : P2 × P2 × P2) : Finset P2 :=
    S.filter fun q => (P.1, q) ∈ E₀ ∧ (P.2.1, q) ∈ E₀ ∧ (P.2.2, q) ∈ E₀
  have hRainbow_sum : Rainbow_u.card = ∑ P ∈ GoodP, (B P).card := by
    have hPmem : ∀ t ∈ Rainbow_u, t.2 ∈ GoodP := by
      intro t ht
      obtain ⟨htA, hu01, hu02, hu12⟩ := mem_filter.mp ht
      have hm := (mem_filter.mp htA).1
      simp only [mem_product] at hm
      simp only [GoodP, mem_filter, mem_product]
      exact ⟨⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩, hu01, hu02, hu12⟩
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := GoodP) hPmem]
    refine sum_congr rfl fun P hP => ?_
    symm
    refine card_bij (fun q _ => (q, P)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).1) ?_
    · intro q hq
      obtain ⟨hqS, h0, h1, h2⟩ := mem_filter.mp hq
      obtain ⟨hPS, hu01, hu02, hu12⟩ := mem_filter.mp hP
      simp only [mem_product] at hPS
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_, h0, h1, h2⟩, hu01, hu02, hu12⟩, rfl⟩
      simp only [mem_product]
      exact ⟨hqS, hPS⟩
    · intro t ht
      obtain ⟨htR, hP_eq⟩ := mem_filter.mp ht
      obtain ⟨htA, _⟩ := mem_filter.mp htR
      obtain ⟨hm, h0, h1, h2⟩ := mem_filter.mp htA
      simp only [mem_product] at hm
      refine ⟨t.1, mem_filter.mpr ⟨hm.1, ?_⟩, Prod.ext rfl hP_eq.symm⟩
      rw [← hP_eq]
      exact ⟨h0, h1, h2⟩
  let AllGrid : Finset ((P2 × P2 × P2) × (P2 × P2 × P2)) :=
    (GoodP ×ˢ (S ×ˢ S ×ˢ S)).filter fun g =>
      g.2.1 ∈ B g.1 ∧ g.2.2.1 ∈ B g.1 ∧ g.2.2.2 ∈ B g.1
  have hAllGrid_card : AllGrid.card = ∑ P ∈ GoodP, (B P).card ^ 3 := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := GoodP)
      (fun g hg => (mem_product.mp (mem_filter.mp hg).1).1)]
    refine sum_congr rfl fun P hP => ?_
    have hfib : (AllGrid.filter fun g => g.1 = P).card = (B P ×ˢ B P ×ˢ B P).card := by
      refine card_bij (fun g _ => g.2) ?_ ?_ ?_
      · intro g hg
        obtain ⟨hgA, hP_eq⟩ := mem_filter.mp hg
        obtain ⟨_, hb0, hb1, hb2⟩ := mem_filter.mp hgA
        simp only [mem_product]
        exact ⟨by rwa [← hP_eq], by rwa [← hP_eq], by rwa [← hP_eq]⟩
      · intro g₁ hg₁ g₂ hg₂ he
        exact Prod.ext ((mem_filter.mp hg₁).2.trans (mem_filter.mp hg₂).2.symm) he
      · rintro ⟨q₀, q₁, q₂⟩ hmem
        simp only [mem_product] at hmem
        refine ⟨(P, q₀, q₁, q₂), mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hmem.1, hmem.2.1, hmem.2.2⟩,
          rfl⟩, rfl⟩
        simp only [mem_product, B, mem_filter] at hmem ⊢
        exact ⟨hP, hmem.1.1, hmem.2.1.1, hmem.2.2.1⟩
    rw [hfib, card_product, card_product]
    ring
  have hAllGrid_ge : (ρ ^ 3 - 3 * δ) ^ 3 * n ^ 6 ≤ (AllGrid.card : ℝ) := by
    have hGoodP_le : (GoodP.card : ℝ) ≤ n ^ 3 := by
      have hle : (GoodP.card : ℝ) ≤ ((S ×ˢ S ×ˢ S).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      have hcr : ((S ×ˢ S ×ˢ S).card : ℝ) = n ^ 3 := by
        simp [card_product, n, pow_three]
      exact hle.trans_eq hcr
    have hGoodP_pos : 0 < (GoodP.card : ℝ) := by
      by_contra! h0
      have hzc : GoodP.card = 0 := by
        have : (GoodP.card : ℝ) ≤ 0 := h0
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      have hRu0 : Rainbow_u.card = 0 := by rw [hRainbow_sum, Finset.card_eq_zero.mp hzc]; simp
      have hRu_pos : 0 < (Rainbow_u.card : ℝ) := by
        have hpos_val : 0 < ρ ^ 3 - 3 * δ := by linarith
        have := lt_of_lt_of_le (mul_pos hpos_val (pow_pos hn_pos 4)) hRainbow_u_ge
        exact this
      rw [hRu0] at hRu_pos
      simp at hRu_pos
    have hpos_coef : 0 ≤ ρ ^ 3 - 3 * δ := by linarith
    have hjens := Erdos101R4H2Proof.sum_cube_le GoodP (fun P => ((B P).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
    have hsum_eq : ∑ P ∈ GoodP, ((B P).card : ℝ) = (Rainbow_u.card : ℝ) := by
      rw [hRainbow_sum]; push_cast; rfl
    have hpow3 : ((ρ ^ 3 - 3 * δ) * n ^ 4) ^ 3 ≤ (∑ P ∈ GoodP, ((B P).card : ℝ)) ^ 3 := by
      rw [hsum_eq]
      exact pow_le_pow_left₀ (by positivity) hRainbow_u_ge 3
    have hcast : (AllGrid.card : ℝ) = ∑ P ∈ GoodP, ((B P).card : ℝ) ^ 3 := by
      rw [hAllGrid_card]; push_cast; rfl
    have hGoodP_sq : (GoodP.card : ℝ) ^ 2 ≤ n ^ 6 := by
      calc
        (GoodP.card : ℝ) ^ 2 ≤ (n ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hGoodP_le 2
        _ = n ^ 6 := by ring
    have hsum3_nn : 0 ≤ ∑ P ∈ GoodP, ((B P).card : ℝ) ^ 3 :=
      sum_nonneg fun P _ => pow_nonneg (Nat.cast_nonneg _) 3
    have h1 : (ρ ^ 3 - 3 * δ) ^ 3 * n ^ 12 ≤ n ^ 6 * (AllGrid.card : ℝ) := by
      calc
        (ρ ^ 3 - 3 * δ) ^ 3 * n ^ 12 = ((ρ ^ 3 - 3 * δ) * n ^ 4) ^ 3 := by ring
        _ ≤ (∑ P ∈ GoodP, ((B P).card : ℝ)) ^ 3 := hpow3
        _ ≤ (GoodP.card : ℝ) ^ 2 * ∑ P ∈ GoodP, ((B P).card : ℝ) ^ 3 := hjens
        _ ≤ n ^ 6 * ∑ P ∈ GoodP, ((B P).card : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hGoodP_sq hsum3_nn
        _ = n ^ 6 * (AllGrid.card : ℝ) := by rw [hcast]
    nlinarith [pow_pos hn_pos 6]
  -- Step 4: Remove `v`-collisions among `(q₀, q₁, q₂)`.
  let Grid := AllGrid.filter fun g =>
    v g.2.1 ≠ v g.2.2.1 ∧ v g.2.1 ≠ v g.2.2.2 ∧ v g.2.2.1 ≠ v g.2.2.2
  have hbad_v_bound (idx : Fin 3) :
      ((AllGrid.filter fun g =>
        match idx with
        | 0 => v g.2.1 = v g.2.2.1
        | 1 => v g.2.1 = v g.2.2.2
        | 2 => v g.2.2.1 = v g.2.2.2).card : ℝ) ≤ δ * n ^ 6 := by
    let S4 := S ×ˢ S ×ˢ S ×ˢ S
    have hS4_card : (S4.card : ℝ) = n ^ 4 := by
      simp [S4, card_product, n]
      ring
    fin_cases idx
    · let C := AllGrid.filter fun g => v g.2.1 = v g.2.2.1
      have h := Erdos101R4H2Proof.card_le_mul_of_fiber S4 C E₀
        (fun pq => v pq.2) (fun z => v z.2.2.1) (δ * n ^ 2)
        (fun z _ => hv_bound (v z.2.2.1))
        (fun g => (g.1.1, g.2.1)) (fun g => (g.1.2.1, g.1.2.2, g.2.2.1, g.2.2.2))
        (fun g hg => (mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).2.1).2.1)
        (fun g hg => by
          have hg1 := (mem_filter.mp (mem_filter.mp hg).1).1
          simp only [mem_product, GoodP, mem_filter] at hg1 ⊢
          exact mem_product.mpr ⟨hg1.1.1.2.1, mem_product.mpr ⟨hg1.1.1.2.2,
            mem_product.mpr ⟨hg1.2.2.1, hg1.2.2.2⟩⟩⟩)
        (fun g hg => (mem_filter.mp hg).2)
        (fun g₁ _ g₂ _ he => by
          have hp := Prod.mk.inj he
          have h1 := Prod.mk.inj hp.1
          have h12 := Prod.mk.inj h1.2
          have h122 := Prod.mk.inj h12.2
          have h2 := Prod.mk.inj hp.2
          exact Prod.ext (Prod.ext h2.1 (Prod.ext h1.1 h12.1))
            (Prod.ext h2.2 (Prod.ext h122.1 h122.2)))
      rw [hS4_card] at h
      exact h.trans_eq (by ring)
    · let C := AllGrid.filter fun g => v g.2.1 = v g.2.2.2
      have h := Erdos101R4H2Proof.card_le_mul_of_fiber S4 C E₀
        (fun pq => v pq.2) (fun z => v z.2.2.2) (δ * n ^ 2)
        (fun z _ => hv_bound (v z.2.2.2))
        (fun g => (g.1.1, g.2.1)) (fun g => (g.1.2.1, g.1.2.2, g.2.2.1, g.2.2.2))
        (fun g hg => (mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).2.1).2.1)
        (fun g hg => by
          have hg1 := (mem_filter.mp (mem_filter.mp hg).1).1
          simp only [mem_product, GoodP, mem_filter] at hg1 ⊢
          exact mem_product.mpr ⟨hg1.1.1.2.1, mem_product.mpr ⟨hg1.1.1.2.2,
            mem_product.mpr ⟨hg1.2.2.1, hg1.2.2.2⟩⟩⟩)
        (fun g hg => (mem_filter.mp hg).2)
        (fun g₁ _ g₂ _ he => by
          have hp := Prod.mk.inj he
          have h1 := Prod.mk.inj hp.1
          have h12 := Prod.mk.inj h1.2
          have h122 := Prod.mk.inj h12.2
          have h2 := Prod.mk.inj hp.2
          exact Prod.ext (Prod.ext h2.1 (Prod.ext h1.1 h12.1))
            (Prod.ext h2.2 (Prod.ext h122.1 h122.2)))
      rw [hS4_card] at h
      exact h.trans_eq (by ring)
    · let C := AllGrid.filter fun g => v g.2.2.1 = v g.2.2.2
      have h := Erdos101R4H2Proof.card_le_mul_of_fiber S4 C E₀
        (fun pq => v pq.2) (fun z => v z.2.2.2) (δ * n ^ 2)
        (fun z _ => hv_bound (v z.2.2.2))
        (fun g => (g.1.1, g.2.2.1)) (fun g => (g.1.2.1, g.1.2.2, g.2.1, g.2.2.2))
        (fun g hg => (mem_filter.mp (mem_filter.mp (mem_filter.mp hg).1).2.2.1).2.1)
        (fun g hg => by
          have hg1 := (mem_filter.mp (mem_filter.mp hg).1).1
          simp only [mem_product, GoodP, mem_filter] at hg1 ⊢
          exact mem_product.mpr ⟨hg1.1.1.2.1, mem_product.mpr ⟨hg1.1.1.2.2,
            mem_product.mpr ⟨hg1.2.1, hg1.2.2.2⟩⟩⟩)
        (fun g hg => (mem_filter.mp hg).2)
        (fun g₁ _ g₂ _ he => by
          have hp := Prod.mk.inj he
          have h1 := Prod.mk.inj hp.1
          have h12 := Prod.mk.inj h1.2
          have h122 := Prod.mk.inj h12.2
          have h2 := Prod.mk.inj hp.2
          exact Prod.ext (Prod.ext h2.1 (Prod.ext h1.1 h12.1))
            (Prod.ext h122.1 (Prod.ext h2.2 h122.2)))
      rw [hS4_card] at h
      exact h.trans_eq (by ring)
  have hGrid_pos : 0 < Grid.card := by
    let C0 := AllGrid.filter fun g => v g.2.1 = v g.2.2.1
    let C1 := AllGrid.filter fun g => v g.2.1 = v g.2.2.2
    let C2 := AllGrid.filter fun g => v g.2.2.1 = v g.2.2.2
    have hsplit : AllGrid.card ≤ Grid.card + C0.card + C1.card + C2.card := by
      have hsub : AllGrid ⊆ Grid ∪ (C0 ∪ C1 ∪ C2) := by
        intro g hg
        by_cases h01 : v g.2.1 = v g.2.2.1
        · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, h01⟩)))
        by_cases h02 : v g.2.1 = v g.2.2.2
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg, h02⟩)))
        by_cases h12 : v g.2.2.1 = v g.2.2.2
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hg, h12⟩))
        exact mem_union_left _ (mem_filter.mpr ⟨hg, h01, h02, h12⟩)
      have hc := card_le_card hsub
      have hu1 := card_union_le Grid (C0 ∪ C1 ∪ C2)
      have hu2 := card_union_le (C0 ∪ C1) C2
      have hu3 := card_union_le C0 C1
      omega
    have hc_real : (AllGrid.card : ℝ) ≤ Grid.card + C0.card + C1.card + C2.card := by
      exact_mod_cast hsplit
    have hc0 := hbad_v_bound 0
    have hc1 := hbad_v_bound 1
    have hc2 := hbad_v_bound 2
    have hpow_ge : ρ ^ 9 / 8 ≤ (ρ ^ 3 - 3 * δ) ^ 3 := by
      have hlin : ρ ^ 3 / 2 ≤ ρ ^ 3 - 3 * δ := by linarith
      calc
        ρ ^ 9 / 8 = (ρ ^ 3 / 2) ^ 3 := by ring
        _ ≤ (ρ ^ 3 - 3 * δ) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
    have hdiff_pos : 0 < ((ρ ^ 3 - 3 * δ) ^ 3 - 3 * δ) * n ^ 6 := by
      have hcoef : 0 < (ρ ^ 3 - 3 * δ) ^ 3 - 3 * δ := by linarith [pow_pos hρ 9]
      exact mul_pos hcoef (pow_pos hn_pos 6)
    have hGrid_real : ((ρ ^ 3 - 3 * δ) ^ 3 - 3 * δ) * n ^ 6 ≤ (Grid.card : ℝ) := by
      nlinarith
    exact_mod_cast hdiff_pos.trans_le hGrid_real
  obtain ⟨⟨⟨p₀, p₁, p₂⟩, ⟨q₀, q₁, q₂⟩⟩, hg⟩ := card_pos.mp hGrid_pos
  obtain ⟨hgA, hv01, hv02, hv12⟩ := mem_filter.mp hg
  obtain ⟨hgp, hq0, hq1, hq2⟩ := mem_filter.mp hgA
  have hPu := (mem_filter.mp (mem_product.mp hgp).1).2
  have hb0 := (mem_filter.mp hq0).2
  have hb1 := (mem_filter.mp hq1).2
  have hb2 := (mem_filter.mp hq2).2
  refine ⟨![p₀, p₁, p₂], ![q₀, q₁, q₂], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact False.elim (hPu.1 hij)
    · exact False.elim (hPu.2.1 hij)
    · exact False.elim (hPu.1 hij.symm)
    · exact False.elim (hPu.2.2 hij)
    · exact False.elim (hPu.2.1 hij.symm)
    · exact False.elim (hPu.2.2 hij.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact False.elim (hv01 hij)
    · exact False.elim (hv02 hij)
    · exact False.elim (hv01 hij.symm)
    · exact False.elim (hv12 hij)
    · exact False.elim (hv02 hij.symm)
    · exact False.elim (hv12 hij.symm)
  · intro i j
    have hmem : (![p₀, p₁, p₂] i, ![q₀, q₁, q₂] j) ∈ E₀ := by
      fin_cases i <;> fin_cases j <;> simp [hb0, hb1, hb2]
    obtain ⟨e, he, heq⟩ := mem_image.mp hmem
    exact ⟨e, he, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
