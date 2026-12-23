import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2

/-!
The projection onto the first and third coordinates is injective by the
edge-disjointness of the marked triangles. The second moment of the third
coordinate multiplicities therefore gives a cubic number of ordered pairs of
distinct marked triangles with a common third point. The two marked lines
are distinct, so each such pair has nonzero oriented area.

At least half of this explicit family has parallel connectors or at least
half has transverse connectors. The remaining incidence bounds are stated
separately for these two families.
-/

-- Credit: @maxkrut
-- This refines the projective-center decomposition by @perturbedmuffin in PR #78757.

namespace OMA.Erdos101FanCount

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private def column (T : Finset (α × α × α)) (z : α) : Finset (α × α × α) :=
  T.filter (fun t => t.2.2 = z)

private def columnPairs (T : Finset (α × α × α)) (z : α) :
    Finset ((α × α × α) × (α × α × α)) :=
  (column T z ×ˢ column T z).filter (fun ef => ef.1 ≠ ef.2)

private theorem card_columnPairs (T : Finset (α × α × α)) (z : α) :
    (columnPairs T z).card = (column T z).card ^ 2 - (column T z).card := by
  let F := column T z
  let diagonal := F.image (fun e => (e, e))
  have hdiag : ((F ×ˢ F)).filter (fun ef => ef.1 = ef.2) = diagonal := by
    ext ef
    rcases ef with ⟨e, f⟩
    simp only [mem_filter, mem_product, diagonal, mem_image]
    constructor
    · rintro ⟨⟨he, _⟩, hef⟩
      change e = f at hef
      subst f
      exact ⟨e, he, rfl⟩
    · rintro ⟨q, hq, hqef⟩
      cases hqef
      exact ⟨⟨hq, hq⟩, rfl⟩
  have hsub : diagonal ⊆ (F ×ˢ F) := hdiag ▸ filter_subset _ _
  have hdiagCard : diagonal.card = F.card :=
    card_image_of_injective _ (fun e f h => congrArg Prod.fst h)
  have hdiff : columnPairs T z = (F ×ˢ F) \ diagonal := by
    ext ef
    rw [← hdiag]
    simp only [columnPairs, F, mem_filter, mem_sdiff]
    tauto
  rw [hdiff, card_sdiff_of_subset hsub, card_product, hdiagCard, pow_two]

/-- A dense set of triples with injective first-and-third projection gives a
cubic number of ordered first-coordinate pairs sharing a third coordinate. -/
theorem common_column_fans [Fintype α] (T : Finset (α × α × α))
    (hkey : Set.InjOn (fun t : α × α × α => (t.1, t.2.2)) (T : Set (α × α × α)))
    {μ : ℝ} (hμ : 0 < μ)
    (hsize : 2 ≤ μ ^ 2 * (Fintype.card α : ℝ))
    (hdense : μ * (Fintype.card α : ℝ) ^ 2 ≤ (T.card : ℝ)) :
    ∃ V : Finset (α × α × α), μ ^ 2 / 2 * (Fintype.card α : ℝ) ^ 3 ≤ (V.card : ℝ) ∧
      ∀ t ∈ V, t.1 ≠ t.2.1 ∧
        ∃ P Q : α, (t.1, P, t.2.2) ∈ T ∧ (t.2.1, Q, t.2.2) ∈ T := by
  classical
  let degree (z : α) := (column T z).card
  let n : ℝ := Fintype.card α
  let pairs := (Finset.univ : Finset α).biUnion (columnPairs T)
  let toFan (ef : (α × α × α) × (α × α × α)) : α × α × α :=
    (ef.1.1, ef.2.1, ef.1.2.2)
  have hfiber {z : α} {ef : (α × α × α) × (α × α × α)} (h : ef ∈ columnPairs T z) :
      ef.1 ∈ T ∧ ef.2 ∈ T ∧ ef.1.2.2 = z ∧ ef.2.2.2 = z ∧ ef.1 ≠ ef.2 := by
    obtain ⟨hp, hne⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨haT, haz⟩ := mem_filter.mp ha
    obtain ⟨hbT, hbz⟩ := mem_filter.mp hb
    exact ⟨haT, hbT, haz, hbz, hne⟩
  have hpair {ef : (α × α × α) × (α × α × α)} (h : ef ∈ pairs) :
      ef.1 ∈ T ∧ ef.2 ∈ T ∧ ef.1.2.2 = ef.2.2.2 ∧ ef.1 ≠ ef.2 := by
    obtain ⟨z, -, hz⟩ := mem_biUnion.mp h
    obtain ⟨ha, hb, haz, hbz, hne⟩ := hfiber hz
    exact ⟨ha, hb, haz.trans hbz.symm, hne⟩
  have hdisjoint : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint (columnPairs T) := by
    intro z _ w _ hzw
    exact Finset.disjoint_left.mpr fun _ hz hw =>
      hzw ((hfiber hz).2.2.1.symm.trans (hfiber hw).2.2.1)
  have hinj : Set.InjOn toFan (pairs : Set ((α × α × α) × (α × α × α))) := by
    intro ef hef fg hfg h
    obtain ⟨he, hf, hcz, _⟩ := hpair hef
    obtain ⟨he', hf', hcz', _⟩ := hpair hfg
    simp only [toFan, Prod.mk.injEq] at h
    obtain ⟨hfirst, hsecond, hthird⟩ := h
    exact Prod.ext
      (hkey he he' (Prod.ext hfirst hthird))
      (hkey hf hf' (Prod.ext hsecond (hcz.symm.trans (hthird.trans hcz'))))
  have hsum : T.card = ∑ z : α, degree z :=
    card_eq_sum_card_fiberwise (f := fun t : α × α × α => t.2.2)
      (s := T) (t := Finset.univ) (fun _ _ => mem_univ _)
  have hsumReal : (T.card : ℝ) = ∑ z : α, (degree z : ℝ) := by exact_mod_cast hsum
  have hsquareCard (z : α) : degree z ≤ degree z ^ 2 := by
    by_cases hz : degree z = 0
    · simp [hz]
    · simpa [pow_two] using Nat.mul_le_mul_left (degree z) (Nat.one_le_iff_ne_zero.mpr hz)
  have hpairsCard : (pairs.card : ℝ) = (∑ z : α, (degree z : ℝ) ^ 2) - (T.card : ℝ) := by
    rw [show pairs.card = ∑ z : α, (columnPairs T z).card from card_biUnion hdisjoint]
    push_cast
    have pointwise (z : α) :
        ((columnPairs T z).card : ℝ) = (degree z : ℝ) ^ 2 - (degree z : ℝ) := by
      rw [card_columnPairs, Nat.cast_sub (hsquareCard z), Nat.cast_pow]
    simp_rw [pointwise]
    rw [sum_sub_distrib, hsumReal]
  have hboundT : (T.card : ℝ) ≤ n ^ 2 := by
    have hle := card_le_card (subset_univ (T.image (fun t => (t.1, t.2.2))))
    rw [card_image_of_injOn hkey, card_univ, Fintype.card_prod] at hle
    dsimp only [n]
    rw [pow_two]
    exact_mod_cast hle
  have hnpos : 0 < n := by
    by_contra! hn
    have hzero : n = 0 := le_antisymm hn (by positivity)
    change 2 ≤ μ ^ 2 * n at hsize
    rw [hzero] at hsize
    norm_num at hsize
  have hsumsq : (T.card : ℝ) ^ 2 ≤ n * ∑ z : α, (degree z : ℝ) ^ 2 := by
    rw [hsumReal]
    simpa only [card_univ, n] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset α)) (f := fun z => (degree z : ℝ))
  have hdenseSq : (μ * n ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdense 2
  have hsumsqLower : μ ^ 2 * n ^ 3 ≤ ∑ z : α, (degree z : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hnpos).mp
    calc
      n * (μ ^ 2 * n ^ 3) = (μ * n ^ 2) ^ 2 := by ring
      _ ≤ n * ∑ z : α, (degree z : ℝ) ^ 2 := hdenseSq.trans hsumsq
  have hsmall : n ^ 2 ≤ μ ^ 2 / 2 * n ^ 3 := by
    calc
      n ^ 2 = 2 * (n ^ 2 / 2) := by ring
      _ ≤ (μ ^ 2 * n) * (n ^ 2 / 2) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = μ ^ 2 / 2 * n ^ 3 := by ring
  refine ⟨pairs.image toFan, ?_, ?_⟩
  · change μ ^ 2 / 2 * n ^ 3 ≤ ((pairs.image toFan).card : ℝ)
    rw [card_image_of_injOn hinj, hpairsCard]
    have htail := sub_le_sub hsumsqLower hboundT
    linarith only [hsmall, htail]
  · intro t ht
    obtain ⟨ef, hef, rfl⟩ := mem_image.mp ht
    obtain ⟨he, hf, hthird, hne⟩ := hpair hef
    have hfirst : ef.1.1 ≠ ef.2.1 := fun heq =>
      hne (hkey he hf (Prod.ext heq hthird))
    refine ⟨hfirst, ef.1.2.1, ef.2.2.1, ?_, ?_⟩
    · exact he
    · simpa only [toFan, hthird] using hf

end OMA.Erdos101FanCount

open AffineSubspace

namespace OMA.Erdos101Geometry

theorem area_nonzero_of_distinct_lines
    (X Y Z P Q : EuclideanSpace ℝ (Fin 2))
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hZX : Z ∈ line[ℝ, X, P]) (hZY : Z ∈ line[ℝ, Y, Q])
    (hLines : line[ℝ, X, P] ≠ line[ℝ, Y, Q]) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) ≠ 0 := by
  intro hdet
  have by_coordinates : ∀ U V : EuclideanSpace ℝ (Fin 2),
      U 0 = V 0 → U 1 = V 1 → U = V := by
    intro U V h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hparam : ∃ r : ℝ, r • (Z - X) + X = Y := by
    by_cases h0 : Z 0 = X 0
    · have h1 : Z 1 - X 1 ≠ 0 := sub_ne_zero.mpr fun h =>
        hXZ ((by_coordinates Z X h0 h).symm)
      have hY : Y 0 = X 0 := by
        rw [h0, sub_self, mul_zero, sub_zero] at hdet
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right h1)
      let r : ℝ := (Y 1 - X 1) / (Z 1 - X 1)
      refine ⟨r, by_coordinates _ _ ?_ ?_⟩
      · change r * (Z 0 - X 0) + X 0 = Y 0
        rw [h0, sub_self, mul_zero, zero_add, hY]
      · change r * (Z 1 - X 1) + X 1 = Y 1
        dsimp [r]
        rw [div_mul_cancel₀ _ h1, sub_add_cancel]
    · have h0' : Z 0 - X 0 ≠ 0 := sub_ne_zero.mpr h0
      let r : ℝ := (Y 0 - X 0) / (Z 0 - X 0)
      refine ⟨r, by_coordinates _ _ ?_ ?_⟩
      · change r * (Z 0 - X 0) + X 0 = Y 0
        dsimp [r]
        rw [div_mul_cancel₀ _ h0', sub_add_cancel]
      · change r * (Z 1 - X 1) + X 1 = Y 1
        have he : r * (Z 1 - X 1) = Y 1 - X 1 := by
          dsimp [r]
          rw [div_mul_eq_mul_div]
          exact (div_eq_iff h0').2 (sub_eq_zero.mp hdet)
        rw [he, sub_add_cancel]
  obtain ⟨r, hr⟩ := hparam
  have hYX : Y ∈ line[ℝ, X, Z] := by
    rw [← hr]
    simpa only [vsub_eq_sub, vadd_eq_add] using
      (smul_vsub_vadd_mem_affineSpan_pair r X Z)
  have h1 : line[ℝ, X, Z] = line[ℝ, X, P] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ X P) hZX hXZ
  have h2 : line[ℝ, Y, Z] = line[ℝ, Y, Q] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ Y Q) hZY hYZ
  have h3 : line[ℝ, Y, Z] = line[ℝ, X, Z] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hYX (right_mem_affineSpan_pair ℝ X Z) hYZ
  exact hLines (h1.symm.trans (h3.symm.trans h2))

end OMA.Erdos101Geometry

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

private def area (U V X : ℝ²) : ℝ :=
  (V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0)

/-- The ordered pairs of row vertices with a common third vertex and
nonzero oriented area. -/
private noncomputable def candidates (S : Finset ℝ²) (T : Finset (S × S × S)) :
    Finset (S × S × S) := by
  classical
  exact Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ ∃ P Q : S, (t.1, P, t.2.2) ∈ T ∧
      (t.2.1, Q, t.2.2) ∈ T ∧ area t.1 t.2.1 t.2.2 ≠ 0

/-- Candidate triples whose center is incident to at least σ times the
number of ambient points, counted by ordered pairs. -/
private noncomputable def richCandidates (S : Finset ℝ²) (T : Finset (S × S × S)) (σ : ℝ) :
    Finset (S × S × S) := by
  classical
  exact (candidates S T).filter fun t =>
    ∃ P Q : S, (t.1, P, t.2.2) ∈ T ∧ (t.2.1, Q, t.2.2) ∈ T ∧
      area t.1 t.2.1 t.2.2 ≠ 0 ∧
      σ * (S.card : ℝ) ≤ (((S ×ˢ S).filter (fun z => z.1 ≠ z.2 ∧
        area z.1 z.2 t.1 * area P Q t.2.1 =
          area z.1 z.2 t.2.1 * area P Q t.1)).card : ℝ)

private theorem candidates_card (S : Finset ℝ²) (T : Finset (S × S × S))
    (hd : ExplicitDisjoint T)
    (hLines : (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hOffBase : ∀ e ∈ T, e.1 ≠ e.2.2)
    (hBase : ∀ e ∈ T, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
    {μ : ℝ} (hμ : 0 < μ) (hSize : 2 ≤ μ ^ 2 * (S.card : ℝ))
    (hDense : μ * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ)) :
    μ ^ 2 / 2 * (S.card : ℝ) ^ 3 ≤ ((candidates S T).card : ℝ) := by
  classical
  letI : ExplicitDisjoint T := hd
  have hkey : Set.InjOn (fun t : S × S × S => (t.1, t.2.2)) (T : Set (S × S × S)) := by
    rintro ⟨A, P, C⟩ hA ⟨B, Q, D⟩ hB h
    have hAB : A = B := congrArg (fun t : S × S => t.1) h
    have hCD : C = D := congrArg (fun t : S × S => t.2) h
    subst B
    subst D
    have hPQ : P = Q := ExplicitDisjoint.inj₁ hA hB
    subst Q
    rfl
  obtain ⟨V, hV, complete⟩ :=
    OMA.Erdos101FanCount.common_column_fans T hkey hμ
      (by simpa only [Fintype.card_coe] using hSize)
      (by simpa only [Fintype.card_coe] using hDense)
  have included : V ⊆ candidates S T := by
    intro t ht
    obtain ⟨hne, P, Q, hP, hQ⟩ := complete t ht
    have hXZ : (t.1 : ℝ²) ≠ (t.2.2 : ℝ²) :=
      fun h => hOffBase (t.1, P, t.2.2) hP (Subtype.ext h)
    have hYZ : (t.2.1 : ℝ²) ≠ (t.2.2 : ℝ²) :=
      fun h => hOffBase (t.2.1, Q, t.2.2) hQ (Subtype.ext h)
    have hdifferent : line[ℝ, (t.1 : ℝ²), (P : ℝ²)] ≠ line[ℝ, (t.2.1 : ℝ²), (Q : ℝ²)] := by
      intro hs
      have he : (t.1, P, t.2.2) = (t.2.1, Q, t.2.2) := hLines hP hQ hs
      exact hne (congrArg (fun e : S × S × S => e.1) he)
    have harea : area t.1 t.2.1 t.2.2 ≠ 0 :=
      OMA.Erdos101Geometry.area_nonzero_of_distinct_lines _ _ _ _ _ hXZ hYZ
        (hBase (t.1, P, t.2.2) hP) (hBase (t.2.1, Q, t.2.2) hQ) hdifferent
    exact mem_filter.mpr ⟨mem_univ _, hne, P, Q, hP, hQ, harea⟩
  exact (by simpa only [Fintype.card_coe] using hV : μ ^ 2 / 2 * (S.card : ℝ) ^ 3 ≤ (V.card : ℝ)).trans
    (by exact_mod_cast card_le_card included)

private def hasParallelConnector (S : Finset ℝ²) (T : Finset (S × S × S))
    (t : S × S × S) : Prop :=
  ∃ P Q : S, (t.1, P, t.2.2) ∈ T ∧ (t.2.1, Q, t.2.2) ∈ T ∧
    area P Q t.1 = area P Q t.2.1

private noncomputable def directionalFans (S : Finset ℝ²) (T : Finset (S × S × S))
    (parallel : Bool) : Finset (S × S × S) := by
  classical
  exact if parallel then (candidates S T).filter (hasParallelConnector S T)
    else (candidates S T).filter fun t => ¬ hasParallelConnector S T t

/-- The incidence estimate in the parallel case. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ σ δ : ℝ, 0 < σ ∧ 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T : Finset (S × S × S), ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ T, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    μ * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) →
    μ ^ 2 / 4 * (S.card : ℝ) ^ 3 ≤ ((directionalFans S T true).card : ℝ) →
    δ * ((directionalFans S T true).card : ℝ) ≤
      (((richCandidates S T σ) ∩ directionalFans S T true).card : ℝ)

/-- The incidence estimate for the complementary family of finite centers. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ σ δ : ℝ, 0 < σ ∧ 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T : Finset (S × S × S), ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ T, (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    μ * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) →
    μ ^ 2 / 4 * (S.card : ℝ) ^ 3 ≤ ((directionalFans S T false).card : ℝ) →
    δ * ((directionalFans S T false).card : ℝ) ≤
      (((richCandidates S T σ) ∩ directionalFans S T false).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H2 := by
  classical
  intro hParallel hTransverse μ hμ
  obtain ⟨σ₁, δ₁, hσ₁, hδ₁, N₁, parallel⟩ := hParallel μ hμ
  obtain ⟨σ₂, δ₂, hσ₂, hδ₂, N₂, transverse⟩ := hTransverse μ hμ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / μ ^ 2)
  let σ := min σ₁ σ₂
  let δ := min δ₁ δ₂
  have hσ : 0 < σ := lt_min hσ₁ hσ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨σ, δ * (μ ^ 2 / 4), hσ, by positivity, max N₀ (max N₁ N₂), ?_⟩
  intro S hs hnc T hd hLines hTriple hColor hBase hDense
  have hS₀ : N₀ ≤ S.card := (le_max_left N₀ (max N₁ N₂)).trans hs
  have hS₁ : N₁ ≤ S.card := (le_max_left N₁ N₂).trans ((le_max_right N₀ (max N₁ N₂)).trans hs)
  have hS₂ : N₂ ≤ S.card := (le_max_right N₁ N₂).trans ((le_max_right N₀ (max N₁ N₂)).trans hs)
  have hRange : 2 / μ ^ 2 ≤ (S.card : ℝ) := hN₀.le.trans (by exact_mod_cast hS₀)
  have hSize : 2 ≤ μ ^ 2 * (S.card : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hμ)).mp hRange
  have hCount := candidates_card S T hd hLines (fun e he => (hTriple e he).2.1)
    hBase hμ hSize hDense
  have hPartNat : (directionalFans S T true).card + (directionalFans S T false).card =
      (candidates S T).card := by
    simpa only [directionalFans, if_true, if_false, Bool.false_eq_true] using
      (Finset.card_filter_add_card_filter_not (s := candidates S T) (p := hasParallelConnector S T))
  have hPart : ((directionalFans S T true).card : ℝ) +
      ((directionalFans S T false).card : ℝ) = ((candidates S T).card : ℝ) := by
    exact_mod_cast hPartNat
  let K : ℝ := μ ^ 2 / 4 * (S.card : ℝ) ^ 3
  have hCase : K ≤ ((directionalFans S T true).card : ℝ) ∨
      K ≤ ((directionalFans S T false).card : ℝ) := by
    by_contra! hm
    have hlt := add_lt_add hm.1 hm.2
    rw [hPart] at hlt
    dsimp only [K] at hlt
    linarith only [hCount, hlt]
  obtain ⟨side, σ', δ', hσ', hδ', hFamily, hRich⟩ :
      ∃ (side : Bool) (σ' δ' : ℝ), σ ≤ σ' ∧ δ ≤ δ' ∧
        K ≤ ((directionalFans S T side).card : ℝ) ∧
        δ' * ((directionalFans S T side).card : ℝ) ≤
          (((richCandidates S T σ') ∩ directionalFans S T side).card : ℝ) := by
    rcases hCase with hP | hT
    · exact ⟨true, σ₁, δ₁, min_le_left _ _, min_le_left _ _, hP,
        parallel S hS₁ hnc T hd hLines hTriple hColor hBase hDense hP⟩
    · exact ⟨false, σ₂, δ₂, min_le_right _ _, min_le_right _ _, hT,
        transverse S hS₂ hnc T hd hLines hTriple hColor hBase hDense hT⟩
  refine ⟨(richCandidates S T σ') ∩ directionalFans S T side, ?_, ?_⟩
  · calc
      δ * (μ ^ 2 / 4) * (S.card : ℝ) ^ 3 = δ * K := by dsimp [K]; ring
      _ ≤ δ' * K := mul_le_mul_of_nonneg_right hδ' (by dsimp [K]; positivity)
      _ ≤ δ' * ((directionalFans S T side).card : ℝ) :=
        mul_le_mul_of_nonneg_left hFamily (hδ.le.trans hδ')
      _ ≤ _ := hRich
  · intro t ht
    have htRich := (mem_inter.mp ht).1
    obtain ⟨htCand, qualified⟩ := mem_filter.mp htRich
    obtain ⟨P, Q, hP, hQ, hArea, hPairs⟩ := qualified
    exact ⟨(mem_filter.mp htCand).2.1, P, Q, hP, hQ, hArea,
      (mul_le_mul_of_nonneg_right hσ' (by positivity)).trans hPairs⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H2_R1
