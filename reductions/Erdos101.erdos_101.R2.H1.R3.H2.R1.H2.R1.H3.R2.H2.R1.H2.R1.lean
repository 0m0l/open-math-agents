import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R2_H2_R1

/-!
# Bounded shadow gains for negative affine coefficients

Normalize the coefficient on the first and third vertices, then control the
remaining differences by a bounded palette after scaling at the middle vertex.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → 12 * δ < 1 → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ E : Finset (S × S × S), ExplicitDisjoint E → δ * (S.card : ℝ) ^ 2 ≤ E.card →
    (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ E, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧
      (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
    ∀ a : S → S → ℝˣ,
    (∀ e ∈ E, (a e.1 e.2.2 : ℝ) < 0 ∧
      (e.2.2 : ℝ²) - (e.2.1 : ℝ²) =
        (a e.1 e.2.2 : ℝ) • ((e.1 : ℝ²) - (e.2.1 : ℝ²))) →
    ∃ F : Finset (S × S × S), F ⊆ E ∧ ε * (S.card : ℝ) ^ 2 ≤ F.card ∧
    ∃ u v : S → ℝˣ, ∀ e ∈ F, a e.1 e.2.2 * v e.2.2 = u e.1

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 12 * δ < 1 → ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
    ∀ E : Finset (S × S × S), ExplicitDisjoint E → δ * (S.card : ℝ) ^ 2 ≤ E.card →
    (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ E, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧
      (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
    ∀ u v : S → ℝˣ,
    (∀ e ∈ E, (u e.1 : ℝ) * (v e.2.2 : ℝ) < 0 ∧
      (v e.2.2 : ℝ) • ((e.2.2 : ℝ²) - (e.2.1 : ℝ²)) =
        (u e.1 : ℝ) • ((e.1 : ℝ²) - (e.2.1 : ℝ²))) →
    ∃ F : Finset (S × S × S), F ⊆ E ∧ ε * (S.card : ℝ) ^ 2 ≤ F.card ∧
    ∃ g : S → ℝˣ, ∃ C : Finset ℝˣ, C.card ≤ k ∧
    ∀ e ∈ F, ∃ c ∈ C, (v e.2.2 : ℝ) - (u e.1 : ℝ) = (g e.2.1 : ℝ) * (c : ℝ)

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro h1 h2 η₀ hη₀ h12
  obtain ⟨ε, hε, N₁, hN₁⟩ := h1 η₀ hη₀ h12
  let δ : ℝ := min η₀ ε
  have hδη : δ ≤ η₀ := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  have hδ : 0 < δ := lt_min hη₀ hε
  have hδ12 : 12 * δ < 1 :=
    (mul_le_mul_of_nonneg_left hδη (by norm_num : (0 : ℝ) ≤ 12)).trans_lt h12
  obtain ⟨k, η, hη, N₂, hN₂⟩ := h2 δ hδ hδ12
  refine ⟨k * k, η, hη, max N₁ N₂, ?_⟩
  intro S hS hnc hord T₂ hdis hdense hinj hgeom a b d habd
  have hb (e : S × S × S) (he : e ∈ T₂) :
      (b e.2.1 e.2.2 : ℝ) = 1 - (a e.1 e.2.2 : ℝ) := by
    have hsum := (habd e he).2.1
    linarith
  have hdiff (e : S × S × S) (he : e ∈ T₂) :
      (e.2.2 : ℝ²) - (e.2.1 : ℝ²) =
        (a e.1 e.2.2 : ℝ) • ((e.1 : ℝ²) - (e.2.1 : ℝ²)) := by
    rw [← (habd e he).2.2.1, hb e he, sub_smul, one_smul, smul_sub]
    abel
  obtain ⟨E, hEsub, hEdense, u, v, huv⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hS) hnc hord T₂ hdis hdense hinj hgeom a
      (fun e he => ⟨(habd e he).1, hdiff e he⟩)
  have hEdis : ExplicitDisjoint E :=
    { inj₀ := fun _ _ _ _ ha hb => hdis.inj₀ (hEsub ha) (hEsub hb)
      inj₁ := fun _ _ _ _ ha hb => hdis.inj₁ (hEsub ha) (hEsub hb)
      inj₂ := fun _ _ _ _ ha hb => hdis.inj₂ (hEsub ha) (hEsub hb) }
  have hordδ : δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (S : Set ℝ²)).ncard :=
    (mul_le_mul_of_nonneg_right hδη (sq_nonneg _)).trans hord
  have hEdenseδ : δ * (S.card : ℝ) ^ 2 ≤ E.card :=
    (mul_le_mul_of_nonneg_right hδε (sq_nonneg _)).trans hEdense
  have hnorm (e : S × S × S) (he : e ∈ E) :
      (a e.1 e.2.2 : ℝ) * (v e.2.2 : ℝ) = (u e.1 : ℝ) :=
    congrArg (fun r : ℝˣ => (r : ℝ)) (huv e he)
  obtain ⟨T, hTE, hTdense, g, C, hCcard, hC⟩ :=
    hN₂ S ((le_max_right N₁ N₂).trans hS) hnc hordδ E hEdis hEdenseδ
      (hinj.mono (by exact_mod_cast hEsub)) (fun e he => hgeom e (hEsub he)) u v (by
        intro e he
        refine ⟨?_, ?_⟩
        · have hv : (v e.2.2 : ℝ) ≠ 0 := (v e.2.2).ne_zero
          have hvv : 0 < (v e.2.2 : ℝ) * (v e.2.2 : ℝ) := by
            rcases lt_or_gt_of_ne hv with hneg | hpos
            · exact mul_pos_of_neg_of_neg hneg hneg
            · exact mul_pos hpos hpos
          rw [← hnorm e he, mul_assoc]
          exact mul_neg_of_neg_of_pos (habd e (hEsub he)).1 hvv
        · rw [hdiff e (hEsub he), smul_smul, mul_comm (v e.2.2 : ℝ), hnorm e he])
  have hTsub : T ⊆ T₂ := hTE.trans hEsub
  have hfactor (e : S × S × S) (he : e ∈ T) :
      ∃ c ∈ C, b e.2.1 e.2.2 * v e.2.2 = g e.2.1 * c := by
    obtain ⟨c, hc, hcval⟩ := hC e he
    refine ⟨c, hc, ?_⟩
    apply Units.ext
    change (b e.2.1 e.2.2 : ℝ) * (v e.2.2 : ℝ) = (g e.2.1 : ℝ) * (c : ℝ)
    rw [hb e (hTsub he), sub_mul, one_mul, hnorm e (hTE he)]
    exact hcval
  have cancel (p q r : ℝˣ) : (p / q) * (q * r) = p * r := by
    calc
      _ = p * (q⁻¹ * (q * r)) := by rw [div_eq_mul_inv, mul_assoc]
      _ = p * r := by rw [← mul_assoc q⁻¹ q r, inv_mul_cancel, one_mul]
  have div_scale (p q r : ℝˣ) : (p * r) / (q * r) = p / q := by
    have h : ((p * r) / (q * r)) * (q * r) = (p / q) * (q * r) := by
      calc
        _ = p * r := by
          simpa only [mul_one] using (cancel (p * r) (q * r) 1)
        _ = _ := (cancel p q r).symm
    exact mul_right_cancel h
  let K : Finset ℝˣ := (C.product C).image (fun p => p.1 / p.2)
  have hK : K.card ≤ k * k := by
    calc
      K.card ≤ (C.product C).card := Finset.card_image_le
      _ = C.card * C.card := Finset.card_product C C
      _ ≤ k * k := Nat.mul_le_mul hCcard hCcard
  refine ⟨T, hTsub, hTdense, K, hK, ?_⟩
  rintro x y z ⟨w, hw⟩ ⟨y', hy'⟩ ⟨x', hx'⟩
  obtain ⟨c, hc, hbw⟩ := hfactor (x, y, w) hw
  obtain ⟨c', hc', hbz⟩ := hfactor (x', y, z) hx'
  have haw : a x w * v w = u x := huv (x, y, w) (hTE hw)
  have haz : a x z * v z = u x := huv (x, y', z) (hTE hy')
  have hd : d x y = b y w / a x w := (habd (x, y, w) (hTsub hw)).2.2.2
  have hdu : d x y * u x = g y * c := by
    calc
      _ = (b y w / a x w) * (a x w * v w) := by rw [hd, haw]
      _ = b y w * v w := cancel _ _ _
      _ = g y * c := hbw
  have hgain : a x z * d x y / b y z = c / c' := by
    calc
      _ = ((a x z * d x y) * v z) / (b y z * v z) := (div_scale _ _ _).symm
      _ = (d x y * (a x z * v z)) / (b y z * v z) := by
        rw [mul_comm (a x z) (d x y), mul_assoc (d x y) (a x z) (v z)]
      _ = (g y * c) / (g y * c') := by rw [haz, hdu, hbz]
      _ = (c * g y) / (c' * g y) := by rw [mul_comm (g y) c, mul_comm (g y) c']
      _ = _ := div_scale _ _ _
  exact Finset.mem_image.mpr ⟨(c, c'), Finset.mem_product.mpr ⟨hc, hc'⟩, hgain.symm⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1
