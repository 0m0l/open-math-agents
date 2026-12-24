import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1)
-- Credit: @Stratkoss

/-! OpenRimCore with many repeated diameter incidences.
H1 selects a connected skeleton and a conservative map from the original optimum.
H2 transfers the rows back and counts strips between exposed unit edges.
H3 keeps the B25 open rim and requires at least (2 ceil D - 3)/5 incidences
beyond the first at each diameter endpoint, summed over all endpoints.
The two pop lemmas are from B25_open_red_h2.lean (@Stratkoss). -/
open Set Metric EuclideanGeometry Filter Real
open scoped InnerProductSpace Classical
namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

lemma pop_of_smaller (A B V : Finset ℝ²) {D : ℝ} (hVA : V ⊆ A) (hV : V.Nonempty)
    (hcard : B.card = A.card) (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hD : diam (B : Set ℝ²) < D) :
    ∃ S ⊂ V, ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
      (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
      (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D) := by
  classical
  obtain ⟨v, hv⟩ := hV
  have hBne : B.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr ⟨v, hVA hv⟩)
  obtain ⟨b, hb⟩ := hBne
  set d := diam (B : Set ℝ²)
  have hd : 0 ≤ d := diam_nonneg
  obtain ⟨c, hc1, hcD⟩ : ∃ c : ℝ, 1 < c ∧ c * d < D := by
    refine ⟨1 + (D - d) / (2 * (d + 1)), by
      have : 0 < (D - d) / (2 * (d + 1)) := div_pos (by linarith) (by linarith)
      linarith, ?_⟩
    have h : (D - d) / (2 * (d + 1)) * d ≤ (D - d) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [mul_nonneg hd (by linarith : 0 ≤ D - d)]
    linarith
  let f : ℝ² → ℝ² := fun x => v + c • (x - b)
  have hf : ∀ x y, dist (f x) (f y) = c * dist x y := by
    intro x y
    simp only [f, dist_add_left, dist_smul₀, dist_sub_right, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < c)]
  have hfb : f b = v := by simp [f]
  have hle : ∀ x ∈ B, ∀ y ∈ B, dist (f x) (f y) < D := by
    intro x hx y hy
    rw [hf]
    exact (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) (by linarith)).trans_lt hcD
  have hgt : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 < dist (f x) (f y) := by
    intro x hx y hy hxy
    rw [hf]
    nlinarith [hsep x hx y hy hxy]
  have hinj : Function.Injective f := by
    intro x y hxy
    have h := hf x y
    rw [hxy, dist_self] at h
    exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by linarith))
  have hVS : V \ V.erase v = {v} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h⟩; by_contra hne; exact h ⟨hne, hx⟩
    · rintro rfl; exact ⟨hv, fun h => h.1 rfl⟩
  refine ⟨V.erase v, Finset.erase_ssubset hv, (B.erase b).image f, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem hv, Finset.card_sdiff_of_subset hVA, hcard]
    have h1 := Finset.card_pos.mpr ⟨v, hv⟩
    have h2 := Finset.card_le_card hVA
    omega
  · intro s hs t ht hst
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    exact (hgt x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      (fun h => hst (h ▸ rfl))).le
  · intro t ht w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    rw [hVS, Finset.mem_singleton] at hw
    rw [hw, ← hfb]
    exact hgt x (Finset.mem_of_mem_erase hx) b hb (Finset.ne_of_mem_erase hx)
  · intro t ht y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_union.mp hy with h | h
    · rw [hVS, Finset.mem_singleton] at h
      rw [h, ← hfb]
      exact hle x (Finset.mem_of_mem_erase hx) b hb
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      exact hle x (Finset.mem_of_mem_erase hx) z (Finset.mem_of_mem_erase hz)

lemma diam_vertices_nonempty (A : Finset ℝ²) (hA : A.Nonempty) :
    (A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))).Nonempty := by
  obtain ⟨⟨p, q⟩, hpq, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => dist x.1 x.2) (hA.product hA)
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  refine ⟨p, Finset.mem_filter.mpr ⟨hp, q, hq, le_antisymm
    (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) ?_⟩⟩
  exact diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
    hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)

def H1 : Prop :=
∀ A : Finset ℝ², 9 ≤ A.card → Erdos99.HasMinDist1 A →
 IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
   {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A →
 ¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) → let D := diam (A : Set ℝ²)
 ∃ P S : Finset ℝ², (∃ f : ℝ² → ℝ², A.image f = P ∧ Set.InjOn f A ∧
   (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1) ∧
   (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (P : Set ℝ²) → dist p q = D)) ∧
  diam (P : Set ℝ²) = D ∧ S ⊆ P ∧ diam (S : Set ℝ²) = diam (P : Set ℝ²) ∧
  (∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) ∧
  let c := fun r : ℝ => (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = r).image
    (fun z => s(z.1,z.2))).card
  2*S.card ≤ c 1 + c (diam (S : Set ℝ²)) + 2

def H2 : Prop :=
∀ A : Finset ℝ², 9 ≤ A.card →
 (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
 ¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) → let D := diam (A : Set ℝ²)
 let V := A.filter (∃ q ∈ A, dist · q=D)
 (∃ v ∈ V, (V.filter (dist v ·=1)).card ≤ 1) →
 (∃ P S : Finset ℝ², (∃ f : ℝ² → ℝ², A.image f = P ∧ Set.InjOn f A ∧
   (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1) ∧
   (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (P : Set ℝ²) → dist p q = D)) ∧
  diam (P : Set ℝ²) = D ∧ S ⊆ P ∧ diam (S : Set ℝ²) = diam (P : Set ℝ²) ∧
  (∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) ∧
  let c := fun r : ℝ => (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = r).image
    (fun z => s(z.1,z.2))).card
  2*S.card ≤ c 1 + c (diam (S : Set ℝ²)) + 2) →
 2*⌈D⌉₊ ≤ 5*(((A ×ˢ A).filter fun z => dist z.1 z.2=D).card - V.card)+3

def H3 : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p ∈ A, ∀ q ∈ A, p ≠ q→1 ≤ dist p q)→D0-2/s3 ≤ D→D < D0-43/1250→
(n-K ≤ ((A.filter fun p => 6 ≤ ((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
(V.card : ℝ) ≤ K→
(∀ w : ℝ²→ℝ², (∀ p ∈ V, w p=0)→
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→⟪p-q, w p-w q⟫_ℝ=0)→
 ∀ p ∈ A, ∀ q ∈ A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q=1→0 < ⟪p-q, v p-v q⟫_ℝ ∨
 (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 < ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ))→
 ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u=1) ∧ (∃ u ∈ A, dist q u=1) ∧ dist p q=D ∧
 (0 < ⟪p-q, v p-v q⟫_ℝ ∨ (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 ≤ ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0→dist p q=1 ∧ (p ∉ V ∨ q ∉ V)) ∧
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→p ∉ V ∨ q ∉ V→0 < s p q) ∧
 ∀ p ∈ A, p ∉ V→∑ q ∈ A, s p q • (p-q)=0)→
¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)→
(∃ v ∈ V, (V.filter (dist v ·=1)).card ≤ 1)→
(∃ w : ℝ²→ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q=1→0 < ⟪p-q, w p-w q⟫_ℝ) ∧
 (∀ p ∈ V, ∀ q ∈ V, dist p q=D→⟪p-q, w p-w q⟫_ℝ < 0) ∧
 ∃ ω l : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q=ω q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0→dist p q=1) ∧ (∀ p q, 0 ≤ l p q ∧ l p q=l q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, l p q ≠ 0→dist p q=D) ∧ ∑ p ∈ A, ∑ q ∈ A, l p q=1 ∧
 (∀ p ∈ A, ∑ q ∈ A, ω p q • (p-q)=∑ q ∈ A, l p q • (p-q)) ∧
 ∑ v ∈ V, ∑ p ∈ A \ V, ω v p*⟪v-p, w v⟫_ℝ < 0)→
¬(∃ S ⊂ V, ∃ T : Finset ℝ², T.card=(A \ V).card+S.card ∧
 (∀ s ∈ T, ∀ t ∈ T, s ≠ t→1 ≤ dist s t) ∧ (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
 ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)→
2*⌈D⌉₊ ≤ 5*(((A ×ˢ A).filter fun z => dist z.1 z.2=D).card - V.card)+3 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3
  filter_upwards [h3, Filter.eventually_ge_atTop 9] with n nh n9
  dsimp only at nh ⊢
  intro A hcard sep lo hi deg vk rig rig2 bars stress free op velocity nopop
  apply nh A hcard sep lo hi deg vk rig rig2 bars stress free op velocity nopop
  have large : 9 ≤ A.card := by rwa [hcard]
  apply h2 A large sep free op
  refine h1 A large ⟨sep,?_⟩ (isMinOn_iff.mpr ?_) free
  · obtain ⟨⟨p,q⟩,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) bars)
    obtain ⟨m,hpq,_⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp m
    exact ⟨p,hp,q,hq,hpq⟩
  · intro B hB
    exact le_of_not_gt fun h => nopop (pop_of_smaller A B _ (Finset.filter_subset _ _)
      (diam_vertices_nonempty A (Finset.card_pos.mp (by omega))) hB.1 hB.2.1 h)

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
