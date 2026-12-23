import OMAStatements.S_mo_130823

open OMA.S_mo_130823 Set
open scoped BigOperators

namespace OMA.P_mo_130823

variable {r : ℕ}

lemma lin_coords (a : Space r →ₗ[ℝ] ℝ) (x : Space r) :
    a x = ∑ i, x i * a (unitVector i) := by
  have hx : ∑ i, x i • unitVector i = x := by
    ext j; simp [unitVector, Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hx]
  simp [map_sum]

lemma coerce (B : Form r) (hB : PositiveSymmetric B) :
    ∃ m : ℝ, 0 < m ∧ ∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x := by
  by_cases hr : r = 0
  · subst hr; exact ⟨1, zero_lt_one, fun i => i.elim0⟩
  have hc : Continuous (height B) := by
    have : height B = fun x => ∑ i, x i * B (unitVector i) x := by
      ext x; simpa only [height, hB.1 x] using lin_coords (B x) x
    rw [this]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (B (unitVector i)).continuous_of_finiteDimensional
  have hs : (Metric.sphere (0 : Space r) 1).Nonempty :=
    ⟨unitVector ⟨0, Nat.pos_of_ne_zero hr⟩, by simp [unitVector, Pi.norm_single]⟩
  obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : Space r) 1).exists_isMinOn hs hc.continuousOn
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  refine ⟨height B y, hB.2 y hy0, fun i x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, height]
  have hn : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space r) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hl : height B y ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * height B x) := by
    simpa [height] using hm hn
  have hb : height B y * ‖x‖ ^ 2 ≤ height B x := by
    have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)
    field_simp [norm_ne_zero_iff.mpr hx] at h1
    linarith
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    have : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  exact (mul_le_mul_of_nonneg_left hsq (hB.2 y hy0).le).trans hb

lemma face_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hs : ∀ x ∈ s, b ≤ f x) :
    (∀ x ∈ convexHull ℝ s, b ≤ f x) ∧
    {x ∈ convexHull ℝ s | f x = b} = convexHull ℝ {x ∈ s | f x = b} := by
  have ht : convexHull ℝ s ⊆
      {x | b ≤ f x ∧ (f x = b → x ∈ convexHull ℝ {x ∈ s | f x = b})} := by
    refine convexHull_min (fun x hx => ⟨hs x hx, fun h => subset_convexHull ℝ _ ⟨hx, h⟩⟩) ?_
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a c ha hc hac
    have h1 := mul_le_mul_of_nonneg_left hx1 ha
    have h2 := mul_le_mul_of_nonneg_left hy1 hc
    have h3 : a * b + c * b = b := by linear_combination b * hac
    refine ⟨by simp only [map_add, map_smul, smul_eq_mul]; linarith, fun he => ?_⟩
    simp only [map_add, map_smul, smul_eq_mul] at he
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show c = 1 by linarith] using hy2 (by nlinarith)
    rcases hc.eq_or_lt with rfl | hc'
    · simpa [show a = 1 by linarith] using hx2 (by nlinarith)
    exact convex_convexHull ℝ _ (hx2 (by nlinarith)) (hy2 (by nlinarith)) ha hc hac
  refine ⟨fun x hx => (ht hx).1, Subset.antisymm (fun x hx => (ht hx.1).2 hx.2) ?_⟩
  refine convexHull_min (fun x hx => ⟨subset_convexHull ℝ _ hx.1, hx.2⟩) ?_
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a c ha hc hac
  exact ⟨convex_convexHull ℝ _ hx1 hy1 ha hc hac, by
    simp only [map_add, map_smul, smul_eq_mul, hx2, hy2]; linear_combination b * hac⟩

def contacts (B : Form r) (a : Space r →ₗ[ℝ] ℝ) (b : ℝ) : Set (Space r) :=
  latticePoint '' {z | a (latticePoint z) + b = height B (latticePoint z)}

lemma cell_iff (B : Form r) (P : Set (Space r)) :
    P ∈ lowerCells B ↔ P.Nonempty ∧ ∃ (a : Space r →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) ∧
      P = convexHull ℝ (contacts B a b) := by
  let s := range fun z : Lattice r => (latticePoint z, height B (latticePoint z))
  have aux (a : Space r →ₗ[ℝ] ℝ) (b : ℝ)
      (h : ∀ z : Lattice r, a (latticePoint z) + b ≤ height B (latticePoint z)) :
      (∀ p ∈ liftedHull B, a p.1 + b ≤ p.2) ∧
      Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2} = convexHull ℝ (contacts B a b) := by
    let f := LinearMap.snd ℝ (Space r) ℝ - a.comp (LinearMap.fst ℝ (Space r) ℝ)
    have he := face_hull s f b (by rintro _ ⟨z, rfl⟩; dsimp [f]; linarith [h z])
    refine ⟨fun p hp => by have := he.1 p hp; dsimp [f] at this; linarith, ?_⟩
    have hs : {p ∈ liftedHull B | a p.1 + b = p.2} = {p ∈ convexHull ℝ s | f p = b} := by
      ext p; dsimp [liftedHull, s, f]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [hs, he.2]
    change LinearMap.fst ℝ (Space r) ℝ '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull]
    congr 1; ext x; dsimp [s, f, contacts]
    constructor
    · rintro ⟨_, ⟨⟨z, rfl⟩, hz⟩, rfl⟩; dsimp [f] at hz; exact ⟨z, by change a _ + b = _; linarith, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨⟨z, rfl⟩, by dsimp [f]; linarith [show a (latticePoint z) + b = height B (latticePoint z) from hz]⟩, rfl⟩
  constructor
  · rintro ⟨hne, a, b, h, hP⟩
    have H (z : Lattice r) := h _ (subset_convexHull ℝ s (mem_range_self z))
    exact ⟨hne, a, b, H, hP.trans (aux a b H).2⟩
  · rintro ⟨hne, a, b, h, hP⟩
    exact ⟨hne, a, b, (aux a b h).1, hP.trans (aux a b h).2.symm⟩

@[simp] lemma lp_add (z w : Lattice r) : latticePoint (z + w) = latticePoint z + latticePoint w := by
  ext i; simp [latticePoint]
@[simp] lemma lp_neg (z : Lattice r) : latticePoint (-z) = -latticePoint z := by
  ext i; simp [latticePoint]
@[simp] lemma lp_zero : latticePoint (0 : Lattice r) = 0 := by ext i; simp [latticePoint]

lemma translate_cell (B : Form r) (hB : PositiveSymmetric B) (P : Set (Space r))
    (z : Lattice r) (hP : P ∈ lowerCells B) :
    (fun x => x + latticePoint z) '' P ∈ lowerCells B := by
  rw [cell_iff] at hP ⊢
  obtain ⟨hne, a, b, h, hP⟩ := hP
  let v := latticePoint z
  let a' := a + (2 : ℝ) • B v
  let b' := b - a v - height B v
  have he (x : Space r) : height B (x + v) - (a' (x + v) + b') = height B x - (a x + b) := by
    simp only [a', b', height, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB.1 x v]; ring
  have hl (w : Lattice r) : latticePoint (w - z) + v = latticePoint w := by simp [sub_eq_add_neg, v]
  have hc : contacts B a' b' = (fun x => x + v) '' contacts B a b := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨latticePoint (w - z), ⟨w - z, ?_, rfl⟩, hl w⟩
      have := he (latticePoint (w - z)); rw [hl] at this
      change a (latticePoint (w - z)) + b = height B (latticePoint (w - z))
      change a' (latticePoint w) + b' = height B (latticePoint w) at hw; linarith
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w + z, ?_, lp_add w z⟩
      have := he (latticePoint w)
      change a (latticePoint w) + b = height B (latticePoint w) at hw
      change a' (latticePoint (w + z)) + b' = height B (latticePoint (w + z))
      rw [lp_add]; linarith
  refine ⟨hne.image _, a', b', fun w => ?_, ?_⟩
  · have := he (latticePoint (w - z)); rw [hl] at this; linarith [h (w - z)]
  · rw [hP, hc]; exact (AffineEquiv.vaddConst ℝ v).toAffineMap.image_convexHull _

lemma box_iff (R : ℕ) (z : Lattice r) :
    z ∈ latticeBox r R ↔ ∀ i, |(z i : ℝ)| ≤ R := by
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun _ => by constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma bound (B : Form r) (m : ℝ) (R : ℕ)
    (hm : 0 < m) (hco : ∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x)
    (hR : 1 ≤ R) (hS : (∑ i, height B (unitVector i)) ≤ m * R)
    (a : Space r →ₗ[ℝ] ℝ) (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
    ∀ z : Lattice r, z ∉ latticeBox r R → a (latticePoint z) < height B (latticePoint z) := by
  have hunit (i : Fin r) : |a (unitVector i)| ≤ height B (unitVector i) := by
    have hp : latticePoint (Pi.single i (1 : ℤ)) = unitVector i := by
      ext j; by_cases h : j = i <;> simp [latticePoint, unitVector, h]
    have hu : (Pi.single i (1 : ℤ) : Lattice r) ∈ latticeBox r R := by
      rw [box_iff]; intro j; by_cases h : j = i <;> simp [h]
      exact_mod_cast hR
    have h1 := ha _ hu
    have h2 := ha (-Pi.single i (1 : ℤ)) ((box_iff R _).2 (by simpa using (box_iff R _).1 hu))
    have hh : height B (-unitVector i) = height B (unitVector i) := by simp [height]
    rw [hp] at h1; rw [lp_neg, hp, map_neg, hh] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  intro z hz
  rw [box_iff] at hz; push Not at hz
  obtain ⟨j, hj⟩ := hz
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |(z i : ℝ)|) ⟨j, Finset.mem_univ _⟩
  let M := |(z k : ℝ)|
  have hM : (R : ℝ) < M := hj.trans_le (hk j (Finset.mem_univ _))
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg R) hM
  have hL : a (latticePoint z) ≤ M * ∑ i, height B (unitVector i) := by
    rw [lin_coords, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul (hk i hi) (hunit i) (abs_nonneg _) hM0.le
  have hQ := hco k (latticePoint z)
  change m * (z k : ℝ) ^ 2 ≤ height B (latticePoint z) at hQ
  rw [← sq_abs (z k : ℝ)] at hQ
  exact hL.trans_lt ((mul_le_mul_of_nonneg_left hS hM0.le).trans_lt
    ((by nlinarith [mul_pos hm (mul_pos hM0 (sub_pos.mpr hM))] : M * (m * R) < m * M ^ 2).trans_le hQ))

lemma anchors (B : Form r) (hB : PositiveSymmetric B) (m : ℝ) (R : ℕ)
    (hm : 0 < m) (hco : ∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x)
    (hR : 1 ≤ R) (hS : (∑ i, height B (unitVector i)) ≤ m * R) :
    anchored (lowerCells B) = boxCells B R := by
  have eqbox (a : Space r →ₗ[ℝ] ℝ) (ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) :
      contacts B a 0 = latticePoint '' {z | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)} := by
    unfold contacts; congr 1; ext z; simp only [add_zero]
    exact ⟨fun h => ⟨by by_contra hn; exact (bound B m R hm hco hR hS a ha z hn).ne h, h⟩, And.right⟩
  ext P; constructor
  · rintro ⟨hP, h0⟩
    obtain ⟨_, a, b, h, hP⟩ := (cell_iff B P).1 hP
    have hb : b ≤ 0 := by simpa [height] using h 0
    have hb' : 0 ≤ b := by
      have hs : contacts B a b ⊆ {x | 0 ≤ a x + b} := by
        rintro _ ⟨z, hz, rfl⟩
        change 0 ≤ a (latticePoint z) + b
        rw [show a (latticePoint z) + b = height B (latticePoint z) from hz]
        by_cases h0' : latticePoint z = 0 <;> [simp [h0', height]; exact (hB.2 _ h0').le]
      have hh : Convex ℝ {x | 0 ≤ a x + b} := fun x hx y hy c d hc hd hcd => by
        dsimp at hx hy ⊢; simp only [map_add, map_smul, smul_eq_mul]; nlinarith
      have hv : 0 ≤ a 0 + b := convexHull_min hs hh (hP ▸ h0)
      simpa using hv
    have hb0 : b = 0 := le_antisymm hb hb'
    subst hb0
    have ha : ∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z) := by simpa using fun z _ => h z
    exact ⟨a, ha, hP.trans (congrArg (convexHull ℝ) (eqbox a ha))⟩
  · rintro ⟨a, ha, hP⟩
    have hzero : (0 : Space r) ∈ P :=
      hP ▸ subset_convexHull ℝ _ ⟨0, ⟨(box_iff R 0).2 (by simp), by simp [height]⟩, lp_zero⟩
    refine ⟨(cell_iff B P).2 ⟨⟨0, hzero⟩, a, 0, fun z => ?_, hP.trans (congrArg (convexHull ℝ) (eqbox a ha).symm)⟩, hzero⟩
    by_cases hz : z ∈ latticeBox r R
    · simpa using ha z hz
    · simpa using (bound B m R hm hco hR hS a ha z hz).le

lemma reconstruct (B : Form r) (hB : PositiveSymmetric B) (paving : Set (Set (Space r)))
    (hV : ∀ P ∈ paving, ∃ V : Finset (Lattice r), P = convexHull ℝ (latticePoint '' (V : Set (Lattice r))))
    (ht : ∀ z : Lattice r, ∀ P : Set (Space r), (fun x => x + latticePoint z) '' P ∈ paving ↔ P ∈ paving)
    (he : anchored paving = anchored (lowerCells B)) : paving \ {∅} = lowerCells B := by
  ext P; constructor
  · rintro ⟨hp, hn⟩
    obtain ⟨V, hV'⟩ := hV P hp
    have hne : P.Nonempty := nonempty_iff_ne_empty.2 (by simpa using hn)
    obtain ⟨_, z, hz, rfl⟩ := convexHull_nonempty_iff.1 (hV' ▸ hne)
    have hA : (fun x => x + latticePoint (-z)) '' P ∈ anchored (lowerCells B) :=
      he ▸ ⟨(ht _ _).2 hp, ⟨latticePoint z, hV' ▸ subset_convexHull ℝ _ ⟨z, hz, rfl⟩, by simp⟩⟩
    have ht' := translate_cell B hB _ z hA.1
    rw [image_image] at ht'; simpa using ht'
  · intro hp
    obtain ⟨hne, a, b, _, hP⟩ := (cell_iff B P).1 hp
    obtain ⟨_, z, hz, rfl⟩ := convexHull_nonempty_iff.1 (hP ▸ hne)
    have hA : (fun x => x + latticePoint (-z)) '' P ∈ anchored paving :=
      he.symm ▸ ⟨translate_cell B hB _ (-z) hp, ⟨latticePoint z, hP ▸ subset_convexHull ℝ _ ⟨z, hz, rfl⟩, by simp⟩⟩
    exact ⟨(ht _ _).1 hA.1, by simpa using hne.ne_empty⟩

end OMA.P_mo_130823

open OMA.P_mo_130823

theorem OMA.solution : type_of% @OMA.S_mo_130823.main := by
  intro r paving hV ht; constructor
  · rintro ⟨B, hB, he⟩
    obtain ⟨m, hm, hco⟩ := coerce B hB
    obtain ⟨N, hN⟩ := exists_nat_ge ((∑ i, height B (unitVector i)) / m)
    have hS : (∑ i, height B (unitVector i)) ≤ m * (N + 1 : ℕ) := by
      have := (div_le_iff₀ hm).1 hN; push_cast; nlinarith
    refine ⟨B, m, N + 1, hB, hm, hco, by omega, hS, ?_⟩
    rw [← anchors B hB m (N + 1) hm hco (by omega) hS, ← he]
    ext P; exact ⟨fun ⟨hp, hz⟩ => ⟨⟨hp, fun h => by rw [h] at hz; exact hz⟩, hz⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rintro ⟨B, m, R, hB, hm, hco, hR, hS, he⟩
    exact ⟨B, hB, reconstruct B hB paving hV ht (he.trans (anchors B hB m R hm hco hR hS).symm)⟩
