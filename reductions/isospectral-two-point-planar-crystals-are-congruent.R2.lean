import OMAStatements.S_isospectral_two_point_planar_crystals_are_congruent
import Mathlib

open OMA.S_isospectral_two_point_planar_crystals_are_congruent

namespace Phase

/-- Apply the adjugate to the proposed relation. No inverse of the determinant
is required, so this works for any additive subgroup, even with torsion in
the quotient. -/
theorem independent : ∀ (K : AddSubgroup ℝ) (u v x y : ℝ) (a b c d : ℤ),
  u - (a • x + b • y) ∈ K → v - (c • x + d • y) ∈ K →
  (∀ m n : ℤ, m • u + n • v ∈ K → m = 0 ∧ n = 0) →
  ∀ m n : ℤ, m • x + n • y ∈ K → m = 0 ∧ n = 0 := by
  intro K u v x y a b c d hu hv hind m n hxy
  have hrel : (m * d - n * c) • u + (n * a - m * b) • v ∈ K := by
    have hk := K.add_mem
      (K.add_mem (K.zsmul_mem hu (m * d - n * c)) (K.zsmul_mem hv (n * a - m * b)))
      (K.zsmul_mem hxy (a * d - b * c))
    convert hk using 1
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul]
    ring
  have hcoeff : (n : ℝ) * (a : ℝ) - (m : ℝ) * (b : ℝ) = 0 := by
    exact_mod_cast (hind _ _ hrel).2
  -- The second coefficient alone eliminates both residual terms.
  have hm : m • u ∈ K := by
    convert K.add_mem (K.zsmul_mem hu m) (K.zsmul_mem hxy a) using 1
    simp only [zsmul_eq_mul]
    linear_combination -y * hcoeff
  have hn : n • u ∈ K := by
    convert K.add_mem (K.zsmul_mem hu n) (K.zsmul_mem hxy b) using 1
    simp only [zsmul_eq_mul]
    linear_combination x * hcoeff
  exact ⟨(hind m 0 (by simpa using hm)).1, (hind n 0 (by simpa using hn)).1⟩

private theorem transfer_coordinates (b : Module.Basis (Fin 2) ℝ Plane) (p : Plane) :
    p ∈ lattice b ↔ ∃ i j : ℤ, p = i • b 0 + j • b 1 := by
  have hr : Set.range b = {b 0, b 1} := by
    ext q
    simp [Fin.exists_fin_two, eq_comm]
  change p ∈ Submodule.span ℤ (Set.range b) ↔ _
  rw [hr, Submodule.mem_span_pair]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

private theorem transfer_pairing (u v s : Plane) (i j : ℤ) :
    2 * inner ℝ (i • u + j • v) s =
      i • (2 * inner ℝ u s) + j • (2 * inner ℝ v s) := by
  simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, real_inner_smul_left, smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
/-- Match the origin and two basis points to transfer independence modulo K. -/
theorem transfer : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
  (K : AddSubgroup ℝ), (∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K) → (∀ x ∈ lattice c, ‖x‖ ^ 2 ∈ K) →
  (∀ x ∈ lattice b, 2 * inner ℝ x s ∈ K → x = 0) →
  (∀ x ∈ lattice b, ∃ y ∈ lattice c, ‖x + s‖ = ‖y + t‖) →
  ∀ y ∈ lattice c, 2 * inner ℝ y t ∈ K → y = 0 := by
  intro b c s t K hb hc hs hmatch
  have hb0 : (0 : Plane) ∈ lattice b := (Submodule.span ℤ (Set.range b)).zero_mem
  obtain ⟨w, hw, hw0⟩ := hmatch 0 hb0
  rw [zero_add] at hw0
  have hbase : ‖s‖ ^ 2 = ‖w‖ ^ 2 + 2 * inner ℝ w t + ‖t‖ ^ 2 := by
    rw [hw0, norm_add_sq_real]
  have hrow (i : Fin 2) :
      ∃ m n : ℤ, 2 * inner ℝ (b i) s -
        (m • (2 * inner ℝ (c 0) t) + n • (2 * inner ℝ (c 1) t)) ∈ K := by
    have hi : b i ∈ lattice b := Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨y, hy, hy0⟩ := hmatch _ hi
    have hyw : y - w ∈ lattice c := (Submodule.span ℤ (Set.range c)).sub_mem hy hw
    obtain ⟨m, n, hmn⟩ := (transfer_coordinates c _).mp hyw
    have he : ‖b i + s‖ ^ 2 = ‖y + t‖ ^ 2 := by rw [hy0]
    rw [norm_add_sq_real, norm_add_sq_real] at he
    refine ⟨m, n, ?_⟩
    rw [← transfer_pairing, ← hmn, inner_sub_left]
    have hdiff : 2 * inner ℝ (b i) s - 2 * (inner ℝ y t - inner ℝ w t) =
        ‖y‖ ^ 2 - ‖w‖ ^ 2 - ‖b i‖ ^ 2 := by linarith only [hbase, he]
    rw [hdiff]
    exact K.sub_mem (K.sub_mem (hc y hy) (hc w hw)) (hb _ hi)
  have hind (i j : ℤ)
      (h : i • (2 * inner ℝ (b 0) s) + j • (2 * inner ℝ (b 1) s) ∈ K) :
      i = 0 ∧ j = 0 := by
    rw [← transfer_pairing] at h
    have hz := hs _ ((transfer_coordinates b _).mpr ⟨i, j, rfl⟩) h
    constructor
    · simpa [Module.Basis.repr_self_apply] using congrArg (fun p => b.repr p 0) hz
    · simpa [Module.Basis.repr_self_apply] using congrArg (fun p => b.repr p 1) hz
  obtain ⟨a₀, a₁, h₀⟩ := hrow 0
  obtain ⟨d₀, d₁, h₁⟩ := hrow 1
  intro y hy ht
  obtain ⟨m, n, rfl⟩ := (transfer_coordinates c y).mp hy
  rw [transfer_pairing] at ht
  obtain ⟨hm, hn⟩ := independent K _ _ _ _ a₀ a₁ d₀ d₁ h₀ h₁ hind m n ht
  rw [hm, hn, zero_smul, zero_smul, zero_add]

/-- Negation pairs all vectors on a nonzero lattice shell. -/
private theorem parity : ∀ (b : Module.Basis (Fin 2) ℝ Plane) (r : ℝ), r ≠ 0 →
  Even {v ∈ lattice b | ‖v‖ = r}.ncard := by
  intro b r hr
  let S := {v ∈ lattice b | ‖v‖ = r}
  change Even S.ncard
  rcases S.finite_or_infinite with hs | hs
  · rw [Set.ncard_eq_toFinset_card _ hs, ← ZMod.natCast_eq_zero_iff_even]
    suffices (∑ _v ∈ hs.toFinset, (1 : ZMod 2)) = 0 by simpa using this
    refine Finset.sum_involution (fun v _ => -v) (fun _ _ => by decide) ?_ ?_
      (fun v _ => neg_neg v)
    · intro v hv _ he
      have : IsAddTorsionFree Plane := .of_isTorsionFree ℝ Plane
      have hz : v = 0 := neg_eq_self.mp he
      have hnorm : ‖v‖ = r := (hs.mem_toFinset.mp hv).2
      exact hr (by rw [← hnorm, hz, norm_zero])
    · intro v hv
      have h := hs.mem_toFinset.mp hv
      exact hs.mem_toFinset.mpr ⟨(Submodule.span ℤ (Set.range b)).neg_mem h.1,
        (norm_neg v).trans h.2⟩
  · rw [hs.ncard]
    exact ⟨0, rfl⟩

/-- Under the independence assumption, a shifted radius determines its lattice vector. -/
private lemma shifted_unique (b : Module.Basis (Fin 2) ℝ Plane) (s : Plane)
    (K : AddSubgroup ℝ) (hK : ∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K)
    (hfree : ∀ x ∈ lattice b, 2 * inner ℝ x s ∈ K → x = 0)
    {x y : Plane} (hx : x ∈ lattice b) (hy : y ∈ lattice b)
    (he : ‖x + s‖ = ‖y + s‖) : x = y := by
  apply sub_eq_zero.mp
  apply hfree _ ((Submodule.span ℤ (Set.range b)).sub_mem hx hy)
  have he2 : ‖x + s‖ ^ 2 = ‖y + s‖ ^ 2 := by rw [he]
  rw [norm_add_sq_real, norm_add_sq_real] at he2
  have hinner : 2 * inner ℝ (x - y) s = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    rw [inner_sub_left]
    linarith only [he2]
  rw [hinner]
  exact K.sub_mem (hK y hy) (hK x hx)

/-- A unique shifted contribution forces a shifted contribution on the other side,
since the unshifted shells have the same parity. -/
theorem occurs : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
  (K : AddSubgroup ℝ), (∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K) →
  (∀ x ∈ lattice b, 2 * inner ℝ x s ∈ K → x = 0) →
  (∀ r : ℝ, multiplicity b s r = multiplicity c t r) →
  ∀ x ∈ lattice b, ∃ y ∈ lattice c, ‖x + s‖ = ‖y + t‖ := by
  intro b c s t K hK hfree hm x hx
  let r := ‖x + s‖
  have hone : {v ∈ lattice b | ‖v + s‖ = r} = {x} := by
    ext y
    constructor
    · rintro ⟨hy, he⟩
      exact Set.mem_singleton_iff.mpr (shifted_unique b s K hK hfree hy hx he)
    · intro hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨hx, rfl⟩
  have h := hm r
  unfold OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity at h
  rw [hone, Set.ncard_singleton] at h
  have hn : {v ∈ lattice c | ‖v + t‖ = r}.ncard ≠ 0 := by
    intro he
    rw [he] at h
    by_cases hr : r = 0
    · have hz (a : Module.Basis (Fin 2) ℝ Plane) :
          {v ∈ lattice a | ‖v‖ = 0} = {0} := by
        ext v
        simp [lattice]
        rintro rfl
        exact Submodule.zero_mem _
      rw [hr, hz, hz] at h
      omega
    · obtain ⟨u, hu⟩ := parity b r hr
      obtain ⟨v, hv⟩ := parity c r hr
      omega
  obtain ⟨y, hy, he⟩ := Set.nonempty_of_ncard_ne_zero hn
  exact ⟨y, hy, he.symm⟩

set_option maxHeartbeats 1000000 in
/-- Centre a matching of shifted radii at the image of zero. The phase differences
modulo K force additivity, and comparing opposite vectors recovers their norms. -/
theorem additive : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
  (K : AddSubgroup ℝ), (∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K) → (∀ x ∈ lattice c, ‖x‖ ^ 2 ∈ K) →
  (∀ x ∈ lattice b, 2 * inner ℝ x s ∈ K → x = 0) →
  (∀ x ∈ lattice b, ∃ y ∈ lattice c, ‖x + s‖ = ‖y + t‖) →
  (∀ y ∈ lattice c, ∃ x ∈ lattice b, ‖y + t‖ = ‖x + s‖) →
  ∃ (F : Plane → Plane) (w : Plane), w ∈ lattice b ∧ F '' lattice c = lattice b ∧
    (∀ y ∈ lattice c, ‖F y‖ = ‖y‖ ∧ ‖F y + (w + s)‖ = ‖y + t‖) ∧
    ∀ y ∈ lattice c, ∀ z ∈ lattice c, F (y + z) = F y + F z := by
  classical
  intro b c s t K hb hc hfree hbc hcb
  let B := Submodule.span ℤ (Set.range b)
  let C := Submodule.span ℤ (Set.range c)
  have hz : (0 : Plane) ∈ lattice c := C.zero_mem
  choose! G hG hnorm using hcb
  let w := G 0
  let F (y : Plane) := G y - w
  have hw : w ∈ lattice b := hG 0 hz
  have h0 : ‖w + s‖ = ‖t‖ := by simpa only [w, zero_add] using (hnorm 0 hz).symm
  have hmem (y : Plane) (hy : y ∈ lattice c) : F y ∈ lattice b :=
    B.sub_mem (hG y hy) hw
  have hshift (y : Plane) (hy : y ∈ lattice c) : ‖F y + (w + s)‖ = ‖y + t‖ := by
    simpa only [F, ← add_assoc, sub_add_cancel] using (hnorm y hy).symm
  have hphase (y : Plane) (hy : y ∈ lattice c) :
      2 * inner ℝ (F y) s - 2 * inner ℝ y t ∈ K := by
    have h1 : ‖G y + s‖ ^ 2 = ‖y + t‖ ^ 2 := by rw [hnorm y hy]
    have h2 : ‖w + s‖ ^ 2 = ‖t‖ ^ 2 := by rw [h0]
    rw [norm_add_sq_real, norm_add_sq_real] at h1
    rw [norm_add_sq_real] at h2
    have eq : 2 * inner ℝ (F y) s - 2 * inner ℝ y t =
        ‖y‖ ^ 2 + ‖w‖ ^ 2 - ‖G y‖ ^ 2 := by
      dsimp [F]
      rw [inner_sub_left]
      linarith only [h1, h2]
    rw [eq]
    exact K.sub_mem (K.add_mem (hc y hy) (hb w hw)) (hb _ (hG y hy))
  have hadd (y : Plane) (hy : y ∈ lattice c) (z : Plane) (hz' : z ∈ lattice c) :
      F (y + z) = F y + F z := by
    have hyz : y + z ∈ lattice c := C.add_mem hy hz'
    apply sub_eq_zero.mp
    apply hfree _ (B.sub_mem (hmem _ hyz) (B.add_mem (hmem _ hy) (hmem _ hz')))
    convert K.sub_mem (hphase _ hyz) (K.add_mem (hphase _ hy) (hphase _ hz')) using 1
    rw [inner_sub_left, inner_add_left, inner_add_left]
    ring
  refine ⟨F, w, hw, ?_, ?_, hadd⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hmem y hy
    intro x hx
    have hxw : x + w ∈ lattice b := B.add_mem hx hw
    obtain ⟨y, hy, he⟩ := hbc (x + w) hxw
    refine ⟨y, hy, sub_eq_iff_eq_add.mpr ?_⟩
    exact shifted_unique b s K hb hfree (hG y hy) hxw ((hnorm y hy).symm.trans he.symm)
  · intro y hy
    refine ⟨?_, hshift y hy⟩
    have hny : -y ∈ lattice c := C.neg_mem hy
    have hneg : F (-y) = -F y := by
      apply eq_neg_of_add_eq_zero_left
      rw [← hadd _ hny _ hy, neg_add_cancel]
      exact sub_self _
    have hplus : ‖F y + (w + s)‖ ^ 2 = ‖y + t‖ ^ 2 := by rw [hshift _ hy]
    have hminus : ‖F (-y) + (w + s)‖ ^ 2 = ‖-y + t‖ ^ 2 := by rw [hshift _ hny]
    rw [norm_add_sq_real (F y) (w + s), norm_add_sq_real y t, h0] at hplus
    rw [hneg, norm_add_sq_real (-F y) (w + s), norm_add_sq_real (-y) t, h0,
      norm_neg, norm_neg, inner_neg_left, inner_neg_left] at hminus
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hplus, hminus]

set_option maxHeartbeats 700000 in
open Submodule in
theorem extend_map : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
  (F : Plane → Plane), F '' lattice c = lattice b →
  (∀ y ∈ lattice c, ‖F y‖ = ‖y‖ ∧ ‖F y + s‖ = ‖y + t‖) →
  (∀ y ∈ lattice c, ∀ z ∈ lattice c, F (y + z) = F y + F z) →
  ∃ f : Plane ≃ₗᵢ[ℝ] Plane, f '' lattice c = lattice b ∧ f t = s := by
  intro b c s t F him hn hadd
  have hc (i : Fin 2) : c i ∈ lattice c :=
    Submodule.subset_span (Set.mem_range_self i)
  have hplus (i : Fin 2) (x : Plane) (hx : x ∈ lattice c) :
      ‖F (c i) + F x‖ = ‖c i + x‖ := by
    rw [← hadd _ (hc i) _ hx]
    exact (hn _ ((Submodule.span ℤ (Set.range c)).add_mem (hc i) hx)).1
  -- Two reflections align the basis, since the norm of its sum fixes the angle.
  let g : Plane ≃ₗᵢ[ℝ] Plane := reflection (ℝ ∙ (c 0 - F (c 0)))ᗮ
  have hg : g (c 0) = F (c 0) := reflection_sub (hn _ (hc 0)).1.symm
  have hg1 : ‖g (c 1)‖ = ‖F (c 1)‖ := (g.norm_map _).trans (hn _ (hc 1)).1.symm
  let k : Plane ≃ₗᵢ[ℝ] Plane := reflection (ℝ ∙ (g (c 1) - F (c 1)))ᗮ
  have hk : k (F (c 0)) = F (c 0) := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
    have h : ‖F (c 0) + g (c 1)‖ ^ 2 = ‖F (c 0) + F (c 1)‖ ^ 2 := by
      rw [hplus 0 _ (hc 1), ← hg, ← map_add, g.norm_map]
    rw [norm_add_sq_real, norm_add_sq_real, hg1] at h
    linarith only [h]
  let f := g.trans k
  have hf (i : Fin 2) : f (c i) = F (c i) := by
    change k (g (c i)) = F (c i)
    fin_cases i
    · exact (congrArg k hg).trans hk
    · exact reflection_sub hg1
  -- Both lattice vectors and the shift are determined by their two pairings.
  have identify (x y : Plane) (hy : ‖y‖ = ‖x‖)
      (h : ∀ i, ‖F (c i) + y‖ = ‖c i + x‖) : f x = y := by
    have eq : f.symm y = x := by
      apply InnerProductSpace.ext_inner_left_basis c
      intro i
      rw [← f.inner_map_eq_flip, hf]
      have hh : ‖F (c i) + y‖ ^ 2 = ‖c i + x‖ ^ 2 := by rw [h i]
      rw [norm_add_sq_real, norm_add_sq_real, (hn _ (hc i)).1, hy] at hh
      linarith only [hh]
    rw [← eq, f.apply_symm_apply]
  have h0 : (0 : Plane) ∈ lattice c := (Submodule.span ℤ (Set.range c)).zero_mem
  have hF : F 0 = 0 := norm_eq_zero.mp ((hn _ h0).1.trans (norm_zero : ‖(0 : Plane)‖ = 0))
  have hs : ‖s‖ = ‖t‖ := by simpa only [hF, zero_add] using (hn _ h0).2
  refine ⟨f, ?_, identify t s hs (fun i => (hn _ (hc i)).2)⟩
  exact (Set.image_congr (f := f) (g := F) (s := lattice c)
    (fun x hx => identify x (F x) (hn _ hx).1 (fun i => hplus i x hx))).trans him

/-- A shift with independent inner products modulo the subgroup of squared
lengths determines the whole crystal. Equality of areas is unnecessary. -/
theorem generic (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
    (K : AddSubgroup ℝ) (hb : ∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K)
    (hc : ∀ x ∈ lattice c, ‖x‖ ^ 2 ∈ K)
    (hs : ∀ x ∈ lattice b, 2 * inner ℝ x s ∈ K → x = 0)
    (he : ∀ r : ℝ, multiplicity b s r = multiplicity c t r) :
    ∃ f : Plane ≃ᵢ Plane, f '' crystal b s = crystal c t := by
  have hst := occurs b c s t K hb hs he
  have ht := transfer b c s t K hb hc hs hst
  have hts := occurs c b t s K hc ht (fun r => (he r).symm)
  obtain ⟨F, w, hw, him, hn, ha⟩ := additive b c s t K hb hc hs hst hts
  obtain ⟨f, hf, hft⟩ := extend_map b c (w + s) t F him hn ha
  have hw' : (fun x => x + w) '' lattice b = lattice b := by
    let L := Submodule.span ℤ (Set.range b)
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact L.add_mem hy hw
    intro hx
    exact ⟨x - w, L.sub_mem hx hw, sub_add_cancel _ _⟩
  have hmap : f '' crystal c t = crystal b s := by
    unfold crystal
    rw [Set.image_union, Set.image_image, hf]
    congr 1
    calc
      _ = (fun y => y + s) '' ((fun x => x + w) '' (f '' lattice c)) := by
        rw [Set.image_image, Set.image_image]
        simp only [map_add, hft, add_assoc]
      _ = _ := by rw [hf, hw']
  refine ⟨f.toIsometryEquiv.symm, ?_⟩
  change f.symm '' _ = _
  rw [← hmap, Set.image_image]
  simp

/-- At each shifted radius, spectral equality supplies a contribution from one
of the two cosets on the first side. -/
theorem positions : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
  (K : AddSubgroup ℝ), (∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K) →
  (∀ r : ℝ, multiplicity b s r = multiplicity c t r) →
  (m : ℤ) → (∀ x ∈ lattice b, m • (2 * inner ℝ x s) ∈ K) →
  ∀ y ∈ lattice c, m • ‖y + t‖ ^ 2 ∈ K ∨ m • (‖y + t‖ ^ 2 - ‖s‖ ^ 2) ∈ K := by
  intro b c s t K hK hm m hshift y hy
  have hf : {z ∈ lattice c | ‖z + t‖ = ‖y + t‖}.Finite := by
    have hball : (Metric.closedBall (-t) ‖y + t‖ ∩ lattice c).Finite :=
      ZSpan.setFinite_inter c Metric.isBounded_closedBall
    apply hball.subset
    rintro z ⟨hz, he⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact he.le
  have hp : 0 < {z ∈ lattice c | ‖z + t‖ = ‖y + t‖}.ncard :=
    (Set.ncard_pos hf).mpr ⟨y, hy, rfl⟩
  have he := hm ‖y + t‖
  unfold OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity at he
  by_cases h : {x ∈ lattice b | ‖x‖ = ‖y + t‖}.ncard = 0
  · right
    have hn : {x ∈ lattice b | ‖x + s‖ = ‖y + t‖}.ncard ≠ 0 := by omega
    obtain ⟨x, hx, hr⟩ := Set.nonempty_of_ncard_ne_zero hn
    rw [← hr, norm_add_sq_real, add_sub_cancel_right, smul_add]
    exact K.add_mem (K.zsmul_mem (hK x hx) m) (hshift x hx)
  · left
    obtain ⟨x, hx, hr⟩ := Set.nonempty_of_ncard_ne_zero h
    rw [← hr]
    exact K.zsmul_mem (hK x hx) m

/-- Two of the three positions have the same class modulo the subgroup. -/
theorem three_positions : ∀ (K : AddSubgroup ℝ) (A B C D : ℝ),
  (A ∈ K ∨ A - D ∈ K) → (B ∈ K ∨ B - D ∈ K) → (C ∈ K ∨ C - D ∈ K) →
  C - 2 * B + A ∈ K → 2 * (B - A) ∈ K := by
  intro K A B C D hA hB hC hsecond
  have same {X Y : ℝ} (hx : X - D ∈ K) (hy : Y - D ∈ K) : X - Y ∈ K := by
    simpa only [sub_sub_sub_cancel_right] using K.sub_mem hx hy
  have hpair : B - A ∈ K ∨ C - B ∈ K ∨ C - A ∈ K := by
    rcases hA with ha | ha <;> rcases hB with hb | hb
    · exact Or.inl (K.sub_mem hb ha)
    · rcases hC with hc | hc
      · exact Or.inr (Or.inr (K.sub_mem hc ha))
      · exact Or.inr (Or.inl (same hc hb))
    · rcases hC with hc | hc
      · exact Or.inr (Or.inl (K.sub_mem hc hb))
      · exact Or.inr (Or.inr (same hc ha))
    · exact Or.inl (same hb ha)
  rcases hpair with h | h | h
  · rw [two_mul]
    exact K.add_mem h h
  · have h' : B - A ∈ K := by
      rw [show B - A = (C - B) - (C - 2 * B + A) by ring]
      exact K.sub_mem h hsecond
    rw [two_mul]
    exact K.add_mem h' h'
  · rw [show 2 * (B - A) = (C - A) - (C - 2 * B + A) by ring]
    exact K.sub_mem h hsecond

set_option maxHeartbeats 600000 in
/-- Compare the shifted radii at the origin, a vector and its double. -/
theorem torsion : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
  (K : AddSubgroup ℝ), (∀ x ∈ lattice b, ‖x‖ ^ 2 ∈ K) → (∀ y ∈ lattice c, ‖y‖ ^ 2 ∈ K) →
  (∀ r : ℝ, multiplicity b s r = multiplicity c t r) →
  (m : ℤ) → (∀ x ∈ lattice b, m • (2 * inner ℝ x s) ∈ K) →
  ∀ y ∈ lattice c, (2 * m) • (2 * inner ℝ y t) ∈ K := by
  intro b c s t K hb hc hspec m hm y hy
  let Z (v : Plane) := m • ‖v + t‖ ^ 2
  have classes (v : Plane) (hv : v ∈ lattice c) :
      Z v ∈ K ∨ Z v - m • ‖s‖ ^ 2 ∈ K := by
    simpa only [Z, smul_sub] using positions b c s t K hb hspec m hm v hv
  have hzero : (0 : Plane) ∈ lattice c := (Submodule.span ℤ (Set.range c)).zero_mem
  have hdouble : y + y ∈ lattice c := (Submodule.span ℤ (Set.range c)).add_mem hy hy
  have hnorm : (2 * m) • ‖y‖ ^ 2 ∈ K := K.zsmul_mem (hc y hy) (2 * m)
  have hsecond : Z (y + y) - 2 * Z y + Z 0 ∈ K := by
    have he : Z (y + y) - 2 * Z y + Z 0 = (2 * m) • ‖y‖ ^ 2 := by
      simp only [Z, norm_zero, inner_zero_left, norm_add_sq_real, inner_add_left,
        real_inner_self_eq_norm_sq, zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      ring
    exact he.symm ▸ hnorm
  have hdiff := three_positions K _ _ _ _ (classes 0 hzero) (classes y hy)
    (classes (y + y) hdouble) hsecond
  have he : (2 * m) • (2 * inner ℝ y t) = 2 * (Z y - Z 0) - (2 * m) • ‖y‖ ^ 2 := by
    simp only [Z, norm_zero, inner_zero_left, norm_add_sq_real,
      zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [he]
  exact K.sub_mem hdiff hnorm

end Phase

namespace OMA.R_isospectral_two_point_planar_crystals_are_congruent_R2
open Phase

/-- Both shifts have finite order modulo the subgroup of squared lengths,
in the sense that a common nonzero integer sends all pairings into it. -/
def H1 : Prop := ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane),
  s ∉ lattice b → t ∉ lattice c → covolume b = covolume c →
  (∀ r : ℝ, multiplicity b s r = multiplicity c t r) →
  ∀ K : AddSubgroup ℝ, K = AddSubgroup.closure
    (((fun x : Plane => ‖x‖ ^ 2) '' lattice b) ∪ ((fun x : Plane => ‖x‖ ^ 2) '' lattice c)) →
  ∀ m : ℤ, m ≠ 0 → (∀ x ∈ lattice b, m • (2 * inner ℝ x s) ∈ K) →
    (∀ y ∈ lattice c, m • (2 * inner ℝ y t) ∈ K) →
    ∃ f : Plane ≃ᵢ Plane, f '' crystal b s = crystal c t

/-- On each side a nonzero lattice direction pairs into the subgroup,
yet no common multiplier works even for one of the two lattices. -/
def H2 : Prop := ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane),
  s ∉ lattice b → t ∉ lattice c → covolume b = covolume c →
  (∀ r : ℝ, multiplicity b s r = multiplicity c t r) →
  ∀ K : AddSubgroup ℝ, K = AddSubgroup.closure
    (((fun x : Plane => ‖x‖ ^ 2) '' lattice b) ∪ ((fun x : Plane => ‖x‖ ^ 2) '' lattice c)) →
  (∃ x ∈ lattice b, x ≠ 0 ∧ 2 * inner ℝ x s ∈ K) →
  (∃ y ∈ lattice c, y ≠ 0 ∧ 2 * inner ℝ y t ∈ K) →
  (∀ m : ℤ, m ≠ 0 → ∃ x ∈ lattice b, m • (2 * inner ℝ x s) ∉ K) →
  (∀ m : ℤ, m ≠ 0 → ∃ y ∈ lattice c, m • (2 * inner ℝ y t) ∉ K) →
    ∃ f : Plane ≃ᵢ Plane, f '' crystal b s = crystal c t

theorem main : H1 → H2 → type_of% @OMA.S_isospectral_two_point_planar_crystals_are_congruent.main := by
  intro h1 h2 b c s t hs ht hd he
  let K := AddSubgroup.closure
    (((fun x : Plane => ‖x‖ ^ 2) '' lattice b) ∪ ((fun x : Plane => ‖x‖ ^ 2) '' lattice c))
  have hb (x : Plane) (hx : x ∈ lattice b) : ‖x‖ ^ 2 ∈ K :=
    AddSubgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
  have hc (x : Plane) (hx : x ∈ lattice c) : ‖x‖ ^ 2 ∈ K :=
    AddSubgroup.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  -- A single independent shift settles the problem by reconstruction.
  have he' (r : ℝ) := (he r).symm
  by_cases hbs : ∀ x ∈ lattice b, 2 * inner ℝ x s ∈ K → x = 0
  · exact Phase.generic b c s t K hb hc hbs he
  by_cases hct : ∀ y ∈ lattice c, 2 * inner ℝ y t ∈ K → y = 0
  · obtain ⟨f, hf⟩ := Phase.generic c b t s K hc hb hct he'
    exact ⟨f.symm, by rw [← hf, Set.image_image]; simp⟩
  -- A multiplier on either side gives a common multiplier after doubling.
  by_cases hm : ∃ m : ℤ, m ≠ 0 ∧ ∀ x ∈ lattice b, m • (2 * inner ℝ x s) ∈ K
  · obtain ⟨m, hne, h⟩ := hm
    refine h1 b c s t hs ht hd he K rfl (2 * m) (by omega) ?_
      (torsion b c s t K hb hc he m h)
    intro x hx
    rw [mul_smul]
    exact K.zsmul_mem (h x hx) 2
  have hn : ¬ ∃ m : ℤ, m ≠ 0 ∧ ∀ y ∈ lattice c, m • (2 * inner ℝ y t) ∈ K := by
    rintro ⟨m, hne, h⟩
    exact hm ⟨2 * m, by omega, torsion c b t s K hc hb he' m h⟩
  push Not at hbs hct hm hn
  obtain ⟨x, hx, hxs, hx0⟩ := hbs
  obtain ⟨y, hy, hyt, hy0⟩ := hct
  exact h2 b c s t hs ht hd he K rfl ⟨x, hx, hx0, hxs⟩ ⟨y, hy, hy0, hyt⟩ hm hn

end OMA.R_isospectral_two_point_planar_crystals_are_congruent_R2
