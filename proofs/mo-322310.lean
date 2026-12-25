import OMAStatements.S_mo_322310
import Mathlib

namespace OMA.P_mo_322310

open OMA.S_mo_322310

-- 1. Hitchin's algebraic Clifford-Ricci identity
private lemma cliff_ei_sq (n : ℕ) (i : Fin n) :
    CliffordAlgebra.ι (negQuad n) (Pi.single i 1) *
    CliffordAlgebra.ι (negQuad n) (Pi.single i 1) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar]
  have hq : negQuad n (Pi.single i 1) = -1 := by
    simp [negQuad, QuadraticMap.sq, Pi.single_apply]
  rw [hq, map_neg, map_one]

private lemma cliff_ei_anticomm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    CliffordAlgebra.ι (negQuad n) (Pi.single i 1) *
    CliffordAlgebra.ι (negQuad n) (Pi.single j 1) =
    -(CliffordAlgebra.ι (negQuad n) (Pi.single j 1) *
      CliffordAlgebra.ι (negQuad n) (Pi.single i 1)) := by
  have hsum := CliffordAlgebra.ι_mul_ι_add_swap (Q := negQuad n) (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hbil : QuadraticMap.polar (negQuad n) (Pi.single i 1) (Pi.single j 1) = 0 := by
    unfold QuadraticMap.polar negQuad
    simp only [neg_apply, sum_apply, QuadraticMap.comp_apply,
      LinearMap.proj_apply, QuadraticMap.sq_apply, Pi.add_apply, Pi.single_apply]
    have h0 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
    have hexp : ∑ k : Fin n, ((if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0)) *
          ((if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0)) =
        (∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0)) +
        (∑ k : Fin n, (if k = j then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) +
        2 * ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    linarith
  rw [hbil, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

private lemma cliff_triple_cyc (n : ℕ) {j k l : Fin n} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    let e := fun a : Fin n => CliffordAlgebra.ι (negQuad n) (Pi.single a 1)
    e k * e l * e j = e j * e k * e l := by
  dsimp only
  calc CliffordAlgebra.ι (negQuad n) (Pi.single k 1) *
        CliffordAlgebra.ι (negQuad n) (Pi.single l 1) *
        CliffordAlgebra.ι (negQuad n) (Pi.single j 1)
      = CliffordAlgebra.ι (negQuad n) (Pi.single k 1) *
          (CliffordAlgebra.ι (negQuad n) (Pi.single l 1) *
            CliffordAlgebra.ι (negQuad n) (Pi.single j 1)) := mul_assoc _ _ _
    _ = -(CliffordAlgebra.ι (negQuad n) (Pi.single k 1) *
          (CliffordAlgebra.ι (negQuad n) (Pi.single j 1) *
            CliffordAlgebra.ι (negQuad n) (Pi.single l 1))) := by
        rw [cliff_ei_anticomm n hjl.symm, mul_neg]
    _ = -((CliffordAlgebra.ι (negQuad n) (Pi.single k 1) *
            CliffordAlgebra.ι (negQuad n) (Pi.single j 1)) *
          CliffordAlgebra.ι (negQuad n) (Pi.single l 1)) := by rw [← mul_assoc]
    _ = CliffordAlgebra.ι (negQuad n) (Pi.single j 1) *
          CliffordAlgebra.ι (negQuad n) (Pi.single k 1) *
          CliffordAlgebra.ι (negQuad n) (Pi.single l 1) := by
        rw [cliff_ei_anticomm n hjk.symm, neg_mul, neg_neg]

private lemma cliff_ricci_identity (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hR : IsCurvTensor n R) (i : Fin n) :
    ∑ j : Fin n, CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * curvCliff n R i j =
    (2 : ℝ) • ∑ k : Fin n, ricciOf n R i k • CliffordAlgebra.ι (negQuad n) (Pi.single k 1) := by
  let e : Fin n → CliffordAlgebra (negQuad n) := fun a => CliffordAlgebra.ι (negQuad n) (Pi.single a 1)
  have hskew := hR.1
  have hbianchi := hR.2
  have hL : ∑ j : Fin n, e j * curvCliff n R i j =
      ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R i j k l • (e j * e k * e l) := by
    apply Finset.sum_congr rfl; intro j _
    simp only [curvCliff, Finset.mul_sum, mul_smul_comm, ← mul_assoc, e]
  rw [hL]
  let f : Fin n → Fin n → Fin n → CliffordAlgebra (negQuad n) :=
    fun j k l => if j ≠ k ∧ j ≠ l ∧ k ≠ l then R i j k l • (e j * e k * e l) else 0
  let g1 : Fin n → Fin n → Fin n → CliffordAlgebra (negQuad n) :=
    fun j k l => if j = k then R i j k l • (e j * e k * e l) else 0
  let g2 : Fin n → Fin n → Fin n → CliffordAlgebra (negQuad n) :=
    fun j k l => if j ≠ k ∧ j = l then R i j k l • (e j * e k * e l) else 0
  have hsplit : ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, R i j k l • (e j * e k * e l) =
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l) +
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g1 j k l) +
      (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g2 j k l) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    simp only [f, g1, g2]
    by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hjl : j = l
      · subst hjl; simp [hjk]
      · by_cases hkl : k = l
        · subst hkl
          have h0 : R i j k k = 0 := by linarith [hskew i j k k]
          simp [hjk, hjl, h0]
        · simp [hjk, hjl, hkl]
  rw [hsplit]
  have hf0 : ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l = 0 := by
    have hrot1 : ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l =
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f k l j := by
      calc ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l
          = ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n, f j k l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n, f j k l := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f k l j := rfl
    have hrot2 : ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l =
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f l j k := by
      calc ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l
          = ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, f j k l := Finset.sum_comm
        _ = ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, f j k l :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f l j k := rfl
    have h3 : (3 : ℝ) • ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f j k l = 0 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      conv_lhs => arg 1; arg 2; rw [hrot1]
      conv_lhs => arg 2; rw [hrot2]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro l _
      simp only [f]
      by_cases h : j ≠ k ∧ j ≠ l ∧ k ≠ l
      · have h1 : k ≠ l ∧ k ≠ j ∧ l ≠ j := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
        have h2 : l ≠ j ∧ l ≠ k ∧ j ≠ k := ⟨h.2.1.symm, h.2.2.symm, h.1⟩
        rw [if_pos h, if_pos h1, if_pos h2]
        have hc1 : e k * e l * e j = e j * e k * e l := cliff_triple_cyc n h.1 h.2.1 h.2.2
        have hc2 : e l * e j * e k = e j * e k * e l :=
          (cliff_triple_cyc n h1.1 h1.2.1 h1.2.2).trans hc1
        rw [hc1, hc2, ← add_smul, ← add_smul, hbianchi i j k l, zero_smul]
      · have h1 : ¬ (k ≠ l ∧ k ≠ j ∧ l ≠ j) := fun ⟨a, b, c⟩ => h ⟨b.symm, c.symm, a⟩
        have h2 : ¬ (l ≠ j ∧ l ≠ k ∧ j ≠ k) := fun ⟨a, b, c⟩ => h ⟨c, a.symm, b.symm⟩
        rw [if_neg h, if_neg h1, if_neg h2, add_zero, add_zero]
    have hne : (3 : ℝ) ≠ 0 := by norm_num
    have := congrArg ((3 : ℝ)⁻¹ • ·) h3
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  have hg1 : ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g1 j k l =
      ∑ l : Fin n, ricciOf n R i l • e l := by
    rw [show (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g1 j k l) =
        ∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n, g1 j k l by
      trans ∑ j, ∑ l, ∑ k, g1 j k l
      · apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
      · exact Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    simp only [ricciOf, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro j _
    simp only [g1]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ j) h)]
    rw [if_pos rfl, show e j * e j * e l = -e l by rw [cliff_ei_sq, neg_one_mul], smul_neg, ← neg_smul]
    congr 1; linarith [hskew i j l j]
  have hg2 : ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g2 j k l =
      ∑ k : Fin n, ricciOf n R i k • e k := by
    rw [show (∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, g2 j k l) =
        ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, g2 j k l from Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    simp only [ricciOf, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro j _
    simp only [g2]
    by_cases hjk : j = k
    · subst hjk
      have h0 : R i j j j = 0 := by linarith [hskew i j j j]
      simp [h0]
    · rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl]) (fun h => absurd (Finset.mem_univ j) h)]
      rw [if_pos ⟨hjk, rfl⟩,
        show e j * e k * e j = e k by
          rw [mul_assoc, cliff_ei_anticomm n (Ne.symm hjk), mul_neg, ← mul_assoc,
            cliff_ei_sq, neg_one_mul, neg_neg]]
  rw [hf0, zero_add, hg1, hg2, ← two_smul ℝ]

private lemma parallel_spinor_ricci_flat (n : ℕ) (S : Type u) [AddCommGroup S] [Module ℝ S]
    [Module (CliffordAlgebra (negQuad n)) S] [IsScalarTower ℝ (CliffordAlgebra (negQuad n)) S]
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (ψ : S) (hR : IsCurvTensor n R) (hψ : ψ ≠ 0)
    (hpar : ∀ i j : Fin n, curvCliff n R i j • ψ = 0) (i k : Fin n) : ricciOf n R i k = 0 := by
  let v : Fin n → ℝ := fun r => ricciOf n R i r
  have h1 : (∑ j : Fin n, CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * curvCliff n R i j) • ψ = 0 := by
    rw [Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => by rw [mul_smul, hpar i j, smul_zero]
  rw [cliff_ricci_identity n R hR i, smul_assoc] at h1
  have h2 : (∑ r : Fin n, v r • CliffordAlgebra.ι (negQuad n) (Pi.single r 1)) • ψ = 0 := by
    have := congrArg ((2 : ℝ)⁻¹ • ·) h1
    simpa [smul_smul, v] using this
  have hlin : ∑ r : Fin n, v r • CliffordAlgebra.ι (negQuad n) (Pi.single r 1) =
      CliffordAlgebra.ι (negQuad n) v := by
    have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : ℝ) := by funext a; simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    apply Finset.sum_congr rfl; intro r _; rw [map_smul]
  rw [hlin] at h2
  have h3 : (CliffordAlgebra.ι (negQuad n) v * CliffordAlgebra.ι (negQuad n) v) • ψ = 0 := by
    rw [mul_smul, h2, smul_zero]
  rw [CliffordAlgebra.ι_sq_scalar, algebraMap_smul] at h3
  have hq0 : negQuad n v = 0 := (smul_eq_zero.mp h3).resolve_right hψ
  have hsum : ∑ r : Fin n, v r ^ 2 = 0 := by
    simp only [negQuad, neg_apply, sum_apply, QuadraticMap.comp_apply, LinearMap.proj_apply,
      QuadraticMap.sq_apply, neg_eq_zero, sq] at hq0 ⊢
    exact hq0
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg _)).mp hsum k
    (Finset.mem_univ k))

-- 2. Classical Lie algebra dimensions
private lemma finrank_soR (n : ℕ) : Module.finrank ℝ (soR n) = n * (n - 1) / 2 := by
  let I := {p : Fin n × Fin n // p.1 < p.2}
  have hcard : Fintype.card I = n * (n - 1) / 2 := by
    rw [show Fintype.card I = ((Finset.univ : Finset (Fin n)).powersetCard 2).card by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun p : I => ⟨{p.1.1, p.1.2},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩) ⟨?_, ?_⟩
      · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
        have hs : ({a, b} : Finset (Fin n)) = {c, d} := congrArg Subtype.val heq
        have ha : a ∈ ({c, d} : Finset (Fin n)) := hs ▸ by simp
        have hb : b ∈ ({c, d} : Finset (Fin n)) := hs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        apply Subtype.ext
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl (ne_of_lt hab)
        · rfl
        · exact absurd (lt_trans hab hcd) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hab)
      · rintro ⟨s, hs⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨(a, b), hlt⟩, rfl⟩
        · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  let toMat : (I → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun v => Matrix.of fun i j =>
        if h : i < j then v ⟨(i, j), h⟩ else if h' : j < i then -v ⟨(j, i), h'⟩ else 0
      map_add' := fun u w => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c u => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> ring }
  have hmem : ∀ v, toMat v ∈ soR n := fun v => by
    change (toMat v).transpose = -toMat v; ext i j
    simp only [toMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [dif_neg (not_lt_of_gt hlt), dif_pos hlt, dif_pos hlt]
    · simp
    · rw [dif_pos hgt, dif_neg (not_lt_of_gt hgt), dif_pos hgt, neg_neg]
  have hinj : Function.Injective (toMat.codRestrict (soR n) hmem) := fun u w h => by
    funext ⟨⟨a, b⟩, hab⟩
    have := congrFun (congrFun (congrArg Subtype.val h) a) b
    simpa [toMat, hab] using this
  have hsurj : Function.Surjective (toMat.codRestrict (soR n) hmem) := fun ⟨A, hA⟩ => by
    refine ⟨fun p => A p.1.1 p.1.2, Subtype.ext ?_⟩
    ext i j; simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt]
    · have := congrFun (congrFun hA i) i; simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      simp; linarith
    · have := congrFun (congrFun hA i) j; simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]; linarith
  rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi, hcard]

private lemma finrank_uLie (m : ℕ) : Module.finrank ℝ (uLie m) = m * m := by
  let I := Fin m ⊕ ({p : Fin m × Fin m // p.1 < p.2} ⊕ {p : Fin m × Fin m // p.1 < p.2})
  have hlt_card : Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) / 2 := by
    have h1 := finrank_soR m
    rw [show Fintype.card {p : Fin m × Fin m // p.1 < p.2} =
        ((Finset.univ : Finset (Fin m)).powersetCard 2).card by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective (f := fun p : {p : Fin m × Fin m // p.1 < p.2} => ⟨{p.1.1, p.1.2},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩) ⟨?_, ?_⟩
      · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
        have hs : ({a, b} : Finset (Fin m)) = {c, d} := congrArg Subtype.val heq
        have ha : a ∈ ({c, d} : Finset (Fin m)) := hs ▸ by simp
        have hb : b ∈ ({c, d} : Finset (Fin m)) := hs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        apply Subtype.ext
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl (ne_of_lt hab)
        · rfl
        · exact absurd (lt_trans hab hcd) (lt_irrefl _)
        · exact absurd rfl (ne_of_lt hab)
      · rintro ⟨s, hs⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨(a, b), hlt⟩, rfl⟩
        · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hcard : Fintype.card I = m * m := by
    simp only [I, Fintype.card_sum, Fintype.card_fin, hlt_card]
    have hev : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    rcases hev with ⟨q, hq⟩
    have hdiv : m * (m - 1) / 2 = q := by rw [hq, Nat.mul_div_right _ (by norm_num)]
    rw [hdiv]
    have hsq : m * m = m + m * (m - 1) := by
      cases m with
      | zero => simp
      | succ k => simp; ring
    omega
  let toMat : (I → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun v => Matrix.of fun i j =>
        if h : i < j then ⟨v (Sum.inr (Sum.inl ⟨(i, j), h⟩)), v (Sum.inr (Sum.inr ⟨(i, j), h⟩))⟩
        else if h' : j < i then ⟨-v (Sum.inr (Sum.inl ⟨(j, i), h'⟩)), v (Sum.inr (Sum.inr ⟨(j, i), h'⟩))⟩
        else ⟨0, v (Sum.inl i)⟩
      map_add' := fun u w => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
        split_ifs <;> (apply Complex.ext <;> simp <;> try ring)
      map_smul' := fun c u => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Complex.real_smul]
        split_ifs <;> (apply Complex.ext <;> simp <;> try ring) }
  have hmem : ∀ v, toMat v ∈ uLie m := fun v => by
    change (toMat v).conjTranspose = -toMat v; ext i j
    simp only [toMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [dif_neg (not_lt_of_gt hlt), dif_pos hlt, dif_pos hlt]
      exact Complex.ext (by simp) (by simp)
    · simp only [lt_irrefl, ↓reduceDIte]
      exact Complex.ext (by simp) (by simp)
    · rw [dif_pos hgt, dif_neg (not_lt_of_gt hgt), dif_pos hgt]
      exact Complex.ext (by simp) (by simp)
  have hinj : Function.Injective (toMat.codRestrict (uLie m) hmem) := fun u w h => by
    have hm := congrArg Subtype.val h; funext x
    rcases x with i | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
    · have := congrArg Complex.im (congrFun (congrFun hm i) i); simpa [toMat] using this
    · have := congrArg Complex.re (congrFun (congrFun hm a) b); simpa [toMat, hab] using this
    · have := congrArg Complex.im (congrFun (congrFun hm a) b); simpa [toMat, hab] using this
  have hsurj : Function.Surjective (toMat.codRestrict (uLie m) hmem) := fun ⟨A, hA⟩ => by
    let v : I → ℝ := fun x => match x with
      | Sum.inl i => (A i i).im
      | Sum.inr (Sum.inl ⟨(a, b), _⟩) => (A a b).re
      | Sum.inr (Sum.inr ⟨(a, b), _⟩) => (A a b).im
    refine ⟨v, Subtype.ext ?_⟩
    ext i j; simp only [toMat, LinearMap.codRestrict_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [dif_pos hlt]
    · have h := congrFun (congrFun hA i) i
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      have hre : (A i i).re = 0 := by have := congrArg Complex.re h; simp at this; linarith
      simp only [lt_irrefl, ↓reduceDIte]; exact Complex.ext hre.symm rfl
    · have h := congrFun (congrFun hA i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      have hre : -(A j i).re = (A i j).re := by have := congrArg Complex.re h; simp at this; linarith
      have him : (A j i).im = (A i j).im := by have := congrArg Complex.im h; simp at this; linarith
      rw [dif_neg (not_lt_of_gt hgt), dif_pos hgt]; exact Complex.ext hre him
  rw [← (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi, hcard]

private lemma finrank_suLie (m : ℕ) (hm : 1 ≤ m) : Module.finrank ℝ (suLie m) = m * m - 1 := by
  let φ : uLie m →ₗ[ℝ] ℝ :=
    { toFun := fun A => (A.1.trace).im
      map_add' := fun A B => by simp [Matrix.trace_add]
      map_smul' := fun c A => by
        simp [Matrix.trace, Matrix.diag, Complex.real_smul, Finset.mul_sum] }
  have hsurj : Function.Surjective φ := fun r => by
    let M : Matrix (Fin m) (Fin m) ℂ := Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (⟨0, r⟩ : ℂ)
    have hM : M ∈ uLie m := by
      change M.conjTranspose = -M; ext i j
      simp only [M, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.single_apply]
      by_cases h1 : (⟨0, hm⟩ : Fin m) = i ∧ (⟨0, hm⟩ : Fin m) = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [Complex.ext_iff]
      · have h2 : ¬ ((⟨0, hm⟩ : Fin m) = j ∧ (⟨0, hm⟩ : Fin m) = i) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        rw [if_neg h2, if_neg h1, star_zero, neg_zero]
    refine ⟨⟨M, hM⟩, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, M, Matrix.trace, Matrix.diag,
      Matrix.single_apply, Complex.im_sum]
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun k _ hk => by simp [Ne.symm hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hker : LinearMap.ker φ ≃ₗ[ℝ] suLie m :=
    { toFun := fun A => ⟨A.1.1, A.1.2, by
        have him : (A.1.1.trace).im = 0 := LinearMap.mem_ker.mp A.2
        have hre : (A.1.1.trace).re = 0 := by
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
          apply Finset.sum_eq_zero; intro i _
          have := congrArg Complex.re (congrFun (congrFun A.1.2 i) i)
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
            Complex.conj_re, Complex.neg_re] at this
          linarith
        exact Complex.ext hre him⟩
      invFun := fun A => ⟨⟨A.1, A.2.1⟩, by change (A.1.trace).im = 0; rw [A.2.2]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hr := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_uLie] at hr
  rw [← hker.finrank_eq]; omega

-- 3. Explicit Cl(9,0) representation on ℝ^16 and spin(9) ⊂ so(16)
private def quatMulZ (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

private def quatConjZ (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![a 0, -a 1, -a 2, -a 3]

private def octMulZ (x y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let p : Fin 4 → ℤ := ![x 0, x 1, x 2, x 3]
  let q : Fin 4 → ℤ := ![x 4, x 5, x 6, x 7]
  let r : Fin 4 → ℤ := ![y 0, y 1, y 2, y 3]
  let s : Fin 4 → ℤ := ![y 4, y 5, y 6, y 7]
  let u := fun i => quatMulZ p r i - quatMulZ (quatConjZ s) q i
  let v := fun i => quatMulZ s p i + quatMulZ q (quatConjZ r) i
  ![u 0, u 1, u 2, u 3, v 0, v 1, v 2, v 3]

private def octLeftZ (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => octMulZ (Pi.single a 1) (Pi.single j 1) i

private lemma quatMul_cast (a b : Fin 4 → ℤ) (i : Fin 4) :
    quatMul (fun k => (a k : ℝ)) (fun k => (b k : ℝ)) i = (quatMulZ a b i : ℝ) := by
  fin_cases i <;> simp [quatMul, quatMulZ]

private lemma quatConj_cast (a : Fin 4 → ℤ) (i : Fin 4) :
    quatConj (fun k => (a k : ℝ)) i = (quatConjZ a i : ℝ) := by
  fin_cases i <;> simp [quatConj, quatConjZ]

private lemma octMul_cast (x y : Fin 8 → ℤ) (i : Fin 8) :
    octMul (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) i = (octMulZ x y i : ℝ) := by
  fin_cases i <;> simp [octMul, octMulZ, quatMul, quatMulZ, quatConj, quatConjZ]

private lemma single_cast8 (a : Fin 8) (k : Fin 8) :
    (Pi.single a (1 : ℝ) : Fin 8 → ℝ) k = ((Pi.single a (1 : ℤ) : Fin 8 → ℤ) k : ℝ) := by
  by_cases h : k = a <;> simp [h]

private lemma octLeftMat_eq_cast (a : Fin 8) :
    octLeftMat a = (octLeftZ a).map (Int.castRingHom ℝ) := by
  ext i j
  simp only [octLeftMat, octLeftZ, Matrix.of_apply, Matrix.map_apply, Int.coe_castRingHom]
  have h1 : (Pi.single a (1 : ℝ) : Fin 8 → ℝ) = fun k => ((Pi.single a (1 : ℤ) : Fin 8 → ℤ) k : ℝ) :=
    funext (single_cast8 a)
  have h2 : (Pi.single j (1 : ℝ) : Fin 8 → ℝ) = fun k => ((Pi.single j (1 : ℤ) : Fin 8 → ℤ) k : ℝ) :=
    funext (single_cast8 j)
  rw [h1, h2, octMul_cast]

private lemma octLeftZ_self (a : Fin 8) :
    (octLeftZ a).transpose * octLeftZ a = 1 ∧ octLeftZ a * (octLeftZ a).transpose = 1 := by
  revert a; decide

private lemma octLeftZ_anti (a b : Fin 8) (hab : a ≠ b) :
    octLeftZ a * (octLeftZ b).transpose + octLeftZ b * (octLeftZ a).transpose = 0 ∧
    (octLeftZ a).transpose * octLeftZ b + (octLeftZ b).transpose * octLeftZ a = 0 := by
  revert a b; decide

private lemma octLeftMat_self (a : Fin 8) :
    (octLeftMat a).transpose * octLeftMat a = 1 ∧ octLeftMat a * (octLeftMat a).transpose = 1 := by
  rw [octLeftMat_eq_cast]
  have ⟨h1, h2⟩ := octLeftZ_self a
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun h1 i) j
    have := congrArg (fun z : ℤ => (z : ℝ)) hij
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply] using this
  · ext i j
    have hij := congrFun (congrFun h2 i) j
    have := congrArg (fun z : ℤ => (z : ℝ)) hij
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply] using this

private lemma octLeftMat_anti (a b : Fin 8) (hab : a ≠ b) :
    octLeftMat a * (octLeftMat b).transpose + octLeftMat b * (octLeftMat a).transpose = 0 ∧
    (octLeftMat a).transpose * octLeftMat b + (octLeftMat b).transpose * octLeftMat a = 0 := by
  rw [octLeftMat_eq_cast, octLeftMat_eq_cast]
  have ⟨h1, h2⟩ := octLeftZ_anti a b hab
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun h1 i) j
    have := congrArg (fun z : ℤ => (z : ℝ)) hij
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using this
  · ext i j
    have hij := congrFun (congrFun h2 i) j
    have := congrArg (fun z : ℤ => (z : ℝ)) hij
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using this

private lemma sum_fin16_split (f : Fin 16 → ℝ) :
    ∑ k : Fin 16, f k = ∑ k : Fin 8, f (Fin.castAdd 8 k) + ∑ k : Fin 8, f (Fin.natAdd 8 k) := by
  exact Fin.sum_univ_add (fun i : Fin (8 + 8) => f i)

private lemma cliff9_symm_sq (a : Fin 9) :
    (cliff9Gen a).transpose = cliff9Gen a ∧ cliff9Gen a * cliff9Gen a = 1 := by
  by_cases ha : a.1 < 8
  · have hsym : (cliff9Gen a).transpose = cliff9Gen a := by
      ext i j; simp only [cliff9Gen, dif_pos ha, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8 <;> simp [hi, hj]
    refine ⟨hsym, ?_⟩
    have ⟨hLLt, hLtL⟩ := octLeftMat_self ⟨a.1, ha⟩
    ext i j
    simp only [cliff9Gen, dif_pos ha, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
    · rw [sum_fin16_split]
      have h1 : ∑ k : Fin 8,
          (if hi' : i.1 < 8 then if hk : (Fin.castAdd 8 k).1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi'⟩ ⟨(Fin.castAdd 8 k).1 - 8, by omega⟩
           else if hk : (Fin.castAdd 8 k).1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨(Fin.castAdd 8 k).1, hk⟩ ⟨i.1 - 8, by omega⟩
           else 0) *
          (if hk : (Fin.castAdd 8 k).1 < 8 then if hj' : j.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨(Fin.castAdd 8 k).1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj'⟩ ⟨(Fin.castAdd 8 k).1 - 8, by omega⟩
           else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [hi, k.isLt]
      have h2 : ∑ k : Fin 8,
          (if hi' : i.1 < 8 then if hk : (Fin.natAdd 8 k).1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi'⟩ ⟨(Fin.natAdd 8 k).1 - 8, by omega⟩
           else if hk : (Fin.natAdd 8 k).1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨(Fin.natAdd 8 k).1, hk⟩ ⟨i.1 - 8, by omega⟩
           else 0) *
          (if hk : (Fin.natAdd 8 k).1 < 8 then if hj' : j.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨(Fin.natAdd 8 k).1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj'⟩ ⟨(Fin.natAdd 8 k).1 - 8, by omega⟩
           else 0) =
          ∑ k : Fin 8, octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi⟩ k * octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj⟩ k :=
        Finset.sum_congr rfl fun k _ => by
          have hnk : ¬ ((Fin.natAdd 8 k).1 < 8) := by simp
          simp only [dif_pos hi, dif_pos hj, dif_neg hnk]
          have hidx : (⟨(Fin.natAdd 8 k).1 - 8, by omega⟩ : Fin 8) = k := Fin.ext (by simp)
          simp only [hidx]
      rw [h1, zero_add, h2]
      have h := congrFun (congrFun hLtL ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff] using h
    · have hz : ∑ k : Fin 16,
          (if hi' : i.1 < 8 then if hk : k.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi'⟩ ⟨k.1 - 8, by omega⟩
           else if hk : k.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨k.1, hk⟩ ⟨i.1 - 8, by omega⟩
           else 0) *
          (if hk : k.1 < 8 then if hj' : j.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨k.1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj'⟩ ⟨k.1 - 8, by omega⟩
           else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hk : k.1 < 8
          · simp [hi, hj, hk]
          · simp [hi, hj, hk]
      have hne : i ≠ j := fun e => hj (e ▸ hi)
      rw [hz, if_neg hne]
    · have hz : ∑ k : Fin 16,
          (if hi' : i.1 < 8 then if hk : k.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi'⟩ ⟨k.1 - 8, by omega⟩
           else if hk : k.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨k.1, hk⟩ ⟨i.1 - 8, by omega⟩
           else 0) *
          (if hk : k.1 < 8 then if hj' : j.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨k.1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj'⟩ ⟨k.1 - 8, by omega⟩
           else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hk : k.1 < 8
          · simp [hi, hj, hk]
          · simp [hi, hj, hk]
      have hne : i ≠ j := fun e => hi (e ▸ hj)
      rw [hz, if_neg hne]
    · rw [sum_fin16_split]
      have h2 : ∑ k : Fin 8,
          (if hi' : i.1 < 8 then if hk : (Fin.natAdd 8 k).1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi'⟩ ⟨(Fin.natAdd 8 k).1 - 8, by omega⟩
           else if hk : (Fin.natAdd 8 k).1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨(Fin.natAdd 8 k).1, hk⟩ ⟨i.1 - 8, by omega⟩
           else 0) *
          (if hk : (Fin.natAdd 8 k).1 < 8 then if hj' : j.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨(Fin.natAdd 8 k).1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj'⟩ ⟨(Fin.natAdd 8 k).1 - 8, by omega⟩
           else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hnk : ¬ ((Fin.natAdd 8 k).1 < 8) := by simp
          simp [hi, hnk]
      have h1 : ∑ k : Fin 8,
          (if hi' : i.1 < 8 then if hk : (Fin.castAdd 8 k).1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨i.1, hi'⟩ ⟨(Fin.castAdd 8 k).1 - 8, by omega⟩
           else if hk : (Fin.castAdd 8 k).1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨(Fin.castAdd 8 k).1, hk⟩ ⟨i.1 - 8, by omega⟩
           else 0) *
          (if hk : (Fin.castAdd 8 k).1 < 8 then if hj' : j.1 < 8 then 0
            else octLeftMat ⟨a.1, ha⟩ ⟨(Fin.castAdd 8 k).1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat ⟨a.1, ha⟩ ⟨j.1, hj'⟩ ⟨(Fin.castAdd 8 k).1 - 8, by omega⟩
           else 0) =
          ∑ k : Fin 8, octLeftMat ⟨a.1, ha⟩ k ⟨i.1 - 8, by omega⟩ * octLeftMat ⟨a.1, ha⟩ k ⟨j.1 - 8, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by
          have hk8 : (Fin.castAdd 8 k).1 < 8 := by simp
          simp only [dif_neg hi, dif_neg hj, dif_pos hk8]
          have hidx : (⟨(Fin.castAdd 8 k).1, hk8⟩ : Fin 8) = k := Fin.ext (by simp)
          simp only [hidx]
      rw [h1, h2, add_zero]
      have h := congrFun (congrFun hLLt ⟨i.1 - 8, by omega⟩) ⟨j.1 - 8, by omega⟩
      have heq : i = j ↔ i.1 - 8 = j.1 - 8 :=
        ⟨fun e => congrArg (fun x : Fin 16 => x.1 - 8) e, fun e => Fin.ext (by omega)⟩
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff, heq] using h
  · have ha8 : a.1 = 8 := by omega
    refine ⟨by ext i j; simp only [cliff9Gen, dif_neg ha, Matrix.transpose_apply, Matrix.of_apply]; by_cases h : i = j <;> simp [h, Ne.symm], ?_⟩
    ext i j
    simp only [cliff9Gen, dif_neg ha, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h)]
    by_cases hij : i = j
    · subst hij; split_ifs <;> norm_num
    · simp [hij]

private lemma cliff9_anti (a b : Fin 9) (hab : a ≠ b) :
    cliff9Gen a * cliff9Gen b + cliff9Gen b * cliff9Gen a = 0 := by
  by_cases ha : a.1 < 8 <;> by_cases hb : b.1 < 8
  · have hab8 : (⟨a.1, ha⟩ : Fin 8) ≠ ⟨b.1, hb⟩ := fun e =>
      hab (Fin.ext (congrArg (fun x : Fin 8 => x.1) e))
    have ⟨h1, h2⟩ := octLeftMat_anti ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab8
    ext i j
    simp only [cliff9Gen, dif_pos ha, dif_pos hb, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
    · have hpair : ∀ x y : Fin 8, ∑ k : Fin 16,
          (if hi' : i.1 < 8 then if hk : k.1 < 8 then (0 : ℝ) else octLeftMat x ⟨i.1, hi'⟩ ⟨k.1 - 8, by omega⟩
           else if hk : k.1 < 8 then octLeftMat x ⟨k.1, hk⟩ ⟨i.1 - 8, by omega⟩ else 0) *
          (if hk : k.1 < 8 then if hj' : j.1 < 8 then 0 else octLeftMat y ⟨k.1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat y ⟨j.1, hj'⟩ ⟨k.1 - 8, by omega⟩ else 0) =
          ∑ k : Fin 8, octLeftMat x ⟨i.1, hi⟩ k * octLeftMat y ⟨j.1, hj⟩ k := fun x y => by
        rw [sum_fin16_split]
        have hz1 : ∑ k : Fin 8,
            (if hi' : i.1 < 8 then if hk : (Fin.castAdd 8 k).1 < 8 then (0 : ℝ) else octLeftMat x ⟨i.1, hi'⟩ ⟨(Fin.castAdd 8 k).1 - 8, by omega⟩
             else if hk : (Fin.castAdd 8 k).1 < 8 then octLeftMat x ⟨(Fin.castAdd 8 k).1, hk⟩ ⟨i.1 - 8, by omega⟩ else 0) *
            (if hk : (Fin.castAdd 8 k).1 < 8 then if hj' : j.1 < 8 then 0 else octLeftMat y ⟨(Fin.castAdd 8 k).1, hk⟩ ⟨j.1 - 8, by omega⟩
             else if hj' : j.1 < 8 then octLeftMat y ⟨j.1, hj'⟩ ⟨(Fin.castAdd 8 k).1 - 8, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [hi, k.isLt]
        rw [hz1, zero_add]
        apply Finset.sum_congr rfl; intro k _
        have hnk : ¬ ((Fin.natAdd 8 k).1 < 8) := by simp
        simp only [dif_pos hi, dif_pos hj, dif_neg hnk]
        have hidx : (⟨(Fin.natAdd 8 k).1 - 8, by omega⟩ : Fin 8) = k := Fin.ext (by simp)
        simp only [hidx]
      rw [hpair ⟨a.1, ha⟩ ⟨b.1, hb⟩, hpair ⟨b.1, hb⟩ ⟨a.1, ha⟩]
      have hh := congrFun (congrFun h1 ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using hh
    · have hz : ∀ x y : Fin 8, ∑ k : Fin 16,
          (if hi' : i.1 < 8 then if hk : k.1 < 8 then (0 : ℝ) else octLeftMat x ⟨i.1, hi'⟩ ⟨k.1 - 8, by omega⟩
           else if hk : k.1 < 8 then octLeftMat x ⟨k.1, hk⟩ ⟨i.1 - 8, by omega⟩ else 0) *
          (if hk : k.1 < 8 then if hj' : j.1 < 8 then 0 else octLeftMat y ⟨k.1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat y ⟨j.1, hj'⟩ ⟨k.1 - 8, by omega⟩ else 0) = 0 :=
        fun _ _ => Finset.sum_eq_zero fun k _ => by by_cases hk : k.1 < 8 <;> simp [hi, hj, hk]
      rw [hz, hz, add_zero]
    · have hz : ∀ x y : Fin 8, ∑ k : Fin 16,
          (if hi' : i.1 < 8 then if hk : k.1 < 8 then (0 : ℝ) else octLeftMat x ⟨i.1, hi'⟩ ⟨k.1 - 8, by omega⟩
           else if hk : k.1 < 8 then octLeftMat x ⟨k.1, hk⟩ ⟨i.1 - 8, by omega⟩ else 0) *
          (if hk : k.1 < 8 then if hj' : j.1 < 8 then 0 else octLeftMat y ⟨k.1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat y ⟨j.1, hj'⟩ ⟨k.1 - 8, by omega⟩ else 0) = 0 :=
        fun _ _ => Finset.sum_eq_zero fun k _ => by by_cases hk : k.1 < 8 <;> simp [hi, hj, hk]
      rw [hz, hz, add_zero]
    · have hpair : ∀ x y : Fin 8, ∑ k : Fin 16,
          (if hi' : i.1 < 8 then if hk : k.1 < 8 then (0 : ℝ) else octLeftMat x ⟨i.1, hi'⟩ ⟨k.1 - 8, by omega⟩
           else if hk : k.1 < 8 then octLeftMat x ⟨k.1, hk⟩ ⟨i.1 - 8, by omega⟩ else 0) *
          (if hk : k.1 < 8 then if hj' : j.1 < 8 then 0 else octLeftMat y ⟨k.1, hk⟩ ⟨j.1 - 8, by omega⟩
           else if hj' : j.1 < 8 then octLeftMat y ⟨j.1, hj'⟩ ⟨k.1 - 8, by omega⟩ else 0) =
          ∑ k : Fin 8, octLeftMat x k ⟨i.1 - 8, by omega⟩ * octLeftMat y k ⟨j.1 - 8, by omega⟩ := fun x y => by
        rw [sum_fin16_split]
        have hz2 : ∑ k : Fin 8,
            (if hi' : i.1 < 8 then if hk : (Fin.natAdd 8 k).1 < 8 then (0 : ℝ) else octLeftMat x ⟨i.1, hi'⟩ ⟨(Fin.natAdd 8 k).1 - 8, by omega⟩
             else if hk : (Fin.natAdd 8 k).1 < 8 then octLeftMat x ⟨(Fin.natAdd 8 k).1, hk⟩ ⟨i.1 - 8, by omega⟩ else 0) *
            (if hk : (Fin.natAdd 8 k).1 < 8 then if hj' : j.1 < 8 then 0 else octLeftMat y ⟨(Fin.natAdd 8 k).1, hk⟩ ⟨j.1 - 8, by omega⟩
             else if hj' : j.1 < 8 then octLeftMat y ⟨j.1, hj'⟩ ⟨(Fin.natAdd 8 k).1 - 8, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hnk : ¬ ((Fin.natAdd 8 k).1 < 8) := by simp
            simp [hi, hnk]
        rw [hz2, add_zero]
        apply Finset.sum_congr rfl; intro k _
        have hk8 : (Fin.castAdd 8 k).1 < 8 := by simp
        simp only [dif_neg hi, dif_neg hj, dif_pos hk8]
        have hidx : (⟨(Fin.castAdd 8 k).1, hk8⟩ : Fin 8) = k := Fin.ext (by simp)
        simp only [hidx]
      rw [hpair ⟨a.1, ha⟩ ⟨b.1, hb⟩, hpair ⟨b.1, hb⟩ ⟨a.1, ha⟩]
      have hh := congrFun (congrFun h2 ⟨i.1 - 8, by omega⟩) ⟨j.1 - 8, by omega⟩
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using hh
  · ext i j
    simp only [cliff9Gen, dif_pos ha, dif_neg hb, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ j) h),
        Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h)]
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8 <;> simp [hi, hj]
  · ext i j
    simp only [cliff9Gen, dif_neg ha, dif_pos hb, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ j) h)]
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8 <;> simp [hi, hj]
  · exact absurd (Fin.ext (by omega)) hab

private lemma cliff9_pair_so16 (a b : Fin 9) (hab : a < b) :
    cliff9Gen a * cliff9Gen b ∈ soR 16 := by
  change (cliff9Gen a * cliff9Gen b).transpose = -(cliff9Gen a * cliff9Gen b)
  rw [Matrix.transpose_mul, (cliff9_symm_sq a).1, (cliff9_symm_sq b).1]
  exact eq_neg_of_add_eq_zero_right (cliff9_anti a b (ne_of_lt hab))

private lemma cliff9_trace_pair_zero {a b : Fin 9} (hab : a ≠ b) :
    (cliff9Gen a * cliff9Gen b).trace = 0 := by
  have h1 : (cliff9Gen a * cliff9Gen b).trace = (cliff9Gen b * cliff9Gen a).trace :=
    Matrix.trace_mul_comm _ _
  have h2 : cliff9Gen b * cliff9Gen a = -(cliff9Gen a * cliff9Gen b) :=
    eq_neg_of_add_eq_zero_right (cliff9_anti a b hab)
  rw [h2, Matrix.trace_neg] at h1
  linarith

private lemma cliff9_trace_quad {a b c d : Fin 9} (hab : a < b) (hcd : c < d) :
    ((cliff9Gen a * cliff9Gen b).transpose * (cliff9Gen c * cliff9Gen d)).trace =
    if a = c ∧ b = d then 16 else 0 := by
  have htr : (cliff9Gen a * cliff9Gen b).transpose = cliff9Gen b * cliff9Gen a := by
    rw [Matrix.transpose_mul, (cliff9_symm_sq a).1, (cliff9_symm_sq b).1]
  rw [htr]
  have hsq : ∀ x : Fin 9, cliff9Gen x * cliff9Gen x = 1 := fun x => (cliff9_symm_sq x).2
  have hanti : ∀ x y : Fin 9, x ≠ y → cliff9Gen x * cliff9Gen y = -(cliff9Gen y * cliff9Gen x) :=
    fun x y h => eq_neg_of_add_eq_zero_left (cliff9_anti x y h)
  by_cases hsame : a = c ∧ b = d
  · rcases hsame with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    have hm : cliff9Gen b * cliff9Gen a * (cliff9Gen a * cliff9Gen b) = 1 := by
      calc cliff9Gen b * cliff9Gen a * (cliff9Gen a * cliff9Gen b)
          = cliff9Gen b * (cliff9Gen a * cliff9Gen a) * cliff9Gen b := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hsq a, Matrix.mul_one, hsq b]
    rw [hm, Matrix.trace_one, Fintype.card_fin]; norm_num
  · rw [if_neg hsame]
    by_cases hac : a = c
    · subst hac; have hbd : b ≠ d := fun e => hsame ⟨rfl, e⟩
      rw [show cliff9Gen b * cliff9Gen a * (cliff9Gen a * cliff9Gen d) =
          cliff9Gen b * (cliff9Gen a * cliff9Gen a) * cliff9Gen d by simp only [Matrix.mul_assoc],
        hsq a, Matrix.mul_one]
      exact cliff9_trace_pair_zero hbd
    · by_cases hbd : b = d
      · subst hbd
        have h1 : (cliff9Gen b * cliff9Gen a * (cliff9Gen c * cliff9Gen b)).trace =
            (cliff9Gen b * (cliff9Gen b * (cliff9Gen a * cliff9Gen c))).trace := by
          have := Matrix.trace_mul_comm (cliff9Gen b * cliff9Gen a * cliff9Gen c) (cliff9Gen b)
          simpa [Matrix.mul_assoc] using this
        rw [h1, ← Matrix.mul_assoc (cliff9Gen b) (cliff9Gen b), hsq b, Matrix.one_mul]
        exact cliff9_trace_pair_zero hac
      · by_cases had : a = d
        · subst had
          have hbc : b ≠ c := by omega
          have h1 : cliff9Gen b * cliff9Gen a * (cliff9Gen c * cliff9Gen a) =
              -(cliff9Gen b * cliff9Gen c) := by
            calc cliff9Gen b * cliff9Gen a * (cliff9Gen c * cliff9Gen a)
                = cliff9Gen b * (cliff9Gen a * cliff9Gen c) * cliff9Gen a := by simp only [Matrix.mul_assoc]
              _ = -(cliff9Gen b * cliff9Gen c * (cliff9Gen a * cliff9Gen a)) := by
                  rw [hanti a c hac]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = -(cliff9Gen b * cliff9Gen c) := by rw [hsq a, Matrix.mul_one]
          rw [h1, Matrix.trace_neg, cliff9_trace_pair_zero hbc, neg_zero]
        · by_cases hbc : b = c
          · subst hbc
            have h1 : cliff9Gen b * cliff9Gen a * (cliff9Gen b * cliff9Gen d) =
                -(cliff9Gen a * cliff9Gen d) := by
              calc cliff9Gen b * cliff9Gen a * (cliff9Gen b * cliff9Gen d)
                  = cliff9Gen b * (cliff9Gen a * cliff9Gen b) * cliff9Gen d := by simp only [Matrix.mul_assoc]
                _ = -(cliff9Gen b * cliff9Gen b * cliff9Gen a * cliff9Gen d) := by
                    rw [hanti a b (ne_of_lt hab)]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
                _ = -(cliff9Gen a * cliff9Gen d) := by rw [hsq b, Matrix.one_mul]
            rw [h1, Matrix.trace_neg, cliff9_trace_pair_zero had, neg_zero]
          · have hcy := Matrix.trace_mul_comm (cliff9Gen b) (cliff9Gen a * cliff9Gen c * cliff9Gen d)
            have hneg : cliff9Gen a * cliff9Gen c * cliff9Gen d * cliff9Gen b =
                -(cliff9Gen b * (cliff9Gen a * cliff9Gen c * cliff9Gen d)) := by
              calc cliff9Gen a * cliff9Gen c * cliff9Gen d * cliff9Gen b
                  = cliff9Gen a * cliff9Gen c * (cliff9Gen d * cliff9Gen b) := by simp only [Matrix.mul_assoc]
                _ = -(cliff9Gen a * (cliff9Gen c * cliff9Gen b) * cliff9Gen d) := by
                    rw [hanti d b (Ne.symm hbd)]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
                _ = cliff9Gen a * cliff9Gen b * cliff9Gen c * cliff9Gen d := by
                    rw [hanti c b (Ne.symm hbc)]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
                _ = -(cliff9Gen b * (cliff9Gen a * cliff9Gen c * cliff9Gen d)) := by
                    rw [hanti a b (ne_of_lt hab)]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
            have hcy' : (cliff9Gen b * cliff9Gen a * (cliff9Gen c * cliff9Gen d)).trace =
                (cliff9Gen a * cliff9Gen c * cliff9Gen d * cliff9Gen b).trace := by
              simpa [Matrix.mul_assoc] using hcy
            rw [hneg, Matrix.trace_neg] at hcy'
            simp only [Matrix.mul_assoc] at hcy' ⊢
            linarith

private lemma cliff9_pairs_li :
    LinearIndependent ℝ (fun p : {p : Fin 9 × Fin 9 // p.1 < p.2} => cliff9Gen p.1.1 * cliff9Gen p.1.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have ht : ((cliff9Gen p.1.1 * cliff9Gen p.1.2).transpose *
      ∑ q : {q : Fin 9 × Fin 9 // q.1 < q.2}, g q • (cliff9Gen q.1.1 * cliff9Gen q.1.2)).trace = 0 := by
    rw [hg, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at ht
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at ht
  rw [Finset.sum_eq_single p
    (fun q _ hq => by
      have hne : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      rw [cliff9_trace_quad p.2 q.2, if_neg hne, mul_zero])
    (fun h => absurd (Finset.mem_univ p) h)] at ht
  rw [cliff9_trace_quad p.2 p.2, if_pos ⟨rfl, rfl⟩] at ht
  linarith

end OMA.P_mo_322310

open OMA.P_mo_322310 OMA.S_mo_322310 in
theorem OMA.solution : type_of% @OMA.S_mo_322310.main := by
  refine ⟨cliff_ricci_identity, parallel_spinor_ricci_flat, finrank_soR, finrank_uLie,
    finrank_suLie, fun n m k => ?_,
    ⟨cliff9_symm_sq, cliff9_anti, cliff9_pair_so16, cliff9_pairs_li, ?_⟩⟩
  · rw [finrank_soR, finrank_soR, finrank_suLie (m + 1) (by omega), finrank_uLie,
        finrank_soR 9, finrank_soR 16]
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
    · have : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with | zero => simp | succ r => simp; ring
      rw [show (n + 1 - 1) = n by omega, this, Nat.add_mul_div_left _ _ (by norm_num)]; omega
    · have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      rw [h1]; omega
    · have : (k + 1) * (2 * (k + 1) + 1) = k * (2 * k + 1) + 4 * k + 3 := by ring
      omega
  · rw [finrank_soR 9]; decide
