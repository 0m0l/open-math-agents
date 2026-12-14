import OMAStatements.S_mo_420270

open scoped Manifold ContDiff Topology Classical
open Set Filter Function Bundle

noncomputable section

namespace Disproof_mo_420270

/-! ### Part 1: Smooth 4-manifold M = S^3 x S^1 and the two Lie group structures G1 and U2 -/

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev S3 := Metric.sphere (0 : E4) 1

/-- Quaternion multiplication on R^4 (viewed as a + bi + cj + dk). -/
def qMul (p q : E4) : E4 :=
  WithLp.toLp 2 ![
    p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Quaternion conjugation on R^4. -/
def qConj (p : E4) : E4 :=
  WithLp.toLp 2 ![p 0, -p 1, -p 2, -p 3]

/-- Identity quaternion (1, 0, 0, 0) in R^4. -/
def qOne : E4 :=
  WithLp.toLp 2 ![1, 0, 0, 0]

/-- Twisted action of z in C on R^4: leaves (a, b) fixed and rotates (c, d) by z. -/
def qTwist (z : ℂ) (q : E4) : E4 :=
  WithLp.toLp 2 ![
    q 0,
    q 1,
    z.re * q 2 - z.im * q 3,
    z.re * q 3 + z.im * q 2]

lemma qNormSq_eq (p : E4) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

lemma mem_S3_iff (p : E4) : p ∈ S3 ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    have h2 : ‖p‖ ^ 2 = 1 := by rw [h, one_pow]
    rwa [qNormSq_eq] at h2
  · intro h
    have h2 : ‖p‖ ^ 2 = 1 ^ 2 := by rw [qNormSq_eq, h, one_pow]
    have hnn : 0 ≤ ‖p‖ := norm_nonneg p
    nlinarith

lemma circle_sq_sum (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.norm_coe z
  have h2 : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  linarith

lemma qMul_assoc (p q r : E4) : qMul (qMul p q) r = qMul p (qMul q r) := by
  ext i; fin_cases i <;> simp [qMul] <;> ring

lemma qMul_one (p : E4) : qMul p qOne = p := by
  ext i; fin_cases i <;> simp [qMul, qOne]

lemma qOne_mul (p : E4) : qMul qOne p = p := by
  ext i; fin_cases i <;> simp [qMul, qOne]

lemma qConj_mul_self (p : E4) (hp : p ∈ S3) : qMul (qConj p) p = qOne := by
  have h1 := (mem_S3_iff p).mp hp
  ext i; fin_cases i <;> simp [qMul, qConj, qOne] <;> linarith

lemma qMul_self_conj (p : E4) (hp : p ∈ S3) : qMul p (qConj p) = qOne := by
  have h1 := (mem_S3_iff p).mp hp
  ext i; fin_cases i <;> simp [qMul, qConj, qOne] <;> linarith

lemma qMul_mem_S3 {p q : E4} (hp : p ∈ S3) (hq : q ∈ S3) : qMul p q ∈ S3 := by
  rw [mem_S3_iff] at hp hq ⊢
  simp only [qMul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  nlinarith

lemma qConj_mem_S3 {p : E4} (hp : p ∈ S3) : qConj p ∈ S3 := by
  rw [mem_S3_iff] at hp ⊢
  simp only [qConj, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  linarith

lemma qOne_mem_S3 : qOne ∈ S3 := by
  rw [mem_S3_iff]; simp [qOne]

lemma qTwist_one (q : E4) : qTwist 1 q = q := by
  ext i; fin_cases i <;> simp [qTwist]

lemma qTwist_mul_z (z w : ℂ) (q : E4) : qTwist (z * w) q = qTwist z (qTwist w q) := by
  ext i; fin_cases i <;> simp [qTwist, Complex.mul_re, Complex.mul_im] <;> ring

lemma qTwist_mem_S3 {z : Circle} {q : E4} (hq : q ∈ S3) : qTwist (z : ℂ) q ∈ S3 := by
  have hz := circle_sq_sum z
  rw [mem_S3_iff] at hq ⊢
  simp only [qTwist, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  nlinarith

lemma qTwist_qMul (z : Circle) (p q : E4) :
    qTwist (z : ℂ) (qMul p q) = qMul (qTwist (z : ℂ) p) (qTwist (z : ℂ) q) := by
  have hz := circle_sq_sum z
  ext i; fin_cases i <;> simp [qTwist, qMul]
  · linear_combination (p 2 * q 2 + p 3 * q 3) * hz
  · linear_combination -(p 2 * q 3 - p 3 * q 2) * hz
  · ring
  · ring

/-- The direct product group G1 = S^3 x S^1. -/
structure G1 where
  q : S3
  z : Circle

lemma G1.ext {a b : G1} (hq : a.q = b.q) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨hq, hz⟩

instance : Group G1 where
  one := ⟨⟨qOne, qOne_mem_S3⟩, 1⟩
  mul a b := ⟨⟨qMul a.q.1 b.q.1, qMul_mem_S3 a.q.2 b.q.2⟩, a.z * b.z⟩
  inv a := ⟨⟨qConj a.q.1, qConj_mem_S3 a.q.2⟩, a.z⁻¹⟩
  mul_assoc a b c :=
    G1.ext (Subtype.ext (qMul_assoc a.q.1 b.q.1 c.q.1)) (mul_assoc a.z b.z c.z)
  one_mul a := G1.ext (Subtype.ext (qOne_mul a.q.1)) (one_mul a.z)
  mul_one a := G1.ext (Subtype.ext (qMul_one a.q.1)) (mul_one a.z)
  inv_mul_cancel a := G1.ext (Subtype.ext (qConj_mul_self a.q.1 a.q.2)) (inv_mul_cancel a.z)

@[simp] lemma G1.one_q : (1 : G1).q.1 = qOne := rfl
@[simp] lemma G1.one_z : (1 : G1).z = 1 := rfl
@[simp] lemma G1.mul_q (a b : G1) : (a * b).q.1 = qMul a.q.1 b.q.1 := rfl
@[simp] lemma G1.mul_z (a b : G1) : (a * b).z = a.z * b.z := rfl
@[simp] lemma G1.inv_q (a : G1) : (a⁻¹).q.1 = qConj a.q.1 := rfl
@[simp] lemma G1.inv_z (a : G1) : (a⁻¹).z = a.z⁻¹ := rfl

/-- The twisted semidirect product group U2 = S^3 \rtimes S^1 (isomorphic to U(2)). -/
structure U2 where
  q : S3
  z : Circle

lemma U2.ext {a b : U2} (hq : a.q = b.q) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨hq, hz⟩

instance : Group U2 where
  one := ⟨⟨qOne, qOne_mem_S3⟩, 1⟩
  mul a b :=
    ⟨⟨qMul a.q.1 (qTwist (a.z : ℂ) b.q.1), qMul_mem_S3 a.q.2 (qTwist_mem_S3 b.q.2)⟩,
      a.z * b.z⟩
  inv a :=
    ⟨⟨qTwist ((a.z⁻¹ : Circle) : ℂ) (qConj a.q.1), qTwist_mem_S3 (qConj_mem_S3 a.q.2)⟩,
      a.z⁻¹⟩
  mul_assoc a b c := by
    apply U2.ext
    · apply Subtype.ext
      change qMul (qMul a.q.1 (qTwist (a.z : ℂ) b.q.1)) (qTwist ((a.z * b.z : Circle) : ℂ) c.q.1) =
        qMul a.q.1 (qTwist (a.z : ℂ) (qMul b.q.1 (qTwist (b.z : ℂ) c.q.1)))
      rw [Circle.coe_mul, qTwist_mul_z, qTwist_qMul, qMul_assoc]
    · exact mul_assoc a.z b.z c.z
  one_mul a := by
    apply U2.ext
    · apply Subtype.ext
      change qMul qOne (qTwist ((1 : Circle) : ℂ) a.q.1) = a.q.1
      rw [Circle.coe_one, qTwist_one, qOne_mul]
    · exact one_mul a.z
  mul_one a := by
    apply U2.ext
    · apply Subtype.ext
      change qMul a.q.1 (qTwist (a.z : ℂ) qOne) = a.q.1
      have hq : qTwist (a.z : ℂ) qOne = qOne := by
        ext i; fin_cases i <;> simp [qTwist, qOne]
      rw [hq, qMul_one]
    · exact mul_one a.z
  inv_mul_cancel a := by
    apply U2.ext
    · apply Subtype.ext
      change qMul (qTwist ((a.z⁻¹ : Circle) : ℂ) (qConj a.q.1))
        (qTwist ((a.z⁻¹ : Circle) : ℂ) a.q.1) = qOne
      rw [← qTwist_qMul, qConj_mul_self a.q.1 a.q.2]
      ext i; fin_cases i <;> simp [qTwist, qOne]
    · exact inv_mul_cancel a.z

@[simp] lemma U2.one_q : (1 : U2).q.1 = qOne := rfl
@[simp] lemma U2.one_z : (1 : U2).z = 1 := rfl
@[simp] lemma U2.mul_q (a b : U2) : (a * b).q.1 = qMul a.q.1 (qTwist (a.z : ℂ) b.q.1) := rfl
@[simp] lemma U2.mul_z (a b : U2) : (a * b).z = a.z * b.z := rfl

/-- U2 and G1 are not isomorphic as abstract groups: Z(U2)[2] has 2 elements while Z(G1)[2] has 4. -/
lemma not_mulEquiv_U2_G1 : IsEmpty (U2 ≃* G1) := by
  refine ⟨fun e => ?_⟩
  let qNegOne : S3 := ⟨WithLp.toLp 2 ![-1, 0, 0, 0], by rw [mem_S3_iff]; simp⟩
  let zNegOne : Circle := ⟨-1, by simp [Submonoid.unitSphere]⟩
  let c0 : G1 := 1
  let c1 : G1 := ⟨qNegOne, 1⟩
  let c2 : G1 := ⟨⟨qOne, qOne_mem_S3⟩, zNegOne⟩
  let c3 : G1 := ⟨qNegOne, zNegOne⟩
  have hcentral : ∀ g ∈ ({c0, c1, c2, c3} : Finset G1),
      (∀ x : G1, g * x = x * g) ∧ g * g = 1 := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨fun x => by simp [c0], by simp [c0]⟩
    · refine ⟨fun x => G1.ext (Subtype.ext ?_) (by simp [c1]),
        G1.ext (Subtype.ext ?_) (by simp [c1])⟩
      · ext i; fin_cases i <;> simp [c1, qNegOne, qMul] <;> ring
      · ext i; fin_cases i <;> simp [c1, qNegOne, qMul, qOne]
    · refine ⟨fun x => G1.ext (Subtype.ext ?_) (by simp [c2, mul_comm]),
        G1.ext (Subtype.ext ?_) (Subtype.ext (show (-1 : ℂ) * (-1) = 1 by norm_num))⟩
      · ext i; fin_cases i <;> simp [c2, qOne, qMul]
      · ext i; fin_cases i <;> simp [c2, qOne, qMul]
    · refine ⟨fun x => G1.ext (Subtype.ext ?_) (by simp [c3, mul_comm]),
        G1.ext (Subtype.ext ?_) (Subtype.ext (show (-1 : ℂ) * (-1) = 1 by norm_num))⟩
      · ext i; fin_cases i <;> simp [c3, qNegOne, qMul] <;> ring
      · ext i; fin_cases i <;> simp [c3, qNegOne, qMul, qOne]
  have hU2_cent : ∀ u : U2, (∀ x : U2, u * x = x * u) → u * u = 1 →
      u = 1 ∨ u = ⟨qNegOne, 1⟩ := by
    intro u hcomm hsq
    let zi : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    let xi : U2 := ⟨⟨qOne, qOne_mem_S3⟩, zi⟩
    have hxi := hcomm xi
    have hxi_q : (u * xi).q.1 = (xi * u).q.1 := congrArg (fun a : U2 => a.q.1) hxi
    have hxi2 : (u * xi).q.1 2 = (xi * u).q.1 2 := congrArg (fun v : E4 => v 2) hxi_q
    have hxi3 : (u * xi).q.1 3 = (xi * u).q.1 3 := congrArg (fun v : E4 => v 3) hxi_q
    have hxi2' : u.q.1 2 = -u.q.1 3 := by
      simpa [xi, zi, qMul, qTwist, qOne] using hxi2
    have hxi3' : u.q.1 3 = u.q.1 2 := by
      simpa [xi, zi, qMul, qTwist, qOne] using hxi3
    have h2 : u.q.1 2 = 0 := by linarith
    have h3 : u.q.1 3 = 0 := by linarith
    have hsq_q : (u * u).q.1 = (1 : U2).q.1 := congrArg (fun a : U2 => a.q.1) hsq
    have hsq0 : (u * u).q.1 0 = (1 : U2).q.1 0 := congrArg (fun v : E4 => v 0) hsq_q
    have hsq1 : (u * u).q.1 1 = (1 : U2).q.1 1 := congrArg (fun v : E4 => v 1) hsq_q
    have hsq0' : u.q.1 0 * u.q.1 0 - u.q.1 1 * u.q.1 1 = 1 := by
      simpa [qMul, qTwist, qOne, h2, h3] using hsq0
    have hsq1' : u.q.1 0 * u.q.1 1 + u.q.1 1 * u.q.1 0 = 0 := by
      simpa [qMul, qTwist, qOne, h2, h3] using hsq1
    have hnorm := (mem_S3_iff u.q.1).mp u.q.2
    rw [h2, h3] at hnorm
    have hu1 : u.q.1 1 = 0 := by nlinarith
    have hu0_sq : u.q.1 0 ^ 2 = 1 := by nlinarith
    let qj : S3 := ⟨WithLp.toLp 2 ![0, 0, 1, 0], by rw [mem_S3_iff]; simp⟩
    let xj : U2 := ⟨qj, 1⟩
    have hxj := hcomm xj
    have hxj_q : (u * xj).q.1 = (xj * u).q.1 := congrArg (fun a : U2 => a.q.1) hxj
    have hxj2 : (u * xj).q.1 2 = (xj * u).q.1 2 := congrArg (fun v : E4 => v 2) hxj_q
    have hxj3 : (u * xj).q.1 3 = (xj * u).q.1 3 := congrArg (fun v : E4 => v 3) hxj_q
    have hxj2' : u.q.1 0 * (u.z : ℂ).re = u.q.1 0 := by
      simpa [xj, qj, qMul, qTwist, hu1, h2, h3] using hxj2
    have hxj3' : u.q.1 0 * (u.z : ℂ).im = 0 := by
      simpa [xj, qj, qMul, qTwist, hu1, h2, h3] using hxj3
    have hu0_ne : u.q.1 0 ≠ 0 := by intro h0; rw [h0] at hu0_sq; norm_num at hu0_sq
    have hz_re : (u.z : ℂ).re = 1 := by
      have : u.q.1 0 * ((u.z : ℂ).re - 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hu0_ne]
    have hz_im : (u.z : ℂ).im = 0 := (mul_eq_zero.mp hxj3').resolve_left hu0_ne
    have huz : u.z = 1 := Subtype.ext (Complex.ext hz_re hz_im)
    rcases sq_eq_one_iff.mp hu0_sq with h0 | h0
    · left
      exact U2.ext (Subtype.ext (by ext i; fin_cases i <;> simp [qOne, h0, hu1, h2, h3])) huz
    · right
      exact U2.ext (Subtype.ext (by ext i; fin_cases i <;> simp [qNegOne, h0, hu1, h2, h3])) huz
  have hmem : ∀ g ∈ ({c0, c1, c2, c3} : Finset G1),
      e.symm g ∈ ({(1 : U2), ⟨qNegOne, 1⟩} : Finset U2) := by
    intro g hg
    obtain ⟨hgc, hgsq⟩ := hcentral g hg
    have hc' : ∀ x : U2, e.symm g * x = x * e.symm g := fun x => by
      apply e.injective
      simp only [map_mul, MulEquiv.apply_symm_apply]
      exact hgc (e x)
    have hsq' : e.symm g * e.symm g = 1 := by
      apply e.injective
      simp only [map_mul, map_one, MulEquiv.apply_symm_apply]
      exact hgsq
    rcases hU2_cent (e.symm g) hc' hsq' with h | h <;> simp [h]
  have hcard4 : ({c0, c1, c2, c3} : Finset G1).card = 4 := by
    have h01 : c0 ≠ c1 := fun h => by
      have := congrArg (fun a : G1 => a.q.1 0) h; simp [c0, c1, qNegOne, qOne] at this; norm_num at this
    have h02 : c0 ≠ c2 := fun h => by
      have := congrArg (fun a : G1 => (a.z : ℂ).re) h; simp [c0, c2, zNegOne] at this; norm_num at this
    have h03 : c0 ≠ c3 := fun h => by
      have := congrArg (fun a : G1 => a.q.1 0) h; simp [c0, c3, qNegOne, qOne] at this; norm_num at this
    have h12 : c1 ≠ c2 := fun h => by
      have := congrArg (fun a : G1 => a.q.1 0) h; simp [c1, c2, qOne, qNegOne] at this; norm_num at this
    have h13 : c1 ≠ c3 := fun h => by
      have := congrArg (fun a : G1 => (a.z : ℂ).re) h; simp [c1, c3, zNegOne] at this; norm_num at this
    have h23 : c2 ≠ c3 := fun h => by
      have := congrArg (fun a : G1 => a.q.1 0) h; simp [c2, c3, qOne, qNegOne] at this; norm_num at this
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
    · simp [h01, h02, h03]
  have hle : ({c0, c1, c2, c3} : Finset G1).card ≤
      ({(1 : U2), ⟨qNegOne, 1⟩} : Finset U2).card := by
    calc
      ({c0, c1, c2, c3} : Finset G1).card =
          (({c0, c1, c2, c3} : Finset G1).image e.symm).card :=
        (Finset.card_image_of_injective _ e.symm.injective).symm
      _ ≤ ({(1 : U2), ⟨qNegOne, 1⟩} : Finset U2).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
  have hle2 : ({(1 : U2), ⟨qNegOne, 1⟩} : Finset U2).card ≤ 2 := Finset.card_le_two
  omega

/-- Canonical equivalence between U2 and S3 x Circle. -/
def U2.toProdEquiv : U2 ≃ S3 × Circle where
  toFun a := (a.q, a.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace U2 := TopologicalSpace.induced U2.toProdEquiv inferInstance

/-- Homeomorphism U2 ≃ₜ S3 x Circle. -/
def U2.toProdHomeo : U2 ≃ₜ S3 × Circle where
  toEquiv := U2.toProdEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space U2 := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (U2.toProdHomeo.injective.ne hxy)
  exact ⟨U2.toProdHomeo ⁻¹' u, U2.toProdHomeo ⁻¹' v, hu.preimage U2.toProdHomeo.continuous,
    hv.preimage U2.toProdHomeo.continuous, hxu, hyv, huv.preimage _⟩

instance : SecondCountableTopology U2 := U2.toProdHomeo.secondCountableTopology
instance : CompactSpace U2 := U2.toProdHomeo.symm.compactSpace

instance : ConnectedSpace S3 := by
  have hrank : 1 < Module.rank ℝ E4 := by
    have hfin : Module.finrank ℝ E4 = 4 := by simp
    have hr : Module.rank ℝ E4 = (4 : Cardinal) := by
      rw [← Module.finrank_eq_rank, hfin]; simp
    rw [hr]; norm_num
  have hconn : IsConnected (Metric.sphere (0 : E4) 1) :=
    (isPathConnected_sphere hrank (0 : E4) zero_le_one).isConnected
  exact isConnected_iff_connectedSpace.mp hconn

instance : ConnectedSpace U2 :=
  U2.toProdHomeo.symm.surjective.connectedSpace U2.toProdHomeo.symm.continuous

/-- Continuous linear equivalence between E3 x E1 and E4. -/
def e31 : (E3 × E1) ≃L[ℝ] E4 :=
  { toFun := fun p => WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2 0]
    invFun := fun v => (WithLp.toLp 2 ![v 0, v 1, v 2], WithLp.toLp 2 ![v 3])
    map_add' := fun x y => by ext i; fin_cases i <;> simp
    map_smul' := fun r x => by ext i; fin_cases i <;> simp
    left_inv := fun ⟨a, b⟩ => by
      ext i
      · fin_cases i <;> simp
      · fin_cases i; simp
    right_inv := fun v => by ext i; fin_cases i <;> simp
    continuous_toFun := by
      have h : Continuous (fun p : E3 × E1 =>
          (![p.1 0, p.1 1, p.1 2, p.2 0] : Fin 4 → ℝ)) := by
        rw [continuous_pi_iff]
        intro i; fin_cases i
        · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
        · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
        · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst
        · exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp h
    continuous_invFun := by
      refine Continuous.prodMk ?_ ?_
      · have h : Continuous (fun v : E4 => (![v 0, v 1, v 2] : Fin 3 → ℝ)) := by
          rw [continuous_pi_iff]
          intro i; fin_cases i
          · exact (EuclideanSpace.proj (0 : Fin 4)).continuous
          · exact (EuclideanSpace.proj (1 : Fin 4)).continuous
          · exact (EuclideanSpace.proj (2 : Fin 4)).continuous
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h
      · have h : Continuous (fun v : E4 => (![v 3] : Fin 1 → ℝ)) := by
          rw [continuous_pi_iff]
          intro i; fin_cases i
          exact (EuclideanSpace.proj (3 : Fin 4)).continuous
        exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp h }

/-- Homeomorphism ModelProd E3 E1 ≃ₜ E4. -/
def e31Homeo : ModelProd E3 E1 ≃ₜ E4 := e31.toHomeomorph

/-- ChartedSpace E4 U2 transported from Prod.chartedSpace on S3 x Circle via toProdHomeo and e31. -/
instance : ChartedSpace E4 U2 where
  atlas := (fun c : OpenPartialHomeomorph (S3 × Circle) (ModelProd E3 E1) =>
      (U2.toProdHomeo.toOpenPartialHomeomorph.trans c).transHomeomorph e31Homeo) ''
      atlas (ModelProd E3 E1) (S3 × Circle)
  chartAt x :=
    (U2.toProdHomeo.toOpenPartialHomeomorph.trans
      (chartAt (ModelProd E3 E1) (U2.toProdHomeo x))).transHomeomorph e31Homeo
  mem_chart_source x := by
    simp [OpenPartialHomeomorph.transHomeomorph, mem_chart_source]
  chart_mem_atlas x := ⟨chartAt (ModelProd E3 E1) (U2.toProdHomeo x), chart_mem_atlas _ _, rfl⟩

instance : IsManifold (𝓡 4) ∞ U2 := by
  refine isManifold_of_contDiffOn (𝓡 4) ∞ U2 ?_
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  have hmem := (contDiffGroupoid ∞ ((𝓡 3).prod (𝓡 1))).compatible hc₁ hc₂
  have htrans : ContDiffOn ℝ ∞
      (fun p : E3 × E1 =>
        ((𝓡 3).prod (𝓡 1)) ((c₁.symm ≫ₕ c₂) (((𝓡 3).prod (𝓡 1)).symm p)))
      ((((𝓡 3).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source) ∩
        Set.range ((𝓡 3).prod (𝓡 1))) := hmem.1
  have hcomp : ContDiffOn ℝ ∞
      (fun y : E4 =>
        e31 (((𝓡 3).prod (𝓡 1)) ((c₁.symm ≫ₕ c₂) (((𝓡 3).prod (𝓡 1)).symm (e31.symm y)))))
      (e31.symm ⁻¹' ((((𝓡 3).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source) ∩
        Set.range ((𝓡 3).prod (𝓡 1)))) :=
    e31.contDiff.comp_contDiffOn (htrans.comp e31.symm.contDiff.contDiffOn (fun _ h => h))
  refine hcomp.congr_mono ?_ ?_
  · intro y _
    simp [OpenPartialHomeomorph.transHomeomorph, e31Homeo]
  · intro y hy
    have hy' : e31.symm y ∈ (c₁.symm ≫ₕ c₂).source := by
      simpa [OpenPartialHomeomorph.transHomeomorph, e31Homeo] using hy
    exact ⟨hy', ⟨e31.symm y, rfl⟩⟩

/-! ### Part 2: Smoothness of U2 Lie group, G1 left translations, Maurer-Cartan coframe, and g1 -/

lemma U2.chartAt_eq (x : U2) :
    chartAt E4 x =
      (U2.toProdHomeo.toOpenPartialHomeomorph.trans
        (chartAt (ModelProd E3 E1) (U2.toProdHomeo x))).transHomeomorph e31Homeo := rfl

lemma U2.contMDiff_toProd : ContMDiff (𝓡 4) ((𝓡 3).prod (𝓡 1)) ∞ U2.toProdHomeo := by
  rw [contMDiff_iff]
  refine ⟨U2.toProdHomeo.continuous, fun x y => ?_⟩
  let c₁ := chartAt (ModelProd E3 E1) (U2.toProdHomeo x)
  let c₂ := chartAt (ModelProd E3 E1) y
  have hmem := (contDiffGroupoid ∞ ((𝓡 3).prod (𝓡 1))).compatible
    (chart_mem_atlas _ (U2.toProdHomeo x)) (chart_mem_atlas _ y)
  have htrans : ContDiffOn ℝ ∞
      (fun p : E3 × E1 =>
        ((𝓡 3).prod (𝓡 1)) ((c₁.symm ≫ₕ c₂) (((𝓡 3).prod (𝓡 1)).symm p)))
      ((((𝓡 3).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source) ∩
        Set.range ((𝓡 3).prod (𝓡 1))) := hmem.1
  have hcomp : ContDiffOn ℝ ∞
      (fun z : E4 =>
        ((𝓡 3).prod (𝓡 1)) ((c₁.symm ≫ₕ c₂) (((𝓡 3).prod (𝓡 1)).symm (e31.symm z))))
      (e31.symm ⁻¹' ((((𝓡 3).prod (𝓡 1)).symm ⁻¹' (c₁.symm ≫ₕ c₂).source) ∩
        Set.range ((𝓡 3).prod (𝓡 1)))) :=
    htrans.comp e31.symm.contDiff.contDiffOn (fun _ h => h)
  refine hcomp.congr_mono ?_ ?_
  · intro z _
    change c₂ (U2.toProdHomeo ((chartAt E4 x).symm z)) = c₂ (c₁.symm (e31.symm z))
    rw [U2.chartAt_eq]
    have h1 : U2.toProdHomeo (((U2.toProdHomeo.toOpenPartialHomeomorph.trans c₁).transHomeomorph e31Homeo).symm z) =
        c₁.symm (e31.symm z) := by
      simp [OpenPartialHomeomorph.transHomeomorph, e31Homeo]
    exact congrArg c₂ h1
  · intro z hz
    have hz1 : z ∈ (chartAt E4 x).target := by
      simpa [extChartAt] using hz.1
    have hz2 : U2.toProdHomeo ((chartAt E4 x).symm z) ∈ c₂.source := by
      simpa [extChartAt, c₂] using hz.2
    rw [U2.chartAt_eq] at hz1 hz2
    have h1 : e31.symm z ∈ c₁.target := by
      simpa [OpenPartialHomeomorph.transHomeomorph, e31Homeo, c₁] using hz1
    have h2 : c₁.symm (e31.symm z) ∈ c₂.source := by
      have heq : U2.toProdHomeo (((U2.toProdHomeo.toOpenPartialHomeomorph.trans c₁).transHomeomorph e31Homeo).symm z) =
          c₁.symm (e31.symm z) := by
        simp [OpenPartialHomeomorph.transHomeomorph, e31Homeo]
      rwa [← heq]
    exact ⟨⟨h1, h2⟩, ⟨e31.symm z, rfl⟩⟩

lemma U2.contMDiff_ofProd : ContMDiff ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ U2.toProdHomeo.symm := by
  rw [contMDiff_iff]
  refine ⟨U2.toProdHomeo.symm.continuous, fun x y => ?_⟩
  let c₁ := chartAt (ModelProd E3 E1) x
  let c₂ := chartAt (ModelProd E3 E1) (U2.toProdHomeo y)
  have hmem := (contDiffGroupoid ∞ ((𝓡 3).prod (𝓡 1))).compatible
    (chart_mem_atlas _ x) (chart_mem_atlas _ (U2.toProdHomeo y))
  have hcomp := e31.contDiff.comp_contDiffOn hmem.1
  refine hcomp.congr_mono ?_ ?_
  · intro z _
    change (chartAt E4 y) (U2.toProdHomeo.symm (c₁.symm z)) = e31 (c₂ (c₁.symm z))
    rw [U2.chartAt_eq]
    rfl
  · intro z hz
    have h1 : z ∈ c₁.target := by
      have hz1 := hz.1
      rw [extChartAt, OpenPartialHomeomorph.extend_target] at hz1
      exact hz1.1
    have h2 : U2.toProdHomeo.symm (c₁.symm z) ∈ (chartAt E4 y).source := by
      have hz2 := hz.2
      simp only [Set.mem_preimage, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.extend_source] at hz2
      exact hz2
    rw [U2.chartAt_eq] at h2
    have h2' : c₁.symm z ∈ c₂.source := by
      simpa [OpenPartialHomeomorph.transHomeomorph, e31Homeo, c₂] using h2
    exact ⟨⟨h1, h2'⟩, ⟨z, rfl⟩⟩

lemma U2.contMDiff_q : ContMDiff (𝓡 4) (𝓡 3) ∞ (fun a : U2 => a.q) :=
  contMDiff_fst.comp U2.contMDiff_toProd

lemma U2.contMDiff_z : ContMDiff (𝓡 4) (𝓡 1) ∞ (fun a : U2 => a.z) :=
  contMDiff_snd.comp U2.contMDiff_toProd

instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

lemma U2.contMDiff_embedQ : ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ (fun a : U2 => a.q.1) :=
  (contMDiff_coe_sphere (n := 3) (E := E4)).comp U2.contMDiff_q

lemma U2.contMDiff_embedZ : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun a : U2 => (a.z : ℂ)) :=
  (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp U2.contMDiff_z

lemma U2.contMDiff_mk {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M']
    {fq : M' → S3} {fz : M' → Circle}
    (hfq : ContMDiff I' (𝓡 3) ∞ fq) (hfz : ContMDiff I' (𝓡 1) ∞ fz) :
    ContMDiff I' (𝓡 4) ∞ (fun x => U2.mk (fq x) (fz x)) :=
  U2.contMDiff_ofProd.comp (hfq.prodMk hfz)

lemma contDiff_toLp4 {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f0 f1 f2 f3 : E' → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1)
    (h2 : ContDiff ℝ ∞ f2) (h3 : ContDiff ℝ ∞ f3) :
    ContDiff ℝ ∞ (fun x => WithLp.toLp 2 ![f0 x, f1 x, f2 x, f3 x]) := by
  have hpi : ContDiff ℝ ∞ (fun x => (![f0 x, f1 x, f2 x, f3 x] : Fin 4 → ℝ)) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

lemma contDiff_qMul : ContDiff ℝ ∞ (fun p : E4 × E4 => qMul p.1 p.2) := by
  have c : ∀ (i : Fin 4), ContDiff ℝ ∞ (fun p : E4 × E4 => p.1 i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have d : ∀ (i : Fin 4), ContDiff ℝ ∞ (fun p : E4 × E4 => p.2 i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine contDiff_toLp4 ?_ ?_ ?_ ?_
  · exact (((c 0).mul (d 0)).sub ((c 1).mul (d 1))).sub ((c 2).mul (d 2)) |>.sub ((c 3).mul (d 3))
  · exact (((c 0).mul (d 1)).add ((c 1).mul (d 0))).add ((c 2).mul (d 3)) |>.sub ((c 3).mul (d 2))
  · exact (((c 0).mul (d 2)).sub ((c 1).mul (d 3))).add ((c 2).mul (d 0)) |>.add ((c 3).mul (d 1))
  · exact (((c 0).mul (d 3)).add ((c 1).mul (d 2))).sub ((c 2).mul (d 1)) |>.add ((c 3).mul (d 0))

lemma contDiff_qConj : ContDiff ℝ ∞ qConj := by
  have c : ∀ (i : Fin 4), ContDiff ℝ ∞ (fun p : E4 => p i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_toLp4 (c 0) (c 1).neg (c 2).neg (c 3).neg

lemma contDiff_qTwist : ContDiff ℝ ∞ (fun p : ℂ × E4 => qTwist p.1 p.2) := by
  have hre : ContDiff ℝ ∞ (fun p : ℂ × E4 => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ (fun p : ℂ × E4 => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have c : ∀ (i : Fin 4), ContDiff ℝ ∞ (fun p : ℂ × E4 => p.2 i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine contDiff_toLp4 (c 0) (c 1) ?_ ?_
  · exact (hre.mul (c 2)).sub (him.mul (c 3))
  · exact (hre.mul (c 3)).add (him.mul (c 2))

instance : LieGroup (𝓡 4) ∞ U2 where
  contMDiff_mul := by
    refine U2.contMDiff_mk ?_ ?_
    · apply ContMDiff.codRestrict_sphere
      have h1 : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, E4) ∞ (fun p : U2 × U2 => p.1.q.1) :=
        U2.contMDiff_embedQ.comp contMDiff_fst
      have h2 : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun p : U2 × U2 => (p.1.z : ℂ)) :=
        U2.contMDiff_embedZ.comp contMDiff_fst
      have h3 : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, E4) ∞ (fun p : U2 × U2 => p.2.q.1) :=
        U2.contMDiff_embedQ.comp contMDiff_snd
      have htw : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, E4) ∞
          (fun p : U2 × U2 => qTwist (p.1.z : ℂ) p.2.q.1) :=
        contDiff_qTwist.contMDiff.comp (h2.prodMk_space h3)
      exact contDiff_qMul.contMDiff.comp (h1.prodMk_space htw)
    · exact (U2.contMDiff_z.comp contMDiff_fst).mul (U2.contMDiff_z.comp contMDiff_snd)
  contMDiff_inv := by
    refine U2.contMDiff_mk ?_ ?_
    · apply ContMDiff.codRestrict_sphere
      have h1 : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun a : U2 => ((a.z⁻¹ : Circle) : ℂ)) :=
        (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp U2.contMDiff_z.inv
      have h2 : ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ (fun a : U2 => qConj a.q.1) :=
        contDiff_qConj.contMDiff.comp U2.contMDiff_embedQ
      exact contDiff_qTwist.contMDiff.comp (h1.prodMk_space h2)
    · exact U2.contMDiff_z.inv

/-- Left translation of G1 acting on the manifold U2. -/
def g1Left (a : G1) : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2 where
  toFun x := ⟨⟨qMul a.q.1 x.q.1, qMul_mem_S3 a.q.2 x.q.2⟩, a.z * x.z⟩
  invFun x := ⟨⟨qMul (qConj a.q.1) x.q.1, qMul_mem_S3 (qConj_mem_S3 a.q.2) x.q.2⟩, a.z⁻¹ * x.z⟩
  left_inv x := by
    apply U2.ext
    · apply Subtype.ext; dsimp only
      rw [← qMul_assoc, qConj_mul_self _ a.q.2, qOne_mul]
    · exact inv_mul_cancel_left a.z x.z
  right_inv x := by
    apply U2.ext
    · apply Subtype.ext; dsimp only
      rw [← qMul_assoc, qMul_self_conj _ a.q.2, qOne_mul]
    · exact mul_inv_cancel_left a.z x.z
  contMDiff_toFun := by
    refine U2.contMDiff_mk ?_ ?_
    · apply ContMDiff.codRestrict_sphere
      have hc : ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ (fun _ : U2 => a.q.1) := contMDiff_const
      exact contDiff_qMul.contMDiff.comp (hc.prodMk_space U2.contMDiff_embedQ)
    · exact (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (n := ∞) (a := a.z)).comp U2.contMDiff_z
  contMDiff_invFun := by
    refine U2.contMDiff_mk ?_ ?_
    · apply ContMDiff.codRestrict_sphere
      have hc : ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ (fun _ : U2 => qConj a.q.1) := contMDiff_const
      exact contDiff_qMul.contMDiff.comp (hc.prodMk_space U2.contMDiff_embedQ)
    · exact (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (n := ∞) (a := a.z⁻¹)).comp U2.contMDiff_z

/-- Canonical smooth embedding of U2 into E4 x C. -/
def U2.embed (a : U2) : E4 × ℂ := (a.q.1, (a.z : ℂ))

lemma U2.contMDiff_embed : ContMDiff (𝓡 4) 𝓘(ℝ, E4 × ℂ) ∞ U2.embed :=
  U2.contMDiff_embedQ.prodMk_space U2.contMDiff_embedZ

/-- Derivative of the canonical embedding at a in U2. -/
def dEmbed (a : U2) : TangentSpace (𝓡 4) a →L[ℝ] E4 × ℂ :=
  mfderiv (𝓡 4) 𝓘(ℝ, E4 × ℂ) U2.embed a

lemma dEmbed_injective (a : U2) : Function.Injective (dEmbed a) := by
  intro v₁ v₂ h
  have h0 : dEmbed a (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
  suffices hv : v₁ - v₂ = 0 from sub_eq_zero.mp hv
  set v := v₁ - v₂
  have hE : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) U2.embed a (dEmbed a) :=
    (U2.contMDiff_embed.mdifferentiable (by simp) a).hasMFDerivAt
  have hFst : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4) (fun x : U2 => x.q.1) a
      ((ContinuousLinearMap.fst ℝ E4 ℂ).comp (dEmbed a)) :=
    ((ContinuousLinearMap.fst ℝ E4 ℂ).hasFDerivAt.hasMFDerivAt).comp a hE
  have hSnd : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x : U2 => (x.z : ℂ)) a
      ((ContinuousLinearMap.snd ℝ E4 ℂ).comp (dEmbed a)) :=
    ((ContinuousLinearMap.snd ℝ E4 ℂ).hasFDerivAt.hasMFDerivAt).comp a hE
  have hfst : mfderiv (𝓡 4) 𝓘(ℝ, E4) (fun x : U2 => x.q.1) a v = 0 := by
    have h1 := congrArg (fun L => L v) hFst.mfderiv
    rw [h1]; change (dEmbed a v).1 = 0; rw [h0]; rfl
  have hsnd : mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun x : U2 => (x.z : ℂ)) a v = 0 := by
    have h1 := congrArg (fun L => L v) hSnd.mfderiv
    rw [h1]; change (dEmbed a v).2 = 0; rw [h0]; rfl
  have hq0 : mfderiv (𝓡 4) (𝓡 3) (fun x : U2 => x.q) a v = 0 := by
    have hqD : HasMFDerivAt (𝓡 4) (𝓡 3) (fun x : U2 => x.q) a
        (mfderiv (𝓡 4) (𝓡 3) (fun x : U2 => x.q) a) :=
      (U2.contMDiff_q.mdifferentiable (by simp) a).hasMFDerivAt
    have hvalD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) a.q
        (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) a.q) :=
      (((contMDiff_coe_sphere (n := 3) (E := E4)).of_le (le_top : (∞ : ℕ∞ω) ≤ ω)).mdifferentiable
        (by simp) a.q).hasMFDerivAt
    have hcomp := congrArg (fun L => L v) (hvalD.comp a hqD).mfderiv
    change mfderiv (𝓡 4) 𝓘(ℝ, E4) (fun x : U2 => x.q.1) a v = _ at hcomp
    rw [hfst] at hcomp
    apply injective_mvfderiv_subtypeVal_sphere (n := 3) (E := E4) a.q
    rw [map_zero]
    exact hcomp.symm
  have hz0 : mfderiv (𝓡 4) (𝓡 1) (fun x : U2 => x.z) a v = 0 := by
    have hzD : HasMFDerivAt (𝓡 4) (𝓡 1) (fun x : U2 => x.z) a
        (mfderiv (𝓡 4) (𝓡 1) (fun x : U2 => x.z) a) :=
      (U2.contMDiff_z.mdifferentiable (by simp) a).hasMFDerivAt
    have hvalD : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) a.z
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) a.z) :=
      (((contMDiff_coe_sphere (n := 1) (E := ℂ)).of_le (le_top : (∞ : ℕ∞ω) ≤ ω)).mdifferentiable
        (by simp) a.z).hasMFDerivAt
    have hcomp := congrArg (fun L => L v) (hvalD.comp a hzD).mfderiv
    change mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun x : U2 => (x.z : ℂ)) a v = _ at hcomp
    rw [hsnd] at hcomp
    let zS : Metric.sphere (0 : ℂ) 1 := a.z
    let wz : TangentSpace (𝓡 1) zS := mfderiv (𝓡 4) (𝓡 1) (fun x : U2 => x.z) a v
    have hzero : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) zS wz =
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) zS 0 := by
      rw [map_zero]
      exact hcomp.symm
    exact injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) zS hzero
  have hprod0 : mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) U2.toProdHomeo a v = 0 := by
    have h1 : mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) (fun x : U2 => (x.q, x.z)) a =
        (mfderiv (𝓡 4) (𝓡 3) (fun x : U2 => x.q) a).prod
          (mfderiv (𝓡 4) (𝓡 1) (fun x : U2 => x.z) a) :=
      mfderiv_prodMk (U2.contMDiff_q.mdifferentiable (by simp) a)
        (U2.contMDiff_z.mdifferentiable (by simp) a)
    change mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) (fun x : U2 => (x.q, x.z)) a v = 0
    rw [h1]
    exact Prod.ext hq0 hz0
  have htoD : HasMFDerivAt (𝓡 4) ((𝓡 3).prod (𝓡 1)) U2.toProdHomeo a
      (mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) U2.toProdHomeo a) :=
    (U2.contMDiff_toProd.mdifferentiable (by simp) a).hasMFDerivAt
  have hofD : HasMFDerivAt ((𝓡 3).prod (𝓡 1)) (𝓡 4) U2.toProdHomeo.symm (U2.toProdHomeo a)
      (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) U2.toProdHomeo.symm (U2.toProdHomeo a)) :=
    (U2.contMDiff_ofProd.mdifferentiable (by simp) (U2.toProdHomeo a)).hasMFDerivAt
  have hidD : HasMFDerivAt (𝓡 4) (𝓡 4) (id : U2 → U2) a
      ((mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) U2.toProdHomeo.symm (U2.toProdHomeo a)).comp
        (mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) U2.toProdHomeo a)) :=
    hofD.comp a htoD
  have hEq := (hasMFDerivAt_id (I := 𝓡 4) a).mfderiv.symm.trans hidD.mfderiv
  have hvEq := congrArg (fun L => L v) hEq
  change v = mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡 4) U2.toProdHomeo.symm (U2.toProdHomeo a)
    (mfderiv (𝓡 4) ((𝓡 3).prod (𝓡 1)) U2.toProdHomeo a v) at hvEq
  rw [hprod0, map_zero] at hvEq
  exact hvEq

lemma dEmbed_orthog (a : U2) (v : TangentSpace (𝓡 4) a) :
    (qMul (qConj a.q.1) (dEmbed a v).1) 0 = 0 ∧
      (star (a.z : ℂ) * (dEmbed a v).2).re = 0 := by
  have hq : (qMul (qConj a.q.1) (dEmbed a v).1) 0 = inner ℝ a.q.1 (dEmbed a v).1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [qMul, qConj, dotProduct, Fin.sum_univ_four]
    ring
  have hz : (star (a.z : ℂ) * (dEmbed a v).2).re = inner ℝ (a.z : ℂ) (dEmbed a v).2 := by
    rw [Complex.inner]
    simp [Complex.mul_re, mul_comm]
  have hE : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) U2.embed a (dEmbed a) :=
    (U2.contMDiff_embed.mdifferentiable (by simp) a).hasMFDerivAt
  constructor
  · rw [hq]
    let sqF : E4 × ℂ → ℝ := fun p => inner ℝ p.1 p.1
    have hsqF : HasFDerivAt sqF
        ((2 : ℝ) • ((innerSL ℝ a.q.1).comp (ContinuousLinearMap.fst ℝ E4 ℂ))) (U2.embed a) := by
      have hf := (ContinuousLinearMap.fst ℝ E4 ℂ).hasFDerivAt (x := U2.embed a)
      refine (hf.inner ℝ hf).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨p1, p2⟩
      simp [U2.embed, innerSL_apply_apply, real_inner_comm]
      ring
    have hconst : sqF ∘ U2.embed = fun _ : U2 => (1 : ℝ) := by
      funext x
      change inner ℝ x.q.1 x.q.1 = 1
      rw [real_inner_self_eq_norm_sq, qNormSq_eq]
      exact (mem_S3_iff x.q.1).mp x.q.2
    have hcomp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (sqF ∘ U2.embed) a
        (((2 : ℝ) • ((innerSL ℝ a.q.1).comp (ContinuousLinearMap.fst ℝ E4 ℂ))).comp (dEmbed a)) :=
      hsqF.hasMFDerivAt.comp a hE
    have hzero : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (sqF ∘ U2.embed) a 0 := by
      rw [hconst]; exact hasMFDerivAt_const (1 : ℝ) a
    have h0 := congrArg (fun L => L v) (hcomp.mfderiv.symm.trans hzero.mfderiv)
    change (2 : ℝ) * inner ℝ a.q.1 (dEmbed a v).1 = 0 at h0
    linarith
  · rw [hz]
    let sqZ : E4 × ℂ → ℝ := fun p => inner ℝ p.2 p.2
    have hsqZ : HasFDerivAt sqZ
        ((2 : ℝ) • ((innerSL ℝ (a.z : ℂ)).comp (ContinuousLinearMap.snd ℝ E4 ℂ))) (U2.embed a) := by
      have hf := (ContinuousLinearMap.snd ℝ E4 ℂ).hasFDerivAt (x := U2.embed a)
      refine (hf.inner ℝ hf).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨p1, p2⟩
      simp [U2.embed, innerSL_apply_apply, real_inner_comm]
      ring
    have hconst : sqZ ∘ U2.embed = fun _ : U2 => (1 : ℝ) := by
      funext x
      change inner ℝ (x.z : ℂ) (x.z : ℂ) = 1
      rw [real_inner_self_eq_norm_sq, Circle.norm_coe, one_pow]
    have hcomp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (sqZ ∘ U2.embed) a
        (((2 : ℝ) • ((innerSL ℝ (a.z : ℂ)).comp (ContinuousLinearMap.snd ℝ E4 ℂ))).comp (dEmbed a)) :=
      hsqZ.hasMFDerivAt.comp a hE
    have hzero : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (sqZ ∘ U2.embed) a 0 := by
      rw [hconst]; exact hasMFDerivAt_const (1 : ℝ) a
    have h0 := congrArg (fun L => L v) (hcomp.mfderiv.symm.trans hzero.mfderiv)
    change (2 : ℝ) * inner ℝ (a.z : ℂ) (dEmbed a v).2 = 0 at h0
    linarith

/-- Bilinear Maurer-Cartan map (p, v) -> (Im(p_q^* v_q), Im(p_z^* v_z)) in E4. -/
def mcBilinLin (p : E4 × ℂ) : (E4 × ℂ) →ₗ[ℝ] E4 where
  toFun v :=
    WithLp.toLp 2 ![
      (qMul (qConj p.1) v.1) 1,
      (qMul (qConj p.1) v.1) 2,
      (qMul (qConj p.1) v.1) 3,
      (star p.2 * v.2).im]
  map_add' v w := by ext i; fin_cases i <;> simp [qMul, qConj, mul_add] <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp [qMul, qConj] <;> ring

def mcBilin : (E4 × ℂ) →L[ℝ] (E4 × ℂ) →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (mcBilinLin p).toContinuousLinearMap
      map_add' := fun p₁ p₂ => by
        apply ContinuousLinearMap.ext; intro v
        ext i; fin_cases i <;> simp [mcBilinLin, qMul, qConj, add_mul] <;> ring
      map_smul' := fun r p => by
        apply ContinuousLinearMap.ext; intro v
        ext i; fin_cases i <;> simp [mcBilinLin, qMul, qConj] <;> ring }

lemma mcBilin_apply (p v : E4 × ℂ) :
    mcBilin p v = WithLp.toLp 2 ![
      (qMul (qConj p.1) v.1) 1,
      (qMul (qConj p.1) v.1) 2,
      (qMul (qConj p.1) v.1) 3,
      (star p.2 * v.2).im] := rfl

/-- The left-invariant Maurer-Cartan coframe on U2. -/
def mc (a : U2) : TangentSpace (𝓡 4) a →L[ℝ] E4 :=
  (mcBilin (U2.embed a)).comp (dEmbed a)

lemma mc_injective (a : U2) : Function.Injective (mc a) := by
  intro v₁ v₂ h
  have h0 : mc a (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
  suffices hv : v₁ - v₂ = 0 from sub_eq_zero.mp hv
  set v := v₁ - v₂
  have horth := dEmbed_orthog a v
  have hq0 : qMul (qConj a.q.1) (dEmbed a v).1 = 0 := by
    have h00 := congrArg (fun w : E4 => w 0) h0
    have h01 := congrArg (fun w : E4 => w 1) h0
    have h02 := congrArg (fun w : E4 => w 2) h0
    simp only [mc, ContinuousLinearMap.comp_apply, mcBilin_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, PiLp.zero_apply] at h00 h01 h02
    ext i; fin_cases i
    · exact horth.1
    · exact h00
    · exact h01
    · exact h02
  have hdq : (dEmbed a v).1 = 0 := by
    have hmul := congrArg (qMul a.q.1) hq0
    rw [← qMul_assoc, qMul_self_conj _ a.q.2, qOne_mul] at hmul
    have hz : qMul a.q.1 0 = 0 := by ext i; fin_cases i <;> simp [qMul]
    exact hmul.trans hz
  have hz0 : star (a.z : ℂ) * (dEmbed a v).2 = 0 := by
    have h03 := congrArg (fun w : E4 => w 3) h0
    simp only [mc, ContinuousLinearMap.comp_apply, mcBilin_apply, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, PiLp.zero_apply] at h03
    apply Complex.ext
    · exact horth.2
    · exact h03
  have hdz : (dEmbed a v).2 = 0 := by
    have hne : star (a.z : ℂ) ≠ 0 := by
      intro hs
      have h1 := Circle.norm_coe a.z
      rw [← norm_star, hs, norm_zero] at h1
      norm_num at h1
    exact (mul_eq_zero.mp hz0).resolve_left hne
  apply dEmbed_injective a
  rw [map_zero]
  exact Prod.ext hdq hdz

/-- Left translation of G1 as a continuous linear map on the ambient space E4 x C. -/
def g1LeftLin (a : G1) : (E4 × ℂ) →L[ℝ] (E4 × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (qMul a.q.1 p.1, (a.z : ℂ) * p.2)
      map_add' := fun p₁ p₂ => by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [qMul] <;> ring
        · exact mul_add _ _ _
      map_smul' := fun r p => by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [qMul] <;> ring
        · simp [Complex.real_smul]; ring }

lemma mc_g1Left (a : G1) (x : U2) (v : TangentSpace (𝓡 4) x) :
    mc (g1Left a x) (mfderiv (𝓡 4) (𝓡 4) (g1Left a) x v) = mc x v := by
  have heq : U2.embed ∘ (g1Left a : U2 → U2) = (g1LeftLin a) ∘ U2.embed := by
    funext y; rfl
  have h1 : dEmbed (g1Left a x) (mfderiv (𝓡 4) (𝓡 4) (g1Left a) x v) =
      g1LeftLin a (dEmbed x v) := by
    have hL := mfderiv_comp (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓘(ℝ, E4 × ℂ)) x
      (f := (g1Left a : U2 → U2)) (g := U2.embed)
      (U2.contMDiff_embed.mdifferentiable (by simp) (g1Left a x))
      ((g1Left a).contMDiff.mdifferentiable (by simp) x)
    have hR := mfderiv_comp (I := 𝓡 4) (I' := 𝓘(ℝ, E4 × ℂ)) (I'' := 𝓘(ℝ, E4 × ℂ)) x
      (f := U2.embed) (g := g1LeftLin a)
      (g1LeftLin a).differentiableAt.mdifferentiableAt
      (U2.contMDiff_embed.mdifferentiable (by simp) x)
    have hEq := congrArg (fun f => mfderiv (𝓡 4) 𝓘(ℝ, E4 × ℂ) f x v) heq
    rw [hL, hR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mfderiv_eq_fderiv, (g1LeftLin a).fderiv] at hEq
    exact hEq
  simp only [mc, ContinuousLinearMap.comp_apply]
  rw [h1]
  have haz := circle_sq_sum a.z
  have hq : qMul (qConj (qMul a.q.1 x.q.1)) (qMul a.q.1 (dEmbed x v).1) =
      qMul (qConj x.q.1) (dEmbed x v).1 := by
    have hconj : qConj (qMul a.q.1 x.q.1) = qMul (qConj x.q.1) (qConj a.q.1) := by
      ext i; fin_cases i <;> simp [qMul, qConj] <;> ring
    rw [hconj, qMul_assoc, ← qMul_assoc (qConj a.q.1), qConj_mul_self _ a.q.2, qOne_mul]
  have hz : star ((a.z : ℂ) * (x.z : ℂ)) * ((a.z : ℂ) * (dEmbed x v).2) =
      star (x.z : ℂ) * (dEmbed x v).2 := by
    have hmul : star (a.z : ℂ) * (a.z : ℂ) = 1 := by
      apply Complex.ext
      · simp [Complex.mul_re]; linarith
      · simp [Complex.mul_im]; ring
    calc
      star ((a.z : ℂ) * (x.z : ℂ)) * ((a.z : ℂ) * (dEmbed x v).2)
        = star (x.z : ℂ) * (star (a.z : ℂ) * (a.z : ℂ)) * (dEmbed x v).2 := by
          rw [star_mul]; ring
      _ = star (x.z : ℂ) * (dEmbed x v).2 := by rw [hmul, mul_one]
  ext i; fin_cases i <;>
    simp only [mcBilin_apply, U2.embed, g1Left, g1LeftLin, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Circle.coe_mul]
  · exact congrArg (fun w : E4 => w 1) hq
  · exact congrArg (fun w : E4 => w 2) hq
  · exact congrArg (fun w : E4 => w 3) hq
  · exact congrArg Complex.im hz

/-- Weighted diagonal inner product diag(1, 2, 4, 1) on E4. -/
def wInnerLin (u : E4) : E4 →ₗ[ℝ] ℝ where
  toFun v := u 0 * v 0 + 2 * u 1 * v 1 + 4 * u 2 * v 2 + u 3 * v 3
  map_add' v w := by simp; ring
  map_smul' r v := by simp; ring

def wInner : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (wInnerLin u).toContinuousLinearMap
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro v; simp [wInnerLin]; ring
      map_smul' := fun r u => by
        apply ContinuousLinearMap.ext; intro v; simp [wInnerLin]; ring }

lemma wInner_apply (u v : E4) :
    wInner u v = u 0 * v 0 + 2 * u 1 * v 1 + 4 * u 2 * v 2 + u 3 * v 3 := rfl

/-- Canonical identification TangentSpace (R 4) x ≃L[R] E4 (avoids transparency issues). -/
def tangentEquiv (x : U2) : TangentSpace (𝓡 4) x ≃L[ℝ] E4 :=
  { toFun := id
    invFun := id
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

/-- Pullback of wInner along a continuous linear map L : E4 ->L[R] E4. -/
def pullWInnerE4 (L : E4 →L[ℝ] E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E4 E4 ℝ).flip L).comp (wInner.comp L)

lemma pullWInnerE4_apply (L : E4 →L[ℝ] E4) (v w : E4) :
    pullWInnerE4 L v w = wInner (L v) (L w) := rfl

lemma contDiff_pullWInnerE4 : ContDiff ℝ ∞ pullWInnerE4 := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  change ContDiff ℝ ∞ (fun L : E4 →L[ℝ] E4 => wInner (L v) (L w))
  have hv : ContDiff ℝ ∞ (fun L : E4 →L[ℝ] E4 => L v) :=
    (ContinuousLinearMap.apply ℝ E4 v).contDiff
  have hw : ContDiff ℝ ∞ (fun L : E4 →L[ℝ] E4 => L w) :=
    (ContinuousLinearMap.apply ℝ E4 w).contDiff
  exact wInner.isBoundedBilinearMap.contDiff.comp (hv.prodMk hw)

/-- Pullback of wInner to TangentSpace (R 4) x via mc x. -/
def g1Inner (x : U2) : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ :=
  ((tangentEquiv x).symm.arrowCongr
    ((tangentEquiv x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
    (pullWInnerE4 ((mc x).comp (tangentEquiv x).symm.toContinuousLinearMap))

lemma g1Inner_apply (x : U2) (v w : TangentSpace (𝓡 4) x) :
    g1Inner x v w = wInner (mc x v) (mc x w) := rfl

/-- In a chart around x0, dEmbed x composed with the tangent trivialization symmL equals
the Euclidean fderiv of embed ∘ chart.symm. -/
lemma dEmbed_comp_symmL {x₀ x : U2} (hx : x ∈ (chartAt E4 x₀).source) :
    (dEmbed x).comp ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x) =
      fderiv ℝ (U2.embed ∘ (chartAt E4 x₀).symm) (chartAt E4 x₀ x) := by
  let c₀ := chartAt E4 x₀
  let cx := chartAt E4 x
  have htriv : ∀ v : E4, (trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x v =
      (tangentEquiv x).symm (fderivWithin ℝ (cx ∘ c₀.symm) (Set.range (𝓡 4)) (c₀ x) v) := by
    intro v
    rw [TangentBundle.symmL_trivializationAt_eq_core hx]
    rfl
  have hf1 : DifferentiableAt ℝ (U2.embed ∘ cx.symm) (cx x) := by
    have hcd := U2.contMDiff_embed.contMDiffAt (x := x)
    rw [contMDiffAt_iff] at hcd
    have hda := hcd.2.differentiableWithinAt (by simp)
    rw [show Set.range (𝓡 4) = Set.univ by simp, differentiableWithinAt_univ] at hda
    simpa [extChartAt, chartAt_self_eq, cx] using hda
  have hf2 : DifferentiableAt ℝ (cx ∘ c₀.symm) (c₀ x) := by
    have hmem := (contDiffGroupoid ∞ (𝓡 4)).compatible (chart_mem_atlas E4 x₀) (chart_mem_atlas E4 x)
    have hsrc : c₀ x ∈ (c₀.symm ≫ₕ cx).source := by
      simp [c₀, cx, hx, mem_chart_source]
    have hda := (hmem.1 (c₀ x)
      (by simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hsrc)).differentiableWithinAt (by simp)
    have hopen : IsOpen ((c₀.symm ≫ₕ cx).source) := (c₀.symm ≫ₕ cx).open_source
    have hda' := hda.differentiableAt
      (by simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hopen.mem_nhds hsrc)
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      OpenPartialHomeomorph.trans_apply] using hda'
  have hdE : ∀ w : E4, dEmbed x ((tangentEquiv x).symm w) = fderiv ℝ (U2.embed ∘ cx.symm) (cx x) w := by
    intro w
    have hmd : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) U2.embed x (dEmbed x) :=
      (U2.contMDiff_embed.mdifferentiable (by simp) x).hasMFDerivAt
    have hwd' : HasFDerivAt (U2.embed ∘ cx.symm)
        ((dEmbed x).comp (tangentEquiv x).symm.toContinuousLinearMap) (cx x) := by
      have h0 := hmd.2
      have hrange : Set.range (𝓡 4) = Set.univ := by simp
      rw [hrange] at h0
      refine ⟨?_⟩
      rw [← nhdsWithin_univ]
      exact h0.1
    exact (congrArg (fun L : E4 →L[ℝ] E4 × ℂ => L w) hwd'.fderiv).symm
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, htriv v, hdE]
  have hrange : Set.range (𝓡 4) = Set.univ := by simp
  rw [hrange, fderivWithin_univ]
  have hcomp_eq : (U2.embed ∘ cx.symm) ∘ (cx ∘ c₀.symm) =ᶠ[𝓝 (c₀ x)] U2.embed ∘ c₀.symm := by
    have hopen : IsOpen ((c₀.symm ≫ₕ cx).source) := (c₀.symm ≫ₕ cx).open_source
    have hsrc : c₀ x ∈ (c₀.symm ≫ₕ cx).source := by simp [c₀, cx, hx, mem_chart_source]
    filter_upwards [hopen.mem_nhds hsrc] with y hy
    have hy2 : c₀.symm y ∈ cx.source := hy.2
    simp only [Function.comp_apply, cx.left_inv hy2]
  have hcx0 : cx (c₀.symm (c₀ x)) = cx x := by simp [c₀, hx]
  have hfcomp := fderiv_comp (c₀ x) (hcx0.symm ▸ hf1) hf2
  have hfv := congrArg (fun L : E4 →L[ℝ] E4 × ℂ => L v) (hfcomp.symm.trans hcomp_eq.fderiv_eq)
  simpa [hcx0, c₀] using hfv

/-- The smooth homogeneous Riemannian metric g1 on U2 (left-invariant under G1 = S^3 x S^1). -/
def g1 : OMA.S_mo_420270.SmoothMetric 4 U2 where
  inner x := g1Inner x
  symm x v w := by
    simp only [g1Inner_apply, wInner_apply]
    ring
  pos x v hv := by
    simp only [g1Inner_apply, wInner_apply]
    have hne : mc x v ≠ 0 := fun h0 => hv (mc_injective x (h0.trans (map_zero _).symm))
    have hpos : 0 < ‖mc x v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [qNormSq_eq] at hpos
    nlinarith [sq_nonneg (mc x v 0), sq_nonneg (mc x v 1), sq_nonneg (mc x v 2), sq_nonneg (mc x v 3)]
  isVonNBounded x := by
    let mcE : E4 →L[ℝ] E4 := (mc x).comp (tangentEquiv x).symm.toContinuousLinearMap
    have hmcE_inj : Function.Injective mcE := fun u₁ u₂ h =>
      (tangentEquiv x).symm.injective (mc_injective x h)
    let e : E4 ≃L[ℝ] E4 :=
      (LinearEquiv.ofInjectiveEndo mcE.toLinearMap hmcE_inj).toContinuousLinearEquiv
    have he : ∀ u : E4, e u = mcE u := fun _ => rfl
    have hsub : {v : TangentSpace (𝓡 4) x | g1Inner x v v < 1} ⊆
        (tangentEquiv x).symm '' Metric.ball (0 : E4) (‖e.symm.toContinuousLinearMap‖ + 1) := by
      intro v hv
      simp only [Set.mem_setOf_eq, g1Inner_apply, wInner_apply] at hv
      have hmc_sq : ‖mc x v‖ ^ 2 < 1 := by
        rw [qNormSq_eq]
        nlinarith [sq_nonneg (mc x v 0), sq_nonneg (mc x v 1), sq_nonneg (mc x v 2),
          sq_nonneg (mc x v 3)]
      have hmc : ‖mc x v‖ < 1 := by nlinarith [norm_nonneg (mc x v)]
      refine ⟨tangentEquiv x v, ?_, (tangentEquiv x).symm_apply_apply v⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hve : tangentEquiv x v = e.symm (mc x v) := by
        apply e.injective
        rw [e.apply_symm_apply, he]
        simp [mcE]
      calc
        ‖tangentEquiv x v‖ = ‖e.symm.toContinuousLinearMap (mc x v)‖ := by rw [hve]; rfl
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖mc x v‖ := e.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖e.symm.toContinuousLinearMap‖ * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt hmc) (norm_nonneg _)
        _ < ‖e.symm.toContinuousLinearMap‖ + 1 := by linarith
    exact ((NormedSpace.isVonNBounded_ball ℝ E4 (‖e.symm.toContinuousLinearMap‖ + 1)).image
      (tangentEquiv x).symm.toContinuousLinearMap).subset hsub
  contMDiff := by
    intro x₀
    rw [contMDiffAt_section]
    let c₀ := chartAt E4 x₀
    have hcd_emb : ContDiffAt ℝ ∞ (U2.embed ∘ c₀.symm) (c₀ x₀) := by
      have h1 := U2.contMDiff_embed.contMDiffAt (x := x₀)
      rw [contMDiffAt_iff] at h1
      have h2 : ContDiffWithinAt ℝ ∞ (U2.embed ∘ c₀.symm) Set.univ (c₀ x₀) := by
        simpa [extChartAt, chartAt_self_eq, c₀] using h1.2
      rwa [contDiffWithinAt_univ] at h2
    have hcd_df : ContDiffAt ℝ ∞ (fderiv ℝ (U2.embed ∘ c₀.symm)) (c₀ x₀) :=
      hcd_emb.fderiv_right (by simp)
    have hcmd_c₀ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ c₀ x₀ := by
      have h := contMDiffAt_extChartAt (I := 𝓡 4) (n := ∞) (x := x₀)
      simpa [extChartAt, c₀] using h
    have hcmd_df : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] E4 × ℂ) ∞
        (fun x => fderiv ℝ (U2.embed ∘ c₀.symm) (c₀ x)) x₀ :=
      hcd_df.contMDiffAt.comp x₀ hcmd_c₀
    have hcmd_mcRaw : ContMDiffAt (𝓡 4) 𝓘(ℝ, (E4 × ℂ) →L[ℝ] E4) ∞
        (fun x => mcBilin (U2.embed x)) x₀ :=
      (mcBilin.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x₀ U2.contMDiff_embed.contMDiffAt
    have hcmd_L : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞
        (fun x => (mcBilin (U2.embed x)).comp (fderiv ℝ (U2.embed ∘ c₀.symm) (c₀ x))) x₀ :=
      hcmd_mcRaw.clm_comp hcmd_df
    have hcmd_B : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
        (fun x => pullWInnerE4
          ((mcBilin (U2.embed x)).comp (fderiv ℝ (U2.embed ∘ c₀.symm) (c₀ x)))) x₀ :=
      contDiff_pullWInnerE4.contMDiff.contMDiffAt.comp x₀ hcmd_L
    refine hcmd_B.congr_of_eventuallyEq ?_
    filter_upwards [c₀.open_source.mem_nhds (mem_chart_source E4 x₀)] with x hx
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    have htriv_apply :
        (trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
          (fun b => TangentSpace (𝓡 4) b →L[ℝ] TangentSpace (𝓡 4) b →L[ℝ] ℝ) x₀ ⟨x, g1Inner x⟩).2 v w =
        g1Inner x ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x v)
          ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x w) := by
      have hx_base : x ∈ (trivializationAt (E4 →L[ℝ] ℝ)
          (fun b => TangentSpace (𝓡 4) b →L[ℝ] ℝ) x₀).baseSet := by
        simp only [hom_trivializationAt_baseSet, Set.mem_inter_iff]
        exact ⟨hx, trivial⟩
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
        Trivialization.linearMapAt_apply, if_pos hx_base]
      simp
    rw [htriv_apply]
    simp only [pullWInnerE4_apply, g1Inner_apply, mc, ContinuousLinearMap.comp_apply]
    have hd := dEmbed_comp_symmL hx
    have hdv := congrArg (fun L : E4 →L[ℝ] E4 × ℂ => L v) hd
    have hdw := congrArg (fun L : E4 →L[ℝ] E4 × ℂ => L w) hd
    simp only [ContinuousLinearMap.comp_apply] at hdv hdw
    rw [hdv, hdw]

lemma g1_preserves_g1Left (a : G1) : OMA.S_mo_420270.PreservesMetric g1 g1 (g1Left a) := by
  intro x v w
  simp only [g1, g1Inner_apply, mc_g1Left]

lemma g1_homogeneous :
    ∀ x y : U2, ∃ f : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2,
      OMA.S_mo_420270.PreservesMetric g1 g1 f ∧ f x = y := by
  intro x y
  let a : G1 := ⟨y.q, y.z⟩ * (⟨x.q, x.z⟩ : G1)⁻¹
  refine ⟨g1Left a, g1_preserves_g1Left a, ?_⟩
  apply U2.ext
  · apply Subtype.ext
    change qMul (qMul y.q.1 (qConj x.q.1)) x.q.1 = y.q.1
    rw [qMul_assoc, qConj_mul_self _ x.q.2, qMul_one]
  · change (y.z * x.z⁻¹) * x.z = y.z
    exact inv_mul_cancel_right y.z x.z

/-! ### Part 3: Coordinate-level Christoffel, Riemann, and Ricci pullback invariance -/

/-- Standard basis vector of E4. -/
noncomputable def eBasis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

lemma eBasis_apply (i j : Fin 4) : eBasis i j = if j = i then 1 else 0 := by
  simp [eBasis, EuclideanSpace.single_apply]

lemma e4_eq_sum_eBasis (v : E4) : v = ∑ a : Fin 4, v a • eBasis a := by
  apply PiLp.ext
  intro j
  simp [eBasis_apply]

/-- Coordinate partial derivative on E4. -/
noncomputable def pderiv (i : Fin 4) (f : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ f x (eBasis i)

lemma pderiv_congr_nhds {i : Fin 4} {f g : E4 → ℝ} {x : E4} (h : f =ᶠ[𝓝 x] g) :
    pderiv i f x = pderiv i g x := by
  simp only [pderiv, h.fderiv_eq]

lemma pderiv_const (i : Fin 4) (c : ℝ) (x : E4) :
    pderiv i (fun _ => c) x = 0 := by
  simp [pderiv]

lemma pderiv_add {i : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simp only [pderiv, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]

lemma pderiv_sub {i : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simp only [pderiv, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

lemma pderiv_const_mul {i : Fin 4} (c : ℝ) {f : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  simp only [pderiv, h, ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma pderiv_mul {i : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma pderiv_sum {ι : Type*} (s : Finset ι) {i : Fin 4} {f : ι → E4 → ℝ} {x : E4}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  have h := (HasFDerivAt.fun_sum (u := s) (fun a ha => (hf a ha).hasFDerivAt)).fderiv
  simp only [pderiv, h, ContinuousLinearMap.sum_apply]

lemma pderiv_comp {i : Fin 4} {F : E4 → E4} {f : E4 → ℝ} {x : E4}
    (hF : DifferentiableAt ℝ F x) (hf : DifferentiableAt ℝ f (F x)) :
    pderiv i (fun y => f (F y)) x = ∑ a : Fin 4, pderiv i (fun y => F y a) x * pderiv a f (F x) := by
  have hcomp : fderiv ℝ (fun y => f (F y)) x = (fderiv ℝ f (F x)).comp (fderiv ℝ F x) :=
    fderiv_comp x hf hF
  have hcoord : ∀ a : Fin 4, (fderiv ℝ F x (eBasis i)) a = pderiv i (fun y => F y a) x := by
    intro a
    have hc := (((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt (x := F x)).comp x hF.hasFDerivAt).fderiv
    have hc' := congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis i)) hc
    exact hc'.symm
  calc
    pderiv i (fun y => f (F y)) x
        = fderiv ℝ f (F x) (fderiv ℝ F x (eBasis i)) := by
          simp only [pderiv, hcomp, ContinuousLinearMap.comp_apply]
    _ = fderiv ℝ f (F x) (∑ a : Fin 4, (fderiv ℝ F x (eBasis i)) a • eBasis a) := by
          rw [← e4_eq_sum_eBasis]
    _ = ∑ a : Fin 4, (fderiv ℝ F x (eBasis i)) a * fderiv ℝ f (F x) (eBasis a) := by
          simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ a : Fin 4, pderiv i (fun y => F y a) x * pderiv a f (F x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hcoord a]; rfl

lemma contDiffAt_pderiv {m n : WithTop ℕ∞} {i : Fin 4} {f : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ m f x) (hm : n + 1 ≤ m) :
    ContDiffAt ℝ n (pderiv i f) x := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right hm
  exact (ContinuousLinearMap.apply ℝ ℝ (eBasis i)).contDiff.contDiffAt.comp x h1

lemma pderiv_comm {i j : Fin 4} {f : E4 → ℝ} {x : E4} (hf : ContDiffAt ℝ 2 f x) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hstep : ∀ a b : Fin 4, pderiv a (pderiv b f) x = fderiv ℝ (fderiv ℝ f) x (eBasis a) (eBasis b) := by
    intro a b
    have hcomp := (((ContinuousLinearMap.apply ℝ ℝ (eBasis b)).hasFDerivAt
      (x := fderiv ℝ f x)).comp x hdf.hasFDerivAt).fderiv
    exact congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis a)) hcomp
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (eBasis i) (eBasis j)

/-- Coordinate-level smooth nondegenerate symmetric metric tensor and its inverse around x. -/
structure SmoothMetricAt (g gi : Fin 4 → Fin 4 → E4 → ℝ) (x : E4) : Prop where
  smooth_g : ∀ i j, ContDiffAt ℝ 3 (g i j) x
  smooth_gi : ∀ i j, ContDiffAt ℝ 3 (gi i j) x
  symm_g : ∀ᶠ y in 𝓝 x, ∀ i j, g i j y = g j i y
  symm_gi : ∀ᶠ y in 𝓝 x, ∀ i j, gi i j y = gi j i y
  inv_l : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k : Fin 4, gi i k y * g k j y = if i = j then 1 else 0
  inv_r : ∀ᶠ y in 𝓝 x, ∀ i j, ∑ k : Fin 4, g i k y * gi k j y = if i = j then 1 else 0

lemma SmoothMetricAt.eventually {g gi : Fin 4 → Fin 4 → E4 → ℝ} {x : E4}
    (h : SmoothMetricAt g gi x) : ∀ᶠ y in 𝓝 x, SmoothMetricAt g gi y := by
  have hsg : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 3 (g i j) y := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    exact (h.smooth_g i j).eventually (by simp)
  have hsgi : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ 3 (gi i j) y := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    exact (h.smooth_gi i j).eventually (by simp)
  filter_upwards [hsg, hsgi, eventually_eventually_nhds.mpr h.symm_g,
    eventually_eventually_nhds.mpr h.symm_gi,
    eventually_eventually_nhds.mpr h.inv_l,
    eventually_eventually_nhds.mpr h.inv_r] with y h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Christoffel symbols Gamma^k_{ij} in coordinates. -/
noncomputable def christoffel (g gi : Fin 4 → Fin 4 → E4 → ℝ) (k i j : Fin 4) (x : E4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin 4, gi k l x *
    (pderiv i (g j l) x + pderiv j (g i l) x - pderiv l (g i j) x)

/-- Riemann curvature tensor R^l_{kij} in coordinates. -/
noncomputable def riemCurv (g gi : Fin 4 → Fin 4 → E4 → ℝ) (l k i j : Fin 4) (x : E4) : ℝ :=
  pderiv i (christoffel g gi l j k) x - pderiv j (christoffel g gi l i k) x +
  ∑ m : Fin 4, (christoffel g gi l i m x * christoffel g gi m j k x -
                christoffel g gi l j m x * christoffel g gi m i k x)

/-- Ricci curvature tensor Ric_{jk} = sum_i R^i_{kij} in coordinates. -/
noncomputable def ricci (g gi : Fin 4 → Fin 4 → E4 → ℝ) (j k : Fin 4) (x : E4) : ℝ :=
  ∑ i : Fin 4, riemCurv g gi i k i j x

lemma contDiffAt_christoffel {g gi : Fin 4 → Fin 4 → E4 → ℝ} {x : E4}
    (hg : SmoothMetricAt g gi x) (k i j : Fin 4) :
    ContDiffAt ℝ 2 (christoffel g gi k i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact ((hg.smooth_gi k l).of_le (by norm_num)).mul
    (((contDiffAt_pderiv (hg.smooth_g j l) (by norm_num)).add
      (contDiffAt_pderiv (hg.smooth_g i l) (by norm_num))).sub
      (contDiffAt_pderiv (hg.smooth_g i j) (by norm_num)))

lemma pderiv_gi_eq {g gi : Fin 4 → Fin 4 → E4 → ℝ} {x : E4}
    (hg : SmoothMetricAt g gi x) (m i j : Fin 4) :
    pderiv m (gi i j) x = - ∑ a : Fin 4, ∑ b : Fin 4, gi i a x * pderiv m (g a b) x * gi b j x := by
  have hdg : ∀ a b, DifferentiableAt ℝ (g a b) x :=
    fun a b => (hg.smooth_g a b).differentiableAt (by simp)
  have hdgi : ∀ a b, DifferentiableAt ℝ (gi a b) x :=
    fun a b => (hg.smooth_gi a b).differentiableAt (by simp)
  have hinv_b : ∀ b, pderiv m (fun y => ∑ a : Fin 4, gi i a y * g a b y) x = 0 := by
    intro b
    have heq : (fun y => ∑ a : Fin 4, gi i a y * g a b y) =ᶠ[𝓝 x]
        fun _ => (if i = b then (1 : ℝ) else 0) := by
      filter_upwards [hg.inv_l] with y hy
      exact hy i b
    rw [pderiv_congr_nhds heq, pderiv_const]
  have hrel : ∀ b, ∑ a : Fin 4, pderiv m (gi i a) x * g a b x =
      - ∑ a : Fin 4, gi i a x * pderiv m (g a b) x := by
    intro b
    have h0 := hinv_b b
    rw [pderiv_sum Finset.univ (fun a _ => (hdgi i a).fun_mul (hdg a b))] at h0
    have h1 : ∑ a : Fin 4, (pderiv m (gi i a) x * g a b x + gi i a x * pderiv m (g a b) x) = 0 := by
      simpa only [pderiv_mul (hdgi i _) (hdg _ b)] using h0
    rw [Finset.sum_add_distrib] at h1
    linarith
  have hinvR : ∀ a, ∑ b : Fin 4, g a b x * gi b j x = if a = j then 1 else 0 :=
    fun a => hg.inv_r.self_of_nhds a j
  calc
    pderiv m (gi i j) x
        = ∑ a : Fin 4, pderiv m (gi i a) x * (if a = j then (1 : ℝ) else 0) := by
          simp
    _ = ∑ a : Fin 4, pderiv m (gi i a) x * (∑ b : Fin 4, g a b x * gi b j x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hinvR a]
    _ = ∑ b : Fin 4, (∑ a : Fin 4, pderiv m (gi i a) x * g a b x) * gi b j x := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ b : Fin 4, (- ∑ a : Fin 4, gi i a x * pderiv m (g a b) x) * gi b j x := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hrel b]
    _ = - ∑ a : Fin 4, ∑ b : Fin 4, gi i a x * pderiv m (g a b) x * gi b j x := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]

lemma pderiv_christoffel_eq {g gi : Fin 4 → Fin 4 → E4 → ℝ} {x : E4}
    (hg : SmoothMetricAt g gi x) (m k i j : Fin 4) :
    pderiv m (christoffel g gi k i j) x =
      (1 / 2 : ℝ) * ∑ l : Fin 4,
        (pderiv m (gi k l) x * (pderiv i (g j l) x + pderiv j (g i l) x - pderiv l (g i j) x) +
         gi k l x * (pderiv m (pderiv i (g j l)) x + pderiv m (pderiv j (g i l)) x -
                     pderiv m (pderiv l (g i j)) x)) := by
  have hdg : ∀ a b, ContDiffAt ℝ 3 (g a b) x := hg.smooth_g
  have hdgi : ∀ a b, DifferentiableAt ℝ (gi a b) x :=
    fun a b => (hg.smooth_gi a b).differentiableAt (by simp)
  have hdp : ∀ p a b, DifferentiableAt ℝ (pderiv p (g a b)) x :=
    fun p a b => (contDiffAt_pderiv (hdg a b) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt (by simp)
  have hterm : ∀ l : Fin 4, DifferentiableAt ℝ (fun y =>
      gi k l y * (pderiv i (g j l) y + pderiv j (g i l) y - pderiv l (g i j) y)) x :=
    fun l => (hdgi k l).fun_mul (((hdp i j l).fun_add (hdp j i l)).fun_sub (hdp l i j))
  unfold christoffel
  rw [pderiv_const_mul _ (DifferentiableAt.fun_sum fun l _ => hterm l)]
  rw [pderiv_sum Finset.univ (fun l _ => hterm l)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_mul (hdgi k l) (((hdp i j l).fun_add (hdp j i l)).fun_sub (hdp l i j))]
  rw [pderiv_sub ((hdp i j l).fun_add (hdp j i l)) (hdp l i j)]
  rw [pderiv_add (hdp i j l) (hdp j i l)]

lemma matrix_mul_eq_one_comm {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : B * A = 1) : A * B = 1 := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : A⁻¹ = B := Matrix.inv_eq_left_inv h
  rw [← hinv]
  exact Matrix.mul_nonsing_inv A hdet

/-- Coordinate-level pullback invariance of the Ricci tensor under a smooth local isometry. -/
lemma ricci_pullback {g gi h hi : Fin 4 → Fin 4 → E4 → ℝ} {F : E4 → E4} {x₀ : E4}
    (hg : SmoothMetricAt g gi x₀) (hh : SmoothMetricAt h hi (F x₀))
    (hF : ContDiffAt ℝ 4 F x₀)
    (hiso : ∀ᶠ y in 𝓝 x₀, ∀ i j : Fin 4,
      g i j y = ∑ a : Fin 4, ∑ b : Fin 4,
        pderiv i (fun z => F z a) y * pderiv j (fun z => F z b) y * h a b (F y)) :
    ∀ j k : Fin 4,
      ricci g gi j k x₀ =
        ∑ a : Fin 4, ∑ b : Fin 4,
          pderiv j (fun z => F z a) x₀ * pderiv k (fun z => F z b) x₀ * ricci h hi a b (F x₀) := by
  let J : Fin 4 → Fin 4 → E4 → ℝ := fun a i y => pderiv i (fun z => F z a) y
  let H : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ := fun a i j y => pderiv i (J a j) y
  let K : Fin 4 → Fin 4 → E4 → ℝ := fun k a y =>
    ∑ l : Fin 4, ∑ b : Fin 4, gi k l y * J b l y * h b a (F y)
  have hF_coord : ∀ a, ContDiffAt ℝ 4 (fun z => F z a) x₀ :=
    fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp x₀ hF
  have hJ_smooth : ∀ a i, ContDiffAt ℝ 3 (J a i) x₀ :=
    fun a i => contDiffAt_pderiv (hF_coord a) (by norm_num)
  have hF_ev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 4 F y := hF.eventually (by simp)
  have hhh_ev : ∀ᶠ y in 𝓝 x₀, SmoothMetricAt h hi (F y) :=
    hF.continuousAt.eventually hh.eventually
  have hhg_ev : ∀ᶠ y in 𝓝 x₀, SmoothMetricAt g gi y := hg.eventually
  have hKJ_ev : ∀ᶠ y in 𝓝 x₀, ∀ k i : Fin 4,
      ∑ a : Fin 4, K k a y * J a i y = if k = i then 1 else 0 := by
    filter_upwards [hiso, hg.inv_l, hg.symm_g, hF.continuousAt.eventually hh.symm_g] with
      y hy hinv hgsym hhsym k i
    have h1 : ∑ a : Fin 4, K k a y * J a i y =
        ∑ l : Fin 4, gi k l y *
          (∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b l y * h a b (F y)) := by
      simp only [K]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [hhsym b a]
      ring
    rw [h1]
    have h2 : ∀ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b l y * h a b (F y) = g l i y := by
      intro l
      rw [hgsym l i]
      exact (hy i l).symm
    simp_rw [h2]
    exact hinv k i
  have hJK_ev : ∀ᶠ y in 𝓝 x₀, ∀ a b : Fin 4,
      ∑ k : Fin 4, J a k y * K k b y = if a = b then 1 else 0 := by
    filter_upwards [hKJ_ev] with y hKJ
    let M_K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k a => K k a y
    let M_J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a i => J a i y
    have hmul : M_K * M_J = 1 := by
      ext k i
      simp [M_K, M_J, Matrix.mul_apply, Matrix.one_apply, hKJ k i]
    have hmul' : M_J * M_K = 1 := matrix_mul_eq_one_comm hmul
    intro a b
    have hab := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b) hmul'
    simpa [M_K, M_J, Matrix.mul_apply, Matrix.one_apply] using hab
  have hgi_pull_ev : ∀ᶠ y in 𝓝 x₀, ∀ a d : Fin 4,
      ∑ i : Fin 4, ∑ j : Fin 4, J a i y * J d j y * gi i j y = hi a d (F y) := by
    filter_upwards [hJK_ev, hF.continuousAt.eventually hh.inv_r,
      hg.symm_gi, hF.continuousAt.eventually hh.symm_g] with y hJK hhiR hgisym hhsym a d
    have hstep : ∀ c : Fin 4,
        ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) * h b c (F y) =
          if a = c then 1 else 0 := by
      intro c
      calc
        ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) * h b c (F y)
            = ∑ i : Fin 4, J a i y * K i c y := by
              simp only [K]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
              ring
        _ = if a = c then 1 else 0 := hJK a c
    calc
      ∑ i : Fin 4, ∑ j : Fin 4, J a i y * J d j y * gi i j y
          = ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) *
              (if b = d then (1 : ℝ) else 0) := by
            simp
      _ = ∑ b : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) *
              (∑ c : Fin 4, h b c (F y) * hi c d (F y)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hhiR b d]
      _ = ∑ c : Fin 4, (∑ b : Fin 4,
              (∑ i : Fin 4, ∑ j : Fin 4, J a i y * J b j y * gi i j y) * h b c (F y)) *
              hi c d (F y) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ c : Fin 4, (if a = c then (1 : ℝ) else 0) * hi c d (F y) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hstep c]
      _ = hi a d (F y) := by simp
  -- Christoffel transformation law on a neighborhood of x0:
  -- sum_m J^c_m Gamma^m_{ij} = H^c_{ij} + sum_{a,b} J^a_i J^b_j Gamma_h^c_{ab}(F)
  have hGamma_ev : ∀ᶠ y in 𝓝 x₀, ∀ c i j : Fin 4,
      ∑ m : Fin 4, J c m y * christoffel g gi m i j y =
        H c i j y + ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y * christoffel h hi c a b (F y) := by
    have hiso_ev : ∀ᶠ y in 𝓝 x₀, ∀ᶠ z in 𝓝 y, ∀ i j : Fin 4,
        g i j z = ∑ a : Fin 4, ∑ b : Fin 4, J a i z * J b j z * h a b (F z) :=
      eventually_eventually_nhds.mpr hiso
    filter_upwards [hiso_ev, hhg_ev, hhh_ev, hF_ev, hJK_ev, hgi_pull_ev] with
      y hy_iso hy_g hy_h hy_F hy_JK hy_gipull c i j
    have hF_coord_y : ∀ a, ContDiffAt ℝ 4 (fun z => F z a) y :=
      fun a => (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y hy_F
    have hJ_diff : ∀ a p, DifferentiableAt ℝ (J a p) y :=
      fun a p => (contDiffAt_pderiv (hF_coord_y a) (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).differentiableAt (by simp)
    have hh_diff : ∀ a b, DifferentiableAt ℝ (h a b) (F y) :=
      fun a b => (hy_h.smooth_g a b).differentiableAt (by simp)
    have hF_diff : DifferentiableAt ℝ F y := hy_F.differentiableAt (by simp)
    have hH_symm : ∀ a p q, H a p q y = H a q p y :=
      fun a p q => pderiv_comm ((hF_coord_y a).of_le (by norm_num))
    have hhsym : ∀ a b, h a b (F y) = h b a (F y) := hy_h.symm_g.self_of_nhds
    have hdg : ∀ p q r : Fin 4, pderiv p (g q r) y =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (H a p q y * J b r y * h a b (F y) +
           J a q y * H b p r y * h a b (F y) +
           ∑ d : Fin 4, J a q y * J b r y * J d p y * pderiv d (h a b) (F y)) := by
      intro p q r
      have heq : g q r =ᶠ[𝓝 y] fun z => ∑ a : Fin 4, ∑ b : Fin 4, J a q z * J b r z * h a b (F z) := by
        filter_upwards [hy_iso] with z hz; exact hz q r
      rw [pderiv_congr_nhds heq]
      have hhF : ∀ a b, DifferentiableAt ℝ (fun z => h a b (F z)) y :=
        fun a b => (hh_diff a b).comp y hF_diff
      rw [pderiv_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hJ_diff a q).fun_mul (hJ_diff b r)).fun_mul (hhF a b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pderiv_sum Finset.univ (fun b _ =>
        ((hJ_diff a q).fun_mul (hJ_diff b r)).fun_mul (hhF a b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pderiv_mul ((hJ_diff a q).fun_mul (hJ_diff b r)) (hhF a b)]
      rw [pderiv_mul (hJ_diff a q) (hJ_diff b r)]
      rw [pderiv_comp hF_diff (hh_diff a b)]
      simp only [H, J, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun d _ => by ring
    -- Compute the Koszul combination: d_i g_{jl} + d_j g_{il} - d_l g_{ij}
    have hkoszul : ∀ l : Fin 4,
        pderiv i (g j l) y + pderiv j (g i l) y - pderiv l (g i j) y =
          2 * (∑ a : Fin 4, ∑ b : Fin 4, H a i j y * J b l y * h a b (F y)) +
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            J a i y * J b j y * J d l y *
              (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y)) := by
      intro l
      rw [hdg i j l, hdg j i l, hdg l i j]
      -- Simplify the H-parts and dh-parts separately
      have hHpart :
          (∑ a : Fin 4, ∑ b : Fin 4, (H a i j y * J b l y * h a b (F y) + J a j y * H b i l y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, (H a j i y * J b l y * h a b (F y) + J a i y * H b j l y * h a b (F y))) -
          (∑ a : Fin 4, ∑ b : Fin 4, (H a l i y * J b j y * h a b (F y) + J a i y * H b l j y * h a b (F y))) =
          2 * ∑ a : Fin 4, ∑ b : Fin 4, H a i j y * J b l y * h a b (F y) := by
        have hswap1 : ∑ a : Fin 4, ∑ b : Fin 4, J a j y * H b i l y * h a b (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, H a l i y * J b j y * h a b (F y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hH_symm a i l, hhsym b a]; ring
        have hswap2 : ∑ a : Fin 4, ∑ b : Fin 4, J a i y * H b j l y * h a b (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, J a i y * H b l j y * h a b (F y) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hH_symm b j l]
        have hswap3 : ∑ a : Fin 4, ∑ b : Fin 4, H a j i y * J b l y * h a b (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, H a i j y * J b l y * h a b (F y) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hH_symm a j i]
        simp_rw [Finset.sum_add_distrib]
        rw [hswap1, hswap2, hswap3]
        ring
      have hDpart :
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b l y * J d j y * pderiv d (h a b) (F y)) -
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b j y * J d l y * pderiv d (h a b) (F y)) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
            J a i y * J b j y * J d l y *
              (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y)) := by
        have hD1 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a j y * J b l y * J d i y * pderiv d (h a b) (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a i y * J b j y * J d l y * pderiv a (h b d) (F y) := by
          calc
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)
                = ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4,
                    J a j y * J b l y * J d i y * pderiv d (h a b) (F y) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                    J a j y * J b l y * J d i y * pderiv d (h a b) (F y) := Finset.sum_comm
            _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
                    J a i y * J b j y * J d l y * pderiv a (h b d) (F y) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun d _ => by ring
        have hD2 : ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a i y * J b l y * J d j y * pderiv d (h a b) (F y) =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J a i y * J b j y * J d l y * pderiv b (h a d) (F y) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hD1, hD2]
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsplit1 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (H a i j y * J b l y * h a b (F y) + J a j y * H b i l y * h a b (F y) +
              ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)) =
          (∑ a : Fin 4, ∑ b : Fin 4, (H a i j y * J b l y * h a b (F y) + J a j y * H b i l y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a j y * J b l y * J d i y * pderiv d (h a b) (F y)) := by
        simp_rw [Finset.sum_add_distrib]
      have hsplit2 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (H a j i y * J b l y * h a b (F y) + J a i y * H b j l y * h a b (F y) +
              ∑ d : Fin 4, J a i y * J b l y * J d j y * pderiv d (h a b) (F y)) =
          (∑ a : Fin 4, ∑ b : Fin 4, (H a j i y * J b l y * h a b (F y) + J a i y * H b j l y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b l y * J d j y * pderiv d (h a b) (F y)) := by
        simp_rw [Finset.sum_add_distrib]
      have hsplit3 :
          ∑ a : Fin 4, ∑ b : Fin 4,
            (H a l i y * J b j y * h a b (F y) + J a i y * H b l j y * h a b (F y) +
              ∑ d : Fin 4, J a i y * J b j y * J d l y * pderiv d (h a b) (F y)) =
          (∑ a : Fin 4, ∑ b : Fin 4, (H a l i y * J b j y * h a b (F y) + J a i y * H b l j y * h a b (F y))) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, J a i y * J b j y * J d l y * pderiv d (h a b) (F y)) := by
        simp_rw [Finset.sum_add_distrib]
      rw [hsplit1, hsplit2, hsplit3]
      linarith [hHpart, hDpart]
    -- Now multiply christoffel by J^c_m and sum over m
    calc
      ∑ m : Fin 4, J c m y * christoffel g gi m i j y
          = (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4,
              J c m y * gi m l y * (pderiv i (g j l) y + pderiv j (g i l) y - pderiv l (g i j) y) := by
            simp only [christoffel]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4,
            (2 * ∑ a : Fin 4, ∑ b : Fin 4, J c m y * gi m l y * H a i j y * J b l y * h a b (F y) +
             ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
               J c m y * gi m l y * J a i y * J b j y * J d l y *
                 (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))) := by
            congr 1
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
            rw [hkoszul l]
            rw [mul_add, ← mul_assoc, mul_comm (J c m y * gi m l y) 2, mul_assoc]
            congr 1
            · congr 1
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            · simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun d _ => by ring
      _ = (∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J c m y * gi m l y * H a i j y * J b l y * h a b (F y)) +
          (1 / 2 : ℝ) * (∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
              J c m y * gi m l y * J a i y * J b j y * J d l y *
                (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
      _ = H c i j y +
          ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y * christoffel h hi c a b (F y) := by
            congr 1
            · -- First term equals sum_a H^a_{ij} * (sum_m J^c_m K^m_a) = H^c_{ij}
              calc
                ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                    J c m y * gi m l y * H a i j y * J b l y * h a b (F y)
                    = ∑ a : Fin 4, H a i j y * (∑ m : Fin 4, J c m y * K m a y) := by
                      simp only [K]
                      simp_rw [Finset.mul_sum]
                      calc
                        ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
                            J c m y * gi m l y * H a i j y * J b l y * h a b (F y)
                            = ∑ m : Fin 4, ∑ a : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4,
                                J c m y * gi m l y * H a i j y * J b l y * h a b (F y) := by
                              refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
                        _ = ∑ a : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4, ∑ b : Fin 4,
                                H a i j y * (J c m y * (gi m l y * J b l y * h b a (F y))) := by
                              rw [Finset.sum_comm]
                              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
                                Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
                              rw [hhsym a b]; ring
                _ = ∑ a : Fin 4, H a i j y * (if c = a then 1 else 0) := by
                      refine Finset.sum_congr rfl fun a _ => by rw [hy_JK c a]
                _ = H c i j y := by simp
            · -- Second term uses sum_{m,l} J^c_m J^d_l gi^{ml} = hi^{cd}(F)
              calc
                (1 / 2 : ℝ) * ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
                    J c m y * gi m l y * J a i y * J b j y * J d l y *
                      (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))
                    = ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y *
                        ((1 / 2 : ℝ) * ∑ d : Fin 4,
                          (∑ m : Fin 4, ∑ l : Fin 4, J c m y * J d l y * gi m l y) *
                          (pderiv a (h b d) (F y) + pderiv b (h a d) (F y) - pderiv d (h a b) (F y))) := by
                      simp_rw [Finset.mul_sum, Finset.sum_mul]
                      -- Move a, b, d outside m, l
                      have hreord : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
                          ∑ m : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, f m l a b d =
                          ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, ∑ m : Fin 4, ∑ l : Fin 4, f m l a b d := by
                        intro f
                        calc
                          ∑ m, ∑ l, ∑ a, ∑ b, ∑ d, f m l a b d
                              = ∑ m, ∑ a, ∑ l, ∑ b, ∑ d, f m l a b d := by
                                refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
                          _ = ∑ a, ∑ m, ∑ l, ∑ b, ∑ d, f m l a b d := Finset.sum_comm
                          _ = ∑ a, ∑ m, ∑ b, ∑ l, ∑ d, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun m _ => Finset.sum_comm
                          _ = ∑ a, ∑ b, ∑ m, ∑ l, ∑ d, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
                          _ = ∑ a, ∑ b, ∑ m, ∑ d, ∑ l, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun b _ =>
                                    Finset.sum_congr rfl fun m _ => Finset.sum_comm
                          _ = ∑ a, ∑ b, ∑ d, ∑ m, ∑ l, f m l a b d := by
                                refine Finset.sum_congr rfl fun a _ =>
                                  Finset.sum_congr rfl fun b _ => Finset.sum_comm
                      rw [hreord]
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                        Finset.sum_congr rfl fun d _ => ?_
                      simp_rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
                _ = ∑ a : Fin 4, ∑ b : Fin 4, J a i y * J b j y * christoffel h hi c a b (F y) := by
                      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                      congr 1
                      unfold christoffel
                      congr 1
                      refine Finset.sum_congr rfl fun d _ => ?_
                      rw [hy_gipull c d]
  -- Now differentiate the Christoffel law at x0 and antisymmetrize to get Riemann pullback!
  have hRiem : ∀ c k i j : Fin 4,
      ∑ r : Fin 4, J c r x₀ * riemCurv g gi r k i j x₀ =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀) := by
    intro c k i j
    have hGamma0 := hGamma_ev.self_of_nhds
    have hF_diff : DifferentiableAt ℝ F x₀ := hF.differentiableAt (by simp)
    have hJ_diff : ∀ a p, DifferentiableAt ℝ (J a p) x₀ :=
      fun a p => (hJ_smooth a p).differentiableAt (by simp)
    have hGg_diff : ∀ m a b, DifferentiableAt ℝ (christoffel g gi m a b) x₀ :=
      fun m a b => (contDiffAt_christoffel hg m a b).differentiableAt (by simp)
    have hGh_diff : ∀ m a b, DifferentiableAt ℝ (christoffel h hi m a b) (F x₀) :=
      fun m a b => (contDiffAt_christoffel hh m a b).differentiableAt (by simp)
    -- Differentiate sum_m J^c_m Gamma^m_{jk} = H^c_{jk} + sum_{a,b} J^a_j J^b_k Gamma_h^c_{ab}(F) wrt x^i
    have hdiff_one : ∀ u v : Fin 4,
        (∑ r : Fin 4, J c r x₀ * (pderiv u (christoffel g gi r v k) x₀ +
            ∑ m : Fin 4, christoffel g gi r u m x₀ * christoffel g gi m v k x₀)) -
        (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * H q v k x₀ * christoffel h hi c p q (F x₀)) -
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p u x₀ * J a v x₀ * J b k x₀ *
              christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) =
        pderiv u (H c v k) x₀ +
        (∑ a : Fin 4, ∑ b : Fin 4, H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀)) +
        (∑ a : Fin 4, ∑ b : Fin 4, J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
        (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) := by
      intro u v
      have heq_fn : (fun y => ∑ m : Fin 4, J c m y * christoffel g gi m v k y) =ᶠ[𝓝 x₀]
          fun y => H c v k y + ∑ a : Fin 4, ∑ b : Fin 4,
            J a v y * J b k y * christoffel h hi c a b (F y) := by
        filter_upwards [hGamma_ev] with y hy; exact hy c v k
      have hp := pderiv_congr_nhds (i := u) heq_fn
      -- Expand LHS of hp
      have hlhs : pderiv u (fun y => ∑ m : Fin 4, J c m y * christoffel g gi m v k y) x₀ =
          (∑ r : Fin 4, J c r x₀ * (pderiv u (christoffel g gi r v k) x₀ +
              ∑ m : Fin 4, christoffel g gi r u m x₀ * christoffel g gi m v k x₀)) -
          (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * H q v k x₀ * christoffel h hi c p q (F x₀)) -
          (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) := by
        rw [pderiv_sum Finset.univ (fun m _ => (hJ_diff c m).fun_mul (hGg_diff m v k))]
        have hstep1 : ∑ m : Fin 4, pderiv u (fun y => J c m y * christoffel g gi m v k y) x₀ =
            (∑ m : Fin 4, H c u m x₀ * christoffel g gi m v k x₀) +
            (∑ r : Fin 4, J c r x₀ * pderiv u (christoffel g gi r v k) x₀) := by
          simp_rw [pderiv_mul (hJ_diff c _) (hGg_diff _ v k), Finset.sum_add_distrib]; rfl
        rw [hstep1]
        have hHsub : ∀ m : Fin 4, H c u m x₀ =
            (∑ r : Fin 4, J c r x₀ * christoffel g gi r u m x₀) -
            (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * J q m x₀ * christoffel h hi c p q (F x₀)) := by
          intro m; linarith [hGamma0 c u m]
        have hpart1 : ∑ m : Fin 4, H c u m x₀ * christoffel g gi m v k x₀ =
            (∑ r : Fin 4, J c r x₀ * ∑ m : Fin 4, christoffel g gi r u m x₀ * christoffel g gi m v k x₀) -
            (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * (∑ m : Fin 4, J q m x₀ * christoffel g gi m v k x₀) *
              christoffel h hi c p q (F x₀)) := by
          simp_rw [hHsub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => by ring
          · calc
              ∑ m : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
                  J p u x₀ * J q m x₀ * christoffel h hi c p q (F x₀) * christoffel g gi m v k x₀
                  = ∑ p : Fin 4, ∑ m : Fin 4, ∑ q : Fin 4,
                      J p u x₀ * J q m x₀ * christoffel h hi c p q (F x₀) * christoffel g gi m v k x₀ :=
                    Finset.sum_comm
              _ = ∑ p : Fin 4, ∑ q : Fin 4, ∑ m : Fin 4,
                      J p u x₀ * (J q m x₀ * christoffel g gi m v k x₀) * christoffel h hi c p q (F x₀) := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => by ring
              _ = ∑ p : Fin 4, ∑ q : Fin 4,
                      (∑ m : Fin 4, J p u x₀ * (J q m x₀ * christoffel g gi m v k x₀)) *
                        christoffel h hi c p q (F x₀) := by
                    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                    rw [Finset.sum_mul]
        rw [hpart1]
        have hpart2 : ∑ p : Fin 4, ∑ q : Fin 4,
              J p u x₀ * (∑ m : Fin 4, J q m x₀ * christoffel g gi m v k x₀) *
                christoffel h hi c p q (F x₀) =
            (∑ p : Fin 4, ∑ q : Fin 4, J p u x₀ * H q v k x₀ * christoffel h hi c p q (F x₀)) +
            (∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) := by
          simp_rw [hGamma0 _ v k, mul_add, add_mul, Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hpart2]
        simp_rw [mul_add, Finset.sum_add_distrib]
        ring
      -- Expand RHS of hp
      have hrhs : pderiv u (fun y => H c v k y + ∑ a : Fin 4, ∑ b : Fin 4,
            J a v y * J b k y * christoffel h hi c a b (F y)) x₀ =
          pderiv u (H c v k) x₀ +
          (∑ a : Fin 4, ∑ b : Fin 4, H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀)) +
          (∑ a : Fin 4, ∑ b : Fin 4, J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
          (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) := by
        have hH_diff : DifferentiableAt ℝ (H c v k) x₀ :=
          (contDiffAt_pderiv (hJ_smooth c k) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt (by simp)
        have hGhF : ∀ a b, DifferentiableAt ℝ (fun y => christoffel h hi c a b (F y)) x₀ :=
          fun a b => (hGh_diff c a b).comp x₀ hF_diff
        have hS_diff : DifferentiableAt ℝ (fun y => ∑ a : Fin 4, ∑ b : Fin 4,
            J a v y * J b k y * christoffel h hi c a b (F y)) x₀ :=
          DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
            ((hJ_diff a v).fun_mul (hJ_diff b k)).fun_mul (hGhF a b)
        rw [pderiv_add hH_diff hS_diff]
        rw [pderiv_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          ((hJ_diff a v).fun_mul (hJ_diff b k)).fun_mul (hGhF a b))]
        have hinner : ∀ a : Fin 4, pderiv u (fun y => ∑ b : Fin 4,
              J a v y * J b k y * christoffel h hi c a b (F y)) x₀ =
            (∑ b : Fin 4, H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀)) +
            (∑ b : Fin 4, J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
            (∑ b : Fin 4, ∑ p : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) := by
          intro a
          rw [pderiv_sum Finset.univ (fun b _ =>
            ((hJ_diff a v).fun_mul (hJ_diff b k)).fun_mul (hGhF a b))]
          have hterm : ∀ b : Fin 4,
              pderiv u (fun y => J a v y * J b k y * christoffel h hi c a b (F y)) x₀ =
              (H a u v x₀ * J b k x₀ * christoffel h hi c a b (F x₀) +
               J a v x₀ * H b u k x₀ * christoffel h hi c a b (F x₀)) +
              ∑ p : Fin 4, J p u x₀ * J a v x₀ * J b k x₀ *
                pderiv p (christoffel h hi c a b) (F x₀) := by
            intro b
            rw [pderiv_mul ((hJ_diff a v).fun_mul (hJ_diff b k)) (hGhF a b)]
            rw [pderiv_mul (hJ_diff a v) (hJ_diff b k)]
            rw [pderiv_comp hF_diff (hGh_diff c a b)]
            simp only [H, J, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun p _ => by ring
          simp_rw [hterm, Finset.sum_add_distrib]
        simp_rw [hinner, Finset.sum_add_distrib]
        have hswap_p :
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ p : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) =
            ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) := by
          calc
            ∑ a, ∑ b, ∑ p, J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)
                = ∑ a, ∑ p, ∑ b, J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ p, ∑ a, ∑ b, J p u x₀ * J a v x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) :=
                  Finset.sum_comm
        rw [hswap_p]
        ring
      rw [← hlhs, ← hrhs]
      exact hp
    -- Subtract hdiff_one j i from hdiff_one i j!
    have h1 := hdiff_one i j
    have h2 := hdiff_one j i
    have hH3 : pderiv i (H c j k) x₀ = pderiv j (H c i k) x₀ := by
      exact pderiv_comm ((hJ_smooth c k).of_le (by norm_num))
    have hHsym : ∀ a : Fin 4, H a i j x₀ = H a j i x₀ :=
      fun a => pderiv_comm ((hF_coord a).of_le (by norm_num))
    have hHcancel :
        ∑ a : Fin 4, ∑ b : Fin 4, H a i j x₀ * J b k x₀ * christoffel h hi c a b (F x₀) =
        ∑ a : Fin 4, ∑ b : Fin 4, H a j i x₀ * J b k x₀ * christoffel h hi c a b (F x₀) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hHsym a]
    have hQuad_swap :
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p j x₀ * J a i x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c a q (F x₀) * christoffel h hi q p b (F x₀) := by
      calc
        ∑ p, ∑ q, ∑ a, ∑ b, J p j x₀ * J a i x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)
            = ∑ p, ∑ a, ∑ q, ∑ b, J p j x₀ * J a i x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ a, ∑ p, ∑ q, ∑ b, J p j x₀ * J a i x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := Finset.sum_comm
        _ = ∑ p, ∑ a, ∑ b, ∑ q, J p i x₀ * J a j x₀ * J b k x₀ *
                christoffel h hi c a q (F x₀) * christoffel h hi q p b (F x₀) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ => by ring
    have hQuad_reord :
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      calc
        ∑ q, ∑ a, ∑ b, J p i x₀ * J a j x₀ * J b k x₀ *
            christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)
            = ∑ a, ∑ q, ∑ b, J p i x₀ * J a j x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ q, J p i x₀ * J a j x₀ * J b k x₀ *
                christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hD_swap :
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p j x₀ * J a i x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ * pderiv a (christoffel h hi c p b) (F x₀) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hLHS_sub :
        (∑ r : Fin 4, J c r x₀ * (pderiv i (christoffel g gi r j k) x₀ +
            ∑ m : Fin 4, christoffel g gi r i m x₀ * christoffel g gi m j k x₀)) -
        (∑ r : Fin 4, J c r x₀ * (pderiv j (christoffel g gi r i k) x₀ +
            ∑ m : Fin 4, christoffel g gi r j m x₀ * christoffel g gi m i k x₀)) =
        ∑ r : Fin 4, J c r x₀ * riemCurv g gi r k i j x₀ := by
      unfold riemCurv
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Finset.sum_sub_distrib]
      ring
    have hRHS_comb :
        (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ * pderiv p (christoffel h hi c a b) (F x₀)) -
        (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ * pderiv a (christoffel h hi c p b) (F x₀)) +
        ((∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ *
              christoffel h hi c p q (F x₀) * christoffel h hi q a b (F x₀)) -
         (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ q : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ *
              christoffel h hi c a q (F x₀) * christoffel h hi q p b (F x₀))) =
        ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀) := by
      unfold riemCurv
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      simp_rw [mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith [h1, h2, hH3, hHcancel, hQuad_swap, hQuad_reord, hD_swap, hLHS_sub, hRHS_comb]
  -- Contract Riemann with K^i_c to obtain Ricci pullback!
  intro j k
  have hKJ0 := hKJ_ev.self_of_nhds
  have hJK0 := hJK_ev.self_of_nhds
  calc
    ricci g gi j k x₀
        = ∑ i : Fin 4, ∑ r : Fin 4, (if i = r then (1 : ℝ) else 0) * riemCurv g gi r k i j x₀ := by
          unfold ricci
          refine Finset.sum_congr rfl fun i _ => by simp
    _ = ∑ i : Fin 4, ∑ r : Fin 4, (∑ c : Fin 4, K i c x₀ * J c r x₀) * riemCurv g gi r k i j x₀ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
          rw [hKJ0 i r]
    _ = ∑ i : Fin 4, ∑ c : Fin 4, K i c x₀ * (∑ r : Fin 4, J c r x₀ * riemCurv g gi r k i j x₀) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ c : Fin 4, K i c x₀ *
          (∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
            J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hRiem c k i j]
    _ = ∑ c : Fin 4, ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ i : Fin 4, J p i x₀ * K i c x₀) *
            (J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          calc
            ∑ i, ∑ c, ∑ p, ∑ a, ∑ b,
                K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀))
                = ∑ c, ∑ i, ∑ p, ∑ a, ∑ b,
                    K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) :=
                  Finset.sum_comm
            _ = ∑ c, ∑ p, ∑ i, ∑ a, ∑ b,
                    K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
                  refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ c, ∑ p, ∑ a, ∑ i, ∑ b,
                    K i c x₀ * (J p i x₀ * J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
                  refine Finset.sum_congr rfl fun c _ =>
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
            _ = ∑ c, ∑ p, ∑ a, ∑ b, ∑ i,
                    J p i x₀ * K i c x₀ * (J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
                  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
                    Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ c : Fin 4, ∑ p : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (if p = c then (1 : ℝ) else 0) *
            (J a j x₀ * J b k x₀ * riemCurv h hi c b p a (F x₀)) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hJK0 p c]
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp
    _ = ∑ a : Fin 4, ∑ b : Fin 4, J a j x₀ * J b k x₀ * ricci h hi a b (F x₀) := by
          unfold ricci
          simp_rw [Finset.mul_sum]
          calc
            ∑ c, ∑ a, ∑ b, J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀)
                = ∑ a, ∑ c, ∑ b, J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀) := Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, J a j x₀ * J b k x₀ * riemCurv h hi c b c a (F x₀) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ### Part 4: Orthographic chart at 1 in U2, explicit Ricci tensor at 0, and Jacobian rigidity -/

noncomputable def rSq3 (x : E4) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
noncomputable def orthoW (x : E4) : ℝ := Real.sqrt (1 - rSq3 x)
noncomputable def orthoC (x : E4) : ℝ := Real.sqrt (1 - x 3 ^ 2)

def orthoSet : Set E4 := {x : E4 | rSq3 x < 1 / 2 ∧ x 3 ^ 2 < 1 / 2}

lemma isOpen_orthoSet : IsOpen orthoSet := by
  have h1 : Continuous rSq3 := by
    unfold rSq3
    have hc : ∀ i : Fin 4, Continuous (fun x : E4 => x i) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    fun_prop
  have h2 : Continuous (fun x : E4 => x 3 ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous).pow 2
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

lemma zero_mem_orthoSet : (0 : E4) ∈ orthoSet := by
  simp [orthoSet, rSq3]

lemma orthoW_pos {x : E4} (hx : x ∈ orthoSet) : 0 < orthoW x :=
  Real.sqrt_pos.mpr (by linarith [hx.1])

lemma orthoC_pos {x : E4} (hx : x ∈ orthoSet) : 0 < orthoC x :=
  Real.sqrt_pos.mpr (by linarith [hx.2])

lemma orthoW_sq {x : E4} (hx : x ∈ orthoSet) : orthoW x ^ 2 = 1 - rSq3 x :=
  Real.sq_sqrt (by linarith [hx.1])

lemma orthoC_sq {x : E4} (hx : x ∈ orthoSet) : orthoC x ^ 2 = 1 - x 3 ^ 2 :=
  Real.sq_sqrt (by linarith [hx.2])

noncomputable def orthoQ (x : E4) : E4 :=
  WithLp.toLp 2 ![orthoW x, x 0, x 1, x 2]

noncomputable def orthoZ (x : E4) : ℂ :=
  ⟨orthoC x, x 3⟩

noncomputable def orthoEmb (x : E4) : E4 × ℂ :=
  (orthoQ x, orthoZ x)

lemma orthoQ_mem_S3 {x : E4} (hx : x ∈ orthoSet) : orthoQ x ∈ S3 := by
  rw [mem_S3_iff]
  simp only [orthoQ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  have hw := orthoW_sq hx
  unfold rSq3 at hw
  linarith

lemma orthoZ_mem_circle {x : E4} (hx : x ∈ orthoSet) : orthoZ x ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖orthoZ x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [orthoZ]
    have hc := orthoC_sq hx
    nlinarith
  nlinarith [norm_nonneg (orthoZ x)]

/-- Smooth local orthographic chart from E4 to U2 around 0 -> 1. -/
noncomputable def ortho (x : E4) : U2 :=
  if hx : x ∈ orthoSet then
    U2.mk ⟨orthoQ x, orthoQ_mem_S3 hx⟩ ⟨orthoZ x, orthoZ_mem_circle hx⟩
  else 1

lemma ortho_zero : ortho 0 = 1 := by
  rw [ortho, dif_pos zero_mem_orthoSet]
  apply U2.ext
  · apply Subtype.ext
    apply PiLp.ext; intro i; fin_cases i <;> simp [orthoQ, orthoW, rSq3, qOne]
  · apply Subtype.ext
    apply Complex.ext <;> simp [orthoZ, orthoC]

lemma embed_ortho {x : E4} (hx : x ∈ orthoSet) : U2.embed (ortho x) = orthoEmb x := by
  simp [ortho, dif_pos hx, U2.embed, orthoEmb]

/-- Globally smooth inverse of ortho near 1 in U2. -/
noncomputable def orthoInv (a : U2) : E4 :=
  WithLp.toLp 2 ![a.q.1 1, a.q.1 2, a.q.1 3, (a.z : ℂ).im]

lemma orthoInv_one : orthoInv 1 = 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [orthoInv, qOne]

lemma orthoInv_ortho {x : E4} (hx : x ∈ orthoSet) : orthoInv (ortho x) = x := by
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [orthoInv, ortho, dif_pos hx, orthoQ, orthoZ]

def orthoU2Set : Set U2 :=
  {a : U2 | 0 < a.q.1 0 ∧ 0 < (a.z : ℂ).re ∧ orthoInv a ∈ orthoSet}

lemma isOpen_orthoU2Set : IsOpen orthoU2Set := by
  have h1 : Continuous (fun a : U2 => a.q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp U2.contMDiff_embedQ.continuous
  have h2 : Continuous (fun a : U2 => (a.z : ℂ).re) :=
    Complex.continuous_re.comp U2.contMDiff_embedZ.continuous
  have h3 : Continuous orthoInv := by
    have hc1 : Continuous (fun a : U2 => a.q.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp U2.contMDiff_embedQ.continuous
    have hc2 : Continuous (fun a : U2 => a.q.1 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp U2.contMDiff_embedQ.continuous
    have hc3 : Continuous (fun a : U2 => a.q.1 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp U2.contMDiff_embedQ.continuous
    have hc4 : Continuous (fun a : U2 => (a.z : ℂ).im) :=
      Complex.continuous_im.comp U2.contMDiff_embedZ.continuous
    have hpi : Continuous (fun a : U2 => (![a.q.1 1, a.q.1 2, a.q.1 3, (a.z : ℂ).im] : Fin 4 → ℝ)) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact hc1
      · exact hc2
      · exact hc3
      · exact hc4
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.continuous.comp hpi
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_orthoSet.preimage h3))

lemma one_mem_orthoU2Set : (1 : U2) ∈ orthoU2Set := by
  refine ⟨?_, ?_, ?_⟩
  · change qOne 0 > 0; simp [qOne]
  · change ((1 : Circle) : ℂ).re > 0; simp
  · rw [orthoInv_one]; exact zero_mem_orthoSet

lemma ortho_orthoInv {a : U2} (ha : a ∈ orthoU2Set) : ortho (orthoInv a) = a := by
  rw [ortho, dif_pos ha.2.2]
  apply U2.ext
  · apply Subtype.ext
    apply PiLp.ext; intro i; fin_cases i
    · simp only [orthoQ, WithLp.ofLp_toLp, Matrix.cons_val_zero, orthoW, rSq3, orthoInv,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hnorm : a.q.1 0 ^ 2 + a.q.1 1 ^ 2 + a.q.1 2 ^ 2 + a.q.1 3 ^ 2 = 1 :=
        (mem_S3_iff a.q.1).mp a.q.2
      have heq : 1 - (a.q.1 1 ^ 2 + a.q.1 2 ^ 2 + a.q.1 3 ^ 2) = a.q.1 0 ^ 2 := by linarith
      change Real.sqrt (1 - (a.q.1 1 ^ 2 + a.q.1 2 ^ 2 + a.q.1 3 ^ 2)) = a.q.1 0
      rw [heq, Real.sqrt_sq (le_of_lt ha.1)]
    · simp [orthoQ, orthoInv]
    · simp [orthoQ, orthoInv]
    · simp [orthoQ, orthoInv]
  · apply Subtype.ext
    apply Complex.ext
    · simp only [orthoZ, orthoC, orthoInv, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      have hnorm : (a.z : ℂ).re ^ 2 + (a.z : ℂ).im ^ 2 = 1 := by
        have h := Complex.sq_norm (a.z : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
        nlinarith
      have heq : 1 - (a.z : ℂ).im ^ 2 = (a.z : ℂ).re ^ 2 := by linarith
      rw [heq, Real.sqrt_sq (le_of_lt ha.2.1)]
    · simp [orthoZ, orthoInv]

lemma contDiffAt_orthoW {x : E4} (hx : x ∈ orthoSet) : ContDiffAt ℝ ∞ orthoW x := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => y i) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => 1 - rSq3 y) x := by
    unfold rSq3
    exact contDiffAt_const.sub ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2))
  exact h1.sqrt (by linarith [hx.1])

lemma contDiffAt_orthoC {x : E4} (hx : x ∈ orthoSet) : ContDiffAt ℝ ∞ orthoC x := by
  have hc3 : ContDiffAt ℝ ∞ (fun y : E4 => y 3) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : E4 => 1 - y 3 ^ 2) x :=
    contDiffAt_const.sub (hc3.pow 2)
  exact h1.sqrt (by linarith [hx.2])

lemma contDiffAt_orthoQ {x : E4} (hx : x ∈ orthoSet) : ContDiffAt ℝ ∞ orthoQ x := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => y i) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hpi : ContDiffAt ℝ ∞ (fun y : E4 => (![orthoW y, y 0, y 1, y 2] : Fin 4 → ℝ)) x := by
    rw [contDiffAt_pi]
    intro i; fin_cases i
    · exact contDiffAt_orthoW hx
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hpi

lemma contDiffAt_orthoZ {x : E4} (hx : x ∈ orthoSet) : ContDiffAt ℝ ∞ orthoZ x := by
  have hc3 : ContDiffAt ℝ ∞ (fun y : E4 => y 3) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
  have heq : orthoZ = fun y : E4 => (orthoC y : ℂ) + (y 3 : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [orthoZ]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_orthoC hx)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hc3).mul contDiffAt_const)

lemma contDiffAt_orthoEmb {x : E4} (hx : x ∈ orthoSet) : ContDiffAt ℝ ∞ orthoEmb x :=
  (contDiffAt_orthoQ hx).prodMk (contDiffAt_orthoZ hx)

lemma contMDiffAt_codRestrict_sphere {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)]
    {f : E4 → Metric.sphere (0 : E) 1} {x : E4}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y : E)) x) :
    ContMDiffAt 𝓘(ℝ, E4) (𝓡 n) ∞ f x := by
  rw [contMDiffAt_iff_target]
  refine ⟨?_, ?_⟩
  · rw [ContinuousAt, nhds_induced (Subtype.val : Metric.sphere (0 : E) 1 → E), Filter.tendsto_comap_iff]
    exact hf.continuousAt
  · let v : Metric.sphere (0 : E) 1 := f x
    let U : (ℝ ∙ (-(v : E)))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-v))).repr
    have hinner_ne : (innerSL ℝ (-(v : E))) (f x : E) ≠ 1 := by
      simp only [innerSL_apply_apply, v, inner_neg_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere, one_pow]
      norm_num
    let g : E → EuclideanSpace ℝ (Fin n) := fun z => U (stereoToFun (-(v : E)) z)
    have hst : ContDiffAt ℝ ∞ g (f x : E) := by
      have h1 : ContDiffOn ℝ ω g {z : E | (innerSL ℝ (-(v : E))) z ≠ 1} :=
        ((U.contDiff.contDiffOn (s := Set.univ)).comp_inter contDiffOn_stereoToFun).mono
          fun z hz => ⟨hz, trivial⟩
      have hopen : IsOpen {z : E | (innerSL ℝ (-(v : E))) z ≠ 1} :=
        isOpen_ne.preimage (innerSL ℝ (-(v : E))).continuous
      exact (h1.contDiffAt (hopen.mem_nhds hinner_ne)).of_le le_top
    have hcomp : ContDiffAt ℝ ∞ (g ∘ fun y : E4 => (f y : E)) x := hst.comp x hf
    exact hcomp.contMDiffAt

lemma contMDiffAt_ortho {x : E4} (hx : x ∈ orthoSet) : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ ortho x := by
  have hQ : ContMDiffAt 𝓘(ℝ, E4) (𝓡 3) ∞ (fun y => (ortho y).q) x := by
    refine contMDiffAt_codRestrict_sphere (n := 3) (E := E4) ?_
    refine (contDiffAt_orthoQ hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_orthoSet.mem_nhds hx] with y hy
    simp [ortho, dif_pos hy]
  have hZ : ContMDiffAt 𝓘(ℝ, E4) (𝓡 1) ∞ (fun y => (ortho y).z) x := by
    refine contMDiffAt_codRestrict_sphere (n := 1) (E := ℂ) (f := fun y => (ortho y).z) ?_
    refine (contDiffAt_orthoZ hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_orthoSet.mem_nhds hx] with y hy
    simp [ortho, dif_pos hy]
  exact U2.contMDiff_ofProd.contMDiffAt.comp x (hQ.prodMk hZ)

lemma contMDiff_orthoInv : ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ orthoInv := by
  have hc1 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun a : U2 => a.q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.contMDiff.comp U2.contMDiff_embedQ
  have hc2 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun a : U2 => a.q.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.contMDiff.comp U2.contMDiff_embedQ
  have hc3 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun a : U2 => a.q.1 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 3).contDiff.contMDiff.comp U2.contMDiff_embedQ
  have hc4 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun a : U2 => (a.z : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp U2.contMDiff_embedZ
  have hpi : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun a : U2 => (![a.q.1 1, a.q.1 2, a.q.1 3, (a.z : ℂ).im] : Fin 4 → ℝ)) := by
    rw [contMDiff_pi_space]; intro i; fin_cases i
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp hpi

lemma pderiv_coord (i j : Fin 4) (x : E4) :
    pderiv i (fun y : E4 => y j) x = if j = i then 1 else 0 := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).fderiv
  change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x) (eBasis i) = _
  rw [h]
  simp [eBasis_apply]

lemma pderiv_orthoW {x : E4} (hx : x ∈ orthoSet) (i : Fin 4) :
    pderiv i orthoW x = if i = 3 then 0 else - x i / orthoW x := by
  have hpos : 0 < 1 - rSq3 x := by linarith [hx.1]
  have hd : ∀ j : Fin 4, DifferentiableAt ℝ (fun y : E4 => y j) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hr : HasFDerivAt (fun y : E4 => 1 - rSq3 y)
      (- (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
       (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 -
       (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
    have h0 : HasFDerivAt (fun y : E4 => y 0 ^ 2) ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x)).pow 2
      simpa [mul_comm, pow_one] using h
    have h1 : HasFDerivAt (fun y : E4 => y 1 ^ 2) ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt (x := x)).pow 2
      simpa [mul_comm, pow_one] using h
    have h2 : HasFDerivAt (fun y : E4 => y 2 ^ 2) ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt (x := x)).pow 2
      simpa [mul_comm, pow_one] using h
    have hsum := ((h0.add h1).add h2)
    have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hsum
    refine hsub.congr_fderiv ?_
    ext v; simp; ring
  have hsqrt : HasFDerivAt orthoW
      ((1 / (2 * orthoW x)) •
        (- (2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
         (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 -
         (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2)) x := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).hasFDerivAt.comp x hr
    refine h.congr_fderiv ?_
    ext v
    simp [orthoW, smul_eq_mul]
    ring
  rw [pderiv, hsqrt.fderiv]
  have hwne : orthoW x ≠ 0 := ne_of_gt (orthoW_pos hx)
  fin_cases i <;> simp [eBasis_apply] <;> (try field_simp [hwne])

lemma pderiv_orthoC {x : E4} (hx : x ∈ orthoSet) (i : Fin 4) :
    pderiv i orthoC x = if i = 3 then - x 3 / orthoC x else 0 := by
  have hpos : 0 < 1 - x 3 ^ 2 := by linarith [hx.2]
  have h3 : HasFDerivAt (fun y : E4 => 1 - y 3 ^ 2)
      (- (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3) x := by
    have h := (hasFDerivAt_const (1 : ℝ) x).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt (x := x)).pow 2)
    refine h.congr_fderiv ?_
    ext v; simp
  have hsqrt : HasFDerivAt orthoC
      ((1 / (2 * orthoC x)) • (- (2 * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3)) x := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).hasFDerivAt.comp x h3
    refine h.congr_fderiv ?_
    ext v
    simp [orthoC, smul_eq_mul]
    ring
  rw [pderiv, hsqrt.fderiv]
  have hcne : orthoC x ≠ 0 := ne_of_gt (orthoC_pos hx)
  fin_cases i <;> simp [eBasis_apply] <;> (try field_simp [hcne])

/-- Explicit Maurer-Cartan matrix M(x)_{a, j} = (mc (ortho x) (d ortho_x e_j))_a. -/
noncomputable def mcMat (a j : Fin 4) (x : E4) : ℝ :=
  match a, j with
  | 0, 0 => orthoW x + x 0 * x 0 / orthoW x
  | 0, 1 => x 2 + x 0 * x 1 / orthoW x
  | 0, 2 => -x 1 + x 0 * x 2 / orthoW x
  | 1, 0 => -x 2 + x 1 * x 0 / orthoW x
  | 1, 1 => orthoW x + x 1 * x 1 / orthoW x
  | 1, 2 => x 0 + x 1 * x 2 / orthoW x
  | 2, 0 => x 1 + x 2 * x 0 / orthoW x
  | 2, 1 => -x 0 + x 2 * x 1 / orthoW x
  | 2, 2 => orthoW x + x 2 * x 2 / orthoW x
  | 3, 3 => 1 / orthoC x
  | _, _ => 0

/-- Exact polynomial inverse N(x) of mcMat(x) on orthoSet. -/
noncomputable def mcMatInv (i a : Fin 4) (x : E4) : ℝ :=
  match i, a with
  | 0, 0 => orthoW x
  | 0, 1 => -x 2
  | 0, 2 => x 1
  | 1, 0 => x 2
  | 1, 1 => orthoW x
  | 1, 2 => -x 0
  | 2, 0 => -x 1
  | 2, 1 => x 0
  | 2, 2 => orthoW x
  | 3, 3 => orthoC x
  | _, _ => 0

lemma contDiffAt_mcMat {x : E4} (hx : x ∈ orthoSet) (a j : Fin 4) :
    ContDiffAt ℝ ∞ (mcMat a j) x := by
  have hc : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => y k) x :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hw := contDiffAt_orthoW hx
  have hC := contDiffAt_orthoC hx
  have hwne : orthoW x ≠ 0 := ne_of_gt (orthoW_pos hx)
  have hcne : orthoC x ≠ 0 := ne_of_gt (orthoC_pos hx)
  fin_cases a <;> fin_cases j <;> simp only [mcMat]
  · exact hw.add (((hc 0).mul (hc 0)).div hw hwne)
  · exact (hc 2).add (((hc 0).mul (hc 1)).div hw hwne)
  · exact (hc 1).neg.add (((hc 0).mul (hc 2)).div hw hwne)
  · exact contDiffAt_const
  · exact (hc 2).neg.add (((hc 1).mul (hc 0)).div hw hwne)
  · exact hw.add (((hc 1).mul (hc 1)).div hw hwne)
  · exact (hc 0).add (((hc 1).mul (hc 2)).div hw hwne)
  · exact contDiffAt_const
  · exact (hc 1).add (((hc 2).mul (hc 0)).div hw hwne)
  · exact (hc 0).neg.add (((hc 2).mul (hc 1)).div hw hwne)
  · exact hw.add (((hc 2).mul (hc 2)).div hw hwne)
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const.div hC hcne

lemma contDiffAt_mcMatInv {x : E4} (hx : x ∈ orthoSet) (i a : Fin 4) :
    ContDiffAt ℝ ∞ (mcMatInv i a) x := by
  have hc : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => y k) x :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  have hw := contDiffAt_orthoW hx
  have hC := contDiffAt_orthoC hx
  fin_cases i <;> fin_cases a <;> simp only [mcMatInv]
  · exact hw
  · exact (hc 2).neg
  · exact hc 1
  · exact contDiffAt_const
  · exact hc 2
  · exact hw
  · exact (hc 0).neg
  · exact contDiffAt_const
  · exact (hc 1).neg
  · exact hc 0
  · exact hw
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hC

lemma mcMatInv_mul_mcMat {x : E4} (hx : x ∈ orthoSet) (i j : Fin 4) :
    ∑ a : Fin 4, mcMatInv i a x * mcMat a j x = if i = j then 1 else 0 := by
  have hwsq := orthoW_sq hx
  unfold rSq3 at hwsq
  have hwne : orthoW x ≠ 0 := ne_of_gt (orthoW_pos hx)
  have hcne : orthoC x ≠ 0 := ne_of_gt (orthoC_pos hx)
  have hw3 : orthoW x ^ 3 = orthoW x * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) := by
    calc orthoW x ^ 3 = orthoW x * orthoW x ^ 2 := by ring
      _ = orthoW x * (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) := by rw [hwsq]; ring
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, mcMatInv, mcMat] <;>
    (try field_simp [hwne, hcne]) <;>
    (ring_nf; try rw [hw3]; ring)

lemma mcMat_mul_mcMatInv {x : E4} (hx : x ∈ orthoSet) (a b : Fin 4) :
    ∑ j : Fin 4, mcMat a j x * mcMatInv j b x = if a = b then 1 else 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => mcMat r c x
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => mcMatInv r c x
  have hNM : N * M = 1 := by
    ext i j; simp [N, M, Matrix.mul_apply, Matrix.one_apply, mcMatInv_mul_mcMat hx i j]
  have hMN : M * N = 1 := matrix_mul_eq_one_comm hNM
  have hab := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A a b) hMN
  simpa [N, M, Matrix.mul_apply, Matrix.one_apply] using hab

/-- Relation between d(ortho) and fderiv of orthoEmb. -/
lemma dEmbed_ortho {x : E4} (hx : x ∈ orthoSet) (v : E4) :
    dEmbed (ortho x) (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x v) = fderiv ℝ orthoEmb x v := by
  have ho : HasMFDerivAt 𝓘(ℝ, E4) (𝓡 4) ortho x (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x) :=
    ((contMDiffAt_ortho hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) U2.embed (ortho x) (dEmbed (ortho x)) :=
    (U2.contMDiff_embed.mdifferentiable (by simp) (ortho x)).hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 × ℂ) (U2.embed ∘ ortho) x
      ((dEmbed (ortho x)).comp (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x)) :=
    he.comp x ho
  have heq : (U2.embed ∘ ortho) =ᶠ[𝓝 x] orthoEmb := by
    filter_upwards [isOpen_orthoSet.mem_nhds hx] with y hy
    exact embed_ortho hy
  have hf : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 × ℂ) orthoEmb x (fderiv ℝ orthoEmb x) :=
    ((contDiffAt_orthoEmb hx).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have hf' : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 × ℂ) (U2.embed ∘ ortho) x (fderiv ℝ orthoEmb x) :=
    hf.congr_of_eventuallyEq heq
  exact congrArg (fun L => L v) (hcomp.mfderiv.symm.trans hf'.mfderiv)

lemma mc_ortho_eBasis {x : E4} (hx : x ∈ orthoSet) (j a : Fin 4) :
    (mc (ortho x) (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x (eBasis j))) a = mcMat a j x := by
  have hd := dEmbed_ortho hx (eBasis j)
  have hQdiff : DifferentiableAt ℝ orthoQ x := (contDiffAt_orthoQ hx).differentiableAt (by simp)
  have hZdiff : DifferentiableAt ℝ orthoZ x := (contDiffAt_orthoZ hx).differentiableAt (by simp)
  have hEmb : fderiv ℝ orthoEmb x (eBasis j) =
      (fderiv ℝ orthoQ x (eBasis j), fderiv ℝ orthoZ x (eBasis j)) := by
    have h := (hQdiff.hasFDerivAt.prodMk hZdiff.hasFDerivAt).fderiv
    exact congrArg (fun L => L (eBasis j)) h
  have hQc : ∀ k : Fin 4, (fderiv ℝ orthoQ x (eBasis j)) k = pderiv j (fun y => orthoQ y k) x := by
    intro k
    have hc := (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := orthoQ x)).comp x
      hQdiff.hasFDerivAt).fderiv
    exact (congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis j)) hc).symm
  have hZre : (fderiv ℝ orthoZ x (eBasis j)).re = pderiv j orthoC x := by
    have hc := (Complex.reCLM.hasFDerivAt (x := orthoZ x)).comp x hZdiff.hasFDerivAt
    exact (congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis j)) hc.fderiv).symm
  have hZim : (fderiv ℝ orthoZ x (eBasis j)).im = pderiv j (fun y : E4 => y 3) x := by
    have hc := (Complex.imCLM.hasFDerivAt (x := orthoZ x)).comp x hZdiff.hasFDerivAt
    exact (congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis j)) hc.fderiv).symm
  have hQ0 : pderiv j (fun y => orthoQ y 0) x = pderiv j orthoW x := rfl
  have hQ1 : pderiv j (fun y => orthoQ y 1) x = pderiv j (fun y : E4 => y 0) x := rfl
  have hQ2 : pderiv j (fun y => orthoQ y 2) x = pderiv j (fun y : E4 => y 1) x := rfl
  have hQ3 : pderiv j (fun y => orthoQ y 3) x = pderiv j (fun y : E4 => y 2) x := rfl
  have hmc : (mc (ortho x) (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x (eBasis j))) a =
      (mcBilin (orthoEmb x) (fderiv ℝ orthoEmb x (eBasis j))) a := by
    simp only [mc, ContinuousLinearMap.comp_apply, embed_ortho hx, hd]
  rw [hmc, hEmb]
  have hcsq := orthoC_sq hx
  have hcne : orthoC x ≠ 0 := ne_of_gt (orthoC_pos hx)
  have hwne : orthoW x ≠ 0 := ne_of_gt (orthoW_pos hx)
  fin_cases a <;> fin_cases j <;>
    simp only [mcBilin_apply, orthoEmb, orthoQ, orthoZ, qMul, qConj, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hQc, hZre, hZim, hQ0, hQ1, hQ2, hQ3, pderiv_orthoW hx, pderiv_orthoC hx,
      pderiv_coord, mcMat] <;>
    simp [pderiv_coord] <;>
    (try ring) <;>
    (field_simp [hwne, hcne]; linarith [hcsq])

/-- Diagonal metric weights (1, 2, 4, 1) and their inverses (1, 1/2, 1/4, 1). -/
def diagWQ : Fin 4 → ℚ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 1

def diagWInvQ : Fin 4 → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 4
  | 3 => 1

def diagW (a : Fin 4) : ℝ := (diagWQ a : ℝ)
def diagWInv (a : Fin 4) : ℝ := (diagWInvQ a : ℝ)

noncomputable def gLoc (i j : Fin 4) (x : E4) : ℝ :=
  ∑ a : Fin 4, diagW a * mcMat a i x * mcMat a j x

noncomputable def gLocInv (i j : Fin 4) (x : E4) : ℝ :=
  ∑ a : Fin 4, diagWInv a * mcMatInv i a x * mcMatInv j a x

lemma gLoc_eq_g1 {x : E4} (hx : x ∈ orthoSet) (i j : Fin 4) :
    gLoc i j x =
      g1.inner (ortho x)
        (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x (eBasis i))
        (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho x (eBasis j)) := by
  simp only [gLoc, g1, g1Inner_apply, wInner_apply, Fin.sum_univ_four, diagW, diagWQ,
    mc_ortho_eBasis hx]
  norm_num

lemma gLoc_symm (i j : Fin 4) (x : E4) : gLoc i j x = gLoc j i x := by
  unfold gLoc
  refine Finset.sum_congr rfl fun a _ => by ring

lemma gLocInv_symm (i j : Fin 4) (x : E4) : gLocInv i j x = gLocInv j i x := by
  unfold gLocInv
  refine Finset.sum_congr rfl fun a _ => by ring

lemma gLocInv_mul_gLoc {x : E4} (hx : x ∈ orthoSet) (i j : Fin 4) :
    ∑ k : Fin 4, gLocInv i k x * gLoc k j x = if i = j then 1 else 0 := by
  have hdiag : ∀ a : Fin 4, diagWInv a * diagW a = 1 := by
    intro a; fin_cases a <;> simp [diagW, diagWInv, diagWQ, diagWInvQ]
  calc
    ∑ k : Fin 4, gLocInv i k x * gLoc k j x
        = ∑ a : Fin 4, ∑ b : Fin 4,
            diagWInv a * diagW b * mcMatInv i a x * mcMat b j x *
              (∑ k : Fin 4, mcMat b k x * mcMatInv k a x) := by
          simp only [gLocInv, gLoc]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          calc
            ∑ k, ∑ a, ∑ b, (diagWInv a * mcMatInv i a x * mcMatInv k a x) *
                (diagW b * mcMat b k x * mcMat b j x)
                = ∑ a, ∑ k, ∑ b, (diagWInv a * mcMatInv i a x * mcMatInv k a x) *
                    (diagW b * mcMat b k x * mcMat b j x) := Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ k, diagWInv a * diagW b * mcMatInv i a x * mcMat b j x *
                    (mcMat b k x * mcMatInv k a x) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a : Fin 4, ∑ b : Fin 4,
            diagWInv a * diagW b * mcMatInv i a x * mcMat b j x *
              (if b = a then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mcMat_mul_mcMatInv hx b a]
    _ = ∑ a : Fin 4, mcMatInv i a x * mcMat a j x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hdiag a]; ring
    _ = if i = j then 1 else 0 := mcMatInv_mul_mcMat hx i j

lemma gLoc_mul_gLocInv {x : E4} (hx : x ∈ orthoSet) (i j : Fin 4) :
    ∑ k : Fin 4, gLoc i k x * gLocInv k j x = if i = j then 1 else 0 := by
  have h := gLocInv_mul_gLoc hx j i
  have h1 : ∑ k : Fin 4, gLoc i k x * gLocInv k j x = ∑ k : Fin 4, gLocInv j k x * gLoc k i x := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gLoc_symm i k, gLocInv_symm k j]; ring
  rw [h1, h]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma smoothMetricAt_gLoc_zero : SmoothMetricAt gLoc gLocInv 0 where
  smooth_g i j := by
    unfold gLoc
    refine (ContDiffAt.sum fun a _ =>
      (contDiffAt_const.mul (contDiffAt_mcMat zero_mem_orthoSet a i)).mul
        (contDiffAt_mcMat zero_mem_orthoSet a j)).of_le (WithTop.coe_le_coe.mpr le_top)
  smooth_gi i j := by
    unfold gLocInv
    refine (ContDiffAt.sum fun a _ =>
      (contDiffAt_const.mul (contDiffAt_mcMatInv zero_mem_orthoSet i a)).mul
        (contDiffAt_mcMatInv zero_mem_orthoSet j a)).of_le (WithTop.coe_le_coe.mpr le_top)
  symm_g := Filter.Eventually.of_forall fun y i j => gLoc_symm i j y
  symm_gi := Filter.Eventually.of_forall fun y i j => gLocInv_symm i j y
  inv_l := by
    filter_upwards [isOpen_orthoSet.mem_nhds zero_mem_orthoSet] with y hy i j
    exact gLocInv_mul_gLoc hy i j
  inv_r := by
    filter_upwards [isOpen_orthoSet.mem_nhds zero_mem_orthoSet] with y hy i j
    exact gLoc_mul_gLocInv hy i j

/-! Exact 0th, 1st, and 2nd derivatives of mcMat and gLoc at 0, reduced to Q-arithmetic! -/

lemma pderiv2_mul {n m : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pderiv n (pderiv m (fun y => f y * g y)) x =
      pderiv n (pderiv m f) x * g x + pderiv m f x * pderiv n g x +
      pderiv n f x * pderiv m g x + f x * pderiv n (pderiv m g) x := by
  have hfev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hgev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have heq : pderiv m (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => pderiv m f y * g y + f y * pderiv m g y := by
    filter_upwards [hfev, hgev] with y hfy hgy
    exact pderiv_mul hfy hgy
  rw [pderiv_congr_nhds heq]
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
  have hdpf : DifferentiableAt ℝ (pderiv m f) x :=
    (contDiffAt_pderiv hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  have hdpg : DifferentiableAt ℝ (pderiv m g) x :=
    (contDiffAt_pderiv hg (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  rw [pderiv_add (hdpf.fun_mul hdg) (hdf.fun_mul hdpg)]
  rw [pderiv_mul hdpf hdg, pderiv_mul hdf hdpg]
  ring

lemma pderiv2_orthoW_zero (n m : Fin 4) :
    pderiv n (pderiv m orthoW) 0 = if n = m ∧ m ≠ 3 then -1 else 0 := by
  have heq : pderiv m orthoW =ᶠ[𝓝 (0 : E4)]
      fun y => if m = 3 then 0 else - y m / orthoW y := by
    filter_upwards [isOpen_orthoSet.mem_nhds zero_mem_orthoSet] with y hy
    exact pderiv_orthoW hy m
  rw [pderiv_congr_nhds heq]
  by_cases hm : m = 3
  · simp [hm, pderiv_const]
  · simp only [hm, ↓reduceIte, ne_eq, not_false_eq_true, and_true]
    have hnum : DifferentiableAt ℝ (fun y : E4 => - y m) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.neg
    have hden : DifferentiableAt ℝ orthoW 0 :=
      (contDiffAt_orthoW zero_mem_orthoSet).differentiableAt (by simp)
    have hinv : DifferentiableAt ℝ (fun y : E4 => (orthoW y)⁻¹) 0 :=
      hden.inv (ne_of_gt (orthoW_pos zero_mem_orthoSet))
    have hrew : (fun y : E4 => - y m / orthoW y) = fun y => (- y m) * (orthoW y)⁻¹ := by
      funext y; rw [div_eq_mul_inv]
    rw [hrew, pderiv_mul hnum hinv]
    have hneg : pderiv n (fun y : E4 => - y m) 0 = -(if m = n then 1 else 0) := by
      have h := (((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt (x := (0 : E4))).neg).fderiv
      change (fderiv ℝ (fun y : E4 => - (EuclideanSpace.proj (𝕜 := ℝ) m y)) 0) (eBasis n) = _
      have hfun : (fun y : E4 => - (EuclideanSpace.proj (𝕜 := ℝ) m y)) = -(EuclideanSpace.proj (𝕜 := ℝ) m) := rfl
      rw [hfun, h]
      simp [eBasis_apply]
    rw [hneg]
    have hw0 : orthoW 0 = 1 := by simp [orthoW, rSq3]
    simp only [PiLp.zero_apply, neg_zero, zero_mul, add_zero, hw0, inv_one, mul_one]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, Ne.symm hnm]

lemma pderiv_inv_orthoC {x : E4} (hx : x ∈ orthoSet) (m : Fin 4) :
    pderiv m (fun y => 1 / orthoC y) x = if m = 3 then x 3 / orthoC x ^ 3 else 0 := by
  have hC := (contDiffAt_orthoC hx).differentiableAt (by simp)
  have hcne : orthoC x ≠ 0 := ne_of_gt (orthoC_pos hx)
  have hinv := ((hasDerivAt_inv hcne).hasFDerivAt.comp x hC.hasFDerivAt).fderiv
  have hrew : (fun y : E4 => 1 / orthoC y) = Inv.inv ∘ orthoC := by
    funext y; simp [one_div]
  rw [hrew, pderiv, hinv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  change pderiv m orthoC x * -(orthoC x ^ 2)⁻¹ = _
  rw [pderiv_orthoC hx m]
  split_ifs
  · field_simp [hcne]
  · ring

lemma pderiv2_inv_orthoC_zero (n m : Fin 4) :
    pderiv n (pderiv m (fun y => 1 / orthoC y)) 0 = if n = 3 ∧ m = 3 then 1 else 0 := by
  have heq : pderiv m (fun y => 1 / orthoC y) =ᶠ[𝓝 (0 : E4)]
      fun y => if m = 3 then y 3 / orthoC y ^ 3 else 0 := by
    filter_upwards [isOpen_orthoSet.mem_nhds zero_mem_orthoSet] with y hy
    exact pderiv_inv_orthoC hy m
  rw [pderiv_congr_nhds heq]
  by_cases hm : m = 3
  · simp only [hm, ↓reduceIte, and_true]
    have hnum : DifferentiableAt ℝ (fun y : E4 => y 3) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 3).differentiableAt
    have hden : DifferentiableAt ℝ (fun y : E4 => (orthoC y ^ 3)⁻¹) 0 :=
      ((contDiffAt_orthoC zero_mem_orthoSet).differentiableAt (by simp)).pow 3 |>.inv
        (pow_ne_zero 3 (ne_of_gt (orthoC_pos zero_mem_orthoSet)))
    have hrew : (fun y : E4 => y 3 / orthoC y ^ 3) = fun y => y 3 * (orthoC y ^ 3)⁻¹ := by
      funext y; rw [div_eq_mul_inv]
    rw [hrew, pderiv_mul hnum hden, pderiv_coord n 3 0]
    have hc0 : orthoC 0 = 1 := by simp [orthoC]
    simp only [PiLp.zero_apply, zero_mul, add_zero, hc0, one_pow, inv_one, mul_one]
    by_cases hn : n = 3
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  · simp [hm, pderiv_const]

lemma pderiv_mul_div_orthoW_zero (a b m : Fin 4) :
    pderiv m (fun y => y a * y b / orthoW y) 0 = 0 := by
  have ha : DifferentiableAt ℝ (fun y : E4 => y a) 0 := (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt
  have hb : DifferentiableAt ℝ (fun y : E4 => y b) 0 := (EuclideanSpace.proj (𝕜 := ℝ) b).differentiableAt
  have hw : DifferentiableAt ℝ (fun y : E4 => (orthoW y)⁻¹) 0 :=
    ((contDiffAt_orthoW zero_mem_orthoSet).differentiableAt (by simp)).inv
      (ne_of_gt (orthoW_pos zero_mem_orthoSet))
  have hrew : (fun y : E4 => y a * y b / orthoW y) = fun y => (y a * y b) * (orthoW y)⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [hrew, pderiv_mul (ha.fun_mul hb) hw, pderiv_mul ha hb]
  simp

lemma pderiv2_mul_div_orthoW_zero (a b n m : Fin 4) :
    pderiv n (pderiv m (fun y => y a * y b / orthoW y)) 0 =
      (if n = a ∧ m = b then 1 else 0) + (if n = b ∧ m = a then 1 else 0) := by
  have ha2 : ContDiffAt ℝ 2 (fun y : E4 => y a) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hb2 : ContDiffAt ℝ 2 (fun y : E4 => y b) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff (n := ∞)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : ContDiffAt ℝ 2 (fun y : E4 => y a * y b) 0 := ha2.mul hb2
  have h2 : ContDiffAt ℝ 2 (fun y : E4 => (orthoW y)⁻¹) 0 :=
    ((contDiffAt_orthoW zero_mem_orthoSet).inv (ne_of_gt (orthoW_pos zero_mem_orthoSet))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hrew : (fun y : E4 => y a * y b / orthoW y) = fun y => (y a * y b) * (orthoW y)⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [hrew, pderiv2_mul h1 h2, pderiv2_mul ha2 hb2]
  have hda : DifferentiableAt ℝ (fun y : E4 => y a) 0 := ha2.differentiableAt (by simp)
  have hdb : DifferentiableAt ℝ (fun y : E4 => y b) 0 := hb2.differentiableAt (by simp)
  have hpd2 : ∀ k p q : Fin 4, pderiv p (pderiv q (fun y : E4 => y k)) 0 = 0 := by
    intro k p q
    have heq : pderiv q (fun y : E4 => y k) = fun _ => (if k = q then (1 : ℝ) else 0) := by
      funext y; exact pderiv_coord q k y
    rw [heq, pderiv_const]
  rw [hpd2 a n m, hpd2 b n m, pderiv_mul hda hdb, pderiv_mul hda hdb]
  have hw0 : orthoW 0 = 1 := by simp [orthoW, rSq3]
  simp only [PiLp.zero_apply, pderiv_coord, zero_mul, mul_zero, add_zero, zero_add, hw0, inv_one, mul_one]
  by_cases hna : n = a <;> by_cases hmb : m = b <;> by_cases hnb : n = b <;>
    by_cases hma : m = a <;> by_cases hab : a = b <;>
    simp_all [Ne.symm]

/-- Rational tables for 0th, 1st, and 2nd derivatives of mcMat at 0. -/
def mcMat0Q (a j : Fin 4) : ℚ := if a = j then 1 else 0

def mcMat1Q (m a j : Fin 4) : ℚ :=
  match a, j with
  | 0, 1 => if m = 2 then 1 else 0
  | 0, 2 => if m = 1 then -1 else 0
  | 1, 0 => if m = 2 then -1 else 0
  | 1, 2 => if m = 0 then 1 else 0
  | 2, 0 => if m = 1 then 1 else 0
  | 2, 1 => if m = 0 then -1 else 0
  | _, _ => 0

def mcMat2Q (n m a j : Fin 4) : ℚ :=
  match a, j with
  | 0, 0 => (if n = m ∧ m ≠ 3 then -1 else 0) + (if n = 0 ∧ m = 0 then 2 else 0)
  | 0, 1 => (if n = 0 ∧ m = 1 then 1 else 0) + (if n = 1 ∧ m = 0 then 1 else 0)
  | 0, 2 => (if n = 0 ∧ m = 2 then 1 else 0) + (if n = 2 ∧ m = 0 then 1 else 0)
  | 1, 0 => (if n = 1 ∧ m = 0 then 1 else 0) + (if n = 0 ∧ m = 1 then 1 else 0)
  | 1, 1 => (if n = m ∧ m ≠ 3 then -1 else 0) + (if n = 1 ∧ m = 1 then 2 else 0)
  | 1, 2 => (if n = 1 ∧ m = 2 then 1 else 0) + (if n = 2 ∧ m = 1 then 1 else 0)
  | 2, 0 => (if n = 2 ∧ m = 0 then 1 else 0) + (if n = 0 ∧ m = 2 then 1 else 0)
  | 2, 1 => (if n = 2 ∧ m = 1 then 1 else 0) + (if n = 1 ∧ m = 2 then 1 else 0)
  | 2, 2 => (if n = m ∧ m ≠ 3 then -1 else 0) + (if n = 2 ∧ m = 2 then 2 else 0)
  | 3, 3 => if n = 3 ∧ m = 3 then 1 else 0
  | _, _ => 0

lemma mcMat_zero (a j : Fin 4) : mcMat a j 0 = (mcMat0Q a j : ℝ) := by
  fin_cases a <;> fin_cases j <;> simp [mcMat, mcMat0Q, orthoW, orthoC, rSq3]

lemma pderiv_mcMat_zero (m a j : Fin 4) : pderiv m (mcMat a j) 0 = (mcMat1Q m a j : ℝ) := by
  have hwd : DifferentiableAt ℝ orthoW 0 := (contDiffAt_orthoW zero_mem_orthoSet).differentiableAt (by simp)
  have hcd : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : E4 => y k) 0 :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt
  have hqd : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y : E4 => y p * y q / orthoW y) 0 := by
    intro p q
    have h1 : ContDiffAt ℝ ∞ (fun y : E4 => y p) 0 :=
      show ContDiffAt ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) p) 0 from
        (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : E4 => y q) 0 :=
      show ContDiffAt ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) q) 0 from
        (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.contDiffAt
    exact ((h1.mul h2).div (contDiffAt_orthoW zero_mem_orthoSet)
      (ne_of_gt (orthoW_pos zero_mem_orthoSet))).differentiableAt (by simp)
  have hw0 : pderiv m orthoW 0 = 0 := by
    rw [pderiv_orthoW zero_mem_orthoSet m]; simp
  have hc0 : pderiv m (fun y => 1 / orthoC y) 0 = 0 := by
    rw [pderiv_inv_orthoC zero_mem_orthoSet m]; simp
  have hneg : ∀ k : Fin 4, pderiv m (fun y : E4 => - y k) 0 = -(if k = m then 1 else 0) := by
    intro k
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := (0 : E4))).neg).fderiv
    have hfun : (fun y : E4 => -(EuclideanSpace.proj (𝕜 := ℝ) k y)) = -(EuclideanSpace.proj (𝕜 := ℝ) k) := rfl
    change (fderiv ℝ (fun y : E4 => -(EuclideanSpace.proj (𝕜 := ℝ) k y)) 0) (eBasis m) = _
    rw [hfun, h]
    simp [eBasis_apply]
  have hcd_neg : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : E4 => - y k) 0 :=
    fun k => (hcd k).fun_neg
  change pderiv m (fun y => mcMat a j y) 0 = (mcMat1Q m a j : ℝ)
  fin_cases a <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mcMat, mcMat1Q]
  · rw [pderiv_add hwd (hqd 0 0), hw0, pderiv_mul_div_orthoW_zero]; simp
  · rw [pderiv_add (hcd 2) (hqd 0 1), pderiv_coord, pderiv_mul_div_orthoW_zero]; fin_cases m <;> simp
  · rw [pderiv_add (hcd_neg 1) (hqd 0 2), hneg 1, pderiv_mul_div_orthoW_zero]; fin_cases m <;> simp
  · rw [pderiv_const]; simp
  · rw [pderiv_add (hcd_neg 2) (hqd 1 0), hneg 2, pderiv_mul_div_orthoW_zero]; fin_cases m <;> simp
  · rw [pderiv_add hwd (hqd 1 1), hw0, pderiv_mul_div_orthoW_zero]; simp
  · rw [pderiv_add (hcd 0) (hqd 1 2), pderiv_coord, pderiv_mul_div_orthoW_zero]; fin_cases m <;> simp
  · rw [pderiv_const]; simp
  · rw [pderiv_add (hcd 1) (hqd 2 0), pderiv_coord, pderiv_mul_div_orthoW_zero]; fin_cases m <;> simp
  · rw [pderiv_add (hcd_neg 0) (hqd 2 1), hneg 0, pderiv_mul_div_orthoW_zero]; fin_cases m <;> simp
  · rw [pderiv_add hwd (hqd 2 2), hw0, pderiv_mul_div_orthoW_zero]; simp
  · rw [pderiv_const]; simp
  · rw [pderiv_const]; simp
  · rw [pderiv_const]; simp
  · rw [pderiv_const]; simp
  · rw [hc0]; simp

lemma pderiv2_add {n m : Fin 4} {f g : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pderiv n (pderiv m (fun y => f y + g y)) x =
      pderiv n (pderiv m f) x + pderiv n (pderiv m g) x := by
  have heq : pderiv m (fun y => f y + g y) =ᶠ[𝓝 x] fun y => pderiv m f y + pderiv m g y := by
    filter_upwards [(hf.eventually (by simp)), (hg.eventually (by simp))] with y hfy hgy
    exact pderiv_add (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp))
  rw [pderiv_congr_nhds heq]
  exact pderiv_add
    ((contDiffAt_pderiv hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp))
    ((contDiffAt_pderiv hg (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp))

lemma pderiv2_mcMat_zero (n m a j : Fin 4) :
    pderiv n (pderiv m (mcMat a j)) 0 = (mcMat2Q n m a j : ℝ) := by
  have hw2 : ContDiffAt ℝ 2 orthoW 0 :=
    (contDiffAt_orthoW zero_mem_orthoSet).of_le (WithTop.coe_le_coe.mpr le_top)
  have hc2 : ∀ k : Fin 4, ContDiffAt ℝ 2 (fun y : E4 => y k) 0 :=
    fun k => ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hq2 : ∀ p q : Fin 4, ContDiffAt ℝ 2 (fun y : E4 => y p * y q / orthoW y) 0 := fun p q =>
    ((hc2 p).mul (hc2 q)).div hw2 (ne_of_gt (orthoW_pos zero_mem_orthoSet))
  have hlin0 : ∀ k : Fin 4, pderiv n (pderiv m (fun y : E4 => y k)) 0 = 0 := by
    intro k
    have heq : pderiv m (fun y : E4 => y k) = fun _ => (if k = m then (1 : ℝ) else 0) := by
      funext y; exact pderiv_coord m k y
    rw [heq, pderiv_const]
  have hneg0 : ∀ k : Fin 4, pderiv n (pderiv m (fun y : E4 => - y k)) 0 = 0 := by
    intro k
    have heq : pderiv m (fun y : E4 => - y k) = fun _ => -(if k = m then (1 : ℝ) else 0) := by
      funext y
      have h := (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := y)).neg).fderiv
      have hfun : (fun z : E4 => - (EuclideanSpace.proj (𝕜 := ℝ) k z)) = -(EuclideanSpace.proj (𝕜 := ℝ) k) := rfl
      change (fderiv ℝ (fun z : E4 => - (EuclideanSpace.proj (𝕜 := ℝ) k z)) y) (eBasis m) = _
      rw [hfun, h]
      simp [eBasis_apply]
    rw [heq, pderiv_const]
  have hconst0 : pderiv n (pderiv m (fun _ : E4 => (0 : ℝ))) 0 = 0 := by
    have heq : pderiv m (fun _ : E4 => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      funext y; exact pderiv_const m 0 y
    rw [heq, pderiv_const]
  change pderiv n (pderiv m (fun y => mcMat a j y)) 0 = (mcMat2Q n m a j : ℝ)
  fin_cases a <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mcMat, mcMat2Q]
  · rw [pderiv2_add hw2 (hq2 0 0), pderiv2_orthoW_zero, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [pderiv2_add (hc2 2) (hq2 0 1), hlin0 2, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [pderiv2_add (hc2 1).neg (hq2 0 2), hneg0 1, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [hconst0]; norm_num
  · rw [pderiv2_add (hc2 2).neg (hq2 1 0), hneg0 2, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [pderiv2_add hw2 (hq2 1 1), pderiv2_orthoW_zero, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [pderiv2_add (hc2 0) (hq2 1 2), hlin0 0, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [hconst0]; norm_num
  · rw [pderiv2_add (hc2 1) (hq2 2 0), hlin0 1, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [pderiv2_add (hc2 0).neg (hq2 2 1), hneg0 0, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [pderiv2_add hw2 (hq2 2 2), pderiv2_orthoW_zero, pderiv2_mul_div_orthoW_zero]
    push_cast; split_ifs <;> norm_num
  · rw [hconst0]; norm_num
  · rw [hconst0]; norm_num
  · rw [hconst0]; norm_num
  · rw [hconst0]; norm_num
  · rw [pderiv2_inv_orthoC_zero]
    push_cast; split_ifs <;> norm_num

/-- Pure rational versions of gLoc, gLocInv, their derivatives, Christoffel, and Ricci at 0. -/
def gLoc0Q (i j : Fin 4) : ℚ := if i = j then diagWQ i else 0
def gLocInv0Q (i j : Fin 4) : ℚ := if i = j then diagWInvQ i else 0

def gLoc1Q (m i j : Fin 4) : ℚ :=
  ∑ a : Fin 4, diagWQ a * (mcMat1Q m a i * mcMat0Q a j + mcMat0Q a i * mcMat1Q m a j)

def gLocInv1Q (m i j : Fin 4) : ℚ :=
  - ∑ a : Fin 4, ∑ b : Fin 4, gLocInv0Q i a * gLoc1Q m a b * gLocInv0Q b j

def gLoc2Q (n m i j : Fin 4) : ℚ :=
  ∑ a : Fin 4, diagWQ a *
    (mcMat2Q n m a i * mcMat0Q a j + mcMat1Q m a i * mcMat1Q n a j +
     mcMat1Q n a i * mcMat1Q m a j + mcMat0Q a i * mcMat2Q n m a j)

def christoffel0Q (k i j : Fin 4) : ℚ :=
  (1 / 2 : ℚ) * ∑ l : Fin 4, gLocInv0Q k l * (gLoc1Q i j l + gLoc1Q j i l - gLoc1Q l i j)

def dChristoffel0Q (m k i j : Fin 4) : ℚ :=
  (1 / 2 : ℚ) * ∑ l : Fin 4,
    (gLocInv1Q m k l * (gLoc1Q i j l + gLoc1Q j i l - gLoc1Q l i j) +
     gLocInv0Q k l * (gLoc2Q m i j l + gLoc2Q m j i l - gLoc2Q m l i j))

def riemCurv0Q (l k i j : Fin 4) : ℚ :=
  dChristoffel0Q i l j k - dChristoffel0Q j l i k +
  ∑ m : Fin 4, (christoffel0Q l i m * christoffel0Q m j k -
                christoffel0Q l j m * christoffel0Q m i k)

def ricci0Q (j k : Fin 4) : ℚ :=
  ∑ i : Fin 4, riemCurv0Q i k i j

def ricciDiagQ : Fin 4 → ℚ
  | 0 => -3 / 4
  | 1 => -5 / 2
  | 2 => 15
  | 3 => 0

def ricciDiag (i : Fin 4) : ℝ := (ricciDiagQ i : ℝ)

def gLoc1Q_val (m i j : Fin 4) : ℚ :=
  match m, i, j with
  | 0, 1, 2 => -2
  | 0, 2, 1 => -2
  | 1, 0, 2 => 3
  | 1, 2, 0 => 3
  | 2, 0, 1 => -1
  | 2, 1, 0 => -1
  | _, _, _ => 0

lemma gLoc1Q_eq (m i j : Fin 4) : gLoc1Q m i j = gLoc1Q_val m i j := by
  have h1 : gLoc1Q m i j = diagWQ j * mcMat1Q m j i + diagWQ i * mcMat1Q m i j := by
    unfold gLoc1Q mcMat0Q
    simp [mul_add, Finset.sum_add_distrib]
  rw [h1]; clear h1
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [diagWQ, mcMat1Q, gLoc1Q_val] <;> norm_num

lemma gLocInv1Q_eq (m i j : Fin 4) :
    gLocInv1Q m i j = -(diagWInvQ i * gLoc1Q_val m i j * diagWInvQ j) := by
  unfold gLocInv1Q gLocInv0Q
  simp only [gLoc1Q_eq, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

def christoffel0Q_val (k i j : Fin 4) : ℚ :=
  match k, i, j with
  | 0, 1, 2 => 2
  | 0, 2, 1 => 2
  | 1, 0, 2 => -3 / 2
  | 1, 2, 0 => -3 / 2
  | 2, 0, 1 => 1 / 4
  | 2, 1, 0 => 1 / 4
  | _, _, _ => 0

lemma christoffel0Q_eq (k i j : Fin 4) : christoffel0Q k i j = christoffel0Q_val k i j := by
  have h1 : christoffel0Q k i j =
      (1 / 2 : ℚ) * diagWInvQ k * (gLoc1Q_val i j k + gLoc1Q_val j i k - gLoc1Q_val k i j) := by
    unfold christoffel0Q gLocInv0Q
    simp only [gLoc1Q_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [h1]; clear h1
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [diagWInvQ, gLoc1Q_val, christoffel0Q_val] <;> norm_num

def gLoc2Q_fast (n m i j : Fin 4) : ℚ :=
  diagWQ j * mcMat2Q n m j i + diagWQ i * mcMat2Q n m i j +
  (diagWQ 0 * (mcMat1Q m 0 i * mcMat1Q n 0 j + mcMat1Q n 0 i * mcMat1Q m 0 j) +
   diagWQ 1 * (mcMat1Q m 1 i * mcMat1Q n 1 j + mcMat1Q n 1 i * mcMat1Q m 1 j) +
   diagWQ 2 * (mcMat1Q m 2 i * mcMat1Q n 2 j + mcMat1Q n 2 i * mcMat1Q m 2 j))

lemma gLoc2Q_eq (n m i j : Fin 4) : gLoc2Q n m i j = gLoc2Q_fast n m i j := by
  unfold gLoc2Q gLoc2Q_fast
  have hsum : ∀ (f : Fin 4 → ℚ), ∑ a : Fin 4, f a = f 0 + f 1 + f 2 + f 3 := by
    intro f; simp [Fin.sum_univ_four]
  have hmc3 : ∀ p k : Fin 4, mcMat1Q p 3 k = 0 := by
    intro p k; fin_cases k <;> rfl
  have h1 : ∑ a : Fin 4, diagWQ a * (mcMat2Q n m a i * mcMat0Q a j) = diagWQ j * mcMat2Q n m j i := by
    simp [mcMat0Q]
  have h2 : ∑ a : Fin 4, diagWQ a * (mcMat0Q a i * mcMat2Q n m a j) = diagWQ i * mcMat2Q n m i j := by
    simp [mcMat0Q]
  calc
    ∑ a : Fin 4, diagWQ a *
        (mcMat2Q n m a i * mcMat0Q a j + mcMat1Q m a i * mcMat1Q n a j +
         mcMat1Q n a i * mcMat1Q m a j + mcMat0Q a i * mcMat2Q n m a j)
        = (∑ a : Fin 4, diagWQ a * (mcMat2Q n m a i * mcMat0Q a j)) +
          (∑ a : Fin 4, diagWQ a * (mcMat0Q a i * mcMat2Q n m a j)) +
          (∑ a : Fin 4, diagWQ a * (mcMat1Q m a i * mcMat1Q n a j + mcMat1Q n a i * mcMat1Q m a j)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = diagWQ j * mcMat2Q n m j i + diagWQ i * mcMat2Q n m i j +
        (diagWQ 0 * (mcMat1Q m 0 i * mcMat1Q n 0 j + mcMat1Q n 0 i * mcMat1Q m 0 j) +
         diagWQ 1 * (mcMat1Q m 1 i * mcMat1Q n 1 j + mcMat1Q n 1 i * mcMat1Q m 1 j) +
         diagWQ 2 * (mcMat1Q m 2 i * mcMat1Q n 2 j + mcMat1Q n 2 i * mcMat1Q m 2 j)) := by
          rw [h1, h2, hsum]
          simp [hmc3]

def sum4Q (f : Fin 4 → ℚ) : ℚ := f 0 + f 1 + f 2 + f 3

lemma sum4Q_eq (f : Fin 4 → ℚ) : ∑ i : Fin 4, f i = sum4Q f := by
  simp [sum4Q, Fin.sum_univ_four]

def dChristoffel0Q_fast (m k i j : Fin 4) : ℚ :=
  (1 / 2 : ℚ) *
    (sum4Q (fun l => -(diagWInvQ k * gLoc1Q_val m k l * diagWInvQ l) *
        (gLoc1Q_val i j l + gLoc1Q_val j i l - gLoc1Q_val l i j)) +
     diagWInvQ k * (gLoc2Q_fast m i j k + gLoc2Q_fast m j i k - gLoc2Q_fast m k i j))

lemma dChristoffel0Q_eq (m k i j : Fin 4) :
    dChristoffel0Q m k i j = dChristoffel0Q_fast m k i j := by
  unfold dChristoffel0Q dChristoffel0Q_fast
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← sum4Q_eq]
    refine Finset.sum_congr rfl fun l _ => by rw [gLocInv1Q_eq, gLoc1Q_eq, gLoc1Q_eq, gLoc1Q_eq]
  · simp [gLocInv0Q, gLoc2Q_eq]

def ricci0Q_fast (j k : Fin 4) : ℚ :=
  sum4Q fun i =>
    dChristoffel0Q_fast i i j k - dChristoffel0Q_fast j i i k +
    sum4Q fun m =>
      christoffel0Q_val i i m * christoffel0Q_val m j k -
      christoffel0Q_val i j m * christoffel0Q_val m i k

lemma ricci0Q_row0 (k : Fin 4) : ricci0Q_fast 0 k = if (0 : Fin 4) = k then ricciDiagQ 0 else 0 := by
  fin_cases k <;>
    simp [ricci0Q_fast, dChristoffel0Q_fast, sum4Q, gLoc2Q_fast, christoffel0Q_val,
      gLoc1Q_val, mcMat1Q, mcMat2Q, diagWQ, diagWInvQ, ricciDiagQ] <;> norm_num

lemma ricci0Q_row1 (k : Fin 4) : ricci0Q_fast 1 k = if (1 : Fin 4) = k then ricciDiagQ 1 else 0 := by
  fin_cases k <;>
    simp [ricci0Q_fast, dChristoffel0Q_fast, sum4Q, gLoc2Q_fast, christoffel0Q_val,
      gLoc1Q_val, mcMat1Q, mcMat2Q, diagWQ, diagWInvQ, ricciDiagQ] <;> norm_num

lemma ricci0Q_row2 (k : Fin 4) : ricci0Q_fast 2 k = if (2 : Fin 4) = k then ricciDiagQ 2 else 0 := by
  fin_cases k <;>
    simp [ricci0Q_fast, dChristoffel0Q_fast, sum4Q, gLoc2Q_fast, christoffel0Q_val,
      gLoc1Q_val, mcMat1Q, mcMat2Q, diagWQ, diagWInvQ, ricciDiagQ] <;> norm_num

lemma ricci0Q_row3 (k : Fin 4) : ricci0Q_fast 3 k = if (3 : Fin 4) = k then ricciDiagQ 3 else 0 := by
  fin_cases k <;>
    simp [ricci0Q_fast, dChristoffel0Q_fast, sum4Q, gLoc2Q_fast, christoffel0Q_val,
      gLoc1Q_val, mcMat1Q, mcMat2Q, diagWQ, diagWInvQ, ricciDiagQ] <;> norm_num

lemma ricci0Q_eq (j k : Fin 4) : ricci0Q j k = if j = k then ricciDiagQ j else 0 := by
  have h1 : ricci0Q j k = ricci0Q_fast j k := by
    unfold ricci0Q riemCurv0Q ricci0Q_fast
    rw [sum4Q_eq]
    congr 1; funext i
    rw [dChristoffel0Q_eq, dChristoffel0Q_eq, sum4Q_eq]
    congr 1; congr 1; funext m
    rw [christoffel0Q_eq, christoffel0Q_eq, christoffel0Q_eq, christoffel0Q_eq]
  rw [h1]
  fin_cases j
  · exact ricci0Q_row0 k
  · exact ricci0Q_row1 k
  · exact ricci0Q_row2 k
  · exact ricci0Q_row3 k

lemma gLoc_zero (i j : Fin 4) : gLoc i j 0 = (gLoc0Q i j : ℝ) := by
  unfold gLoc gLoc0Q
  simp only [mcMat_zero, mcMat0Q, diagW]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, diagWQ]

lemma gLocInv_zero (i j : Fin 4) : gLocInv i j 0 = (gLocInv0Q i j : ℝ) := by
  unfold gLocInv gLocInv0Q
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, mcMatInv, diagWInv, diagWInvQ, orthoW, orthoC, rSq3]

lemma pderiv_gLoc_zero (m i j : Fin 4) : pderiv m (gLoc i j) 0 = (gLoc1Q m i j : ℝ) := by
  have hd : ∀ a k, DifferentiableAt ℝ (mcMat a k) 0 :=
    fun a k => (contDiffAt_mcMat zero_mem_orthoSet a k).differentiableAt (by simp)
  unfold gLoc gLoc1Q
  rw [pderiv_sum Finset.univ (fun a _ => (differentiableAt_const (diagW a)).fun_mul (hd a i) |>.fun_mul (hd a j))]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrew : (fun y => diagW a * mcMat a i y * mcMat a j y) =
      fun y => diagW a * (mcMat a i y * mcMat a j y) := by funext y; ring
  rw [hrew, pderiv_const_mul (diagW a) ((hd a i).fun_mul (hd a j)),
    pderiv_mul (hd a i) (hd a j), mcMat_zero, mcMat_zero, pderiv_mcMat_zero, pderiv_mcMat_zero]
  simp [diagW]

lemma pderiv_gLocInv_zero (m i j : Fin 4) : pderiv m (gLocInv i j) 0 = (gLocInv1Q m i j : ℝ) := by
  rw [pderiv_gi_eq smoothMetricAt_gLoc_zero m i j]
  unfold gLocInv1Q
  simp only [gLocInv_zero, pderiv_gLoc_zero]
  push_cast; rfl

lemma pderiv2_gLoc_zero (n m i j : Fin 4) :
    pderiv n (pderiv m (gLoc i j)) 0 = (gLoc2Q n m i j : ℝ) := by
  have hcd : ∀ a k, ContDiffAt ℝ 2 (mcMat a k) 0 :=
    fun a k => (contDiffAt_mcMat zero_mem_orthoSet a k).of_le (WithTop.coe_le_coe.mpr le_top)
  have hev : ∀ a k, ∀ᶠ y in 𝓝 (0 : E4), DifferentiableAt ℝ (mcMat a k) y :=
    fun a k => ((hcd a k).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have heq : pderiv m (gLoc i j) =ᶠ[𝓝 (0 : E4)]
      fun y => ∑ a : Fin 4, diagW a * pderiv m (fun z => mcMat a i z * mcMat a j z) y := by
    have h1 : ∀ᶠ y in 𝓝 (0 : E4), ∀ a : Fin 4, DifferentiableAt ℝ (mcMat a i) y ∧ DifferentiableAt ℝ (mcMat a j) y := by
      rw [Filter.eventually_all]; intro a
      exact (hev a i).and (hev a j)
    filter_upwards [h1] with y hy
    unfold gLoc
    rw [pderiv_sum Finset.univ (fun a _ => ((differentiableAt_const (diagW a)).fun_mul (hy a).1).fun_mul (hy a).2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hrew : (fun z => diagW a * mcMat a i z * mcMat a j z) =
        fun z => diagW a * (mcMat a i z * mcMat a j z) := by funext z; ring
    rw [hrew, pderiv_const_mul (diagW a) ((hy a).1.fun_mul (hy a).2)]
  rw [pderiv_congr_nhds heq]
  have hdiff_p : ∀ a : Fin 4, DifferentiableAt ℝ (pderiv m (fun z => mcMat a i z * mcMat a j z)) 0 :=
    fun a => (contDiffAt_pderiv ((hcd a i).mul (hcd a j)) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  rw [pderiv_sum Finset.univ (fun a _ => (differentiableAt_const (diagW a)).fun_mul (hdiff_p a))]
  unfold gLoc2Q
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pderiv_const_mul (diagW a) (hdiff_p a), pderiv2_mul (hcd a i) (hcd a j)]
  simp only [mcMat_zero, pderiv_mcMat_zero, pderiv2_mcMat_zero, diagW]

lemma christoffel_gLoc_zero (k i j : Fin 4) :
    christoffel gLoc gLocInv k i j 0 = (christoffel0Q k i j : ℝ) := by
  unfold christoffel christoffel0Q
  simp only [gLocInv_zero, pderiv_gLoc_zero]
  push_cast; rfl

lemma pderiv_christoffel_gLoc_zero (m k i j : Fin 4) :
    pderiv m (christoffel gLoc gLocInv k i j) 0 = (dChristoffel0Q m k i j : ℝ) := by
  rw [pderiv_christoffel_eq smoothMetricAt_gLoc_zero m k i j]
  unfold dChristoffel0Q
  simp only [gLocInv_zero, pderiv_gLocInv_zero, pderiv_gLoc_zero, pderiv2_gLoc_zero]
  push_cast; rfl

lemma ricci_gLoc_zero (j k : Fin 4) :
    ricci gLoc gLocInv j k 0 = if j = k then ricciDiag j else 0 := by
  have h1 : ricci gLoc gLocInv j k 0 = (ricci0Q j k : ℝ) := by
    unfold ricci ricci0Q riemCurv riemCurv0Q
    simp only [pderiv_christoffel_gLoc_zero, christoffel_gLoc_zero]
    push_cast; rfl
  rw [h1, ricci0Q_eq j k]
  split_ifs <;> simp [ricciDiag]

/-- Key algebraic rigidity lemma: any 4x4 matrix preserving both g_0 = diag(1,2,4,1)
and Ric_0 = diag(-3/4, -5/2, 15, 0) must be diagonal with diagonal entries in {1, -1}. -/
lemma orthog_ricci_diag_pm_one (J : Fin 4 → Fin 4 → ℝ)
    (hg : ∀ i j : Fin 4, ∑ a : Fin 4, diagW a * J a i * J a j = if i = j then diagW i else 0)
    (hric : ∀ i j : Fin 4, ∑ a : Fin 4, ricciDiag a * J a i * J a j = if i = j then ricciDiag i else 0) :
    (∀ a j : Fin 4, a ≠ j → J a j = 0) ∧ (∀ a : Fin 4, J a a = 1 ∨ J a a = -1) := by
  let lam : Fin 4 → ℝ := ![(-3 : ℝ) / 4, -5 / 4, 15 / 4, 0]
  have hlam : ∀ a : Fin 4, ricciDiag a = diagW a * lam a := by
    intro a; fin_cases a <;> simp [ricciDiag, ricciDiagQ, diagW, diagWQ, lam] <;> norm_num
  have hwpos : ∀ a : Fin 4, diagW a ≠ 0 := by
    intro a; fin_cases a <;> simp [diagW, diagWQ]
  let MJ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a i => J a i
  let MB : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i a => (diagW a / diagW i) * J a i
  have hBJ : MB * MJ = 1 := by
    ext i j
    simp only [MB, MJ, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    have h := hg i j
    have h1 : ∑ a : Fin 4, diagW a / diagW i * J a i * J a j =
        (∑ a : Fin 4, diagW a * J a i * J a j) / diagW i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1, h]
    split_ifs with hij
    · subst hij; exact div_self (hwpos i)
    · exact zero_div _
  have hJB : MJ * MB = 1 := matrix_mul_eq_one_comm hBJ
  let ML : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal lam
  have hBLJ : MB * ML * MJ = ML := by
    ext i j
    simp only [MB, MJ, ML, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h := hric i j
    have h1 : ∑ a : Fin 4, diagW a / diagW i * J a i * lam a * J a j =
        (∑ a : Fin 4, ricciDiag a * J a i * J a j) / diagW i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by rw [hlam a]; ring
    rw [h1, h]
    split_ifs with hij
    · subst hij; rw [hlam i]; field_simp [hwpos i]
    · exact zero_div _
  have hcomm : ML * MJ = MJ * ML := by
    calc
      ML * MJ = (MJ * MB) * (ML * MJ) := by rw [hJB, Matrix.one_mul]
      _ = MJ * (MB * ML * MJ) := by simp only [Matrix.mul_assoc]
      _ = MJ * ML := by rw [hBLJ]
  have hdiag : ∀ a j : Fin 4, a ≠ j → J a j = 0 := by
    intro a j haj
    have heq := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M a j) hcomm
    simp only [ML, MJ, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply] at heq
    have hne : lam a ≠ lam j := by
      fin_cases a <;> fin_cases j <;> simp [lam] at haj ⊢ <;> norm_num
    have h0 : (lam a - lam j) * J a j = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  refine ⟨hdiag, fun a => ?_⟩
  have h := hg a a
  simp only [↓reduceIte] at h
  have hsum : ∑ b : Fin 4, diagW b * J b a * J b a = diagW a * J a a * J a a := by
    rw [Finset.sum_eq_single a]
    · intro b _ hba; rw [hdiag b a hba]; ring
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum] at h
  have hsq : J a a ^ 2 = 1 := by
    have h1 : diagW a * (J a a ^ 2 - 1) = 0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_left (hwpos a)
    linarith
  exact sq_eq_one_iff.mp hsq

/-! ### Part 5: Global isometry rigidity, group isomorphism U2 ≃* G1, and OMA.disproof -/

lemma preservesMetric_trans {g₁ g₂ g₃ : OMA.S_mo_420270.SmoothMetric 4 U2}
    {f₁ f₂ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2}
    (h₁ : OMA.S_mo_420270.PreservesMetric g₁ g₂ f₁)
    (h₂ : OMA.S_mo_420270.PreservesMetric g₂ g₃ f₂) :
    OMA.S_mo_420270.PreservesMetric g₁ g₃ (f₁.trans f₂) := by
  intro x v w
  have hf₁ : HasMFDerivAt (𝓡 4) (𝓡 4) f₁ x (mfderiv (𝓡 4) (𝓡 4) f₁ x) :=
    (f₁.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
  have hf₂ : HasMFDerivAt (𝓡 4) (𝓡 4) f₂ (f₁ x) (mfderiv (𝓡 4) (𝓡 4) f₂ (f₁ x)) :=
    (f₂.contMDiff.mdifferentiable (by simp) (f₁ x)).hasMFDerivAt
  have hcomp := (hf₂.comp x hf₁).mfderiv
  have hv : mfderiv (𝓡 4) (𝓡 4) (f₁.trans f₂) x v =
      mfderiv (𝓡 4) (𝓡 4) f₂ (f₁ x) (mfderiv (𝓡 4) (𝓡 4) f₁ x v) :=
    congrArg (fun L => L v) hcomp
  have hw : mfderiv (𝓡 4) (𝓡 4) (f₁.trans f₂) x w =
      mfderiv (𝓡 4) (𝓡 4) f₂ (f₁ x) (mfderiv (𝓡 4) (𝓡 4) f₁ x w) :=
    congrArg (fun L => L w) hcomp
  change g₃.inner (f₂ (f₁ x)) (mfderiv (𝓡 4) (𝓡 4) (f₁.trans f₂) x v)
      (mfderiv (𝓡 4) (𝓡 4) (f₁.trans f₂) x w) = g₁.inner x v w
  rw [hv, hw, h₂, h₁]

lemma preservesMetric_symm {g₁ g₂ : OMA.S_mo_420270.SmoothMetric 4 U2}
    {f : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2}
    (h : OMA.S_mo_420270.PreservesMetric g₁ g₂ f) :
    OMA.S_mo_420270.PreservesMetric g₂ g₁ f.symm := by
  intro y v w
  have hf₁ : HasMFDerivAt (𝓡 4) (𝓡 4) f.symm y (mfderiv (𝓡 4) (𝓡 4) f.symm y) :=
    (f.symm.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt
  have hf₂ : HasMFDerivAt (𝓡 4) (𝓡 4) f (f.symm y) (mfderiv (𝓡 4) (𝓡 4) f (f.symm y)) :=
    (f.contMDiff.mdifferentiable (by simp) (f.symm y)).hasMFDerivAt
  have hcomp : HasMFDerivAt (𝓡 4) (𝓡 4) (id : U2 → U2) y
      ((mfderiv (𝓡 4) (𝓡 4) f (f.symm y)).comp (mfderiv (𝓡 4) (𝓡 4) f.symm y)) := by
    have h1 := hf₂.comp y hf₁
    have hid : (f ∘ f.symm : U2 → U2) = id := by funext z; exact f.apply_symm_apply z
    rwa [hid] at h1
  have hEq := (hasMFDerivAt_id (I := 𝓡 4) y).mfderiv.symm.trans hcomp.mfderiv
  have hv : v = mfderiv (𝓡 4) (𝓡 4) f (f.symm y) (mfderiv (𝓡 4) (𝓡 4) f.symm y v) :=
    congrArg (fun L => L v) hEq
  have hw : w = mfderiv (𝓡 4) (𝓡 4) f (f.symm y) (mfderiv (𝓡 4) (𝓡 4) f.symm y w) :=
    congrArg (fun L => L w) hEq
  have hy := h (f.symm y) (mfderiv (𝓡 4) (𝓡 4) f.symm y v) (mfderiv (𝓡 4) (𝓡 4) f.symm y w)
  have hfy : f (f.symm y) = y := f.apply_symm_apply y
  have hcast : ∀ (z : U2) (hz : z = y) (v₁ w₁ : TangentSpace (𝓡 4) z),
      (hz ▸ v₁) = v → (hz ▸ w₁) = w → g₂.inner z v₁ w₁ = g₂.inner y v w := by
    intro z hz v₁ w₁ h1 h2; subst hz; subst h1; subst h2; rfl
  rw [← hy]
  refine hcast (f (f.symm y)) hfy _ _ ?_ ?_
  · generalize hfg : f (f.symm y) = z at hfy hv ⊢; subst hfy; exact hv.symm
  · generalize hfg : f (f.symm y) = z at hfy hw ⊢; subst hfy; exact hw.symm

/-- Standard tangent basis at 1 in U2 corresponding to eBasis under mc 1. -/
noncomputable def vOne (j : Fin 4) : TangentSpace (𝓡 4) (1 : U2) :=
  ortho_zero ▸ mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho 0 (eBasis j)

lemma mc_cast_eq {p q : U2} (hpq : p = q) (u : TangentSpace (𝓡 4) p) :
    mc q (hpq ▸ u) = mc p u := by
  subst hpq; rfl

lemma inner_cast_eq {p q : U2} (hpq : p = q) (u v : TangentSpace (𝓡 4) p) :
    g1.inner q (hpq ▸ u) (hpq ▸ v) = g1.inner p u v := by
  subst hpq; rfl

/-- Identification of TangentSpace 𝓘(ℝ, E4) y with E4. -/
def e4TangentEquiv (y : E4) : TangentSpace 𝓘(ℝ, E4) y ≃L[ℝ] E4 :=
  { toFun := fun v => v
    invFun := fun v => v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

/-- Differential of ortho with explicit E4 domain to avoid TangentSpace transparency issues. -/
noncomputable def dOrtho (y : E4) : E4 →L[ℝ] TangentSpace (𝓡 4) (ortho y) :=
  (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho y).comp (e4TangentEquiv y).symm.toContinuousLinearMap

lemma dOrtho_apply (y v : E4) : dOrtho y v = mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho y v := rfl

lemma mc_vOne (j : Fin 4) : mc 1 (vOne j) = eBasis j := by
  apply PiLp.ext
  intro a
  have h := mc_ortho_eBasis zero_mem_orthoSet j a
  rw [mcMat_zero, mcMat0Q] at h
  unfold vOne
  rw [mc_cast_eq ortho_zero, h, eBasis_apply]
  split_ifs <;> simp

lemma tangentOne_eq_sum (v : TangentSpace (𝓡 4) (1 : U2)) :
    v = ∑ j : Fin 4, mc 1 v j • vOne j := by
  apply mc_injective 1
  rw [map_sum]
  simp_rw [map_smul, mc_vOne]
  exact e4_eq_sum_eBasis (mc 1 v)

lemma e4_proj_sum {ι : Type*} (s : Finset ι) (f : ι → E4) (a : Fin 4) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  change (EuclideanSpace.proj (𝕜 := ℝ) a) (∑ i ∈ s, f i) = _
  rw [map_sum]
  rfl

lemma e4_proj_smul (c : ℝ) (v : E4) (a : Fin 4) : (c • v) a = c * v a := rfl

/-- Any global g1-isometry fixing 1 acts diagonally with +-1 signs on mc (φ 1). -/
lemma iso_at_one_mc (φ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2)
    (hφ : OMA.S_mo_420270.PreservesMetric g1 g1 φ) (hφ1 : φ 1 = 1) :
    ∃ ε : Fin 4 → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ (v : TangentSpace (𝓡 4) (1 : U2)) (a : Fin 4),
        mc (φ 1) (mfderiv (𝓡 4) (𝓡 4) φ 1 v) a = ε a * mc 1 v a := by
  let F : E4 → E4 := fun x => orthoInv (φ (ortho x))
  have hF0 : F 0 = 0 := by simp [F, ortho_zero, hφ1, orthoInv_one]
  have hF_smooth : ContDiffAt ℝ ∞ F 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ F 0 :=
      (contMDiff_orthoInv.contMDiffAt).comp 0
        ((φ.contMDiff.contMDiffAt).comp 0 (contMDiffAt_ortho zero_mem_orthoSet))
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hF_ev : ∀ᶠ y in 𝓝 (0 : E4),
      y ∈ orthoSet ∧ φ (ortho y) ∈ orthoU2Set ∧ F y ∈ orthoSet ∧ ortho (F y) = φ (ortho y) := by
    have hcont : ContinuousAt (fun y : E4 => φ (ortho y)) 0 :=
      (φ.contMDiff.continuous.continuousAt).comp (contMDiffAt_ortho zero_mem_orthoSet).continuousAt
    have hmem : φ (ortho 0) ∈ orthoU2Set := by
      rw [ortho_zero, hφ1]; exact one_mem_orthoU2Set
    filter_upwards [isOpen_orthoSet.mem_nhds zero_mem_orthoSet,
      hcont.eventually (isOpen_orthoU2Set.mem_nhds hmem)] with y hy1 hy2
    exact ⟨hy1, hy2, hy2.2.2, ortho_orthoInv hy2⟩
  -- Key helper: pushforward relation for ortho ∘ F =ᶠ φ ∘ ortho at any point y
  have hpush_gen : ∀ {y : E4} (hy1 : y ∈ orthoSet) (hy2 : F y ∈ orthoSet)
      (heq_pt : ortho (F y) = φ (ortho y))
      (heq_fn : (fun z => ortho (F z)) =ᶠ[𝓝 y] (fun z => φ (ortho z)))
      (hFdiff : DifferentiableAt ℝ F y) (k : Fin 4),
      mfderiv (𝓡 4) (𝓡 4) φ (ortho y) (dOrtho y (eBasis k)) =
        heq_pt ▸ ∑ a : Fin 4, pderiv k (fun z => F z a) y • dOrtho (F y) (eBasis a) := by
    intro y hy1 hy2 heq_pt heq_fn hFdiff k
    have hL : HasMFDerivAt 𝓘(ℝ, E4) (𝓡 4) (fun z => ortho (F z)) y
        ((mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho (F y)).comp (fderiv ℝ F y)) :=
      (((contMDiffAt_ortho hy2).mdifferentiableAt (by simp)).hasMFDerivAt).comp y
        hFdiff.hasFDerivAt.hasMFDerivAt
    have hR : HasMFDerivAt 𝓘(ℝ, E4) (𝓡 4) (fun z => φ (ortho z)) y
        ((mfderiv (𝓡 4) (𝓡 4) φ (ortho y)).comp (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho y)) :=
      (φ.contMDiff.mdifferentiable (by simp) (ortho y)).hasMFDerivAt.comp y
        ((contMDiffAt_ortho hy1).mdifferentiableAt (by simp)).hasMFDerivAt
    have hR' : HasMFDerivAt 𝓘(ℝ, E4) (𝓡 4) (fun z => ortho (F z)) y
        (heq_pt.symm ▸ ((mfderiv (𝓡 4) (𝓡 4) φ (ortho y)).comp (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho y))) := by
      have h1 := hR.congr_of_eventuallyEq heq_fn
      generalize hof : ortho (F y) = p at heq_pt h1 ⊢
      generalize hfo : φ (ortho y) = q at heq_pt h1 ⊢
      subst heq_pt
      exact h1
    have hEqD := hL.mfderiv.symm.trans hR'.mfderiv
    have hk := congrArg (fun L => L (eBasis k)) hEqD
    have hcoord : ∀ a : Fin 4, (fderiv ℝ F y (eBasis k)) a = pderiv k (fun z => F z a) y := by
      intro a
      have hc := (((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt (x := F y)).comp y
        hFdiff.hasFDerivAt).fderiv
      exact (congrArg (fun L : E4 →L[ℝ] ℝ => L (eBasis k)) hc).symm
    have hsum : dOrtho (F y) (fderiv ℝ F y (eBasis k)) =
        ∑ a : Fin 4, pderiv k (fun z => F z a) y • dOrtho (F y) (eBasis a) := by
      conv_lhs => rw [e4_eq_sum_eBasis (fderiv ℝ F y (eBasis k))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, hcoord a]
    have hcast_eq : ∀ {p q : U2} (hpq : p = q)
        (L₁ : TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace (𝓡 4) p)
        (L₂ : TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace (𝓡 4) q)
        (w : TangentSpace 𝓘(ℝ, E4) y),
        (L₁ = hpq.symm ▸ L₂) → L₂ w = hpq ▸ L₁ w := by
      intro p q hpq L₁ L₂ w h; subst hpq; subst h; rfl
    have hres := hcast_eq heq_pt _ _ (eBasis k) hEqD
    change mfderiv (𝓡 4) (𝓡 4) φ (ortho y) (dOrtho y (eBasis k)) =
      heq_pt ▸ dOrtho (F y) (fderiv ℝ F y (eBasis k)) at hres
    rw [hres, hsum]
  have hiso : ∀ᶠ y in 𝓝 (0 : E4), ∀ i j : Fin 4,
      gLoc i j y = ∑ a : Fin 4, ∑ b : Fin 4,
        pderiv i (fun z => F z a) y * pderiv j (fun z => F z b) y * gLoc a b (F y) := by
    have hF_diff_ev : ∀ᶠ y in 𝓝 (0 : E4), DifferentiableAt ℝ F y :=
      ((hF_smooth.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun y hy => hy.differentiableAt (by simp)
    filter_upwards [eventually_eventually_nhds.mpr hF_ev, hF_ev, hF_diff_ev] with
      y hy_ev hy hy_Fdiff i j
    have heq_fn : (fun z => ortho (F z)) =ᶠ[𝓝 y] (fun z => φ (ortho z)) :=
      hy_ev.mono fun z hz => hz.2.2.2
    have hpi := hpush_gen hy.1 hy.2.2.1 hy.2.2.2 heq_fn hy_Fdiff i
    have hpj := hpush_gen hy.1 hy.2.2.1 hy.2.2.2 heq_fn hy_Fdiff j
    rw [gLoc_eq_g1 hy.1 i j, ← hφ (ortho y)]
    change g1.inner (φ (ortho y)) (mfderiv (𝓡 4) (𝓡 4) φ (ortho y) (dOrtho y (eBasis i)))
        (mfderiv (𝓡 4) (𝓡 4) φ (ortho y) (dOrtho y (eBasis j))) = _
    have hbilin : ∀ (u v : Fin 4 → ℝ),
        g1.inner (ortho (F y)) (∑ a : Fin 4, u a • dOrtho (F y) (eBasis a))
          (∑ b : Fin 4, v b • dOrtho (F y) (eBasis b)) =
        ∑ a : Fin 4, ∑ b : Fin 4, u a * v b * gLoc a b (F y) := by
      intro u v
      have h1 : g1.inner (ortho (F y)) (∑ a : Fin 4, u a • dOrtho (F y) (eBasis a)) =
          ∑ a : Fin 4, u a • g1.inner (ortho (F y)) (dOrtho (F y) (eBasis a)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul _ _ _
      rw [h1, ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ContinuousLinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul, dOrtho_apply, dOrtho_apply, ← gLoc_eq_g1 hy.2.2.1 a b]
      ring
    rw [hpi, hpj, inner_cast_eq hy.2.2.2, hbilin]
  have hric_pb := ricci_pullback smoothMetricAt_gLoc_zero
    (hF0.symm ▸ smoothMetricAt_gLoc_zero)
    (hF_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) hiso
  let J0 : Fin 4 → Fin 4 → ℝ := fun a i => pderiv i (fun z => F z a) 0
  have hg0 : ∀ i j : Fin 4, ∑ a : Fin 4, diagW a * J0 a i * J0 a j = if i = j then diagW i else 0 := by
    intro i j
    have h := hiso.self_of_nhds i j
    rw [hF0, gLoc_zero] at h
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, J0 a i * J0 b j * gLoc a b 0 =
        ∑ a : Fin 4, diagW a * J0 a i * J0 a j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [gLoc_zero, gLoc0Q, diagW]
      rw [Finset.sum_eq_single a]
      · simp [diagW]; ring
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [← hsum]
    have hrhs : (gLoc0Q i j : ℝ) = if i = j then diagW i else 0 := by
      unfold gLoc0Q diagW; split_ifs <;> simp
    rw [← hrhs]
    exact h.symm
  have hric0 : ∀ i j : Fin 4, ∑ a : Fin 4, ricciDiag a * J0 a i * J0 a j = if i = j then ricciDiag i else 0 := by
    intro i j
    have h := hric_pb i j
    rw [hF0] at h
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, J0 a i * J0 b j * ricci gLoc gLocInv a b 0 =
        ∑ a : Fin 4, ricciDiag a * J0 a i * J0 a j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [ricci_gLoc_zero]
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [← hsum, ← ricci_gLoc_zero i j]
    exact h.symm
  obtain ⟨hdiag, hpm⟩ := orthog_ricci_diag_pm_one J0 hg0 hric0
  refine ⟨fun a => J0 a a, hpm, fun v a => ?_⟩
  have hpush0 : ∀ j : Fin 4, mc (φ 1) (mfderiv (𝓡 4) (𝓡 4) φ 1 (vOne j)) a = J0 a j := by
    intro j
    have hy_ev := (eventually_eventually_nhds.mpr hF_ev).self_of_nhds
    have hFdiff0 : DifferentiableAt ℝ F 0 := hF_smooth.differentiableAt (by simp)
    have heq_fn : (fun z => ortho (F z)) =ᶠ[𝓝 (0 : E4)] (fun z => φ (ortho z)) :=
      hy_ev.mono fun z hz => hz.2.2.2
    have hF0_mem : F 0 ∈ orthoSet := hF0.symm ▸ zero_mem_orthoSet
    have heq_pt : ortho (F 0) = φ (ortho 0) := by rw [hF0, ortho_zero, hφ1]
    have hp := hpush_gen zero_mem_orthoSet hF0_mem heq_pt heq_fn hFdiff0 j
    have hmc_step : mc (φ 1) (mfderiv (𝓡 4) (𝓡 4) φ 1 (vOne j)) =
        mc (φ (ortho 0)) (mfderiv (𝓡 4) (𝓡 4) φ (ortho 0) (dOrtho 0 (eBasis j))) := by
      have hcast_mf : ∀ {p q : U2} (hpq : p = q) (u : TangentSpace (𝓡 4) p),
          mc (φ q) (mfderiv (𝓡 4) (𝓡 4) φ q (hpq ▸ u)) =
            mc (φ p) (mfderiv (𝓡 4) (𝓡 4) φ p u) := by
        intro p q hpq u; subst hpq; rfl
      exact hcast_mf ortho_zero (dOrtho 0 (eBasis j))
    rw [hmc_step, hp, mc_cast_eq heq_pt, map_sum]
    rw [e4_proj_sum]
    have hterm : ∀ b : Fin 4, (mc (ortho (F 0)) (J0 b j • dOrtho (F 0) (eBasis b))) a =
        if a = b then J0 a j else 0 := by
      intro b
      rw [map_smul, e4_proj_smul]
      have hmc_b : (mc (ortho (F 0)) (dOrtho (F 0) (eBasis b))) a = if a = b then 1 else 0 := by
        have h := mc_ortho_eBasis hF0_mem b a
        rw [dOrtho_apply, h, hF0, mcMat_zero, mcMat0Q]
        split_ifs <;> simp
      rw [hmc_b]
      split_ifs with hab
      · subst hab; ring
      · ring
    have hterm' : ∀ b : Fin 4, (mc (ortho (F 0)) (pderiv j (fun z => F z b) 0 • dOrtho (F 0) (eBasis b))) a =
        if a = b then J0 a j else 0 := hterm
    simp_rw [hterm']
    simp
  conv_lhs => rw [tangentOne_eq_sum v]
  rw [map_sum, map_sum, e4_proj_sum]
  have hterm : ∀ j : Fin 4, (mc (φ 1) (mfderiv (𝓡 4) (𝓡 4) φ 1 (mc 1 v j • vOne j))) a =
      mc 1 v j * J0 a j := by
    intro j
    rw [map_smul, map_smul, e4_proj_smul, hpush0 j]
  simp_rw [hterm]
  rw [Finset.sum_eq_single a]
  · ring
  · intro j _ hja; rw [hdiag a j (Ne.symm hja)]; ring
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Left-invariant tangent frame at x in U2 corresponding to eBasis under mc x. -/
noncomputable def vFrame (x : U2) (a : Fin 4) : TangentSpace (𝓡 4) x :=
  (show g1Left ⟨x.q, x.z⟩ 1 = x by
    apply U2.ext
    · apply Subtype.ext; change qMul x.q.1 qOne = x.q.1; exact qMul_one _
    · change x.z * 1 = x.z; exact mul_one _) ▸
  mfderiv (𝓡 4) (𝓡 4) (g1Left ⟨x.q, x.z⟩) 1 (vOne a)

lemma mc_vFrame (x : U2) (a : Fin 4) : mc x (vFrame x a) = eBasis a := by
  have h1 : g1Left ⟨x.q, x.z⟩ 1 = x := by
    apply U2.ext
    · apply Subtype.ext; change qMul x.q.1 qOne = x.q.1; exact qMul_one _
    · change x.z * 1 = x.z; exact mul_one _
  unfold vFrame
  rw [mc_cast_eq h1, mc_g1Left, mc_vOne]

/-- Sign of a global g1-isometry φ on the a-th Maurer-Cartan coordinate at x. -/
noncomputable def mcSign (φ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2) (x : U2) (a : Fin 4) : ℝ :=
  mc (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x (vFrame x a)) a

lemma mc_g1Left_symm (a : G1) (y : U2) (u : TangentSpace (𝓡 4) y) :
    mc ((g1Left a).symm y) (mfderiv (𝓡 4) (𝓡 4) (g1Left a).symm y u) = mc y u :=
  mc_g1Left a⁻¹ y u

lemma iso_mc_eq_mcSign (φ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2)
    (hφ : OMA.S_mo_420270.PreservesMetric g1 g1 φ) (x : U2) :
    (∀ a : Fin 4, mcSign φ x a = 1 ∨ mcSign φ x a = -1) ∧
    (∀ (v : TangentSpace (𝓡 4) x) (a : Fin 4),
      mc (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x v) a = mcSign φ x a * mc x v a) := by
  let Lx := g1Left ⟨x.q, x.z⟩
  let Ly := g1Left ⟨(φ x).q, (φ x).z⟩
  have hLx1 : Lx 1 = x := by
    apply U2.ext
    · apply Subtype.ext; change qMul x.q.1 qOne = x.q.1; exact qMul_one _
    · change x.z * 1 = x.z; exact mul_one _
  have hLy1 : Ly 1 = φ x := by
    apply U2.ext
    · apply Subtype.ext; change qMul (φ x).q.1 qOne = (φ x).q.1; exact qMul_one _
    · change (φ x).z * 1 = (φ x).z; exact mul_one _
  let ψ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2 := (Lx.trans φ).trans Ly.symm
  have hψ : OMA.S_mo_420270.PreservesMetric g1 g1 ψ :=
    preservesMetric_trans (preservesMetric_trans (g1_preserves_g1Left _) hφ)
      (preservesMetric_symm (g1_preserves_g1Left _))
  have hψ1 : ψ 1 = 1 := by
    change Ly.symm (φ (Lx 1)) = 1
    rw [hLx1, ← hLy1, Ly.symm_apply_apply]
  obtain ⟨ε, hε_pm, hε⟩ := iso_at_one_mc ψ hψ hψ1
  have hrel : ∀ w : TangentSpace (𝓡 4) (1 : U2),
      mc (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x (hLx1 ▸ mfderiv (𝓡 4) (𝓡 4) Lx 1 w)) =
        mc (ψ 1) (mfderiv (𝓡 4) (𝓡 4) ψ 1 w) := by
    intro w
    have h1 : HasMFDerivAt (𝓡 4) (𝓡 4) Lx 1 (mfderiv (𝓡 4) (𝓡 4) Lx 1) :=
      (Lx.contMDiff.mdifferentiable (by simp) 1).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 4) (𝓡 4) φ (Lx 1) (mfderiv (𝓡 4) (𝓡 4) φ (Lx 1)) :=
      (φ.contMDiff.mdifferentiable (by simp) (Lx 1)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡 4) (𝓡 4) Ly.symm (φ (Lx 1)) (mfderiv (𝓡 4) (𝓡 4) Ly.symm (φ (Lx 1))) :=
      (Ly.symm.contMDiff.mdifferentiable (by simp) (φ (Lx 1))).hasMFDerivAt
    have h123 := (h3.comp 1 (h2.comp 1 h1)).mfderiv
    have hw1 := congrArg (fun L => L w) h123
    change mfderiv (𝓡 4) (𝓡 4) ψ 1 w =
      mfderiv (𝓡 4) (𝓡 4) Ly.symm (φ (Lx 1))
        (mfderiv (𝓡 4) (𝓡 4) φ (Lx 1) (mfderiv (𝓡 4) (𝓡 4) Lx 1 w)) at hw1
    change mc (φ x) _ = mc (Ly.symm (φ (Lx 1))) (mfderiv (𝓡 4) (𝓡 4) ψ 1 w)
    rw [hw1, mc_g1Left_symm ⟨(φ x).q, (φ x).z⟩ (φ (Lx 1))]
    have hcast_mf : ∀ {p q : U2} (hpq : p = q) (u : TangentSpace (𝓡 4) p),
        mc (φ q) (mfderiv (𝓡 4) (𝓡 4) φ q (hpq ▸ u)) =
          mc (φ p) (mfderiv (𝓡 4) (𝓡 4) φ p u) := by
      intro p q hpq u; subst hpq; rfl
    exact hcast_mf hLx1 (mfderiv (𝓡 4) (𝓡 4) Lx 1 w)
  have hsign_eq : ∀ a : Fin 4, mcSign φ x a = ε a := by
    intro a
    unfold mcSign vFrame
    have h := congrArg (fun e : E4 => e a) (hrel (vOne a))
    rw [h, hε (vOne a) a, mc_vOne, eBasis_apply]
    simp
  refine ⟨fun a => by rw [hsign_eq a]; exact hε_pm a, fun v a => ?_⟩
  rw [hsign_eq a]
  have hv_sum : v = ∑ j : Fin 4, mc x v j • vFrame x j := by
    apply mc_injective x
    rw [map_sum]
    simp_rw [map_smul, mc_vFrame]
    exact e4_eq_sum_eBasis (mc x v)
  conv_lhs => rw [hv_sum]
  rw [map_sum, map_sum, e4_proj_sum]
  have hterm : ∀ j : Fin 4, (mc (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x (mc x v j • vFrame x j))) a =
      if a = j then ε a * mc x v a else 0 := by
    intro j
    rw [map_smul, map_smul, e4_proj_smul]
    unfold vFrame
    have h := congrArg (fun e : E4 => e a) (hrel (vOne j))
    rw [h, hε (vOne j) a, mc_vOne, eBasis_apply]
    split_ifs with haj
    · subst haj; ring
    · ring
  simp_rw [hterm]
  simp

/-- A smooth map from the connected manifold U2 to E4 x C with zero mfderiv is constant. -/
lemma const_of_mfderiv_eq_zero {Ψ : U2 → E4 × ℂ}
    (hΨ : ContMDiff (𝓡 4) 𝓘(ℝ, E4 × ℂ) ∞ Ψ)
    (h0 : ∀ x : U2, mfderiv (𝓡 4) 𝓘(ℝ, E4 × ℂ) Ψ x = 0) :
    ∀ x : U2, Ψ x = Ψ 1 := by
  let S : Set U2 := {x : U2 | Ψ x = Ψ 1}
  have hclosed : IsClosed S := isClosed_eq hΨ.continuous continuous_const
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    let c₀ := chartAt E4 x₀
    have htarget : c₀ x₀ ∈ c₀.target := c₀.map_source (mem_chart_source E4 x₀)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c₀.open_target (c₀ x₀) htarget
    have hcs_on : ContMDiffOn 𝓘(ℝ, E4) (𝓡 4) ∞ c₀.symm c₀.target := by
      have h := contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) x₀
      simpa [extChartAt, c₀] using h
    have hconst_ball : ∀ y ∈ Metric.ball (c₀ x₀) r, Ψ (c₀.symm y) = Ψ x₀ := by
      have hcd : ContDiffOn ℝ ∞ (Ψ ∘ c₀.symm) (Metric.ball (c₀ x₀) r) := by
        intro y hy
        have hcs : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ c₀.symm y :=
          hcs_on.contMDiffAt (c₀.open_target.mem_nhds (hball hy))
        exact (contMDiffAt_iff_contDiffAt.mp (hΨ.contMDiffAt.comp y hcs)).contDiffWithinAt
      have hdiff : DifferentiableOn ℝ (Ψ ∘ c₀.symm) (Metric.ball (c₀ x₀) r) :=
        hcd.differentiableOn (by simp)
      have hf0 : ∀ y ∈ Metric.ball (c₀ x₀) r,
          fderivWithin ℝ (Ψ ∘ c₀.symm) (Metric.ball (c₀ x₀) r) y = 0 := by
        intro y hy
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
        have hcs : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ c₀.symm y :=
          hcs_on.contMDiffAt (c₀.open_target.mem_nhds (hball hy))
        have hcomp : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 × ℂ) (Ψ ∘ c₀.symm) y
            ((mfderiv (𝓡 4) 𝓘(ℝ, E4 × ℂ) Ψ (c₀.symm y)).comp
              (mfderiv 𝓘(ℝ, E4) (𝓡 4) c₀.symm y)) :=
          (hΨ.mdifferentiable (by simp) (c₀.symm y)).hasMFDerivAt.comp y
            (hcs.mdifferentiableAt (by simp)).hasMFDerivAt
        rw [h0 (c₀.symm y), ContinuousLinearMap.zero_comp] at hcomp
        have hfd : HasFDerivAt (Ψ ∘ c₀.symm) (0 : E4 →L[ℝ] E4 × ℂ) y := by
          have h1 := hcomp.2
          have hrange : Set.range (𝓘(ℝ, E4)) = Set.univ := by simp
          rw [hrange] at h1
          refine ⟨?_⟩
          rw [← nhdsWithin_univ]
          exact h1.1
        exact hfd.fderiv
      intro y hy
      have h := (convex_ball (c₀ x₀) r).is_const_of_fderivWithin_eq_zero hdiff hf0 hy (Metric.mem_ball_self hr)
      simpa [c₀.left_inv (mem_chart_source E4 x₀)] using h
    have hUopen : IsOpen (c₀.source ∩ c₀ ⁻¹' Metric.ball (c₀ x₀) r) :=
      c₀.continuousOn.isOpen_inter_preimage c₀.open_source Metric.isOpen_ball
    have hUmem : x₀ ∈ c₀.source ∩ c₀ ⁻¹' Metric.ball (c₀ x₀) r :=
      ⟨mem_chart_source E4 x₀, Metric.mem_ball_self hr⟩
    filter_upwards [hUopen.mem_nhds hUmem] with x hx
    have heq := hconst_ball (c₀ x) hx.2
    rw [c₀.left_inv hx.1] at heq
    exact heq.trans hx₀
  have huniv : S = Set.univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, rfl⟩)
  intro x
  have hx : x ∈ S := by rw [huniv]; trivial
  exact hx

lemma qConj_add (a b : E4) : qConj (a + b) = qConj a + qConj b := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qConj] <;> ring

lemma qConj_smul (r : ℝ) (a : E4) : qConj (r • a) = r • qConj a := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qConj]

lemma qMul_add (a b c : E4) : qMul a (b + c) = qMul a b + qMul a c := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qMul] <;> ring

lemma add_qMul (a b c : E4) : qMul (a + b) c = qMul a c + qMul b c := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qMul] <;> ring

lemma qMul_smul (a : E4) (r : ℝ) (b : E4) : qMul a (r • b) = r • qMul a b := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qMul] <;> ring

lemma smul_qMul (r : ℝ) (a b : E4) : qMul (r • a) b = r • qMul a b := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qMul] <;> ring

lemma qConj_one : qConj qOne = qOne := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qConj, qOne]

lemma qConj_mul (a b : E4) : qConj (qMul a b) = qMul (qConj b) (qConj a) := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qConj, qMul] <;> ring

lemma qConj_conj (a : E4) : qConj (qConj a) = a := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [qConj]

lemma qMul_conj_self (a : E4) (ha : a ∈ S3) : qMul a (qConj a) = qOne := by
  have h1 := (mem_S3_iff a).mp ha
  apply PiLp.ext; intro i; fin_cases i <;> simp [qMul, qConj, qOne] <;> nlinarith

/-- If a smooth diffeomorphism φ of U2 preserves the Maurer-Cartan form mc everywhere,
then φ is left multiplication in G1 by a = ⟨(φ 1).q, (φ 1).z⟩. -/
lemma eq_g1Left_of_mc_eq (φ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2)
    (hmc : ∀ (x : U2) (v : TangentSpace (𝓡 4) x),
      mc (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x v) = mc x v) :
    ∀ x : U2, φ x = g1Left ⟨(φ 1).q, (φ 1).z⟩ x := by
  let Ψ : U2 → E4 × ℂ := fun x =>
    (qMul (φ x).q.1 (qConj x.q.1), ((φ x).z : ℂ) * star (x.z : ℂ))
  have hΨ_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, E4 × ℂ) ∞ Ψ := by
    have hq : ContMDiff (𝓡 4) 𝓘(ℝ, E4) ∞ (fun x : U2 => qMul (φ x).q.1 (qConj x.q.1)) :=
      contDiff_qMul.contMDiff.comp
        ((U2.contMDiff_embedQ.comp φ.contMDiff).prodMk_space
          (contDiff_qConj.contMDiff.comp U2.contMDiff_embedQ))
    have hz : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x : U2 => ((φ x).z : ℂ) * star (x.z : ℂ)) :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        ((U2.contMDiff_embedZ.comp φ.contMDiff).prodMk_space
          (Complex.conjCLE.contDiff.contMDiff.comp U2.contMDiff_embedZ))
    exact hq.prodMk_space hz
  have hΨ0 : ∀ x : U2, mfderiv (𝓡 4) 𝓘(ℝ, E4 × ℂ) Ψ x = 0 := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    let B : (E4 × ℂ) →L[ℝ] (E4 × ℂ) →L[ℝ] (E4 × ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a => LinearMap.toContinuousLinearMap
            { toFun := fun b => (qMul a.1 (qConj b.1), a.2 * star b.2)
              map_add' := fun b₁ b₂ => by
                apply Prod.ext
                · simp [qConj_add, qMul_add]
                · simp [mul_add]
              map_smul' := fun r b => by
                apply Prod.ext
                · simp [qConj_smul, qMul_smul]
                · simp [Complex.real_smul]; ring }
          map_add' := fun a₁ a₂ => by
            apply ContinuousLinearMap.ext; intro b
            apply Prod.ext
            · simp [add_qMul]
            · simp [add_mul]
          map_smul' := fun r a => by
            apply ContinuousLinearMap.ext; intro b
            apply Prod.ext
            · simp [smul_qMul]
            · simp [Complex.real_smul]; ring }
    have hEmb_φ : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) (fun y : U2 => U2.embed (φ y)) x
        ((dEmbed (φ x)).comp (mfderiv (𝓡 4) (𝓡 4) φ x)) :=
      (U2.contMDiff_embed.mdifferentiable (by simp) (φ x)).hasMFDerivAt.comp x
        (φ.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
    have hEmb_x : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) U2.embed x (dEmbed x) :=
      (U2.contMDiff_embed.mdifferentiable (by simp) x).hasMFDerivAt
    have hPair : HasMFDerivAt (𝓡 4) 𝓘(ℝ, (E4 × ℂ) × (E4 × ℂ))
        (fun y : U2 => (U2.embed (φ y), U2.embed y)) x
        (((dEmbed (φ x)).comp (mfderiv (𝓡 4) (𝓡 4) φ x)).prod (dEmbed x)) :=
      ⟨hEmb_φ.1.prodMk hEmb_x.1, hEmb_φ.2.prodMk hEmb_x.2⟩
    have hB : HasFDerivAt (fun p : (E4 × ℂ) × (E4 × ℂ) => B p.1 p.2)
        (B.isBoundedBilinearMap.deriv (U2.embed (φ x), U2.embed x))
        (U2.embed (φ x), U2.embed x) :=
      B.isBoundedBilinearMap.hasFDerivAt (U2.embed (φ x), U2.embed x)
    have hComp : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E4 × ℂ) Ψ x
        ((B.isBoundedBilinearMap.deriv (U2.embed (φ x), U2.embed x)).comp
          (((dEmbed (φ x)).comp (mfderiv (𝓡 4) (𝓡 4) φ x)).prod (dEmbed x))) :=
      hB.hasMFDerivAt.comp x hPair
    have hval := congrArg (fun L => L v) hComp.mfderiv
    rw [hval]
    set p : E4 := (φ x).q.1
    set dp : E4 := (dEmbed (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x v)).1
    set q : E4 := x.q.1
    set dq : E4 := (dEmbed x v).1
    set w : ℂ := ((φ x).z : ℂ)
    set dw : ℂ := (dEmbed (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x v)).2
    set z : ℂ := (x.z : ℂ)
    set dz : ℂ := (dEmbed x v).2
    change (qMul p (qConj dq) + qMul dp (qConj q), w * star dz + dw * star z) = (0, 0)
    have horth_p := dEmbed_orthog (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x v)
    have horth_q := dEmbed_orthog x v
    have hmc_v := hmc x v
    have hq_eq : qMul (qConj p) dp = qMul (qConj q) dq := by
      apply PiLp.ext; intro i; fin_cases i
      · exact horth_p.1.trans horth_q.1.symm
      · exact congrArg (fun e : E4 => e 0) hmc_v
      · exact congrArg (fun e : E4 => e 1) hmc_v
      · exact congrArg (fun e : E4 => e 2) hmc_v
    have hdp_eq : dp = qMul p (qMul (qConj q) dq) := by
      rw [← hq_eq, ← qMul_assoc, qMul_conj_self p (φ x).q.2, qOne_mul]
    have hanti : qConj (qMul (qConj q) dq) = - qMul (qConj q) dq := by
      have h0q : (qMul (qConj q) dq) 0 = 0 := horth_q.1
      apply PiLp.ext; intro i; fin_cases i
      · change (qMul (qConj q) dq) 0 = - (qMul (qConj q) dq) 0; linarith
      · simp [qConj]
      · simp [qConj]
      · simp [qConj]
    have hconj_dq : qConj dq = - qMul (qMul (qConj q) dq) (qConj q) := by
      have h1 : qMul (qConj dq) q = - qMul (qConj q) dq := by
        rw [← hanti, qConj_mul, qConj_conj]
      calc
        qConj dq = qMul (qConj dq) (qMul q (qConj q)) := by rw [qMul_conj_self q x.q.2, qMul_one]
        _ = qMul (qMul (qConj dq) q) (qConj q) := (qMul_assoc _ _ _).symm
        _ = qMul (- qMul (qConj q) dq) (qConj q) := by rw [h1]
        _ = - qMul (qMul (qConj q) dq) (qConj q) := by
            have := smul_qMul (-1 : ℝ) (qMul (qConj q) dq) (qConj q)
            simpa using this
    have hz_eq : star w * dw = star z * dz := by
      apply Complex.ext
      · exact horth_p.2.trans horth_q.2.symm
      · exact congrArg (fun e : E4 => e 3) hmc_v
    have hw_norm : w * star w = 1 := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      have h := Complex.sq_norm w
      rw [Circle.norm_coe, one_pow] at h
      exact_mod_cast h.symm
    have hz_norm : z * star z = 1 := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      have h := Complex.sq_norm z
      rw [Circle.norm_coe, one_pow] at h
      exact_mod_cast h.symm
    have hdw_eq : dw = w * (star z * dz) := by
      rw [← hz_eq, ← mul_assoc, hw_norm, one_mul]
    have hstar_zdz : star (star z * dz) = - (star z * dz) := by
      have hre : (star z * dz).re = 0 := horth_q.2
      apply Complex.ext
      · rw [Complex.star_def] at hre ⊢
        rw [Complex.conj_re, Complex.neg_re, hre, neg_zero]
      · rw [Complex.star_def, Complex.conj_im, Complex.neg_im]
    apply Prod.ext
    · change qMul p (qConj dq) + qMul dp (qConj q) = 0
      rw [hdp_eq, hconj_dq]
      have hneg := qMul_smul p (-1 : ℝ) (qMul (qMul (qConj q) dq) (qConj q))
      have hneg' : qMul p (- qMul (qMul (qConj q) dq) (qConj q)) =
          - qMul p (qMul (qMul (qConj q) dq) (qConj q)) := by simpa using hneg
      rw [hneg']
      simp only [qMul_assoc, neg_add_cancel]
    · rw [hdw_eq]
      have h1 : star dz * z = - (star z * dz) := by
        simpa [star_mul, star_star] using hstar_zdz
      have h2 : star dz = - (star z * dz * star z) := by
        calc
          star dz = star dz * (z * star z) := by rw [hz_norm, mul_one]
          _ = (star dz * z) * star z := (mul_assoc _ _ _).symm
          _ = - (star z * dz * star z) := by rw [h1, neg_mul]
      rw [h2]; ring
  have hconst := const_of_mfderiv_eq_zero hΨ_smooth hΨ0
  intro x
  have hx := hconst x
  have hq : qMul (φ x).q.1 (qConj x.q.1) = (φ 1).q.1 := by
    have h1 := congrArg Prod.fst hx
    change qMul (φ x).q.1 (qConj x.q.1) = qMul (φ 1).q.1 (qConj qOne) at h1
    rw [qConj_one, qMul_one] at h1
    exact h1
  have hz : ((φ x).z : ℂ) * star (x.z : ℂ) = ((φ 1).z : ℂ) := by
    have h1 := congrArg Prod.snd hx
    change ((φ x).z : ℂ) * star (x.z : ℂ) = ((φ 1).z : ℂ) * star (1 : ℂ) at h1
    simpa using h1
  apply U2.ext
  · apply Subtype.ext
    change (φ x).q.1 = qMul (φ 1).q.1 x.q.1
    rw [← hq, qMul_assoc, qConj_mul_self _ x.q.2, qMul_one]
  · apply Subtype.ext
    change ((φ x).z : ℂ) = ((φ 1).z : ℂ) * (x.z : ℂ)
    rw [← hz, mul_assoc]
    have hz1 : star (x.z : ℂ) * (x.z : ℂ) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      have h := Complex.sq_norm (x.z : ℂ)
      rw [Circle.norm_coe, one_pow] at h
      exact_mod_cast h.symm
    rw [hz1, mul_one]

/-- G1 multiplication action on U2 x U2 as a named map to keep elaboration fast. -/
def g1Action (p : U2 × U2) : U2 := g1Left ⟨p.1.q, p.1.z⟩ p.2

/-- Smoothness of the G1 multiplication action on U2 x U2. -/
lemma contMDiff_g1Mul : ContMDiff ((𝓡 4).prod (𝓡 4)) (𝓡 4) ∞ g1Action := by
  have hq : ContMDiff ((𝓡 4).prod (𝓡 4)) (𝓡 3) ∞ (fun p : U2 × U2 => (g1Action p).q) := by
    have h1 : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, E4) ∞
        (fun p : U2 × U2 => qMul p.1.q.1 p.2.q.1) :=
      contDiff_qMul.contMDiff.comp
        ((U2.contMDiff_embedQ.comp contMDiff_fst).prodMk_space
          (U2.contMDiff_embedQ.comp contMDiff_snd))
    exact h1.codRestrict_sphere (n := 3) (E := E4) (fun p => qMul_mem_S3 p.1.q.2 p.2.q.2)
  have hz : ContMDiff ((𝓡 4).prod (𝓡 4)) (𝓡 1) ∞ (fun p : U2 × U2 => (g1Action p).z) := by
    have h1 : ContMDiff ((𝓡 4).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞
        (fun p : U2 × U2 => (p.1.z : ℂ) * (p.2.z : ℂ)) :=
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        ((U2.contMDiff_embedZ.comp contMDiff_fst).prodMk_space
          (U2.contMDiff_embedZ.comp contMDiff_snd))
    exact h1.codRestrict_sphere (n := 1) (E := ℂ) (fun p => (p.1.z * p.2.z).2)
  exact U2.contMDiff_mk hq hz

/-- Local smoothness of the conjugated flow map in chart coordinates. -/
lemma contDiffAt_conjFlow (f : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2) (u₀ x₀ : U2) :
    ContDiffAt ℝ ∞
      (fun w : E4 × E4 × E4 =>
        U2.embed (f.symm ((chartAt E4 u₀).symm w.1 *
          f (g1Action ((chartAt E4 x₀).symm w.2.1, ortho w.2.2)))))
      (chartAt E4 u₀ u₀, chartAt E4 x₀ x₀, (0 : E4)) := by
  let cu := chartAt E4 u₀
  let cx := chartAt E4 x₀
  let w₀ : E4 × E4 × E4 := (cu u₀, cx x₀, 0)
  have hcu : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ cu.symm (cu u₀) := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) u₀).contMDiffAt
      (by simpa [extChartAt, cu] using cu.open_target.mem_nhds (cu.map_source (mem_chart_source E4 u₀)))
    simpa [extChartAt, cu] using h
  have hcx : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ cx.symm (cx x₀) := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) x₀).contMDiffAt
      (by simpa [extChartAt, cx] using cx.open_target.mem_nhds (cx.map_source (mem_chart_source E4 x₀)))
    simpa [extChartAt, cx] using h
  have h1 : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) (𝓡 4) ∞ (fun w : E4 × E4 × E4 => cu.symm w.1) w₀ :=
    hcu.comp w₀ (ContinuousLinearMap.fst ℝ E4 (E4 × E4)).contDiff.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) (𝓡 4) ∞ (fun w : E4 × E4 × E4 => cx.symm w.2.1) w₀ :=
    hcx.comp w₀ ((ContinuousLinearMap.fst ℝ E4 E4).comp
      (ContinuousLinearMap.snd ℝ E4 (E4 × E4))).contDiff.contMDiff.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) (𝓡 4) ∞ (fun w : E4 × E4 × E4 => ortho w.2.2) w₀ :=
    (contMDiffAt_ortho zero_mem_orthoSet).comp w₀
      ((ContinuousLinearMap.snd ℝ E4 E4).comp
        (ContinuousLinearMap.snd ℝ E4 (E4 × E4))).contDiff.contMDiff.contMDiffAt
  have h4 : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) (𝓡 4) ∞
      (fun w : E4 × E4 × E4 => g1Action (cx.symm w.2.1, ortho w.2.2)) w₀ :=
    contMDiff_g1Mul.contMDiffAt.comp w₀ (h2.prodMk h3)
  have h4f : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) (𝓡 4) ∞
      (fun w : E4 × E4 × E4 => f (g1Action (cx.symm w.2.1, ortho w.2.2))) w₀ :=
    f.contMDiff.contMDiffAt.comp w₀ h4
  have h5 : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) (𝓡 4) ∞
      (fun w : E4 × E4 × E4 => cu.symm w.1 * f (g1Action (cx.symm w.2.1, ortho w.2.2))) w₀ :=
    h1.mul h4f
  have h6 : ContMDiffAt 𝓘(ℝ, E4 × E4 × E4) 𝓘(ℝ, E4 × ℂ) ∞
      (fun w : E4 × E4 × E4 => U2.embed (f.symm (cu.symm w.1 * f (g1Action (cx.symm w.2.1, ortho w.2.2))))) w₀ :=
    U2.contMDiff_embed.contMDiffAt.comp w₀ (f.symm.contMDiff.contMDiffAt.comp w₀ h5)
  exact contMDiffAt_iff_contDiffAt.mp h6

/-- Continuity of (u, x) ↦ mcSign (f⁻¹ ∘ L_u ∘ f) x a on U2 x U2. -/
lemma continuous_mcSign_conj (f : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2) (a : Fin 4) :
    Continuous (fun p : U2 × U2 =>
      mcSign ((f.trans (OMA.S_mo_420270.leftTranslation p.1)).trans f.symm) p.2 a) := by
  let ρ : U2 → (U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2) :=
    fun u => (f.trans (OMA.S_mo_420270.leftTranslation u)).trans f.symm
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀⟩
  let cu := chartAt E4 u₀
  let cx := chartAt E4 x₀
  let G : E4 × E4 × E4 → E4 × ℂ :=
    fun w => U2.embed (f.symm (cu.symm w.1 * f (g1Action (cx.symm w.2.1, ortho w.2.2))))
  have hG_smooth : ContDiffAt ℝ ∞ G (cu u₀, cx x₀, 0) := contDiffAt_conjFlow f u₀ x₀
  have hchart : ContinuousAt (fun p : U2 × U2 => (cu p.1, cx p.2, (0 : E4))) (u₀, x₀) :=
    ((cu.continuousAt (mem_chart_source E4 u₀)).comp continuous_fst.continuousAt).prodMk
      (((cx.continuousAt (mem_chart_source E4 x₀)).comp continuous_snd.continuousAt).prodMk
        continuousAt_const)
  have hG_deriv_cont : ContinuousAt
      (fun p : U2 × U2 => fderiv ℝ G (cu p.1, cx p.2, 0) ((0 : E4), (0 : E4), eBasis a))
      (u₀, x₀) := by
    have hdf : ContinuousAt (fderiv ℝ G) (cu u₀, cx x₀, 0) :=
      (hG_smooth.fderiv_right (m := 0) (by simp)).continuousAt
    have heval : Continuous (fun L : (E4 × E4 × E4) →L[ℝ] E4 × ℂ =>
        L ((0 : E4), (0 : E4), eBasis a)) :=
      (ContinuousLinearMap.apply ℝ (E4 × ℂ) ((0 : E4), (0 : E4), eBasis a)).continuous
    have hcomp1 : ContinuousAt
        (fun w : E4 × E4 × E4 => fderiv ℝ G w ((0 : E4), (0 : E4), eBasis a))
        (cu u₀, cx x₀, 0) :=
      heval.continuousAt.comp hdf
    exact hcomp1.comp_of_eq hchart rfl
  have hmc_cont : ContinuousAt
      (fun p : U2 × U2 =>
        (mcBilin (U2.embed (ρ p.1 p.2))
          (fderiv ℝ G (cu p.1, cx p.2, 0) ((0 : E4), (0 : E4), eBasis a))) a) (u₀, x₀) := by
    have hρ_cont : Continuous (fun p : U2 × U2 => U2.embed (ρ p.1 p.2)) :=
      U2.contMDiff_embed.continuous.comp
        (f.symm.contMDiff.continuous.comp
          ((contMDiff_mul (𝓡 4) ∞).continuous.comp
            (continuous_fst.prodMk (f.contMDiff.continuous.comp continuous_snd))))
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousAt.comp
      (mcBilin.isBoundedBilinearMap.continuous.continuousAt.comp
        (hρ_cont.continuousAt.prodMk hG_deriv_cont))
  refine hmc_cont.congr ?_
  have hG_diff_ev : ∀ᶠ w in 𝓝 (cu u₀, cx x₀, (0 : E4)), DifferentiableAt ℝ G w :=
    ((hG_smooth.of_le (WithTop.coe_le_coe.mpr le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun w hw => hw.differentiableAt (by simp)
  filter_upwards [
    (cu.open_source.prod cx.open_source).mem_nhds ⟨mem_chart_source E4 u₀, mem_chart_source E4 x₀⟩,
    hchart.eventually hG_diff_ev] with p hp hGdiff
  let slice : E4 → E4 × E4 × E4 := fun t => (cu p.1, cx p.2, t)
  have hslice_deriv : HasFDerivAt slice
      ((0 : E4 →L[ℝ] E4).prod ((0 : E4 →L[ℝ] E4).prod (ContinuousLinearMap.id ℝ E4))) 0 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hG_slice : HasFDerivAt (G ∘ slice)
      ((fderiv ℝ G (cu p.1, cx p.2, 0)).comp
        ((0 : E4 →L[ℝ] E4).prod ((0 : E4 →L[ℝ] E4).prod (ContinuousLinearMap.id ℝ E4)))) 0 :=
    hGdiff.hasFDerivAt.comp 0 hslice_deriv
  have hG_eq : G ∘ slice = fun t => U2.embed (ρ p.1 (g1Left ⟨p.2.q, p.2.z⟩ (ortho t))) := by
    funext t
    simp [G, g1Action, slice, ρ, OMA.S_mo_420270.leftTranslation, cu.left_inv hp.1, cx.left_inv hp.2]
    rfl
  have hM_slice : HasMFDerivAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 × ℂ)
      (fun t => U2.embed (ρ p.1 (g1Left ⟨p.2.q, p.2.z⟩ (ortho t)))) 0
      ((dEmbed (ρ p.1 (g1Left ⟨p.2.q, p.2.z⟩ (ortho 0)))).comp
        ((mfderiv (𝓡 4) (𝓡 4) (ρ p.1) (g1Left ⟨p.2.q, p.2.z⟩ (ortho 0))).comp
          ((mfderiv (𝓡 4) (𝓡 4) (g1Left ⟨p.2.q, p.2.z⟩) (ortho 0)).comp
            (mfderiv 𝓘(ℝ, E4) (𝓡 4) ortho 0)))) :=
    (U2.contMDiff_embed.mdifferentiable (by simp) _).hasMFDerivAt.comp 0
      (((ρ p.1).contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp 0
        (((g1Left ⟨p.2.q, p.2.z⟩).contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp 0
          ((contMDiffAt_ortho zero_mem_orthoSet).mdifferentiableAt (by simp)).hasMFDerivAt))
  rw [hG_eq] at hG_slice
  have hEqL := hG_slice.hasMFDerivAt.mfderiv.symm.trans hM_slice.mfderiv
  have hev := congrArg (fun L => L (eBasis a)) hEqL
  have hLx1 : g1Left ⟨p.2.q, p.2.z⟩ 1 = p.2 := by
    apply U2.ext
    · apply Subtype.ext; change qMul p.2.q.1 qOne = p.2.q.1; exact qMul_one _
    · change p.2.z * 1 = p.2.z; exact mul_one _
  have hfv : fderiv ℝ G (cu p.1, cx p.2, 0) ((0 : E4), (0 : E4), eBasis a) =
      dEmbed (ρ p.1 p.2) (mfderiv (𝓡 4) (𝓡 4) (ρ p.1) p.2 (vFrame p.2 a)) := by
    have hstep1 : ∀ (q₁ q₂ : U2) (hq : q₁ = q₂) (w : TangentSpace (𝓡 4) q₁),
        dEmbed (ρ p.1 q₂) (mfderiv (𝓡 4) (𝓡 4) (ρ p.1) q₂ (hq ▸ w)) =
          dEmbed (ρ p.1 q₁) (mfderiv (𝓡 4) (𝓡 4) (ρ p.1) q₁ w) := by
      intro q₁ q₂ hq w; subst hq; rfl
    have hstep2 : ∀ (q₁ q₂ : U2) (hq : q₁ = q₂) (w : TangentSpace (𝓡 4) q₁),
        dEmbed (ρ p.1 (g1Left ⟨p.2.q, p.2.z⟩ q₂))
          (mfderiv (𝓡 4) (𝓡 4) (ρ p.1) (g1Left ⟨p.2.q, p.2.z⟩ q₂)
            (mfderiv (𝓡 4) (𝓡 4) (g1Left ⟨p.2.q, p.2.z⟩) q₂ (hq ▸ w))) =
        dEmbed (ρ p.1 (g1Left ⟨p.2.q, p.2.z⟩ q₁))
          (mfderiv (𝓡 4) (𝓡 4) (ρ p.1) (g1Left ⟨p.2.q, p.2.z⟩ q₁)
            (mfderiv (𝓡 4) (𝓡 4) (g1Left ⟨p.2.q, p.2.z⟩) q₁ w)) := by
      intro q₁ q₂ hq w; subst hq; rfl
    unfold vFrame vOne
    rw [hstep1 (g1Left ⟨p.2.q, p.2.z⟩ 1) p.2 hLx1,
        hstep2 (ortho 0) 1 ortho_zero]
    exact hev
  change (mcBilin (U2.embed (ρ p.1 p.2))
    (fderiv ℝ G (cu p.1, cx p.2, 0) ((0 : E4), (0 : E4), eBasis a))) a =
    mc (ρ p.1 p.2) (mfderiv (𝓡 4) (𝓡 4) (ρ p.1) p.2 (vFrame p.2 a)) a
  rw [hfv]
  rfl

/-- No left-invariant metric on U2 can be isometric to (U2, g1). -/
lemma no_left_invariant_isometry (h : OMA.S_mo_420270.SmoothMetric 4 U2)
    (hh : ∀ a : U2, OMA.S_mo_420270.PreservesMetric h h (OMA.S_mo_420270.leftTranslation a))
    (f : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2)
    (hf : OMA.S_mo_420270.PreservesMetric g1 h f) : False := by
  let ρ : U2 → (U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2) :=
    fun u => (f.trans (OMA.S_mo_420270.leftTranslation u)).trans f.symm
  have hρ_iso : ∀ u : U2, OMA.S_mo_420270.PreservesMetric g1 g1 (ρ u) := fun u =>
    preservesMetric_trans (preservesMetric_trans hf (hh u)) (preservesMetric_symm hf)
  have hρ1 : ∀ x : U2, ρ 1 x = x := by
    intro x
    change f.symm (1 * f x) = x
    rw [one_mul, f.symm_apply_apply]
  have hsign_one : ∀ (u x : U2) (a : Fin 4), mcSign (ρ u) x a = 1 := by
    intro u x a
    let σ : U2 × U2 → ℝ := fun p => mcSign (ρ p.1) p.2 a
    have hσ_pm : ∀ p : U2 × U2, σ p = 1 ∨ σ p = -1 :=
      fun p => (iso_mc_eq_mcSign (ρ p.1) (hρ_iso p.1) p.2).1 a
    have hσ_cont : Continuous σ := continuous_mcSign_conj f a
    have hσ_11 : σ (1, 1) = 1 := by
      have hEq1 : (ρ 1 : U2 → U2) = id := funext hρ1
      have hstep : ∀ {g : U2 → U2} (hg : g = id),
          mc (g 1) (mfderiv (𝓡 4) (𝓡 4) g 1 (vFrame 1 a)) a = mc 1 (vFrame 1 a) a := by
        intro g hg
        subst hg
        have hEq := (hasMFDerivAt_id (I := 𝓡 4) (1 : U2)).mfderiv
        rw [hEq]; rfl
      change mc (ρ 1 1) (mfderiv (𝓡 4) (𝓡 4) (ρ 1) 1 (vFrame 1 a)) a = 1
      rw [hstep hEq1, mc_vFrame, eBasis_apply]
      simp
    let S : Set (U2 × U2) := {p | σ p = 1}
    have hSopen : IsOpen S := by
      have heq : S = σ ⁻¹' Set.Ioi 0 := by
        ext p; simp only [S, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
        rcases hσ_pm p with h1 | h1 <;> rw [h1] <;> norm_num
      rw [heq]; exact isOpen_Ioi.preimage hσ_cont
    have hSclosed : IsClosed S := isClosed_eq hσ_cont continuous_const
    have hSuniv : S = Set.univ :=
      (isClopen_iff.mp ⟨hSclosed, hSopen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(1, 1), hσ_11⟩)
    have hmem : (u, x) ∈ S := by rw [hSuniv]; trivial
    exact hmem
  let aFun : U2 → G1 := fun u => ⟨(ρ u 1).q, (ρ u 1).z⟩
  have hρ_eq : ∀ u x : U2, ρ u x = g1Left (aFun u) x := by
    intro u
    refine eq_g1Left_of_mc_eq (ρ u) fun x v => ?_
    apply PiLp.ext; intro k
    have h := (iso_mc_eq_mcSign (ρ u) (hρ_iso u) x).2 v k
    rw [hsign_one u x k, one_mul] at h
    exact h
  have ha_mul : ∀ u v : U2, aFun (u * v) = aFun u * aFun v := by
    intro u v
    have h1 : ρ (u * v) 1 = ρ u (ρ v 1) := by
      change f.symm ((u * v) * f 1) = f.symm (u * f (f.symm (v * f 1)))
      rw [f.apply_symm_apply, mul_assoc]
    have h2 : g1Left (aFun (u * v)) 1 = g1Left (aFun u * aFun v) 1 := by
      rw [← hρ_eq (u * v) 1, h1, hρ_eq u (ρ v 1), hρ_eq v 1]
      apply U2.ext
      · apply Subtype.ext
        change qMul (aFun u).q.1 (qMul (aFun v).q.1 qOne) =
          qMul (qMul (aFun u).q.1 (aFun v).q.1) qOne
        rw [qMul_assoc]
      · change (aFun u).z * ((aFun v).z * 1) = ((aFun u).z * (aFun v).z) * 1
        rw [mul_assoc]
    have hg1_1 : ∀ b : G1, g1Left b 1 = U2.mk b.q b.z := by
      intro b
      apply U2.ext
      · apply Subtype.ext; change qMul b.q.1 qOne = b.q.1; exact qMul_one _
      · change b.z * 1 = b.z; exact mul_one _
    rw [hg1_1, hg1_1] at h2
    exact G1.ext (congrArg U2.q h2) (congrArg U2.z h2)
  have ha_inj : Function.Injective aFun := by
    intro u v huv
    have h1 : ρ u 1 = ρ v 1 := U2.ext (congrArg G1.q huv) (congrArg G1.z huv)
    change f.symm (u * f 1) = f.symm (v * f 1) at h1
    have h2 : u * f 1 = v * f 1 := f.symm.injective h1
    exact mul_right_cancel h2
  have ha_surj : Function.Surjective aFun := by
    intro b
    refine ⟨f (U2.mk b.q b.z) * (f 1)⁻¹, ?_⟩
    have h1 : ρ (f (U2.mk b.q b.z) * (f 1)⁻¹) 1 = U2.mk b.q b.z := by
      change f.symm (f (U2.mk b.q b.z) * (f 1)⁻¹ * f 1) = U2.mk b.q b.z
      rw [inv_mul_cancel_right, f.symm_apply_apply]
    exact G1.ext (congrArg U2.q h1) (congrArg U2.z h1)
  have ha_one : aFun 1 = 1 := by
    apply G1.ext
    · exact congrArg U2.q (hρ1 1)
    · exact congrArg U2.z (hρ1 1)
  let e : U2 ≃* G1 :=
    MulEquiv.ofBijective ({ toFun := aFun, map_one' := ha_one, map_mul' := ha_mul } : U2 →* G1)
      ⟨ha_inj, ha_surj⟩
  exact not_mulEquiv_U2_G1.false e

/-! ### Universe-polymorphic lift ULift.{u} U2 for OMA.disproof -/

section ULiftU2

universe u

abbrev U2L := ULift.{u} U2

def uliftHomeo : U2L.{u} ≃ₜ U2 := Homeomorph.ulift

instance : T2Space U2L.{u} := uliftHomeo.symm.t2Space
instance : SecondCountableTopology U2L.{u} := uliftHomeo.secondCountableTopology
instance : CompactSpace U2L.{u} := uliftHomeo.symm.compactSpace
instance : ConnectedSpace U2L.{u} :=
  uliftHomeo.symm.surjective.connectedSpace uliftHomeo.symm.continuous

instance : ChartedSpace E4 U2L.{u} where
  atlas := { e : OpenPartialHomeomorph U2L.{u} E4 |
    ∃ c ∈ atlas E4 U2, e = uliftHomeo.toOpenPartialHomeomorph.trans c }
  chartAt x := uliftHomeo.toOpenPartialHomeomorph.trans (chartAt E4 x.down)
  mem_chart_source x := by simp [uliftHomeo, Homeomorph.ulift, mem_chart_source]
  chart_mem_atlas x := ⟨chartAt E4 x.down, chart_mem_atlas E4 x.down, rfl⟩

lemma U2L.chartAt_eq (x : U2L.{u}) :
    chartAt E4 x = uliftHomeo.toOpenPartialHomeomorph.trans (chartAt E4 x.down) := rfl

instance : IsManifold (𝓡 4) ∞ U2L.{u} where
  compatible := by
    rintro e₁ e₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    have hmem := (contDiffGroupoid ∞ (𝓡 4)).compatible hc₁ hc₂
    refine ⟨hmem.1.congr_mono ?_ ?_, hmem.2.congr_mono ?_ ?_⟩
    · intro z _; rfl
    · intro z hz
      refine ⟨?_, hz.2⟩
      have h1 := hz.1
      simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.coe_trans,
        Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        Set.mem_inter_iff, Set.mem_univ, and_true, true_and, Function.comp_apply,
        Homeomorph.apply_symm_apply] at h1 ⊢
      exact h1
    · intro z _; rfl
    · intro z hz
      refine ⟨?_, hz.2⟩
      have h1 := hz.1
      simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_target,
        OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.symm_symm,
        Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
        Set.mem_inter_iff, Set.mem_univ, and_true, true_and, Function.comp_apply,
        Homeomorph.apply_symm_apply] at h1 ⊢
      exact h1

lemma contMDiff_uliftDown : ContMDiff (𝓡 4) (𝓡 4) ∞ (ULift.down : U2L.{u} → U2) := by
  rw [contMDiff_iff]
  refine ⟨uliftHomeo.continuous, fun x y => ?_⟩
  have hmem := (contDiffGroupoid ∞ (𝓡 4)).compatible
    (chart_mem_atlas E4 x.down) (chart_mem_atlas E4 y)
  refine hmem.1.congr_mono ?_ ?_
  · intro z _; rfl
  · intro z hz
    have h1 : z ∈ (chartAt E4 x.down).target := by
      have hz1 := hz.1
      rw [extChartAt, OpenPartialHomeomorph.extend_target, U2L.chartAt_eq] at hz1
      simpa [OpenPartialHomeomorph.trans_target] using hz1.1
    have h2 : (chartAt E4 x.down).symm z ∈ (chartAt E4 y).source := by
      have hz2 := hz.2
      simp only [Set.mem_preimage, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.extend_source, U2L.chartAt_eq] at hz2
      exact hz2
    exact ⟨⟨h1, h2⟩, ⟨z, rfl⟩⟩

lemma contMDiff_uliftUp : ContMDiff (𝓡 4) (𝓡 4) ∞ (ULift.up : U2 → U2L.{u}) := by
  rw [contMDiff_iff]
  refine ⟨uliftHomeo.symm.continuous, fun x y => ?_⟩
  have hmem := (contDiffGroupoid ∞ (𝓡 4)).compatible
    (chart_mem_atlas E4 x) (chart_mem_atlas E4 y.down)
  refine hmem.1.congr_mono ?_ ?_
  · intro z _; rfl
  · intro z hz
    have h1 : z ∈ (chartAt E4 x).target := by
      have hz1 := hz.1
      rw [extChartAt, OpenPartialHomeomorph.extend_target] at hz1
      exact hz1.1
    have h2 : (chartAt E4 x).symm z ∈ (chartAt E4 y.down).source := by
      have hz2 := hz.2
      simp only [Set.mem_preimage, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.extend_source, U2L.chartAt_eq, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
        Set.univ_inter, modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq] at hz2
      exact hz2
    exact ⟨⟨h1, h2⟩, ⟨z, rfl⟩⟩

def uliftDiffeo : U2L.{u} ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2 where
  toEquiv := Equiv.ulift
  contMDiff_toFun := contMDiff_uliftDown
  contMDiff_invFun := contMDiff_uliftUp

instance : ContMDiffMul (𝓡 4) ∞ U2L.{u} where
  contMDiff_mul := by
    have hmul : ContMDiff ((𝓡 4).prod (𝓡 4)) (𝓡 4) ∞ (fun p : U2 × U2 => p.1 * p.2) :=
      contMDiff_mul (𝓡 4) ∞
    have h : (fun p : U2L.{u} × U2L.{u} => p.1 * p.2) =
        ULift.up ∘ (fun p : U2 × U2 => p.1 * p.2) ∘ (fun p : U2L.{u} × U2L.{u} => (p.1.down, p.2.down)) := rfl
    rw [h]
    exact contMDiff_uliftUp.comp
      (hmul.comp ((contMDiff_uliftDown.comp contMDiff_fst).prodMk (contMDiff_uliftDown.comp contMDiff_snd)))

instance : LieGroup (𝓡 4) ∞ U2L.{u} where
  contMDiff_inv := by
    have hinv : ContMDiff (𝓡 4) (𝓡 4) ∞ (Inv.inv : U2 → U2) := contMDiff_inv (𝓡 4) ∞
    have h : (Inv.inv : U2L.{u} → U2L.{u}) = ULift.up ∘ Inv.inv ∘ ULift.down := rfl
    rw [h]
    exact contMDiff_uliftUp.comp (hinv.comp contMDiff_uliftDown)

/-- Identification of TangentSpace (R 4) x on U2L with TangentSpace (R 4) x.down on U2. -/
def uliftTangentEquiv (x : U2L.{u}) :
    TangentSpace (𝓡 4) x ≃L[ℝ] TangentSpace (𝓡 4) x.down :=
  { toFun := fun v => v
    invFun := fun v => v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

lemma mfderiv_uliftDown (x : U2L.{u}) :
    mfderiv (𝓡 4) (𝓡 4) (uliftDiffeo.{u} : U2L.{u} → U2) x =
      (uliftTangentEquiv.{u} x).toContinuousLinearMap := by
  have hmd : HasMFDerivAt (𝓡 4) (𝓡 4) (uliftDiffeo.{u} : U2L.{u} → U2) x
      (uliftTangentEquiv.{u} x).toContinuousLinearMap := by
    refine ⟨contMDiff_uliftDown.continuous.continuousAt, ?_⟩
    have hEq : writtenInExtChartAt (𝓡 4) (𝓡 4) x (uliftDiffeo.{u} : U2L.{u} → U2) =ᶠ[𝓝 (extChartAt (𝓡 4) x x)] id := by
      have hopen : IsOpen (chartAt E4 x.down).target := (chartAt E4 x.down).open_target
      have hmem : (chartAt E4 x.down) x.down ∈ (chartAt E4 x.down).target :=
        (chartAt E4 x.down).map_source (mem_chart_source E4 x.down)
      filter_upwards [hopen.mem_nhds hmem] with z hz
      change (chartAt E4 x.down) ((chartAt E4 x.down).symm z) = z
      exact (chartAt E4 x.down).right_inv hz
    have hid := hasFDerivWithinAt_id (extChartAt (𝓡 4) x x) (Set.range (𝓡 4)) (𝕜 := ℝ)
    exact hid.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds)
      (by
        change (chartAt E4 x.down) ((chartAt E4 x.down).symm ((chartAt E4 x.down) x.down)) = (chartAt E4 x.down) x.down
        rw [(chartAt E4 x.down).left_inv (mem_chart_source E4 x.down)])
  exact hmd.mfderiv

lemma mfderiv_uliftUp (y : U2) :
    mfderiv (𝓡 4) (𝓡 4) (uliftDiffeo.{u}.symm : U2 → U2L.{u}) y =
      (uliftTangentEquiv.{u} (ULift.up.{u} y)).symm.toContinuousLinearMap := by
  have hmd : HasMFDerivAt (𝓡 4) (𝓡 4) (uliftDiffeo.{u}.symm : U2 → U2L.{u}) y
      (uliftTangentEquiv.{u} (ULift.up.{u} y)).symm.toContinuousLinearMap := by
    refine ⟨contMDiff_uliftUp.continuous.continuousAt, ?_⟩
    have hEq : writtenInExtChartAt (𝓡 4) (𝓡 4) y (uliftDiffeo.{u}.symm : U2 → U2L.{u}) =ᶠ[𝓝 (extChartAt (𝓡 4) y y)] id := by
      have hopen : IsOpen (chartAt E4 y).target := (chartAt E4 y).open_target
      have hmem : (chartAt E4 y) y ∈ (chartAt E4 y).target :=
        (chartAt E4 y).map_source (mem_chart_source E4 y)
      filter_upwards [hopen.mem_nhds hmem] with z hz
      change (chartAt E4 y) ((chartAt E4 y).symm z) = z
      exact (chartAt E4 y).right_inv hz
    have hid := hasFDerivWithinAt_id (extChartAt (𝓡 4) y y) (Set.range (𝓡 4)) (𝕜 := ℝ)
    exact hid.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds)
      (by
        change (chartAt E4 y) ((chartAt E4 y).symm ((chartAt E4 y) y)) = (chartAt E4 y) y
        rw [(chartAt E4 y).left_inv (mem_chart_source E4 y)])
  exact hmd.mfderiv

lemma symmL_ulift_eq {x₀ x : U2L.{u}} (hx : x ∈ (chartAt E4 x₀).source) (v : E4) :
    uliftTangentEquiv.{u} x ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x v) =
      (trivializationAt E4 (TangentSpace (𝓡 4)) x₀.down).symmL ℝ x.down v := by
  have hx' : x.down ∈ (chartAt E4 x₀.down).source := by
    simpa [U2L.chartAt_eq, uliftHomeo, Homeomorph.ulift] using hx
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,
      TangentBundle.symmL_trivializationAt_eq_core hx']
  rfl

/-- Lift of a SmoothMetric from U2 to U2L. -/
noncomputable def liftSmoothMetric (g : OMA.S_mo_420270.SmoothMetric 4 U2) :
    OMA.S_mo_420270.SmoothMetric 4 U2L.{u} where
  inner x :=
    ((uliftTangentEquiv.{u} x).symm.arrowCongr
      ((uliftTangentEquiv.{u} x).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
      (g.inner x.down)
  symm x v w := g.symm x.down (uliftTangentEquiv.{u} x v) (uliftTangentEquiv.{u} x w)
  pos x v hv := g.pos x.down (uliftTangentEquiv.{u} x v) fun h0 =>
    hv ((uliftTangentEquiv.{u} x).injective (h0.trans (map_zero _).symm))
  isVonNBounded x := by
    have hsub : {v : TangentSpace (𝓡 4) x |
        g.inner x.down (uliftTangentEquiv.{u} x v) (uliftTangentEquiv.{u} x v) < 1} ⊆
        (uliftTangentEquiv.{u} x).symm.toContinuousLinearMap ''
          {w : TangentSpace (𝓡 4) x.down | g.inner x.down w w < 1} := by
      intro v hv
      exact ⟨uliftTangentEquiv.{u} x v, hv, (uliftTangentEquiv.{u} x).symm_apply_apply v⟩
    exact ((g.isVonNBounded x.down).image (uliftTangentEquiv.{u} x).symm.toContinuousLinearMap).subset hsub
  contMDiff := by
    intro x₀
    rw [contMDiffAt_section]
    have hbase := g.contMDiff x₀.down
    rw [contMDiffAt_section] at hbase
    refine (hbase.comp x₀ contMDiff_uliftDown.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E4 x₀).open_source.mem_nhds (mem_chart_source E4 x₀)] with x hx
    have hx' : x.down ∈ (chartAt E4 x₀.down).source := by
      simpa [U2L.chartAt_eq, uliftHomeo, Homeomorph.ulift] using hx
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    have h1 : x ∈ (trivializationAt (E4 →L[ℝ] ℝ)
        (fun b : U2L.{u} => TangentSpace (𝓡 4) b →L[ℝ] ℝ) x₀).baseSet := by
      simp only [hom_trivializationAt_baseSet, Set.mem_inter_iff]; exact ⟨hx, trivial⟩
    have h2 : x.down ∈ (trivializationAt (E4 →L[ℝ] ℝ)
        (fun b : U2 => TangentSpace (𝓡 4) b →L[ℝ] ℝ) x₀.down).baseSet := by
      simp only [hom_trivializationAt_baseSet, Set.mem_inter_iff]; exact ⟨hx', trivial⟩
    simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply, if_pos h1, if_pos h2]
    have ht1 : ∀ r : ℝ, (if x ∈ (trivializationAt ℝ (fun _ : U2L.{u} => ℝ) x₀).baseSet then
        (trivializationAt ℝ (fun _ : U2L.{u} => ℝ) x₀ ⟨x, r⟩).2 else 0) = r := fun _ => by simp
    have ht2 : ∀ r : ℝ, (if x.down ∈ (trivializationAt ℝ (fun _ : U2 => ℝ) x₀.down).baseSet then
        (trivializationAt ℝ (fun _ : U2 => ℝ) x₀.down ⟨x.down, r⟩).2 else 0) = r := fun _ => by simp
    rw [ht1, ht2]
    change g.inner x.down (uliftTangentEquiv.{u} x ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x v))
      (uliftTangentEquiv.{u} x ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x w)) = _
    rw [symmL_ulift_eq hx v, symmL_ulift_eq hx w]

/-- Pushdown of a SmoothMetric from U2L to U2. -/
noncomputable def downSmoothMetric (g : OMA.S_mo_420270.SmoothMetric 4 U2L.{u}) :
    OMA.S_mo_420270.SmoothMetric 4 U2 where
  inner y :=
    ((uliftTangentEquiv.{u} (ULift.up.{u} y)).arrowCongr
      ((uliftTangentEquiv.{u} (ULift.up.{u} y)).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
      (g.inner (ULift.up.{u} y))
  symm y v w := g.symm (ULift.up.{u} y) _ _
  pos y v hv := g.pos (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v) fun h0 =>
    hv ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm.injective (h0.trans (map_zero _).symm))
  isVonNBounded y := by
    have hsub : {v : TangentSpace (𝓡 4) y |
        g.inner (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v)
          ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v) < 1} ⊆
        (uliftTangentEquiv.{u} (ULift.up.{u} y)).toContinuousLinearMap ''
          {w : TangentSpace (𝓡 4) (ULift.up.{u} y) | g.inner (ULift.up.{u} y) w w < 1} := by
      intro v hv
      exact ⟨(uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v, hv,
        (uliftTangentEquiv.{u} (ULift.up.{u} y)).apply_symm_apply v⟩
    exact ((g.isVonNBounded (ULift.up.{u} y)).image
      (uliftTangentEquiv.{u} (ULift.up.{u} y)).toContinuousLinearMap).subset hsub
  contMDiff := by
    intro y₀
    rw [contMDiffAt_section]
    have hbase := g.contMDiff (ULift.up.{u} y₀)
    rw [contMDiffAt_section] at hbase
    refine (hbase.comp y₀ contMDiff_uliftUp.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E4 y₀).open_source.mem_nhds (mem_chart_source E4 y₀)] with y hy
    have hy' : ULift.up.{u} y ∈ (chartAt E4 (ULift.up.{u} y₀)).source := by
      simpa [U2L.chartAt_eq, uliftHomeo, Homeomorph.ulift] using hy
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    have h1 : y ∈ (trivializationAt (E4 →L[ℝ] ℝ)
        (fun b : U2 => TangentSpace (𝓡 4) b →L[ℝ] ℝ) y₀).baseSet := by
      simp only [hom_trivializationAt_baseSet, Set.mem_inter_iff]; exact ⟨hy, trivial⟩
    have h2 : ULift.up.{u} y ∈ (trivializationAt (E4 →L[ℝ] ℝ)
        (fun b : U2L.{u} => TangentSpace (𝓡 4) b →L[ℝ] ℝ) (ULift.up.{u} y₀)).baseSet := by
      simp only [hom_trivializationAt_baseSet, Set.mem_inter_iff]; exact ⟨hy', trivial⟩
    simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_apply, if_pos h1, if_pos h2]
    have ht1 : ∀ r : ℝ, (if y ∈ (trivializationAt ℝ (fun _ : U2 => ℝ) y₀).baseSet then
        (trivializationAt ℝ (fun _ : U2 => ℝ) y₀ ⟨y, r⟩).2 else 0) = r := fun _ => by simp
    have ht2 : ∀ r : ℝ, (if ULift.up.{u} y ∈ (trivializationAt ℝ (fun _ : U2L.{u} => ℝ) (ULift.up.{u} y₀)).baseSet then
        (trivializationAt ℝ (fun _ : U2L.{u} => ℝ) (ULift.up.{u} y₀) ⟨ULift.up.{u} y, r⟩).2 else 0) = r := fun _ => by simp
    rw [ht1, ht2]
    change g.inner (ULift.up.{u} y)
      ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm ((trivializationAt E4 (TangentSpace (𝓡 4)) y₀).symmL ℝ y v))
      ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm ((trivializationAt E4 (TangentSpace (𝓡 4)) y₀).symmL ℝ y w)) = _
    have hs : ∀ u' : E4,
        (uliftTangentEquiv.{u} (ULift.up.{u} y)).symm ((trivializationAt E4 (TangentSpace (𝓡 4)) y₀).symmL ℝ y u') =
          (trivializationAt E4 (TangentSpace (𝓡 4)) (ULift.up.{u} y₀)).symmL ℝ (ULift.up.{u} y) u' := by
      intro u'
      apply (uliftTangentEquiv.{u} (ULift.up.{u} y)).injective
      rw [(uliftTangentEquiv.{u} (ULift.up.{u} y)).apply_symm_apply]
      exact (symmL_ulift_eq hy' u').symm
    rw [hs v, hs w]

lemma preservesMetric_uliftDown (g : OMA.S_mo_420270.SmoothMetric 4 U2) :
    ∀ (x : U2L.{u}) (v w : TangentSpace (𝓡 4) x),
      g.inner (uliftDiffeo x)
        (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo x v)
        (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo x w) =
      (liftSmoothMetric g).inner x v w := by
  intro x v w
  rw [mfderiv_uliftDown]
  rfl

lemma g1L_homogeneous :
    ∀ x y : U2L.{u}, ∃ f : U2L.{u} ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2L.{u},
      OMA.S_mo_420270.PreservesMetric (liftSmoothMetric g1) (liftSmoothMetric g1) f ∧ f x = y := by
  intro x y
  obtain ⟨f₀, hf₀, hxy⟩ := g1_homogeneous x.down y.down
  let f : U2L.{u} ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2L.{u} := (uliftDiffeo.{u}.trans f₀).trans uliftDiffeo.{u}.symm
  refine ⟨f, ?_, ?_⟩
  · intro z v w
    have h1 := (uliftDiffeo.{u}.contMDiff.mdifferentiable (by simp) z).hasMFDerivAt
    have h2 := (f₀.contMDiff.mdifferentiable (by simp) z.down).hasMFDerivAt
    have h3 := (uliftDiffeo.{u}.symm.contMDiff.mdifferentiable (by simp) (f₀ z.down)).hasMFDerivAt
    have hcomp := (h3.comp z (h2.comp z h1)).mfderiv
    have hv : mfderiv (𝓡 4) (𝓡 4) f z v =
        mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u}.symm (f₀ z.down)
          (mfderiv (𝓡 4) (𝓡 4) f₀ z.down (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u} z v)) :=
      congrArg (fun L => L v) hcomp
    have hw : mfderiv (𝓡 4) (𝓡 4) f z w =
        mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u}.symm (f₀ z.down)
          (mfderiv (𝓡 4) (𝓡 4) f₀ z.down (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u} z w)) :=
      congrArg (fun L => L w) hcomp
    rw [hv, hw, mfderiv_uliftUp, mfderiv_uliftDown]
    change g1.inner (f₀ z.down)
      (uliftTangentEquiv.{u} (ULift.up.{u} (f₀ z.down))
        ((uliftTangentEquiv.{u} (ULift.up.{u} (f₀ z.down))).symm
          (mfderiv (𝓡 4) (𝓡 4) f₀ z.down (uliftTangentEquiv.{u} z v))))
      (uliftTangentEquiv.{u} (ULift.up.{u} (f₀ z.down))
        ((uliftTangentEquiv.{u} (ULift.up.{u} (f₀ z.down))).symm
          (mfderiv (𝓡 4) (𝓡 4) f₀ z.down (uliftTangentEquiv.{u} z w)))) =
      g1.inner z.down (uliftTangentEquiv.{u} z v) (uliftTangentEquiv.{u} z w)
    rw [(uliftTangentEquiv.{u} _).apply_symm_apply, (uliftTangentEquiv.{u} _).apply_symm_apply]
    exact hf₀ z.down (uliftTangentEquiv.{u} z v) (uliftTangentEquiv.{u} z w)
  · change ULift.up.{u} (f₀ x.down) = y
    rw [hxy]

lemma no_left_invariant_isometry_ulift (h : OMA.S_mo_420270.SmoothMetric 4 U2L.{u})
    (hh : ∀ a : U2L.{u}, OMA.S_mo_420270.PreservesMetric h h (OMA.S_mo_420270.leftTranslation a))
    (f : U2L.{u} ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2L.{u})
    (hf : OMA.S_mo_420270.PreservesMetric (liftSmoothMetric g1) h f) : False := by
  let h₀ : OMA.S_mo_420270.SmoothMetric 4 U2 := downSmoothMetric h
  let f₀ : U2 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U2 := (uliftDiffeo.{u}.symm.trans f).trans uliftDiffeo.{u}
  have hh₀ : ∀ a : U2, OMA.S_mo_420270.PreservesMetric h₀ h₀ (OMA.S_mo_420270.leftTranslation a) := by
    intro a y v w
    have hL_eq : (OMA.S_mo_420270.leftTranslation (n := 4) a : U2 → U2) =
        (uliftDiffeo.{u} : U2L.{u} → U2) ∘
          (OMA.S_mo_420270.leftTranslation (n := 4) (ULift.up.{u} a) : U2L.{u} → U2L.{u}) ∘
            ULift.up.{u} := rfl
    have h1 := (uliftDiffeo.{u}.symm.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt
    have h2 := ((OMA.S_mo_420270.leftTranslation (n := 4) (ULift.up.{u} a)).contMDiff.mdifferentiable (by simp) (ULift.up.{u} y)).hasMFDerivAt
    have h3 := (uliftDiffeo.{u}.contMDiff.mdifferentiable (by simp) (ULift.up.{u} a * ULift.up.{u} y)).hasMFDerivAt
    have hcomp := (h3.comp y (h2.comp y h1)).mfderiv
    rw [← hL_eq] at hcomp
    have hv : mfderiv (𝓡 4) (𝓡 4) (OMA.S_mo_420270.leftTranslation (n := 4) a) y v =
        mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u} (ULift.up.{u} a * ULift.up.{u} y)
          (mfderiv (𝓡 4) (𝓡 4) (OMA.S_mo_420270.leftTranslation (n := 4) (ULift.up.{u} a)) (ULift.up.{u} y)
            (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u}.symm y v)) :=
      congrArg (fun L => L v) hcomp
    have hw : mfderiv (𝓡 4) (𝓡 4) (OMA.S_mo_420270.leftTranslation (n := 4) a) y w =
        mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u} (ULift.up.{u} a * ULift.up.{u} y)
          (mfderiv (𝓡 4) (𝓡 4) (OMA.S_mo_420270.leftTranslation (n := 4) (ULift.up.{u} a)) (ULift.up.{u} y)
            (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u}.symm y w)) :=
      congrArg (fun L => L w) hcomp
    rw [hv, hw, mfderiv_uliftDown, mfderiv_uliftUp]
    exact hh (ULift.up.{u} a) (ULift.up.{u} y)
      ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v)
      ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm w)
  have hf₀ : OMA.S_mo_420270.PreservesMetric g1 h₀ f₀ := by
    intro y v w
    have h1 := (uliftDiffeo.{u}.symm.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt
    have h2 := (f.contMDiff.mdifferentiable (by simp) (ULift.up.{u} y)).hasMFDerivAt
    have h3 := (uliftDiffeo.{u}.contMDiff.mdifferentiable (by simp) (f (ULift.up.{u} y))).hasMFDerivAt
    have hcomp := (h3.comp y (h2.comp y h1)).mfderiv
    have hv : mfderiv (𝓡 4) (𝓡 4) f₀ y v =
        mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u} (f (ULift.up.{u} y))
          (mfderiv (𝓡 4) (𝓡 4) f (ULift.up.{u} y) (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u}.symm y v)) :=
      congrArg (fun L => L v) hcomp
    have hw : mfderiv (𝓡 4) (𝓡 4) f₀ y w =
        mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u} (f (ULift.up.{u} y))
          (mfderiv (𝓡 4) (𝓡 4) f (ULift.up.{u} y) (mfderiv (𝓡 4) (𝓡 4) uliftDiffeo.{u}.symm y w)) :=
      congrArg (fun L => L w) hcomp
    rw [hv, hw, mfderiv_uliftDown, mfderiv_uliftUp]
    change h.inner (f (ULift.up.{u} y))
      ((uliftTangentEquiv.{u} (f (ULift.up.{u} y))).symm
        (uliftTangentEquiv.{u} (f (ULift.up.{u} y))
          (mfderiv (𝓡 4) (𝓡 4) f (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v))))
      ((uliftTangentEquiv.{u} (f (ULift.up.{u} y))).symm
        (uliftTangentEquiv.{u} (f (ULift.up.{u} y))
          (mfderiv (𝓡 4) (𝓡 4) f (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm w)))) =
      g1.inner y v w
    rw [(uliftTangentEquiv.{u} _).symm_apply_apply, (uliftTangentEquiv.{u} _).symm_apply_apply]
    have hres := hf (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v)
      ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm w)
    rw [hres]
    change g1.inner y (uliftTangentEquiv.{u} (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm v))
      (uliftTangentEquiv.{u} (ULift.up.{u} y) ((uliftTangentEquiv.{u} (ULift.up.{u} y)).symm w)) = g1.inner y v w
    rw [(uliftTangentEquiv.{u} _).apply_symm_apply, (uliftTangentEquiv.{u} _).apply_symm_apply]
  exact no_left_invariant_isometry h₀ hh₀ f₀ hf₀

end ULiftU2

end Disproof_mo_420270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420270.main) := by
  intro hmain
  obtain ⟨h, hh, f, hf⟩ :=
    hmain 4 Disproof_mo_420270.U2L (Disproof_mo_420270.liftSmoothMetric Disproof_mo_420270.g1)
      Disproof_mo_420270.g1L_homogeneous
  exact Disproof_mo_420270.no_left_invariant_isometry_ulift h hh f hf

end
