import OMAStatements.S_mo_122356
import Mathlib

namespace OMA.P_mo_122356

open OMA.S_mo_122356


private lemma qmul_eq (a b c : Quaternion ℝ)
    (h1 : a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK = c.re)
    (h2 : a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ = c.imI)
    (h3 : a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI = c.imJ)
    (h4 : a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re = c.imK) :
    a * b = c := by
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; linarith
  · rw [Quaternion.imI_mul]; linarith
  · rw [Quaternion.imJ_mul]; linarith
  · rw [Quaternion.imK_mul]; linarith

private lemma normSq_smul_real (r : ℝ) (q : Quaternion ℝ) :
    Quaternion.normSq (r • q) = r ^ 2 * Quaternion.normSq q := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    smul_eq_mul]
  ring

private lemma mul_star_eq_normSq (q : Quaternion ℝ) :
    q * star q = Quaternion.coe (R := ℝ) (Quaternion.normSq q) :=
  Quaternion.self_mul_star q

private lemma star_mul_eq_normSq (q : Quaternion ℝ) :
    star q * q = Quaternion.coe (R := ℝ) (Quaternion.normSq q) :=
  Quaternion.star_mul_self q

private lemma coe_real_mul_eq_smul (r : ℝ) (q : Quaternion ℝ) :
    Quaternion.coe (R := ℝ) r * q = r • q :=
  Quaternion.coe_mul_eq_smul r q

private lemma mul_smul_comm_q (r : ℝ) (a b : Quaternion ℝ) :
    a * (r • b) = r • (a * b) := by
  apply Quaternion.ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] 

private lemma normSq_eq_zero_iff (q : Quaternion ℝ) :
    Quaternion.normSq q = 0 ↔ q = 0 := by
  rw [Quaternion.normSq_def']
  constructor
  · intro h
    have hre : q.re = 0 := by
      have : q.re * q.re = 0 := by
        nlinarith [mul_self_nonneg q.re, mul_self_nonneg q.imI,
          mul_self_nonneg q.imJ, mul_self_nonneg q.imK]
      exact mul_self_eq_zero.mp this
    have hi : q.imI = 0 := by
      have : q.imI * q.imI = 0 := by
        nlinarith [mul_self_nonneg q.re, mul_self_nonneg q.imI,
          mul_self_nonneg q.imJ, mul_self_nonneg q.imK]
      exact mul_self_eq_zero.mp this
    have hj : q.imJ = 0 := by
      have : q.imJ * q.imJ = 0 := by
        nlinarith [mul_self_nonneg q.re, mul_self_nonneg q.imI,
          mul_self_nonneg q.imJ, mul_self_nonneg q.imK]
      exact mul_self_eq_zero.mp this
    have hk : q.imK = 0 := by
      have : q.imK * q.imK = 0 := by
        nlinarith [mul_self_nonneg q.re, mul_self_nonneg q.imI,
          mul_self_nonneg q.imJ, mul_self_nonneg q.imK]
      exact mul_self_eq_zero.mp this
    ext <;> simp [hre, hi, hj, hk, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]
  · intro h; simp [h, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]

private lemma normSq_coe_real (r : ℝ) : Quaternion.normSq (Quaternion.coe (R := ℝ) r) = r ^ 2 := by
  rw [Quaternion.normSq_def']; simp [sq]

end OMA.P_mo_122356

open OMA.S_mo_122356 OMA.P_mo_122356 in
/-- Solution to `OMA.S_mo_122356.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_122356.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuity of qHopf
    refine Continuous.prodMk ?_ ?_
    · exact (Quaternion.continuous_normSq.comp continuous_fst).sub
        (Quaternion.continuous_normSq.comp continuous_snd)
    · have h1 : Continuous (fun p : Quaternion ℝ × Quaternion ℝ => p.1) := continuous_fst
      have h2 : Continuous (fun p : Quaternion ℝ × Quaternion ℝ => p.2) := continuous_snd
      have hc : Continuous (fun _ : Quaternion ℝ × Quaternion ℝ => (2 : ℝ)) := continuous_const
      exact hc.smul (h1.mul h2.star)
  · -- Sphere preservation S⁷ → S⁴
    intro p hp
    unfold inS7 at hp
    unfold inS4 qHopf
    dsimp only
    rw [normSq_smul_real, map_mul, Quaternion.normSq_star]
    nlinarith
  · -- Surjectivity S⁷ → S⁴
    rintro ⟨t, v⟩ hw
    unfold inS4 at hw
    dsimp only at hw
    have hv_nn : 0 ≤ Quaternion.normSq v := Quaternion.normSq_nonneg
    have ht_le : t ≤ 1 := by nlinarith
    have ht_ge : -1 ≤ t := by nlinarith
    by_cases htm : t = -1
    · rw [htm] at hw ⊢
      have hv0 : v = 0 := (normSq_eq_zero_iff v).mp (by nlinarith)
      refine ⟨(0, 1), by simp [inS7], ?_⟩
      simp [qHopf, hv0]
    · have hpos : 0 < (1 + t) / 2 := by
        have : -1 < t := lt_of_le_of_ne ht_ge (Ne.symm htm)
        linarith
      let r : ℝ := Real.sqrt ((1 + t) / 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = (1 + t) / 2 := Real.sq_sqrt hpos.le
      let q1 : Quaternion ℝ := Quaternion.coe r
      let q2 : Quaternion ℝ := ((2 * r)⁻¹ : ℝ) • star v
      have hq1_ns : Quaternion.normSq q1 = (1 + t) / 2 := by
        dsimp only [q1]; rw [normSq_coe_real, hr_sq]
      have hq2_ns : Quaternion.normSq q2 = (1 - t) / 2 := by
        dsimp only [q2]
        rw [normSq_smul_real, Quaternion.normSq_star, inv_pow]
        have hvn : Quaternion.normSq v = 1 - t ^ 2 := by linarith
        rw [hvn, show (2 * r) ^ 2 = 4 * r ^ 2 by ring, hr_sq]
        have hne : (1 + t : ℝ) ≠ 0 := by linarith
        field_simp [hne]; ring
      refine ⟨(q1, q2), ?_, ?_⟩
      · unfold inS7; dsimp only; rw [hq1_ns, hq2_ns]; ring
      · unfold qHopf; dsimp only
        refine Prod.ext (by rw [hq1_ns, hq2_ns]; ring) ?_
        dsimp only [q1, q2]
        have hstar : star (((2 * r)⁻¹ : ℝ) • star v) = ((2 * r)⁻¹ : ℝ) • v := by
          ext <;> simp
        rw [hstar]
        ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
          field_simp [hr_pos.ne']
  · -- Right S³-invariance
    rintro ⟨p1, p2⟩ u hu
    unfold inS3 at hu
    unfold qHopf; dsimp only
    rw [Prod.mk.injEq]; constructor
    · simp only [map_mul, hu, mul_one]
    · congr 1
      rw [star_mul, mul_assoc p1 u, ← mul_assoc u (star u), mul_star_eq_normSq, hu, Quaternion.coe_one, one_mul]
  · -- Free right S³-action on S⁷
    rintro ⟨p1, p2⟩ u hp _ heq
    unfold inS7 at hp; dsimp only at hp
    have h1 : p1 * u = p1 := congrArg Prod.fst heq
    have h2 : p2 * u = p2 := congrArg Prod.snd heq
    by_cases hp1 : p1 = 0
    · have hp2 : p2 ≠ 0 := by
        intro h0; simp [hp1, h0] at hp
      have hn : Quaternion.normSq p2 ≠ 0 := fun h0 => hp2 ((normSq_eq_zero_iff p2).mp h0)
      have hmul := congrArg (star p2 * ·) h2
      rw [← mul_assoc, star_mul_eq_normSq] at hmul
      have hinv := congrArg (((Quaternion.normSq p2)⁻¹ : ℝ) • ·) hmul
      have hsm : ∀ x : Quaternion ℝ, ((Quaternion.normSq p2)⁻¹ : ℝ) • (Quaternion.coe (R := ℝ) (Quaternion.normSq p2) * x) = x := by
        intro x; rw [coe_real_mul_eq_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]
      rw [hsm] at hinv
      have hrhs : ((Quaternion.normSq p2)⁻¹ : ℝ) • Quaternion.coe (R := ℝ) (Quaternion.normSq p2) = 1 := by
        rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, inv_mul_cancel₀ hn, Quaternion.coe_one]
      simpa [hrhs] using hinv
    · have hn : Quaternion.normSq p1 ≠ 0 := fun h0 => hp1 ((normSq_eq_zero_iff p1).mp h0)
      have hmul := congrArg (star p1 * ·) h1
      rw [← mul_assoc, star_mul_eq_normSq] at hmul
      have hinv := congrArg (((Quaternion.normSq p1)⁻¹ : ℝ) • ·) hmul
      have hsm : ∀ x : Quaternion ℝ, ((Quaternion.normSq p1)⁻¹ : ℝ) • (Quaternion.coe (R := ℝ) (Quaternion.normSq p1) * x) = x := by
        intro x; rw [coe_real_mul_eq_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]
      rw [hsm] at hinv
      have hrhs : ((Quaternion.normSq p1)⁻¹ : ℝ) • Quaternion.coe (R := ℝ) (Quaternion.normSq p1) = 1 := by
        rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, inv_mul_cancel₀ hn, Quaternion.coe_one]
      simpa [hrhs] using hinv
  · -- Exact S³-orbit fibers on S⁷
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hp hq
    constructor
    · intro heq
      have hdiff : Quaternion.normSq p1 - Quaternion.normSq p2 =
          Quaternion.normSq q1 - Quaternion.normSq q2 := congrArg Prod.fst heq
      have hprod2 : (2 : ℝ) • (p1 * star p2) = (2 : ℝ) • (q1 * star q2) := congrArg Prod.snd heq
      have hprod : p1 * star p2 = q1 * star q2 := by
        have h := congrArg ((2 : ℝ)⁻¹ • ·) hprod2
        simpa [smul_smul] using h
      unfold inS7 at hp hq; dsimp only at hp hq
      have hns1 : Quaternion.normSq q1 = Quaternion.normSq p1 := by linarith
      have hns2 : Quaternion.normSq q2 = Quaternion.normSq p2 := by linarith
      by_cases hp1 : Quaternion.normSq p1 = 0
      · have hp1z : p1 = 0 := (normSq_eq_zero_iff p1).mp hp1
        have hq1z : q1 = 0 := (normSq_eq_zero_iff q1).mp (by linarith)
        have hp2_ns : Quaternion.normSq p2 = 1 := by linarith
        let u : Quaternion ℝ := star p2 * q2
        have hu_ns : inS3 u := by
          unfold inS3; dsimp only [u]; rw [map_mul, Quaternion.normSq_star, hp2_ns, hns2, hp2_ns, mul_one]
        refine ⟨u, hu_ns, Prod.ext (by simp [hp1z, hq1z]) ?_⟩
        dsimp only [u]
        rw [← mul_assoc, mul_star_eq_normSq, hp2_ns, Quaternion.coe_one, one_mul]
      · let r1 : ℝ := Quaternion.normSq p1
        let u : Quaternion ℝ := r1⁻¹ • (star p1 * q1)
        have hu_ns : inS3 u := by
          unfold inS3; dsimp only [u]
          rw [normSq_smul_real, map_mul, Quaternion.normSq_star, hns1]
          change r1⁻¹ ^ 2 * (r1 * r1) = 1
          field_simp [hp1]
          exact div_self hp1
        have hq1_eq : q1 = p1 * u := by
          dsimp only [u]
          rw [mul_smul_comm_q, ← mul_assoc, mul_star_eq_normSq]
          change q1 = r1⁻¹ • (Quaternion.coe r1 * q1)
          rw [coe_real_mul_eq_smul, smul_smul, inv_mul_cancel₀ hp1, one_smul]
        have hq2_eq : q2 = p2 * u := by
          have hsp : p1 * star p2 = p1 * (u * star q2) := by
            rw [hprod, hq1_eq, mul_assoc]
          have hcancel : star p2 = u * star q2 := by
            have hm := congrArg (star p1 * ·) hsp
            rw [← mul_assoc, ← mul_assoc, star_mul_eq_normSq] at hm
            have hi := congrArg (r1⁻¹ • ·) hm
            have hsm : ∀ x : Quaternion ℝ, r1⁻¹ • (Quaternion.coe (R := ℝ) (Quaternion.normSq p1) * x) = x := fun x => by
              change r1⁻¹ • (Quaternion.coe (R := ℝ) r1 * x) = x
              rw [coe_real_mul_eq_smul, smul_smul, inv_mul_cancel₀ hp1, one_smul]
            simpa [hsm] using hi
          have hst := congrArg star hcancel
          rw [star_star, star_mul, star_star] at hst
          have hmu := congrArg (· * u) hst
          rw [mul_assoc, star_mul_eq_normSq, hu_ns] at hmu
          simpa using hmu.symm
        exact ⟨u, hu_ns, Prod.ext hq1_eq hq2_eq⟩
    · rintro ⟨u, hu, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      unfold inS3 at hu
      unfold qHopf; dsimp only
      rw [Prod.mk.injEq]; constructor
      · simp only [map_mul, hu, mul_one]
      · congr 1
        rw [star_mul, mul_assoc p1 u, ← mul_assoc u (star u), mul_star_eq_normSq, hu]
        simp
  · -- Q₈ ⊂ S³ properties and free 8-element action on S³
    have hinj8 : Function.Injective q8Elem := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [q8Elem] at hab ⊢ <;>
        (try have h := congrArg QuaternionAlgebra.re hab; norm_num at h) <;>
        (try have h := congrArg QuaternionAlgebra.imI hab; norm_num at h) <;>
        (try have h := congrArg QuaternionAlgebra.imJ hab; norm_num at h) <;>
        (try have h := congrArg QuaternionAlgebra.imK hab; norm_num at h)
    have hmem8 : ∀ a : Fin 8, inS3 (q8Elem a) := by
      intro a; fin_cases a <;> (unfold inS3; rw [Quaternion.normSq_def']; dsimp only [q8Elem]; norm_num)
    have hmul8 : ∀ a b : Fin 8, ∃ c : Fin 8, q8Elem a * q8Elem b = q8Elem c := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
    have hinv8 : ∀ a : Fin 8, ∃ b : Fin 8, q8Elem a * q8Elem b = 1 ∧ q8Elem b * q8Elem a = 1 := by
      intro a
      fin_cases a
      · exact ⟨0, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨1, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨3, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨2, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨5, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨4, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨7, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
      · exact ⟨6, by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num),
                  by apply qmul_eq <;> ((try rw [show (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ from rfl]); dsimp only [q8Elem]; norm_num)⟩
    have hnonab : q8Elem 2 * q8Elem 4 ≠ q8Elem 4 * q8Elem 2 := by
      intro h
      have hk := congrArg QuaternionAlgebra.imK h
      rw [Quaternion.imK_mul, Quaternion.imK_mul] at hk; dsimp only [q8Elem] at hk
      norm_num at hk
    refine ⟨hinj8, hmem8, hmul8, hinv8, hnonab, fun x hx => ⟨?_, ?_⟩⟩
    · intro a b hab
      apply hinj8
      have hm := congrArg (star x * ·) hab
      rw [← mul_assoc, ← mul_assoc, star_mul_eq_normSq, hx] at hm
      simpa using hm
    · intro a; unfold inS3 at hx ⊢; rw [map_mul, hx, hmem8 a, mul_one]
