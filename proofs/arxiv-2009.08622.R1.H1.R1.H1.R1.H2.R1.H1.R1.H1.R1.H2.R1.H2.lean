import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.P_arxiv_2009_08622_H2

open Polynomial
open OMA.S_arxiv_2009_08622

lemma ideal_sq_le {R : Type*} [CommRing R] {d : R} {m : ℕ} {I J : Ideal R}
    (h : Ideal.span {d ^ m} * I ≤ J) :
    Ideal.span {d ^ (2 * m)} * I ^ 2 ≤ J ^ 2 := by
  have hpow : Ideal.span {d ^ (2 * m)} = Ideal.span {d ^ m} * Ideal.span {d ^ m} := by
    rw [Ideal.span_singleton_mul_span_singleton, ← pow_add, two_mul]
  rw [hpow, sq, sq]
  calc
    Ideal.span {d ^ m} * Ideal.span {d ^ m} * (I * I)
        = (Ideal.span {d ^ m} * I) * (Ideal.span {d ^ m} * I) := by ring
    _ ≤ J * J := Ideal.mul_mono h h

lemma ideal_principal_mul_sq {R : Type*} [CommRing R] (x : R) (I : Ideal R) :
    (Ideal.span {x} * I) ^ 2 = Ideal.span {x ^ 2} * I ^ 2 := by
  rw [mul_pow, sq, Ideal.span_singleton_mul_span_singleton, ← sq]

lemma span_le_exists_mul {R : Type*} [CommRing R] {d x y : R} {k : ℕ}
    (h : Ideal.span {d ^ k} * Ideal.span {x} ≤ Ideal.span {y}) :
    ∃ r : R, r * y = d ^ k * x := by
  rw [Ideal.span_singleton_mul_span_singleton] at h
  have hmem : d ^ k * x ∈ Ideal.span {y} := h (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨r, by rw [mul_comm, ← hr]⟩

end OMA.P_arxiv_2009_08622_H2

open Polynomial OMA.S_arxiv_2009_08622 OMA.P_arxiv_2009_08622_H2 in
theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro P _ g d _ S hS
  let L := AdjoinRoot g
  let O := integralClosure ℚ[X] L
  let dO : O := algebraMap ℚ[X] O d
  let dL : L := algebraMap ℚ[X] L d
  have hd_coe : (dO : L) = dL := rfl
  let Valid (b : Ideal O) : Prop :=
    ∃ (zb : O) (ab : Ideal O) (fb hb : O) (m1 m2 : ℕ),
      IsUnit (zb : L) ∧ IsUnit (fb : L) ∧ IsUnit (hb : L) ∧
      Ideal.span {dO ^ m1} * Ideal.span {zb} ≤ ab ^ 2 ∧
      Ideal.span {dO ^ m1} * ab ^ 2 ≤ Ideal.span {zb} ∧
      Ideal.span {dO ^ m2} * (Ideal.span {fb} * ab) ≤ Ideal.span {hb} * b ∧
      Ideal.span {dO ^ m2} * (Ideal.span {hb} * b) ≤ Ideal.span {fb} * ab
  let rep : Ideal O → L := fun b =>
    if h : Valid b then ((Classical.choose h : O) : L) else 0
  refine ⟨S.image rep, ?_⟩
  intro z hz_unit ⟨hzO, a, m, hza1, hza2⟩
  let zO : O := ⟨z, hzO⟩
  obtain ⟨b, hbS, f, h, hf_unit, hh_unit, m2, hfa1, hfa2⟩ :=
    hS zO a hz_unit ⟨m, hza1, hza2⟩
  have hvb : Valid b := ⟨zO, a, f, h, m, m2, hz_unit, hf_unit, hh_unit, hza1, hza2, hfa1, hfa2⟩
  have hsT : rep b ∈ S.image rep := Finset.mem_image_of_mem rep hbS
  have hrep : rep b = ((Classical.choose hvb : O) : L) := dif_pos hvb
  let zb : O := Classical.choose hvb
  obtain ⟨ab, fb, hb, m1b, m2b, hzb_unit, hfb_unit, hhb_unit, hzb1, hzb2, hfb1, hfb2⟩ :=
    Classical.choose_spec hvb
  -- Square the two ideal equivalences
  have hfa1_sq : Ideal.span {dO ^ (2 * m2)} * (Ideal.span {f ^ 2} * a ^ 2) ≤ Ideal.span {h ^ 2} * b ^ 2 := by
    simpa only [ideal_principal_mul_sq] using ideal_sq_le hfa1
  have hfa2_sq : Ideal.span {dO ^ (2 * m2)} * (Ideal.span {h ^ 2} * b ^ 2) ≤ Ideal.span {f ^ 2} * a ^ 2 := by
    simpa only [ideal_principal_mul_sq] using ideal_sq_le hfa2
  have hfb1_sq : Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {fb ^ 2} * ab ^ 2) ≤ Ideal.span {hb ^ 2} * b ^ 2 := by
    simpa only [ideal_principal_mul_sq] using ideal_sq_le hfb1
  have hfb2_sq : Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {hb ^ 2} * b ^ 2) ≤ Ideal.span {fb ^ 2} * ab ^ 2 := by
    simpa only [ideal_principal_mul_sq] using ideal_sq_le hfb2
  let x : O := f ^ 2 * hb ^ 2 * zO
  let y : O := h ^ 2 * fb ^ 2 * zb
  let k : ℕ := m + 2 * m2 + 2 * m2b + m1b
  have hxy : Ideal.span {dO ^ k} * Ideal.span {x} ≤ Ideal.span {y} := by
    have hstep1 : Ideal.span {dO ^ m} * Ideal.span {x} ≤ Ideal.span {f ^ 2 * hb ^ 2} * a ^ 2 := by
      have : Ideal.span {x} = Ideal.span {f ^ 2 * hb ^ 2} * Ideal.span {zO} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [this, mul_left_comm]
      exact Ideal.mul_mono_right hza1
    have hstep2 : Ideal.span {dO ^ (2 * m2)} * (Ideal.span {f ^ 2 * hb ^ 2} * a ^ 2) ≤
        Ideal.span {h ^ 2 * hb ^ 2} * b ^ 2 := by
      have h1 : Ideal.span {f ^ 2 * hb ^ 2} = Ideal.span {hb ^ 2} * Ideal.span {f ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton, mul_comm]
      have h2 : Ideal.span {h ^ 2 * hb ^ 2} = Ideal.span {hb ^ 2} * Ideal.span {h ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton, mul_comm]
      rw [h1, h2]
      calc
        Ideal.span {dO ^ (2 * m2)} * (Ideal.span {hb ^ 2} * Ideal.span {f ^ 2} * a ^ 2)
            = Ideal.span {hb ^ 2} * (Ideal.span {dO ^ (2 * m2)} * (Ideal.span {f ^ 2} * a ^ 2)) := by ring
        _ ≤ Ideal.span {hb ^ 2} * (Ideal.span {h ^ 2} * b ^ 2) := Ideal.mul_mono_right hfa1_sq
        _ = Ideal.span {hb ^ 2} * Ideal.span {h ^ 2} * b ^ 2 := by ring
    have hstep3 : Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {h ^ 2 * hb ^ 2} * b ^ 2) ≤
        Ideal.span {h ^ 2 * fb ^ 2} * ab ^ 2 := by
      have h1 : Ideal.span {h ^ 2 * hb ^ 2} = Ideal.span {h ^ 2} * Ideal.span {hb ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      have h2 : Ideal.span {h ^ 2 * fb ^ 2} = Ideal.span {h ^ 2} * Ideal.span {fb ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [h1, h2]
      calc
        Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {h ^ 2} * Ideal.span {hb ^ 2} * b ^ 2)
            = Ideal.span {h ^ 2} * (Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {hb ^ 2} * b ^ 2)) := by ring
        _ ≤ Ideal.span {h ^ 2} * (Ideal.span {fb ^ 2} * ab ^ 2) := Ideal.mul_mono_right hfb2_sq
        _ = Ideal.span {h ^ 2} * Ideal.span {fb ^ 2} * ab ^ 2 := by ring
    have hstep4 : Ideal.span {dO ^ m1b} * (Ideal.span {h ^ 2 * fb ^ 2} * ab ^ 2) ≤ Ideal.span {y} := by
      have : Ideal.span {y} = Ideal.span {h ^ 2 * fb ^ 2} * Ideal.span {zb} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [this, mul_left_comm]
      exact Ideal.mul_mono_right hzb2
    have hk : Ideal.span {dO ^ k} = Ideal.span {dO ^ m1b} * Ideal.span {dO ^ (2 * m2b)} *
        Ideal.span {dO ^ (2 * m2)} * Ideal.span {dO ^ m} := by
      simp only [Ideal.span_singleton_mul_span_singleton, ← pow_add]
      have hkeq : k = m1b + 2 * m2b + 2 * m2 + m := by dsimp only [k]; omega
      rw [hkeq]
    rw [hk]
    calc
      Ideal.span {dO ^ m1b} * Ideal.span {dO ^ (2 * m2b)} * Ideal.span {dO ^ (2 * m2)} *
          Ideal.span {dO ^ m} * Ideal.span {x}
          = Ideal.span {dO ^ m1b} * (Ideal.span {dO ^ (2 * m2b)} *
              (Ideal.span {dO ^ (2 * m2)} * (Ideal.span {dO ^ m} * Ideal.span {x}))) := by ring
      _ ≤ Ideal.span {dO ^ m1b} * (Ideal.span {dO ^ (2 * m2b)} *
              (Ideal.span {dO ^ (2 * m2)} * (Ideal.span {f ^ 2 * hb ^ 2} * a ^ 2))) :=
          Ideal.mul_mono_right (Ideal.mul_mono_right (Ideal.mul_mono_right hstep1))
      _ ≤ Ideal.span {dO ^ m1b} * (Ideal.span {dO ^ (2 * m2b)} *
              (Ideal.span {h ^ 2 * hb ^ 2} * b ^ 2)) :=
          Ideal.mul_mono_right (Ideal.mul_mono_right hstep2)
      _ ≤ Ideal.span {dO ^ m1b} * (Ideal.span {h ^ 2 * fb ^ 2} * ab ^ 2) :=
          Ideal.mul_mono_right hstep3
      _ ≤ Ideal.span {y} := hstep4
  have hyx : Ideal.span {dO ^ k} * Ideal.span {y} ≤ Ideal.span {x} := by
    have hstep1 : Ideal.span {dO ^ m1b} * Ideal.span {y} ≤ Ideal.span {h ^ 2 * fb ^ 2} * ab ^ 2 := by
      have : Ideal.span {y} = Ideal.span {h ^ 2 * fb ^ 2} * Ideal.span {zb} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [this, mul_left_comm]
      exact Ideal.mul_mono_right hzb1
    have hstep2 : Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {h ^ 2 * fb ^ 2} * ab ^ 2) ≤
        Ideal.span {h ^ 2 * hb ^ 2} * b ^ 2 := by
      have h1 : Ideal.span {h ^ 2 * fb ^ 2} = Ideal.span {h ^ 2} * Ideal.span {fb ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      have h2 : Ideal.span {h ^ 2 * hb ^ 2} = Ideal.span {h ^ 2} * Ideal.span {hb ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [h1, h2]
      calc
        Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {h ^ 2} * Ideal.span {fb ^ 2} * ab ^ 2)
            = Ideal.span {h ^ 2} * (Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {fb ^ 2} * ab ^ 2)) := by ring
        _ ≤ Ideal.span {h ^ 2} * (Ideal.span {hb ^ 2} * b ^ 2) := Ideal.mul_mono_right hfb1_sq
        _ = Ideal.span {h ^ 2} * Ideal.span {hb ^ 2} * b ^ 2 := by ring
    have hstep3 : Ideal.span {dO ^ (2 * m2)} * (Ideal.span {h ^ 2 * hb ^ 2} * b ^ 2) ≤
        Ideal.span {f ^ 2 * hb ^ 2} * a ^ 2 := by
      have h1 : Ideal.span {h ^ 2 * hb ^ 2} = Ideal.span {hb ^ 2} * Ideal.span {h ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton, mul_comm]
      have h2 : Ideal.span {f ^ 2 * hb ^ 2} = Ideal.span {hb ^ 2} * Ideal.span {f ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton, mul_comm]
      rw [h1, h2]
      calc
        Ideal.span {dO ^ (2 * m2)} * (Ideal.span {hb ^ 2} * Ideal.span {h ^ 2} * b ^ 2)
            = Ideal.span {hb ^ 2} * (Ideal.span {dO ^ (2 * m2)} * (Ideal.span {h ^ 2} * b ^ 2)) := by ring
        _ ≤ Ideal.span {hb ^ 2} * (Ideal.span {f ^ 2} * a ^ 2) := Ideal.mul_mono_right hfa2_sq
        _ = Ideal.span {hb ^ 2} * Ideal.span {f ^ 2} * a ^ 2 := by ring
    have hstep4 : Ideal.span {dO ^ m} * (Ideal.span {f ^ 2 * hb ^ 2} * a ^ 2) ≤ Ideal.span {x} := by
      have : Ideal.span {x} = Ideal.span {f ^ 2 * hb ^ 2} * Ideal.span {zO} := by
        rw [Ideal.span_singleton_mul_span_singleton]
      rw [this, mul_left_comm]
      exact Ideal.mul_mono_right hza2
    have hk : Ideal.span {dO ^ k} = Ideal.span {dO ^ m} * Ideal.span {dO ^ (2 * m2)} *
        Ideal.span {dO ^ (2 * m2b)} * Ideal.span {dO ^ m1b} := by
      simp only [Ideal.span_singleton_mul_span_singleton, ← pow_add]
      rfl
    rw [hk]
    calc
      Ideal.span {dO ^ m} * Ideal.span {dO ^ (2 * m2)} * Ideal.span {dO ^ (2 * m2b)} *
          Ideal.span {dO ^ m1b} * Ideal.span {y}
          = Ideal.span {dO ^ m} * (Ideal.span {dO ^ (2 * m2)} *
              (Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {dO ^ m1b} * Ideal.span {y}))) := by ring
      _ ≤ Ideal.span {dO ^ m} * (Ideal.span {dO ^ (2 * m2)} *
              (Ideal.span {dO ^ (2 * m2b)} * (Ideal.span {h ^ 2 * fb ^ 2} * ab ^ 2))) :=
          Ideal.mul_mono_right (Ideal.mul_mono_right (Ideal.mul_mono_right hstep1))
      _ ≤ Ideal.span {dO ^ m} * (Ideal.span {dO ^ (2 * m2)} *
              (Ideal.span {h ^ 2 * hb ^ 2} * b ^ 2)) :=
          Ideal.mul_mono_right (Ideal.mul_mono_right hstep2)
      _ ≤ Ideal.span {dO ^ m} * (Ideal.span {f ^ 2 * hb ^ 2} * a ^ 2) :=
          Ideal.mul_mono_right hstep3
      _ ≤ Ideal.span {x} := hstep4
  obtain ⟨r1, hr1⟩ := span_le_exists_mul hxy
  obtain ⟨r2, hr2⟩ := span_le_exists_mul hyx
  -- Lift to L using units
  obtain ⟨uf, huf⟩ := hf_unit
  obtain ⟨uhb, huhb⟩ := hhb_unit
  obtain ⟨uh, huh⟩ := hh_unit
  obtain ⟨ufb, hufb⟩ := hfb_unit
  obtain ⟨uzb, huzb⟩ := hzb_unit
  obtain ⟨uz, huz⟩ := hz_unit
  have hx_unit : IsUnit (x : L) :=
    ⟨uf ^ 2 * uhb ^ 2 * uz, by simp [x, zO, huf, huhb, huz]⟩
  have hy_unit : IsUnit (y : L) :=
    ⟨uh ^ 2 * ufb ^ 2 * uzb, by simp [y, zb, huh, hufb, huzb]⟩
  obtain ⟨ux, hux⟩ := hx_unit
  obtain ⟨uy, huy⟩ := hy_unit
  let u : L := (ux : L) * (uy⁻¹ : Lˣ)
  let v : L := (uy : L) * (ux⁻¹ : Lˣ)
  let w : L := (h : L) * (fb : L) * ((uf⁻¹ : Lˣ) * (uhb⁻¹ : Lˣ))
  refine ⟨rep b, hsT, u, v, w, ?_, ⟨k, ?_, ?_⟩, ?_⟩
  · dsimp only [u, v]
    calc
      (ux : L) * (uy⁻¹ : Lˣ) * ((uy : L) * (ux⁻¹ : Lˣ))
          = ((ux : L) * (ux⁻¹ : Lˣ)) * ((uy⁻¹ : Lˣ) * (uy : L)) := by ring
      _ = 1 * 1 := by simp
      _ = 1 := one_mul 1
  · have hr1L : (r1 : L) * (uy : L) = dL ^ k * (ux : L) := by
      have := congrArg (fun t : O => (t : L)) hr1
      simpa only [Submonoid.coe_mul, Subsemiring.coe_mul, Subalgebra.coe_mul,
        Subalgebra.coe_pow, hd_coe, hux, huy] using this
    have hu_eq : dL ^ k * u = (r1 : L) := by
      dsimp only [u]
      calc
        dL ^ k * ((ux : L) * (uy⁻¹ : Lˣ))
            = (dL ^ k * (ux : L)) * (uy⁻¹ : Lˣ) := by ring
        _ = ((r1 : L) * (uy : L)) * (uy⁻¹ : Lˣ) := by rw [← hr1L]
        _ = (r1 : L) * ((uy : L) * (uy⁻¹ : Lˣ)) := by ring
        _ = (r1 : L) := by simp
    rw [hu_eq]
    exact r1.2
  · have hr2L : (r2 : L) * (ux : L) = dL ^ k * (uy : L) := by
      have := congrArg (fun t : O => (t : L)) hr2
      simpa only [Submonoid.coe_mul, Subsemiring.coe_mul, Subalgebra.coe_mul,
        Subalgebra.coe_pow, hd_coe, hux, huy] using this
    have hv_eq : dL ^ k * v = (r2 : L) := by
      dsimp only [v]
      calc
        dL ^ k * ((uy : L) * (ux⁻¹ : Lˣ))
            = (dL ^ k * (uy : L)) * (ux⁻¹ : Lˣ) := by ring
        _ = ((r2 : L) * (ux : L)) * (ux⁻¹ : Lˣ) := by rw [← hr2L]
        _ = (r2 : L) * ((ux : L) * (ux⁻¹ : Lˣ)) := by ring
        _ = (r2 : L) := by simp
    rw [hv_eq]
    exact r2.2
  · rw [hrep]
    dsimp only [u, w]
    have hx_val : (ux : L) = (uf : L) ^ 2 * (uhb : L) ^ 2 * z := by
      rw [hux]; simp [x, zO, huf, huhb]
    have hy_val : (uy : L) = (h : L) ^ 2 * (fb : L) ^ 2 * (zb : L) := by
      rw [huy]; simp [y]
    have hmul : (zb : L) * ((ux : L) * (uy⁻¹ : Lˣ)) * ((h : L) * (fb : L) * ((uf⁻¹ : Lˣ) * (uhb⁻¹ : Lˣ))) ^ 2 =
        ((uy : L) * (uy⁻¹ : Lˣ)) * (((uf : L) * (uf⁻¹ : Lˣ)) ^ 2) * (((uhb : L) * (uhb⁻¹ : Lˣ)) ^ 2) * z := by
      rw [hx_val, hy_val]
      ring
    rw [hmul]
    simp
