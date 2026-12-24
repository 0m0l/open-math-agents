import OMAStatements.S_mo_289050
import Mathlib

open OMA.S_mo_289050 in
theorem OMA.solution : type_of% @OMA.S_mo_289050.main := by
  intro p q X Y g
  have hdet_pauli : ∀ r : MinkC, (pauliMap r).det = minkQ r := by
    rintro ⟨t, x, y, z⟩
    simp only [pauliMap, minkQ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.det_fin_two_of]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination y ^ 2 * hI
  refine ⟨?_, ?_, hdet_pauli p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MinkC, Module.finrank_prod, Module.finrank_self]
  · simp [Twist, Module.finrank_prod, Module.finrank_self]
  · rcases p with ⟨t, x, y, z⟩
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).im) h
      have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
      have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
      simp [pauliMap, Matrix.conjTranspose_apply] at h00 h11 h01r h01i
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨ht, hx, hy, hz⟩
      dsimp only at ht hx hy hz
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliMap, Matrix.conjTranspose_apply, Complex.ext_iff, ht, hx, hy, hz]
  · have hinj : Function.Injective (graphEmbed X) := fun u v h => congrArg Prod.fst h
    have he := LinearEquiv.ofInjective (graphEmbed X) hinj
    change Module.finrank ℂ (LinearMap.range (graphEmbed X)) = 2
    rw [← he.finrank_eq, Module.finrank_pi]
    simp
  · intro h
    ext i j
    have hv : graphEmbed X (Pi.single j 1) ∈ penrosePlane Y := by
      rw [← h]; exact ⟨Pi.single j 1, rfl⟩
    rcases hv with ⟨w, hw⟩
    have hw1 : w = Pi.single j 1 := congrArg Prod.fst hw
    have hw2 : Y.mulVec (Pi.single j 1) = X.mulVec (Pi.single j 1) := by
      have hs := congrArg Prod.snd hw
      simp only [graphEmbed, LinearMap.coe_mk, AddHom.coe_mk] at hs
      rwa [hw1] at hs
    have hi := congrFun hw2 i
    simpa [Matrix.mulVec_single] using hi.symm
  · rw [← hdet_pauli (p - q), map_sub]
    constructor
    · rintro ⟨z, hz, ⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
      have hw : w1 = w2 := (congrArg Prod.fst hw1).trans (congrArg Prod.fst hw2).symm
      subst hw
      have hne : w1 ≠ 0 := fun h0 => by
        subst h0; apply hz
        rw [← hw1]; exact map_zero (graphEmbed (pauliMap p))
      have hmul : (pauliMap p - pauliMap q).mulVec w1 = 0 := by
        rw [Matrix.sub_mulVec]
        have hs : (pauliMap p).mulVec w1 = (pauliMap q).mulVec w1 :=
          (congrArg Prod.snd hw1).trans (congrArg Prod.snd hw2).symm
        rw [hs, sub_self]
      by_contra hdet
      have hker := Matrix.isUnit_iff_isUnit_det (pauliMap p - pauliMap q)
      have hu : IsUnit (pauliMap p - pauliMap q) := hker.mpr (isUnit_iff_ne_zero.mpr hdet)
      exact hne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
    · intro hdet
      have hex : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ (pauliMap p - pauliMap q).mulVec w = 0 := by
        set M := pauliMap p - pauliMap q
        by_cases h00 : M 0 0 ≠ 0
        · refine ⟨![M 0 1, -M 0 0], fun h0 => h00 (by simpa using congrFun h0 1), ?_⟩
          ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [Matrix.det_fin_two] at hdet; linear_combination -hdet
        · push Not at h00
          by_cases h10 : M 1 0 ≠ 0
          · refine ⟨![M 1 1, -M 1 0], fun h0 => h10 (by simpa using congrFun h0 1), ?_⟩
            ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              rw [Matrix.det_fin_two] at hdet; linear_combination hdet
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · push Not at h10
            refine ⟨![(1 : ℂ), 0], fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 0), ?_⟩
            ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]
      rcases hex with ⟨w, hw, hmw⟩
      have hEq : (pauliMap p).mulVec w = (pauliMap q).mulVec w := by
        rw [Matrix.sub_mulVec] at hmw; exact sub_eq_zero.mp hmw
      refine ⟨(w, (pauliMap p).mulVec w), fun h0 => hw (congrArg Prod.fst h0),
        ⟨w, rfl⟩, ⟨w, Prod.ext rfl hEq.symm⟩⟩
  · refine ⟨?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, g.2, star_one, one_mul, mul_one]
    · intro hX
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_assoc]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a0, a1, a2, a3⟩ ha hnorm
      dsimp only at ha; subst ha
      simp only [qDotR] at hnorm
      refine ⟨?_, ?_, ?_⟩
      · apply LinearMap.ext; rintro ⟨u0, u1, u2, u3⟩
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
            qLeft, LinearMap.coe_mk, AddHom.coe_mk, qMulR, Prod.fst_neg, Prod.snd_neg]
        · linear_combination -u0 * hnorm
        · linear_combination -u1 * hnorm
        · linear_combination -u2 * hnorm
        · linear_combination -u3 * hnorm
      · rintro ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩
        simp only [qLeft, LinearMap.coe_mk, AddHom.coe_mk, qDotR, qMulR]
        linear_combination (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) * hnorm
      · rintro ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩
        simp only [qLeft, LinearMap.coe_mk, AddHom.coe_mk, qDotR, qMulR]; ring
    · rintro a b h
      have h1 := congrArg (fun f : QuatR →ₗ[ℝ] QuatR => f (1, 0, 0, 0)) h
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simpa [qLeft, qMulR] using congrArg (fun w : QuatR => w.1) h1
      · simpa [qLeft, qMulR] using congrArg (fun w : QuatR => w.2.1) h1
      · simpa [qLeft, qMulR] using congrArg (fun w : QuatR => w.2.2.1) h1
      · simpa [qLeft, qMulR] using congrArg (fun w : QuatR => w.2.2.2) h1
    · apply LinearMap.ext; rintro ⟨u0, u1, u2, u3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [qLeft, qMulR]
    · apply LinearMap.ext; rintro ⟨u0, u1, u2, u3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [qLeft, qMulR]
  · rintro ⟨a, b, ha, _⟩; omega
  · rintro ⟨J, hsq, horth⟩
    let e0 : QuatR := (1, 0, 0, 0)
    let e1 : QuatR := J e0
    have h00 : minkDotR e0 e0 = 1 := by simp [minkDotR, e0]
    have h11 : minkDotR e1 e1 = 1 := (horth e0 e0).trans h00
    have h01 : minkDotR e0 e1 = 0 := by
      have h1 := horth e0 e1
      have hJe1 : J e1 = -e0 := by
        have := congrArg (fun f : QuatR →ₗ[ℝ] QuatR => f e0) hsq
        simpa [e1] using this
      rw [hJe1] at h1
      have hneg : minkDotR e1 (-e0) = -minkDotR e0 e1 := by
        simp only [minkDotR, Prod.fst_neg, Prod.snd_neg]; ring
      linarith
    let w : QuatR := e1.1 • e0 - e0.1 • e1
    have hw0 : w.1 = 0 := by simp [w, e0]
    have hw_le : minkDotR w w ≤ 0 := by
      simp only [minkDotR, hw0]; nlinarith
    have hw_eq : minkDotR w w = e1.1 ^ 2 * minkDotR e0 e0 - 2 * e1.1 * e0.1 * minkDotR e0 e1 +
        e0.1 ^ 2 * minkDotR e1 e1 := by
      simp only [minkDotR, w, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    have he0_1 : e0.1 = 1 := rfl
    rw [h00, h11, h01, he0_1] at hw_eq
    nlinarith [hw_le, hw_eq]
