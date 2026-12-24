import OMAStatements.S_mo_229564
import Mathlib

namespace OMA_H_S
open OMA.S_mo_229564 MvPolynomial
variable {k : Type*} [CommRing k]

lemma homd (d : ℤ) (f : MvPolynomial (Fin 2) k) (hf : IsHomPoly d f) :
    IsHomPoly (d+2) (X 1 * pderiv 0 f) := by
  classical
  intro t ht
  rw [f.as_sum, map_sum, Finset.mul_sum] at ht
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 (support_sum ht)
  rw [pderiv_monomial, X, monomial_mul] at h
  have := Finset.mem_singleton.1 (support_monomial_subset h)
  subst this
  have := hf s hs
  simp
  omega

lemma const (p : Polynomial k) (n : ℕ) (h : ∀ b ∈ p.support, b = n) :
    p = Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
  ext b
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hb
  · rw [hb]
  · by_contra hc
    exact hb (h b (Polynomial.mem_support_iff.2 hc))

lemma zero_of (p : Polynomial k) (d : ℤ) (h : IsHomUPoly d p) (hd : ∀ b : ℕ, 2 * (b:ℤ) ≠ d) : p = 0 := by
  rw [← Polynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  exact hd b (h b hb)

lemma mulU (d e : ℤ) (p q : Polynomial k) (hp : IsHomUPoly d p) (hq : IsHomUPoly e q) :
    IsHomUPoly (d+e) (p*q) := by
  intro b hb
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hb
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have h1 := hp x.1 (Polynomial.mem_support_iff.2 (left_ne_zero_of_mul h))
  have h2 := hq x.2 (Polynomial.mem_support_iff.2 (right_ne_zero_of_mul h))
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  omega

lemma phiHom (d : ℤ) (f : MvPolynomial (Fin 2) k) (hf : IsHomPoly d f) :
    IsHomUPoly d (aeval (![0, Polynomial.X] : Fin 2 → Polynomial k) f) := by
  classical
  intro b hb
  rw [f.as_sum, map_sum] at hb
  rw [Polynomial.mem_support_iff, Polynomial.finset_sum_coeff] at hb
  obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  by_cases h0 : s 0 = 0
  · rw [h0, pow_zero, one_mul, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow] at h
    split_ifs at h with hb'
    · rw [hb']; exact hf s hs
    · exact absurd rfl h
  · rw [zero_pow h0] at h
    simp at h

end OMA_H_S

open OMA.S_mo_229564 MvPolynomial OMA_H_S in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_229564.main := by
  intro k _ _
  have hx : diffAu (xVar (k := k)) = uVar * yVar := by
    apply TrivSqZeroExt.ext <;> simp [diffAu, xVar, uVar, yVar]
  have hu : (uVar : Au k) = embedU Polynomial.X := by
    simp [uVar, embedU]
  refine ⟨⟨hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · apply TrivSqZeroExt.ext <;> simp [diffAu, yVar]
  · apply TrivSqZeroExt.ext <;> simp [diffAu, uVar, pderiv_X_of_ne]
  · intro a
    apply TrivSqZeroExt.ext <;> simp [diffAu, uVar, pderiv_X_of_ne, mul_comm]
  · intro d a ha
    refine ⟨?_, ?_⟩
    · intro s hs; simp [diffAu] at hs
    · have := homd d _ ha.1
      rw [show d+1+1 = d+2 by ring]
      simpa [diffAu] using this
  · intro a
    apply TrivSqZeroExt.ext <;> simp [diffAu]
  · intro d a b ha
    split_ifs with hd
    · have hs : a.snd = 0 := by
        rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have := ha.2 s hs
        obtain ⟨r, hr⟩ := hd
        omega
      apply TrivSqZeroExt.ext
      · simp [diffAu]
      · simp [diffAu, hs, pderiv_mul]
        ring
    · have hf : a.fst = 0 := by
        rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have := ha.1 s hs
        exact hd ⟨s 1, by omega⟩
      apply TrivSqZeroExt.ext
      · simp [diffAu, hf]
      · simp [diffAu, hf]
  · intro a
    apply TrivSqZeroExt.ext <;> simp [diffAu, evalUZeroAu]
  · rintro ⟨act, dM, h1, h2, h3, h4, h5, h6, h7⟩
    letI := act
    change ∀ p : Polynomial k, ∀ m : Mu k, embedU p • m = TrivSqZeroExt.inl (p * m.fst) + TrivSqZeroExt.inr (p * m.snd) at h2
    change ∀ d₁ d₂ : ℤ, ∀ a : Au k, ∀ m : Mu k, IsHomAu d₁ a → IsHomMu d₂ m → IsHomMu (d₁ + d₂) (a • m) at h3
    change evalUZeroMu ((xVar (k := k)) • (1 : Mu k)) = 0 at h4
    change evalUZeroMu ((yVar (k := k)) • (1 : Mu k)) = TrivSqZeroExt.inr 1 at h5
    change dM ((xVar (k := k)) • (1 : Mu k)) = diffAu (xVar (k := k)) • (1 : Mu k) + (xVar (k := k)) • (dM (1 : Mu k)) at h7
    have one : IsHomMu 0 (1 : Mu k) := by
      refine ⟨?_, ?_⟩
      · intro b hb
        rw [TrivSqZeroExt.fst_one, Polynomial.mem_support_iff, Polynomial.coeff_one] at hb
        split_ifs at hb with h
        · simp [h]
        · exact absurd rfl hb
      · intro b hb; simp at hb
    have ay : IsHomAu (-1) (yVar : Au k) := by
      refine ⟨?_, ?_⟩
      · intro s hs; simp [yVar] at hs
      · intro s hs
        simp [yVar] at hs
        obtain ⟨_, rfl⟩ := hs
        simp
    have ax : IsHomAu 0 (xVar : Au k) := by
      refine ⟨?_, ?_⟩
      · intro s hs
        simp [xVar, support_X] at hs
        subst hs
        simp
      · intro s hs; simp [xVar] at hs
    have ky := h3 _ _ _ _ ay one
    have kx := h3 _ _ _ _ ax one
    have y1 : (yVar : Au k) • (1 : Mu k) = TrivSqZeroExt.inr 1 := by
      have f0 := zero_of _ _ ky.1 (by intro b; omega)
      have s0 := const ((yVar : Au k) • (1 : Mu k)).snd 0 (by
        intro b hb
        have := ky.2 b hb
        omega)
      have e := congrArg TrivSqZeroExt.snd h5
      simp [evalUZeroMu] at e
      rw [← Polynomial.coeff_zero_eq_eval_zero] at e
      rw [e] at s0
      apply TrivSqZeroExt.ext
      · simpa using f0
      · simpa using s0
    have x1 : (xVar : Au k) • (1 : Mu k) = 0 := by
      have s0 := zero_of _ _ kx.2 (by intro b; omega)
      have f0 := const ((xVar : Au k) • (1 : Mu k)).fst 0 (by
        intro b hb
        have := kx.1 b hb
        omega)
      have e := congrArg TrivSqZeroExt.fst h4
      simp [evalUZeroMu] at e
      rw [← Polynomial.coeff_zero_eq_eval_zero] at e
      rw [e] at f0
      apply TrivSqZeroExt.ext
      · simpa using f0
      · simpa using s0
    have d1 := h6 _ _ one
    have f0 := zero_of _ _ d1.1 (by intro b; omega)
    have ed : dM 1 = embedU (dM 1).snd • ((yVar : Au k) • (1 : Mu k)) := by
      rw [y1, h2]
      apply TrivSqZeroExt.ext
      · simpa using f0
      · simp
    have xd : (xVar : Au k) • dM 1 = 0 := by
      rw [ed, smul_comm, smul_comm (xVar : Au k), x1, smul_zero, smul_zero]
    rw [x1, map_zero, xd, add_zero, hx, mul_smul, y1, hu, h2] at h7
    have e := congrArg TrivSqZeroExt.snd h7
    simp at e
    exact Polynomial.X_ne_zero e.symm
  · rintro ⟨act, dM, h1, h2, h3, h4⟩
    letI := act
    change ∀ m : Mu k, (xVar (k := k)) • m = 0 at h1
    change (yVar (k := k)) • (1 : Mu k) = TrivSqZeroExt.inr 1 at h2
    change ∀ p : Polynomial k, ∀ m : Mu k, embedU p • m = TrivSqZeroExt.inl (p * m.fst) + TrivSqZeroExt.inr (p * m.snd) at h3
    change dM ((xVar (k := k)) • (1 : Mu k)) = diffAu (xVar (k := k)) • (1 : Mu k) + (xVar (k := k)) • (dM (1 : Mu k)) at h4
    rw [h1, h1, map_zero, add_zero, hx, mul_smul, h2, hu, h3] at h4
    have e := congrArg TrivSqZeroExt.snd h4
    simp at e
    exact Polynomial.X_ne_zero e.symm
  · let f : Au k →+* MvPolynomial (Fin 2) k :=
      (TrivSqZeroExt.fstHom k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)).toRingHom
    refine ⟨Module.compHom _ f, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro c m
      show f (algebraMap k (Au k) c) * m = c • m
      rw [smul_eq_C_mul]
      rfl
    · intro d1 d2 a m ha hm
      show IsHomPoly (d1+d2) (a.fst * m)
      classical
      intro s hs
      obtain ⟨x, hx', y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hs)
      have := ha.1 x hx'
      have := hm y hy
      simp
      omega
    · intro d m _ s hs; simp at hs
    · simp
    · intro d a m _
      show 0 = (diffAu a).fst * m + _ • (a.fst * 0)
      simp [diffAu]
    · show (yVar : Au k).fst * 1 = 0
      simp [yVar]
    · show (xVar : Au k).fst * 1 = X 0
      simp [xVar]
  · let f : Au k →+* Polynomial k :=
      (aeval (![0, Polynomial.X] : Fin 2 → Polynomial k)).toRingHom.comp
        (TrivSqZeroExt.fstHom k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k)).toRingHom
    have hf : ∀ a : Au k, f a = aeval (![0, Polynomial.X] : Fin 2 → Polynomial k) a.fst := fun a => rfl
    refine ⟨Module.compHom _ f, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro c m
      show f (algebraMap k (Au k) c) * m = c • m
      rw [hf, Polynomial.smul_eq_C_mul, show (algebraMap k (Au k) c).fst = C c from rfl, aeval_C]
      rfl
    · intro d1 d2 a m ha hm
      show IsHomUPoly (d1+d2) (f a * m)
      exact mulU _ _ _ _ (phiHom _ _ ha.1) hm
    · intro d m _ s hs; simp at hs
    · simp
    · intro d a m _
      show 0 = f (diffAu a) * m + _ • (f a * 0)
      simp [hf, diffAu]
    · show f xVar * 1 = 0
      simp [hf, xVar]
    · show f yVar * 1 = 0
      simp [hf, yVar]
    · show f uVar * 1 = Polynomial.X
      simp [hf, uVar]
