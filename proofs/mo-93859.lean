import OMAStatements.S_mo_93859
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

open OMA.S_mo_93859

namespace OMA.P_mo_93859

theorem det_criterion {K : Type*} [Field K] (ht : (2 : K) ≠ 0) (M : Sym3 K) :
    sym3Det M ≠ 0 ↔
      ∀ x y z : K, gradQuad M x y z = (0, 0, 0) → x = 0 ∧ y = 0 ∧ z = 0 := by
  let A : Matrix (Fin 3) (Fin 3) K :=
    !![M.a00, M.a01, M.a02; M.a01, M.a11, M.a12; M.a02, M.a12, M.a22]
  have hd : A.det = sym3Det M := by
    simp [A, Matrix.det_fin_three, sym3Det]
    ring
  have hk (v : Fin 3 → K) : gradQuad M (v 0) (v 1) (v 2) = (0, 0, 0) ↔
      A.mulVec v = 0 := by
    simp only [gradQuad, Prod.mk.injEq, mul_eq_zero, ht, false_or]
    constructor
    · rintro ⟨h0, h1, h2⟩
      funext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, A, Fin.sum_univ_succ, ← add_assoc, h0, h1, h2]
    · intro h
      exact ⟨by simpa [Matrix.mulVec, dotProduct, A, Fin.sum_univ_succ, add_assoc] using congrFun h 0,
        by simpa [Matrix.mulVec, dotProduct, A, Fin.sum_univ_succ, add_assoc] using congrFun h 1,
        by simpa [Matrix.mulVec, dotProduct, A, Fin.sum_univ_succ, add_assoc] using congrFun h 2⟩
  rw [← hd, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hi x y z h
    let v : Fin 3 → K := ![x, y, z]
    have hv : v = 0 := hi ((hk v).mp h |>.trans (Matrix.mulVec_zero A).symm)
    exact ⟨congrFun hv 0, congrFun hv 1, congrFun hv 2⟩
  · intro h v w he
    have hz : A.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
    obtain ⟨h0, h1, h2⟩ := h _ _ _ ((hk (v - w)).mpr hz)
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2

theorem resultant_criterion {K : Type*} [Field K] (b m d B M D : K) :
    let R := binQuadRes b m d B M D
    (R ≠ 0 → ∀ x y : K, binQuadEval b m d x y = 0 → binQuadEval B M D x y = 0 →
      x = 0 ∧ y = 0) ∧
    ((∀ a b c : K, ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ binQuadEval a b c x y = 0) →
      (R ≠ 0 ↔ ∀ x y : K, binQuadEval b m d x y = 0 → binQuadEval B M D x y = 0 →
        x = 0 ∧ y = 0)) := by
  let a := b * D - B * d
  let k := b * M - B * m
  let c := m * D - M * d
  change (a ^ 2 - k * c ≠ 0 → _) ∧ (_ → (a ^ 2 - k * c ≠ 0 ↔ _))
  have hf (hr : a ^ 2 - k * c ≠ 0) (x y : K)
      (h : binQuadEval b m d x y = 0) (H : binQuadEval B M D x y = 0) :
      x = 0 ∧ y = 0 := by
    unfold binQuadEval at h H
    by_cases hy : y = 0
    · subst y
      refine ⟨?_, rfl⟩
      by_contra hx
      have hb : b = 0 := (mul_eq_zero.mp (by simpa using h)).resolve_right (pow_ne_zero 2 hx)
      have hB : B = 0 := (mul_eq_zero.mp (by simpa using H)).resolve_right (pow_ne_zero 2 hx)
      exact hr (by simp [a, k, hb, hB])
    · exfalso
      have h₁ : y * (k * x + a * y) = 0 := by
        dsimp [a, k]
        linear_combination b * H - B * h
      have h₂ : a * x + c * y = 0 := by
        by_cases hx : x = 0
        · subst x
          have hd : d = 0 := (mul_eq_zero.mp (by simpa using h)).resolve_right (pow_ne_zero 2 hy)
          have hD : D = 0 := (mul_eq_zero.mp (by simpa using H)).resolve_right (pow_ne_zero 2 hy)
          simp [c, hd, hD]
        · apply (mul_eq_zero.mp (show x * (a * x + c * y) = 0 from ?_)).resolve_left hx
          dsimp [a, c]
          linear_combination D * h - d * H
      have h₁' := (mul_eq_zero.mp h₁).resolve_left hy
      exact hr ((mul_eq_zero.mp (show (a ^ 2 - k * c) * y = 0 by
        linear_combination a * h₁' - k * h₂)).resolve_right hy)
  refine ⟨hf, fun hs ↦ ⟨hf, ?_⟩⟩
  intro hn hr
  by_cases hk : k = 0
  · have ha : a = 0 := eq_zero_of_pow_eq_zero (n := 2) (by simpa [hk] using hr)
    by_cases hb : b = 0
    · by_cases hB : B = 0
      · exact one_ne_zero (hn 1 0 (by simp [binQuadEval, hb]) (by simp [binQuadEval, hB])).1
      · obtain ⟨x, y, hxy, h⟩ := hs B M D
        have hh : B * binQuadEval b m d x y = 0 := by
          unfold binQuadEval at *
          dsimp [a, k] at ha hk
          linear_combination b * h - x * y * hk - y ^ 2 * ha
        have hz := hn x y ((mul_eq_zero.mp hh).resolve_left hB) h
        exact hxy.elim (fun hx ↦ hx hz.1) (fun hy ↦ hy hz.2)
    · obtain ⟨x, y, hxy, h⟩ := hs b m d
      have hh : b * binQuadEval B M D x y = 0 := by
        unfold binQuadEval at *
        dsimp [a, k] at ha hk
        linear_combination B * h + x * y * hk + y ^ 2 * ha
      have hz := hn x y h ((mul_eq_zero.mp hh).resolve_left hb)
      exact hxy.elim (fun hx ↦ hx hz.1) (fun hy ↦ hy hz.2)
  · have h : binQuadEval b m d (-a) k = 0 := by
      dsimp [binQuadEval, a, k, c] at *
      linear_combination b * hr
    have H : binQuadEval B M D (-a) k = 0 := by
      dsimp [binQuadEval, a, k, c] at *
      linear_combination B * hr
    exact hk (hn (-a) k h H).2

end OMA.P_mo_93859

open OMA.P_mo_93859

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_93859.main := by
  refine ⟨fun ht M ↦ det_criterion ht M, ?_, ?_, ?_, ?_⟩
  · intro K _ _ a0 a1 a2 h0 h1 h2
    simp [jet2IsSmooth, sym3DetJet2, sym3DiagJet2, jet2Zero, jet2Sub, jet2Add,
      jet2Mul, jet2Two, h2, mul_eq_zero, h0, h1]
  · intro K _ _ M h00 h01 h02 h11 h12 h22
    rcases M with ⟨a, p, q, b, m, d⟩
    dsimp at h00 h01 h02 h11 h12 h22
    subst p q
    dsimp only
    let delta := sym3DetJet2 ⟨a, jet2Zero, jet2Zero, b, m, d⟩
    let res := binQuadRes b.cu (2 * m.cu) d.cu b.cv (2 * m.cv) d.cv
    have hz : delta.c0 = 0 ∧ delta.cu = 0 ∧ delta.cv = 0 := by
      simp [delta, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero, h11, h12, h22]
    have hd : delta.cuv ^ 2 - 4 * delta.cuu * delta.cvv = a.c0 ^ 2 * res := by
      simp [delta, res, sym3DetJet2, jet2Sub, jet2Add, jet2Mul, jet2Two, jet2Zero,
        h11, h12, h22, binQuadRes]
      ring
    have ho : jet2IsODP delta ↔ res ≠ 0 := by
      simp [jet2IsODP, hz.1, hz.2.1, hz.2.2, hd, mul_eq_zero, pow_ne_zero 2 h00]
    obtain ⟨hf, hr⟩ := resultant_criterion b.cu (2 * m.cu) d.cu b.cv (2 * m.cv) d.cv
    exact ⟨hz.1, hz.2.1, hz.2.2, hd, fun h ↦ hf (ho.mp h), fun h ↦ ho.trans (hr h)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro R _ t s x y z h
      unfold arithConicEq
      linear_combination -(t * y ^ 2) * h
    · intro t ht
      simpa [sym3Det, arithConicMat] using ht
    · intro K _ ht x y t h
      by_cases hy : y = 0
      · subst y
        left
        refine mul_ne_zero ht ?_
        intro hx
        subst x
        simpa [arithConicEq] using h
      · exact Or.inr (Or.inr (pow_ne_zero 2 hy))
    · intro K _ ht x y t h
      by_cases hy : y = 0
      · subst y
        right
        refine ⟨rfl, sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) ?_)⟩
        unfold arithConicEq at h
        linear_combination h - x * ht
      · exact Or.inl (pow_ne_zero 2 hy)
    · intro u y t
      unfold arithConicEq
      ring
  · intro K _ ht t r hr
    subst t
    constructor
    · intro x y z
      unfold arithConicEq
      linear_combination -(x * r * y + x * z + r * y * z) * ht
    · have h4 : (4 : K) = 0 := by linear_combination 2 * ht
      rw [h4, zero_mul]
