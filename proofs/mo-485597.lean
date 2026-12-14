import OMAStatements.S_mo_485597
import Mathlib

namespace W288
open MonoidAlgebra OMA.S_mo_485597

lemma sum4 {R : Type} [AddCommMonoid R] (f : G → R) :
    ∑ a : G, f a = f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) +
      f (Multiplicative.ofAdd 2) + f (Multiplicative.ofAdd 3) := by
  rw [← Equiv.sum_comp Multiplicative.ofAdd]
  exact Fin.sum_univ_four _

lemma cm {R : Type} [Semiring R] (x y : MonoidAlgebra R G) (z : G) :
    (x * y).coeff z = ∑ a : G, x.coeff a * y.coeff (a⁻¹ * z) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype]
  intro; simp

lemma all4 (P : G → Prop) (h0 : P (Multiplicative.ofAdd 0)) (h1 : P (Multiplicative.ofAdd 1))
    (h2 : P (Multiplicative.ofAdd 2)) (h3 : P (Multiplicative.ofAdd 3)) : ∀ z, P z := by
  intro z
  have : ∀ k : Fin 4, P (Multiplicative.ofAdd k) := by
    intro k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact this (Multiplicative.toAdd z)

noncomputable def mk {R : Type} [Semiring R] (a b c d : R) : MonoidAlgebra R G :=
  ofCoeff (Finsupp.equivFunOnFinite.symm (fun z => ![a, b, c, d] (Multiplicative.toAdd z)))

section
variable {R : Type} [Semiring R] (a b c d : R)
lemma mk0 : (mk a b c d).coeff (Multiplicative.ofAdd 0) = a := rfl
lemma mk1 : (mk a b c d).coeff (Multiplicative.ofAdd 1) = b := rfl
lemma mk2 : (mk a b c d).coeff (Multiplicative.ofAdd 2) = c := rfl
lemma mk3 : (mk a b c d).coeff (Multiplicative.ofAdd 3) = d := rfl
end

lemma eta {R : Type} [Semiring R] (x : MonoidAlgebra R G) :
    x = mk (x.coeff (Multiplicative.ofAdd 0)) (x.coeff (Multiplicative.ofAdd 1))
      (x.coeff (Multiplicative.ofAdd 2)) (x.coeff (Multiplicative.ofAdd 3)) := by
  ext z; revert z; apply all4 <;> rfl

lemma mk_inj {R : Type} [Semiring R] {a b c d a' b' c' d' : R} :
    mk a b c d = mk a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrArg (fun x => x.coeff (Multiplicative.ofAdd 0)) h
    · exact congrArg (fun x => x.coeff (Multiplicative.ofAdd 1)) h
    · exact congrArg (fun x => x.coeff (Multiplicative.ofAdd 2)) h
    · exact congrArg (fun x => x.coeff (Multiplicative.ofAdd 3)) h
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

lemma mk_mul {R : Type} [Semiring R] (a b c d a' b' c' d' : R) :
    mk a b c d * mk a' b' c' d' =
      mk (a*a' + b*d' + c*c' + d*b') (a*b' + b*a' + c*d' + d*c')
        (a*c' + b*b' + c*a' + d*d') (a*d' + b*c' + c*b' + d*a') := by
  ext z; revert z; apply all4 <;> (rw [cm, sum4]; rfl)

lemma mk_add {R : Type} [Semiring R] (a b c d a' b' c' d' : R) :
    mk a b c d + mk a' b' c' d' = mk (a+a') (b+b') (c+c') (d+d') := by
  ext z; revert z; apply all4 <;> rfl

lemma mk_zero {R : Type} [Semiring R] : (0 : MonoidAlgebra R G) = mk 0 0 0 0 := by
  ext z; revert z; apply all4 <;> rfl

lemma mk_smul {R : Type} [Semiring R] (r a b c d : R) :
    r • mk a b c d = mk (r*a) (r*b) (r*c) (r*d) := by
  ext z; revert z; apply all4 <;> rfl

lemma mk_map {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) (a b c d : R) :
    MonoidAlgebra.mapRingHom G f (mk a b c d) = mk (f a) (f b) (f c) (f d) := by
  ext z; revert z; apply all4 <;> (rw [coeff_mapRingHom]; rfl)


lemma left_eq {A : Type} [Ring A] {a b e : A} (ha : IsIdempotentElem a) (hab : a * b = 0)
    (hs : a + b = e) : a * e = a := by
  rw [← hs, mul_add, hab, add_zero, ha.eq]

lemma prim_of {K A : Type} [Field K] [Ring A] [Algebra K A] (e : A) (he : IsIdempotentElem e)
    (hne : e ≠ 0) (h : ∀ x : A, ∃ c : K, x * e = c • e) : IsPrimitiveIdempotent e := by
  refine ⟨he, hne, ?_⟩
  intro a b ha hb hab hba hs
  have hae := left_eq ha hab hs
  obtain ⟨c, hc⟩ := h a
  rw [hae] at hc
  have h2 : (c * c) • e = c • e := by
    have := ha.eq
    rw [hc, smul_mul_smul, he.eq] at this
    exact this
  have h3 : (c * c - c) • e = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h4
      rcases mul_eq_zero.mp this with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (sub_eq_zero.mp h5)
    rcases this with rfl | rfl
    · left; rw [hc, zero_smul]
    · right; rw [hc, one_smul] at hs
      exact (add_eq_left).mp hs
  · exact absurd h4 hne

noncomputable def eC : MonoidAlgebra ℂ G := mk (1/4) (Complex.I/4) (-1/4) (-Complex.I/4)
noncomputable def ER : MonoidAlgebra ℝ G := mk (1/2) 0 (-1/2) 0

lemma eC_idem : IsIdempotentElem eC := by
  unfold IsIdempotentElem eC
  rw [mk_mul, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Complex.ext <;> simp <;> norm_num)

lemma eC_ne : eC ≠ 0 := by
  unfold eC; rw [mk_zero, Ne, mk_inj]; norm_num

lemma eC_prim : IsPrimitiveIdempotent eC := by
  refine prim_of (K := ℂ) eC eC_idem eC_ne ?_
  intro x
  refine ⟨x.coeff (Multiplicative.ofAdd 0) - Complex.I * x.coeff (Multiplicative.ofAdd 1)
    - x.coeff (Multiplicative.ofAdd 2) + Complex.I * x.coeff (Multiplicative.ofAdd 3), ?_⟩
  rw [eta x]
  simp only [mk0, mk1, mk2, mk3]
  unfold eC
  rw [mk_mul, mk_smul, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Complex.ext <;> simp <;> ring)

lemma bar_eC : eC + bar eC = mk (1/2) 0 (-1/2) 0 := by
  unfold bar eC
  rw [mk_map, mk_add, mk_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Complex.ext <;> simp [map_ofNat] <;> norm_num)

lemma not_idem : ¬ IsIdempotentElem ((1 / 2 : ℂ) • (eC + bar eC)) := by
  rw [bar_eC, mk_smul]
  unfold IsIdempotentElem
  rw [mk_mul, mk_inj]
  intro h
  have := h.1
  norm_num at this

lemma ER_idem : IsIdempotentElem ER := by
  unfold IsIdempotentElem ER
  rw [mk_mul, mk_inj]
  norm_num

lemma ER_prim : IsPrimitiveIdempotent ER := by
  refine ⟨ER_idem, ?_, ?_⟩
  · unfold ER; rw [mk_zero, Ne, mk_inj]; norm_num
  intro a b ha hb hab hba hs
  have hae := left_eq ha hab hs
  have ha2 := ha.eq
  rw [eta a] at hae ha2
  unfold ER at hae
  rw [mk_mul, mk_inj] at hae ha2
  set a0 := a.coeff (Multiplicative.ofAdd 0)
  set a1 := a.coeff (Multiplicative.ofAdd 1)
  set a2 := a.coeff (Multiplicative.ofAdd 2)
  set a3 := a.coeff (Multiplicative.ofAdd 3)
  obtain ⟨h0, h1, -, -⟩ := hae
  obtain ⟨g0, g1, -, -⟩ := ha2
  have e2 : a2 = -a0 := by linarith
  have e3 : a3 = -a1 := by linarith
  rw [e2, e3] at g0 g1
  have k1 : a1 = 0 := by
    by_contra hne
    have : a0 = 1/4 := by
      have : a1 * (4 * a0 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hne
      · linarith
    rw [this] at g0
    nlinarith [sq_nonneg a1]
  rw [k1] at g0
  have : a0 * (2 * a0 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · left
    rw [eta a, mk_zero, mk_inj]
    refine ⟨h, k1, ?_, ?_⟩
    · show a2 = 0; rw [e2, h]; simp
    · show a3 = 0; rw [e3, k1]; simp
  · right
    have haE : a = ER := by
      rw [eta a]; unfold ER; rw [mk_inj]
      refine ⟨by linarith, k1, ?_, ?_⟩
      · show a2 = _; rw [e2]; linarith
      · show a3 = _; rw [e3, k1]; simp
    rw [haE] at hs
    exact (add_eq_left).mp hs

lemma map_ER : MonoidAlgebra.mapRingHom G Complex.ofRealHom ER = eC + bar eC := by
  rw [bar_eC]; unfold ER; rw [mk_map]; rw [mk_inj]; norm_num

end W288

theorem OMA.solution : type_of% @OMA.S_mo_485597.main :=
  ⟨W288.eC, W288.eC_prim, W288.not_idem, W288.ER, W288.ER_prim, W288.map_ER⟩
