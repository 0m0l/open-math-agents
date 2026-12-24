import OMAStatements.S_arxiv_2008_02299
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2008_02299

lemma pair_add_left {n : ℕ} (x x' y : Fin n → ℤ) :
    pairVec (fun i => x i + x' i) y = pairVec x y + pairVec x' y := by
  simp only [pairVec, add_mul, Finset.sum_add_distrib]

lemma pair_add_right {n : ℕ} (x y y' : Fin n → ℤ) :
    pairVec x (fun i => y i + y' i) = pairVec x y + pairVec x y' := by
  simp only [pairVec, mul_add, add_mul, Finset.sum_add_distrib]

lemma pair_single {n : ℕ} (k l : Fin n) :
    pairVec (fun i => if i = k then 1 else 0) (fun i => if i = l then 1 else 0)
      = cyclePair n k l := by
  simp [pairVec, ite_mul]

lemma hodge (ρ : ℕ) (a b : ℝ × (Fin ρ → ℝ)) (ha : 0 < minkowski a a)
    (hab : minkowski a b = 0) :
    minkowski b b ≤ 0 ∧ (minkowski b b = 0 → b = 0) := by
  unfold minkowski at *
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a.2 b.2
  have hA : ∑ i, a.2 i * a.2 i = ∑ i, a.2 i ^ 2 := by simp only [sq]
  have hB : ∑ i, b.2 i * b.2 i = ∑ i, b.2 i ^ 2 := by simp only [sq]
  have hA0 : 0 ≤ ∑ i, a.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ i, b.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hA] at ha
  rw [hB]
  have h1 : ∑ i, a.2 i * b.2 i = a.1 * b.1 := by linarith
  rw [h1] at cs
  have key : 0 ≤ (a.1 * a.1 - ∑ i, a.2 i ^ 2) * ∑ i, b.2 i ^ 2 := mul_nonneg ha.le hB0
  have hpos : 0 < a.1 * a.1 := by linarith
  constructor
  · by_contra h
    push Not at h
    have := mul_pos hpos h
    nlinarith
  · intro h
    have e : b.1 * b.1 = ∑ i, b.2 i ^ 2 := by linarith
    have h2 : (a.1 * a.1 - ∑ i, a.2 i ^ 2) * ∑ i, b.2 i ^ 2 ≤ 0 := by
      have : (a.1 * b.1) ^ 2 = a.1 * a.1 * ∑ i, b.2 i ^ 2 := by rw [← e]; ring
      nlinarith
    have h3 : ∑ i, b.2 i ^ 2 = 0 := by
      rcases mul_eq_zero.mp (le_antisymm h2 key) with h | h
      · linarith
      · exact h
    have h4 : b.1 = 0 := mul_self_eq_zero.mp (e.trans h3)
    refine Prod.ext h4 (funext fun i => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b.2 i))).mp h3 i
      (Finset.mem_univ i)
    simpa using this

lemma integral {A' : Type} [CommRing A'] (A : Subring A') (x y : A')
    (hs : x + y ∈ A) (hp : x * y ∈ A) : IsIntegral A x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨x + y, hs⟩ * Polynomial.X
    + Polynomial.C ⟨x * y, hp⟩, by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  change x ^ 2 - (x + y) * x + x * y = 0
  ring

lemma expand {R : Type} [CommRing R] {Γ : Type}
    (mul : (Γ →₀ R) →ₗ[R] (Γ →₀ R) →ₗ[R] (Γ →₀ R)) (f g : Γ →₀ R) (r : Γ)
    (h : mul f g r ≠ 0) :
    ∃ P Q, f P ≠ 0 ∧ g Q ≠ 0 ∧ mul (Finsupp.single P 1) (Finsupp.single Q 1) r ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  have hf : f = ∑ P ∈ f.support, f P • Finsupp.single P (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    simp [Finsupp.sum]
  have hg : g = ∑ P ∈ g.support, g P • Finsupp.single P (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single g]
    simp [Finsupp.sum]
  rw [hf, hg]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply]
  refine Finset.sum_eq_zero fun Q hQ => ?_
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun P hP => ?_)
  rw [hc P Q (Finsupp.mem_support_iff.mp hP) (Finsupp.mem_support_iff.mp hQ), smul_zero]

end OMA_Helpers

open OMA_Helpers OMA.S_arxiv_2008_02299 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02299.main := by
  refine ⟨hodge, ?_, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro n hn e a b
    have m : ∀ k, k < 7 → k % n = k := fun k hk => Nat.mod_eq_of_lt (by omega)
    simp only [a, b, e, pair_add_left, pair_add_right, pair_single, cyclePair, Fin.mk.injEq]
    norm_num [m]
  · intro A' _ A x y hs hp
    exact ⟨integral A x y hs hp,
      integral A y x (by rwa [add_comm]) (by rwa [mul_comm])⟩
  · intro R _ Γ δ mul hm I
    constructor
    · intro f hf g r hr
      obtain ⟨P, Q, hP, hQ, h⟩ := expand mul f g r hr
      exact (hm P Q r h).1 (hf P hP)
    · intro f g hg r hr
      obtain ⟨P, Q, hP, hQ, h⟩ := expand mul f g r hr
      exact (hm P Q r h).2 (hg Q hQ)
  · intro N _ N₁ N₂ h
    rintro ⟨a, b⟩ ⟨c, d⟩ hh
    have hh' : (a : N) + b = c + d := hh
    have e : (a : N) - c = d - b := by
      rw [sub_eq_sub_iff_add_eq_add, hh', add_comm]
    have h1 : (a : N) - c ∈ N₁ ⊓ N₂ :=
      ⟨N₁.sub_mem a.2 c.2, e ▸ N₂.sub_mem d.2 b.2⟩
    rw [h, AddSubgroup.mem_bot] at h1
    have h2 : (d : N) - b = 0 := e ▸ h1
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp h2).symm)
  · intro N₁ N₂
    constructor
    · rw [eq_bot_iff]
      rintro ⟨x, y⟩ ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
      obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk hl
      rw [AddSubgroup.mem_bot, Prod.mk_eq_zero]
      omega
    · refine ⟨QuotientAddGroup.mk (0, 1), ?_, ?_⟩
      · intro h
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_sup] at h
        obtain ⟨u, hu, v, hv, huv⟩ := h
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
        obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at huv
        omega
      · rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_sup]
        exact ⟨-(1, 0), N₁.neg_mem (AddSubgroup.mem_zmultiples _), (1, 2),
          AddSubgroup.mem_zmultiples _, by simp⟩
