import OMAStatements.S_mo_473833
import Mathlib

namespace OMA_H_S
open Polynomial

theorem inj {R S : Type} [CommRing R] [CommRing S] (g : R[X]) (hg : g.Monic) (hd : g.natDegree = 2 ∨ Subsingleton R)
    {T : Type} [Ring T] (φ : R[X] ⧸ Ideal.span {g} →+* T)
    (h : ∀ a b : R, φ (Ideal.Quotient.mk _ (C b * X + C a)) = 0 → a = 0 ∧ b = 0) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases hd with hd | hd
  swap
  · have : f = 0 := Subsingleton.elim _ _
    simp [this]
  nontriviality R
  have e : Ideal.Quotient.mk (Ideal.span {g}) f = Ideal.Quotient.mk _ (f %ₘ g) := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨f /ₘ g, by linear_combination -(modByMonic_add_div f g)⟩
  have hlt : (f %ₘ g).degree ≤ 1 := by
    have := degree_modByMonic_lt f hg
    rw [degree_eq_natDegree hg.ne_zero, hd] at this
    exact Order.le_of_lt_succ this
  have e2 := eq_X_add_C_of_degree_le_one hlt
  rw [e, e2] at hx ⊢
  obtain ⟨h1, h2⟩ := h _ _ hx
  rw [h1, h2]
  simp

theorem le1 {S : Type} [CommRing S] (P x M : S) (h : x ^ 2 = -(P * M)) :
    Ideal.span {P, x} ^ 2 ≤ Ideal.span {P} := by
  rw [pow_two, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_span_singleton]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl
  · exact dvd_mul_right _ _
  · rcases hb with rfl | rfl
    · exact dvd_mul_left _ _
    · dsimp only
      rw [← pow_two, h, dvd_neg]
      exact dvd_mul_right _ _

theorem le2 {S : Type} [CommRing S] (P x M U V : S) (h : x ^ 2 = -(P * M))
    (e : P = U * (P * P) + V * (P * M)) : Ideal.span {P} ≤ Ideal.span {P, x} ^ 2 := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, pow_two]
  have hP : P ∈ Ideal.span {P, x} := Ideal.subset_span (Set.mem_insert _ _)
  have hx : x ∈ Ideal.span {P, x} := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have e2 : P = U * (P * P) - V * (x * x) := by linear_combination e + V * h
  have m : U * (P * P) - V * (x * x) ∈ Ideal.span {P, x} * Ideal.span {P, x} :=
    sub_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hP hP))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hx))
  rwa [← e2] at m

end OMA_H_S

open Polynomial OMA.S_mo_473833 in
theorem OMA.solution : type_of% @OMA.S_mo_473833.main := by
  have p1 : ∀ (R : Type) [CommRing R] (δ : R), ∃ φ : (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 + Polynomial.C δ}) →+* Matrix (Fin 2) (Fin 2) R, Function.Injective φ ∧ φ (Ideal.Quotient.mk _ Polynomial.X) = regMat R δ 0 1 ∧ (∀ a b : R, (regMat R δ a b).det = a ^ 2 + δ * b ^ 2 ∧ (regMat R δ a b).trace = 2 * a) := by
    intro R _ δ
    have eM : ∀ a b : R, regMat R δ a b = !![a, -δ * b; b, a] := fun _ _ => rfl
    have hM : aeval (regMat R δ 0 1) (X ^ 2 + C δ) = 0 := by
      rw [map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [eM, pow_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    let φ : (R[X] ⧸ Ideal.span {X ^ 2 + C δ}) →+* Matrix (Fin 2) (Fin 2) R :=
      Ideal.Quotient.lift _ (aeval (regMat R δ 0 1) : R[X] →ₐ[R] _).toRingHom (by
        intro a ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        show aeval (regMat R δ 0 1) _ = 0
        rw [map_mul, hM, zero_mul])
    have hφ : ∀ f, φ (Ideal.Quotient.mk _ f) = aeval (regMat R δ 0 1) f := fun f => rfl
    refine ⟨φ, ?_, ?_, ?_⟩
    · refine OMA_H_S.inj (S := R) _ (monic_X_pow_add_C _ two_ne_zero) ?_ φ ?_
      · rcases subsingleton_or_nontrivial R with h | h
        · exact Or.inr h
        · exact Or.inl (natDegree_X_pow_add_C)
      · intro a b h
        rw [hφ, map_add, map_mul, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
        have h0 := congrFun (congrFun h 0) 0
        have h1 := congrFun (congrFun h 1) 0
        rw [eM, Matrix.one_fin_two] at h0 h1
        simp at h0 h1
        exact ⟨h0, h1⟩
    · rw [hφ, aeval_X]
    · intro a b
      constructor
      · rw [eM, Matrix.det_fin_two_of]; ring
      · rw [eM, Matrix.trace_fin_two_of]; ring
  refine ⟨p1, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro k
    have eM : ∀ a b : ℤ, maxRegMat k a b = !![a, -k * b; b, a + b] := fun _ _ => rfl
    have hM : aeval (maxRegMat k 0 1) (X ^ 2 - X + C k : ℤ[X]) = 0 := by
      rw [map_add, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [eM, pow_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    let φ : quadMaxOrder k →+* Matrix (Fin 2) (Fin 2) ℤ :=
      Ideal.Quotient.lift _ (aeval (maxRegMat k 0 1) : ℤ[X] →ₐ[ℤ] _).toRingHom (by
        intro a ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        show aeval (maxRegMat k 0 1) _ = 0
        rw [map_mul, hM, zero_mul])
    have hφ : ∀ f, φ (Ideal.Quotient.mk _ f) = aeval (maxRegMat k 0 1) f := fun f => rfl
    refine ⟨φ, ?_, ?_, ?_⟩
    · refine OMA_H_S.inj (S := ℤ) (X ^ 2 - X + C k : ℤ[X]) (by monicity!) (Or.inl (by compute_degree!)) φ ?_
      intro a b h
      rw [hφ, map_add, map_mul, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
      have h0 := congrFun (congrFun h 0) 0
      have h1 := congrFun (congrFun h 1) 0
      rw [eM, Matrix.one_fin_two] at h0 h1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rw [hφ, aeval_X]
    · intro a b
      constructor
      · rw [eM, Matrix.det_fin_two_of]; ring
      · rw [eM, Matrix.trace_fin_two_of]; ring
  · intro δ A _ hA
    obtain ⟨φ, hφ, -⟩ := p1 ℤ δ
    suffices Function.Injective (matAct A) from
      ⟨(matAct A).comp φ, fun x y h => hφ (this h)⟩
    rw [injective_iff_map_eq_zero]
    intro M hM
    have h1 : ∀ x : A, (M 0 0 • x + M 0 1 • (0:A), M 1 0 • x + M 1 1 • (0:A)) = ((0, 0) : A × A) :=
      fun x => DFunLike.congr_fun hM (x, 0)
    have h2 : ∀ y : A, (M 0 0 • (0:A) + M 0 1 • y, M 1 0 • (0:A) + M 1 1 • y) = ((0, 0) : A × A) :=
      fun y => DFunLike.congr_fun hM (0, y)
    simp only [smul_zero, add_zero, zero_add, Prod.mk.injEq] at h1 h2
    ext i j
    fin_cases i <;> fin_cases j
    · exact hA _ fun x => (h1 x).1
    · exact hA _ fun x => (h2 x).1
    · exact hA _ fun x => (h1 x).2
    · exact hA _ fun x => (h2 x).2
  · intro δ p _
    have hX : (Ideal.Quotient.mk (Ideal.span {X ^ 2 + C δ}) X) ^ 2 = -(Ideal.Quotient.mk _ (C δ)) := by
      rw [eq_neg_iff_add_eq_zero, ← map_pow, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have hmap : ∀ m : ℤ, δ = p * m →
        (Ideal.Quotient.mk (Ideal.span {X ^ 2 + C δ}) X) ^ 2 =
        -(Ideal.Quotient.mk _ (C (p:ℤ)) * Ideal.Quotient.mk _ (C m)) := by
      intro m hm
      rw [hX, ← map_mul, ← C_mul, ← hm]
    have le : (p : ℤ) ∣ δ → ramIdeal δ p ^ 2 ≤ Ideal.span {Ideal.Quotient.mk _ (Polynomial.C (p : ℤ))} := by
      rintro ⟨m, hm⟩
      exact OMA_H_S.le1 _ _ _ (hmap m hm)
    refine ⟨le, fun hd hn => le_antisymm (le hd) ?_⟩
    obtain ⟨m, hm⟩ := hd
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd hp).mpr (by
      intro h
      apply hn
      have h' := mul_dvd_mul_left (p:ℤ) h
      rwa [← hm, ← pow_two] at h')
    obtain ⟨u, v, huv⟩ := hc
    have e : (p : ℤ) = u * ((p:ℤ) * p) + v * ((p:ℤ) * m) := by
      linear_combination -(p:ℤ) * huv
    have e' := congrArg (fun z => Ideal.Quotient.mk (Ideal.span {X ^ 2 + C δ}) (C z)) e
    simp only [map_add, map_mul C, map_mul (Ideal.Quotient.mk _)] at e'
    exact OMA_H_S.le2 _ _ _ _ _ (hmap m hm) e'
  · intro δ hδ a b
    have : (regMat ℤ δ a b).det = a ^ 2 + δ * b ^ 2 := by
      rw [show regMat ℤ δ a b = !![a, -δ * b; b, a] from rfl, Matrix.det_fin_two_of]; ring
    rw [this]
    have h1 := sq_nonneg a
    have h2 := mul_nonneg hδ.le (sq_nonneg b)
    refine ⟨by omega, fun h => ?_, fun ⟨ha, hb⟩ => by simp [ha, hb]⟩
    have ha : a ^ 2 = 0 := by omega
    have hb : δ * b ^ 2 = 0 := by omega
    exact ⟨by simpa using ha, by simpa [hδ.ne'] using hb⟩
