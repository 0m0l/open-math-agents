import OMAStatements.S_mo_325896

open OMA.S_mo_325896
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ p _ _
  classical
  let A := MvPolynomial (Fin 2) k
  let B := Polynomial (Polynomial k)
  let a : B := Polynomial.C Polynomial.X
  let b : B := Polynomial.X
  have hp : f1 k p ^ p + f2 k p = 0 := by
    unfold f1 f2
    rw [sub_pow_char, pow_two, pow_mul]
    unfold g
    ring
  let j : Polynomial k →ₐ[k] A := Polynomial.aeval (f1 k p)
  let F : B →ₐ[k] A := Polynomial.aevalTower j (g k p)
  let G : A →ₐ[k] B := MvPolynomial.aeval ![a + b ^ p, b - (a + b ^ p) ^ p]
  have Fa : F a = f1 k p := by
    unfold F a j
    rw [Polynomial.aevalTower_C, Polynomial.aeval_X]
  have Fb : F b = g k p := by
    unfold F b
    rw [Polynomial.aevalTower_X]
  have G0 : G (X 0) = a + b ^ p := by
    unfold G
    rw [MvPolynomial.aeval_X] <;> rfl
  have G1 : G (X 1) = b - (a + b ^ p) ^ p := by
    unfold G
    rw [MvPolynomial.aeval_X] <;> rfl
  have Gg : G (g k p) = b := by
    unfold g
    rw [map_add, map_pow, G0, G1]
    ring
  have Gf : G (f1 k p) = a := by
    unfold f1
    rw [map_sub, map_pow, G0, Gg]
    ring
  have FG : F.comp G = AlgHom.id k A := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change F (G (X 0)) = X 0
      rw [G0, map_add, map_pow, Fa, Fb]
      unfold f1
      ring
    · change F (G (X 1)) = X 1
      rw [G1, map_sub, map_pow, map_add, map_pow, Fa, Fb]
      rw [show f1 k p + g k p ^ p = X 0 by unfold f1; ring]
      unfold g
      ring
  have GF : G.comp F = AlgHom.id k B := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change G (F a) = a
      rw [Fa, Gf]
    · change G (F b) = b
      rw [Fb, Gg]
  let e : B ≃ₐ[k] A := AlgEquiv.ofAlgHom F G FG GF
  let q : A →ₐ[k] Polynomial k := MvPolynomial.aeval ![Polynomial.X, -Polynomial.X ^ p]
  have q0 : q (X 0) = Polynomial.X := by
    unfold q
    rw [MvPolynomial.aeval_X] <;> rfl
  have q1 : q (X 1) = -Polynomial.X ^ p := by
    unfold q
    rw [MvPolynomial.aeval_X] <;> rfl
  have qg : q (g k p) = 0 := by
    unfold g
    rw [map_add, map_pow, q0, q1, add_neg_cancel]
  have qf : q (f1 k p) = Polynomial.X := by
    have hn : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [f1, qg, hn, q0]
  have qj : q.comp j = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    simpa [j] using qf
  have hj : Function.Injective j := by
    apply Function.LeftInverse.injective (g := q)
    intro x
    exact DFunLike.congr_fun qj x
  let z : A := X 0 ^ p + X 1
  let I : Ideal A := Ideal.span {z}
  let m : A →ₐ[k] A ⧸ I := Ideal.Quotient.mkₐ k I
  have hqz : q z = 0 := by rw [show z = X 0 ^ p + X 1 from rfl, map_add, map_pow, q0, q1, add_neg_cancel]
  have hqI : I ≤ RingHom.ker (q : A →+* Polynomial k) := by
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hqz
  let L : A ⧸ I →ₐ[k] Polynomial k :=
    Ideal.Quotient.liftₐ I q (fun x hx => hqI hx)
  have Lm : L.comp m = q := Ideal.Quotient.liftₐ_comp _ _ _
  let s : Polynomial k →ₐ[k] A ⧸ I := Polynomial.aeval (m (X 0))
  have mz : m z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton z))
  have mx : m (X 1) = -m (X 0) ^ p := by
    change m (X 0 ^ p + X 1) = 0 at mz
    rw [map_add, map_pow] at mz
    linear_combination mz
  have sq : s.comp q = m := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [q, s]
    · simp [q, s, mx]
  have Ls : L.comp s = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    change L (s Polynomial.X) = Polynomial.X
    rw [show s Polynomial.X = m (X 0) by simp [s]]
    exact (DFunLike.congr_fun Lm (X 0)).trans q0
  have sL : s.comp L = AlgHom.id k (A ⧸ I) := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
    change s (L (m y)) = m y
    rw [show L (m y) = q y from DFunLike.congr_fun Lm y]
    exact DFunLike.congr_fun sq y
  let eqv := AlgEquiv.ofAlgHom L s Ls sL
  have hf : f2 k p = -(f1 k p ^ p) := by linear_combination hp
  have heval : (MvPolynomial.aeval ![f1 k p, f2 k p] : A →ₐ[k] A) = j.comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [q, j, hf]
  refine ⟨hp, ⟨e, Fa, Fb⟩, ?_, ⟨eqv⟩⟩
  change RingHom.ker ((MvPolynomial.aeval ![f1 k p, f2 k p] : A →ₐ[k] A) : A →+* A) = I
  rw [heval]
  ext x
  change j (q x) = 0 ↔ x ∈ I
  constructor
  · intro hx
    have hqx : q x = 0 := hj (hx.trans (map_zero j).symm)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m x = 0
    rw [← DFunLike.congr_fun sq x]
    change s (q x) = 0
    rw [hqx, map_zero]
  · intro hx
    have hqx : q x = 0 := hqI hx
    rw [hqx, map_zero]
