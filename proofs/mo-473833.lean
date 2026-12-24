import OMAStatements.S_mo_473833
import Mathlib

open OMA.S_mo_473833
open scoped Matrix

private lemma mod_quad_decomp {R : Type} [CommRing R] (f : Polynomial R) (hf : f.Monic)
    (hdeg : f.natDegree = 2) (p : Polynomial R) :
    ∃ a b : R, p - (Polynomial.C a + Polynomial.C b * Polynomial.X) ∈ Ideal.span {f} := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have := hsub
    refine ⟨0, 0, ?_⟩
    rw [Subsingleton.elim (p - (Polynomial.C 0 + Polynomial.C 0 * Polynomial.X)) 0]
    exact Ideal.zero_mem _
  · have := hnt
    let r := p %ₘ f
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    have hreq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      apply Polynomial.ext; intro j
      match j with
      | 0 => simp
      | 1 => simp
      | j + 2 =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), zero_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
        by_cases hr0 : r = 0
        · rw [hr0]; simp
        · have hlt := Polynomial.degree_modByMonic_lt p hf
          change r.degree < f.degree at hlt
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf.ne_zero,
            hdeg] at hlt
          have hnat : r.natDegree < 2 := WithBot.coe_lt_coe.mp hlt
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [← hreq, Ideal.mem_span_singleton]
    refine ⟨p /ₘ f, ?_⟩
    have hdiv : r + f * (p /ₘ f) = p := Polynomial.modByMonic_add_div p f
    calc p - r = (r + f * (p /ₘ f)) - r := by rw [hdiv]
      _ = f * (p /ₘ f) := by ring

private lemma regMat_alg {R : Type} [CommRing R] (δ : R) :
    ∃ φ : (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 + Polynomial.C δ}) →+* Matrix (Fin 2) (Fin 2) R,
      Function.Injective φ ∧
      φ (Ideal.Quotient.mk _ Polynomial.X) = regMat R δ 0 1 ∧
      ∀ a b : R, (regMat R δ a b).det = a ^ 2 + δ * b ^ 2 ∧ (regMat R δ a b).trace = 2 * a := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have := hsub
    refine ⟨{ toFun := fun _ => 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _,
              map_zero' := rfl, map_add' := fun _ _ => Subsingleton.elim _ _ },
      fun x y _ => Subsingleton.elim x y, Subsingleton.elim _ _,
      fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · have := hnt
    let f : Polynomial R := Polynomial.X ^ 2 + Polynomial.C δ
    have hf_deg : f.natDegree = 2 := by
      change (Polynomial.X ^ 2 + Polynomial.C δ).natDegree = 2
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; decide
    have hf_mon : f.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]
      change (Polynomial.X ^ 2 + Polynomial.C δ).coeff 2 = 1
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.coeff_C, if_neg (by decide), add_zero]
    let ev : Polynomial R →+* Matrix (Fin 2) (Fin 2) R :=
      (Polynomial.aeval (R := R) (regMat R δ 0 1)).toRingHom
    have hsq : regMat R δ 0 1 ^ 2 + algebraMap R (Matrix (Fin 2) (Fin 2) R) δ = 0 := by
      rw [pow_two, Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; rw [Matrix.mul_apply]; simp [regMat, Fin.sum_univ_two]; try ring)
    have hker : Ideal.span {f} ≤ RingHom.ker ev := by
      rw [Ideal.span_le]; rintro _ rfl
      change ev (Polynomial.X ^ 2 + Polynomial.C δ) = 0
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_pow,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact hsq
    let φ := Ideal.Quotient.lift (Ideal.span {f}) ev (fun a ha => hker ha)
    have hev_lin : ∀ a b : R, ev (Polynomial.C a + Polynomial.C b * Polynomial.X) = regMat R δ a b := by
      intro a b
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; rw [Matrix.mul_apply]; simp [regMat, Fin.sum_univ_two]; try ring)
    refine ⟨φ, ?_, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq]
      obtain ⟨a, b, hab⟩ := mod_quad_decomp f hf_mon hf_deg (p - q)
      have h0 : ev (p - q) = 0 := by
        change φ (Ideal.Quotient.mk _ p) = φ (Ideal.Quotient.mk _ q) at hxy
        rw [map_sub]; exact sub_eq_zero.mpr hxy
      have hab0 : ev (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 := by
        have := hker hab
        change ev ((p - q) - (Polynomial.C a + Polynomial.C b * Polynomial.X)) = 0 at this
        rw [map_sub, h0, zero_sub, neg_eq_zero] at this
        exact this
      rw [hev_lin] at hab0
      have ha : a = 0 := by simpa [regMat] using congrFun (congrFun hab0 0) 0
      have hb : b = 0 := by simpa [regMat] using congrFun (congrFun hab0 1) 0
      subst ha; subst hb
      simp only [map_zero, zero_mul, add_zero, sub_zero] at hab
      exact hab
    · change (Polynomial.aeval (R := R) (regMat R δ 0 1)) Polynomial.X = regMat R δ 0 1
      exact Polynomial.aeval_X _
    · intro a b
      constructor
      · rw [Matrix.det_fin_two]; simp [regMat]; ring
      · simp only [regMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring

theorem OMA.solution : type_of% @OMA.S_mo_473833.main := by
  refine ⟨fun R _ δ => regMat_alg δ, ?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro k
    let f : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k
    have hf_deg : f.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).natDegree = 2 := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; decide
      change (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k).natDegree = 2
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_C, h1]; decide
    have hf_mon : f.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hf_deg]
      change (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k).coeff 2 = 1
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by decide), if_neg (by decide)]
      ring
    let ev : Polynomial ℤ →+* Matrix (Fin 2) (Fin 2) ℤ :=
      (Polynomial.aeval (R := ℤ) (maxRegMat k 0 1)).toRingHom
    have hsq : maxRegMat k 0 1 ^ 2 - maxRegMat k 0 1 + algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) k = 0 := by
      rw [pow_two, Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; rw [Matrix.mul_apply]; simp [maxRegMat, Fin.sum_univ_two]; try ring)
    have hker : Ideal.span {f} ≤ RingHom.ker ev := by
      rw [Ideal.span_le]; rintro _ rfl
      change ev (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k) = 0
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_pow,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact hsq
    let ψ := Ideal.Quotient.lift (Ideal.span {f}) ev (fun a ha => hker ha)
    have hev_lin : ∀ a b : ℤ, ev (Polynomial.C a + Polynomial.C b * Polynomial.X) = maxRegMat k a b := by
      intro a b
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; rw [Matrix.mul_apply]; simp [maxRegMat, Fin.sum_univ_two]; try ring)
    refine ⟨ψ, ?_, by change (Polynomial.aeval (R := ℤ) (maxRegMat k 0 1)) Polynomial.X = maxRegMat k 0 1; exact Polynomial.aeval_X _, ?_⟩
    · intro x y hxy
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq]
      obtain ⟨a, b, hab⟩ := mod_quad_decomp f hf_mon hf_deg (p - q)
      have h0 : ev (p - q) = 0 := by
        change ψ (Ideal.Quotient.mk _ p) = ψ (Ideal.Quotient.mk _ q) at hxy
        rw [map_sub]; exact sub_eq_zero.mpr hxy
      have hab0 : ev (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 := by
        have := hker hab
        change ev ((p - q) - (Polynomial.C a + Polynomial.C b * Polynomial.X)) = 0 at this
        rw [map_sub, h0, zero_sub, neg_eq_zero] at this
        exact this
      rw [hev_lin] at hab0
      have ha : a = 0 := by simpa [maxRegMat] using congrFun (congrFun hab0 0) 0
      have hb : b = 0 := by simpa [maxRegMat] using congrFun (congrFun hab0 1) 0
      subst ha; subst hb
      simp only [map_zero, zero_mul, add_zero, sub_zero] at hab
      exact hab
    · intro a b
      constructor
      · rw [Matrix.det_fin_two]; simp [maxRegMat]; ring
      · simp only [maxRegMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
  · intro δ A _ hfaith
    obtain ⟨φ, hφ_inj, _, _⟩ := regMat_alg (R := ℤ) δ
    refine ⟨(matAct A).comp φ, ?_⟩
    have hact_inj : Function.Injective (matAct A) := by
      intro M N hMN
      ext i j
      apply sub_eq_zero.mp
      apply hfaith
      intro x
      fin_cases i <;> fin_cases j
      · have h : (matAct A M (x, 0)).1 = (matAct A N (x, 0)).1 := congrArg Prod.fst (DFunLike.congr_fun hMN (x, 0))
        change M 0 0 • x + M 0 1 • (0 : A) = N 0 0 • x + N 0 1 • (0 : A) at h
        rw [smul_zero, add_zero, smul_zero, add_zero, ← sub_eq_zero, ← sub_smul] at h; exact h
      · have h : (matAct A M (0, x)).1 = (matAct A N (0, x)).1 := congrArg Prod.fst (DFunLike.congr_fun hMN (0, x))
        change M 0 0 • (0 : A) + M 0 1 • x = N 0 0 • (0 : A) + N 0 1 • x at h
        rw [smul_zero, zero_add, smul_zero, zero_add, ← sub_eq_zero, ← sub_smul] at h; exact h
      · have h : (matAct A M (x, 0)).2 = (matAct A N (x, 0)).2 := congrArg Prod.snd (DFunLike.congr_fun hMN (x, 0))
        change M 1 0 • x + M 1 1 • (0 : A) = N 1 0 • x + N 1 1 • (0 : A) at h
        rw [smul_zero, add_zero, smul_zero, add_zero, ← sub_eq_zero, ← sub_smul] at h; exact h
      · have h : (matAct A M (0, x)).2 = (matAct A N (0, x)).2 := congrArg Prod.snd (DFunLike.congr_fun hMN (0, x))
        change M 1 0 • (0 : A) + M 1 1 • x = N 1 0 • (0 : A) + N 1 1 • x at h
        rw [smul_zero, zero_add, smul_zero, zero_add, ← sub_eq_zero, ← sub_smul] at h; exact h
    exact hact_inj.comp hφ_inj
  · intro δ p hp
    let mk := Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 2 + Polynomial.C δ} : Set (Polynomial ℤ)))
    have hX2 : mk Polynomial.X ^ 2 = -mk (Polynomial.C δ) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← map_pow, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hle : (p : ℤ) ∣ δ → ramIdeal δ p ^ 2 ≤ Ideal.span {mk (Polynomial.C (p : ℤ))} := by
      rintro ⟨m, hm⟩
      rw [pow_two (ramIdeal δ p), Ideal.mul_le]
      intro x hx y hy
      rw [ramIdeal, Ideal.mem_span_pair] at hx hy
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := hy
      have hfac : (a * mk (Polynomial.C (p : ℤ)) + b * mk Polynomial.X) *
          (c * mk (Polynomial.C (p : ℤ)) + d * mk Polynomial.X) =
          (a * c * mk (Polynomial.C (p : ℤ)) + a * d * mk Polynomial.X + b * c * mk Polynomial.X) *
            mk (Polynomial.C (p : ℤ)) + b * d * mk Polynomial.X ^ 2 := by ring
      have hδfac : mk (Polynomial.C δ) = mk (Polynomial.C (p : ℤ)) * mk (Polynomial.C m) := by
        rw [← map_mul, ← Polynomial.C_mul, ← hm]
      rw [hfac, hX2, hδfac]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))) ?_
      rw [Ideal.mem_span_singleton]
      exact ⟨-(b * d * mk (Polynomial.C m)), by ring⟩
    refine ⟨hle, ?_⟩
    intro hpd hnp2
    apply le_antisymm (hle hpd)
    rw [Ideal.span_le]; rintro _ rfl
    obtain ⟨m, hm⟩ := hpd
    have hnot : ¬ ((p : ℤ) ∣ m) := fun hpm => hnp2 (by
      obtain ⟨r, rfl⟩ := hpm; exact ⟨r, by rw [hm]; ring⟩)
    have hcop : IsCoprime (p : ℤ) m := by
      have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      exact hp_prime.coprime_iff_not_dvd.mpr hnot
    obtain ⟨u, v, huv⟩ := hcop
    have hp_mem : mk (Polynomial.C (p : ℤ)) ∈ ramIdeal δ p := Ideal.subset_span (Set.mem_insert _ _)
    have hX_mem : mk Polynomial.X ∈ ramIdeal δ p := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hX2_mem : mk Polynomial.X ^ 2 ∈ ramIdeal δ p ^ 2 := by
      exact Ideal.pow_mem_pow hX_mem 2
    have hδ_mem : mk (Polynomial.C δ) ∈ ramIdeal δ p ^ 2 := by
      have : mk (Polynomial.C δ) = -mk Polynomial.X ^ 2 := by rw [hX2, neg_neg]
      rw [this]; exact neg_mem hX2_mem
    have hp2_mem : mk (Polynomial.C (p : ℤ)) ^ 2 ∈ ramIdeal δ p ^ 2 := by
      exact Ideal.pow_mem_pow hp_mem 2
    have heq : mk (Polynomial.C (p : ℤ)) =
        mk (Polynomial.C u) * mk (Polynomial.C (p : ℤ)) ^ 2 +
        mk (Polynomial.C v) * mk (Polynomial.C δ) := by
      have h1 : u * (p : ℤ) ^ 2 + v * δ = (p : ℤ) := by
        calc u * (p : ℤ) ^ 2 + v * δ = u * (p : ℤ) ^ 2 + v * ((p : ℤ) * m) := by rw [hm]
          _ = (u * (p : ℤ) + v * m) * (p : ℤ) := by ring
          _ = 1 * (p : ℤ) := by rw [huv]
          _ = (p : ℤ) := one_mul _
      rw [← map_pow, ← map_mul, ← map_mul, ← map_add,
        ← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, h1]
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp2_mem) (Ideal.mul_mem_left _ _ hδ_mem)
  · intro δ hδ a b
    have hdet : (regMat ℤ δ a b).det = a ^ 2 + δ * b ^ 2 := by rw [Matrix.det_fin_two]; simp [regMat]; ring
    rw [hdet]
    refine ⟨by nlinarith [sq_nonneg a, sq_nonneg b], ?_⟩
    constructor
    · intro h; constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    · rintro ⟨rfl, rfl⟩; ring
