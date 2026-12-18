import OMAStatements.S_mo_483756
import Mathlib
open Polynomial NumberField

namespace T7

lemma irr_mod (p : ℕ) [Fact p.Prime] (hp : p % 8 = 5) :
    Irreducible (X ^ 4 - C 2 : (ZMod p)[X]) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have hn2 : ¬ IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff hp2]; omega
  have hm : (X ^ 4 - C 2 : (ZMod p)[X]).Monic := by monicity!
  have hd : (X ^ 4 - C 2 : (ZMod p)[X]).natDegree = 4 := by compute_degree!
  rw [hm.irreducible_iff_natDegree']
  refine ⟨by intro h; have := congrArg natDegree h; simp [hd] at this, ?_⟩
  intro f g hf hg hfg hgd
  rw [hd] at hgd
  simp only [Finset.mem_Ioc] at hgd
  have hfd : f.natDegree + g.natDegree = 4 := by
    have := natDegree_mul hf.ne_zero hg.ne_zero
    rw [hfg, hd] at this; omega
  have hgd2 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hgd2 with h1 | h1
  · obtain ⟨c, hc⟩ : ∃ c, g = X + C c := by
      refine ⟨g.coeff 0, ?_⟩
      apply Polynomial.ext; intro n
      rcases Nat.lt_or_ge 1 n with hn | hn
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [coeff_X, coeff_C, show n ≠ 0 by omega] <;> omega
      · interval_cases n
        · simp
        · have := hg.coeff_natDegree; rw [h1] at this; simp [this]
    have hr : (X ^ 4 - C 2 : (ZMod p)[X]).eval (-c) = 0 := by
      rw [← hfg, hc]; simp
    simp at hr
    apply h2
    refine ⟨c ^ 2, ?_⟩
    linear_combination (-1 : ZMod p) * hr
  · have hfd2 : f.natDegree = 2 := by omega
    have mk : ∀ q : (ZMod p)[X], q.Monic → q.natDegree = 2 →
        q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      intro q hq hqd
      apply Polynomial.ext; intro n
      rcases Nat.lt_or_ge 2 n with hn | hn
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [coeff_X, coeff_C, coeff_X_pow, show n ≠ 0 by omega, show n ≠ 2 by omega] <;> (try intro h) <;> omega
      · interval_cases n
        · simp
        · simp [coeff_X, coeff_C, coeff_X_pow]
        · have := hq.coeff_natDegree; rw [hqd] at this; simp [coeff_X, coeff_C, coeff_X_pow, this]
    have ef := mk f hf hfd2
    have eg := mk g hg h1
    set a := f.coeff 1; set b := f.coeff 0; set c := g.coeff 1; set d := g.coeff 0
    have key : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) = (X ^ 4 - C 2 : (ZMod p)[X]) := by
      rw [← ef, ← eg]; exact hfg
    have c3 := congrArg (fun q => q.coeff 3) key
    have c2 := congrArg (fun q => q.coeff 2) key
    have c1 := congrArg (fun q => q.coeff 1) key
    have c0 := congrArg (fun q => q.coeff 0) key
    simp [mul_add, add_mul, coeff_X, coeff_C, coeff_X_pow, coeff_C_mul, coeff_mul_X, pow_two, mul_assoc] at c3 c2 c1 c0
    by_cases ha : a = 0
    · have hd' : d = -b := by linear_combination c2 - c * ha
      apply h2
      refine ⟨b, ?_⟩
      rw [hd'] at c0; linear_combination c0
    · have hdb : d = b := by
        have : a * (d - b) = 0 := by linear_combination c1 - b * c3
        have h' := (mul_eq_zero.1 this).resolve_left ha
        linear_combination h'
      apply hn2
      refine ⟨b, ?_⟩
      rw [hdb] at c0; linear_combination -c0


noncomputable def f : ℚ[X] := X ^ 4 - C 2

lemma f_monic : f.Monic := by unfold f; monicity!
lemma f_natDegree : f.natDegree = 4 := by unfold f; compute_degree!

lemma fZ_irred : Irreducible (X ^ 4 - C 2 : ℤ[X]) := by
  have hm : (X ^ 4 - C 2 : ℤ[X]).Monic := by monicity!
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : Irreducible ((X ^ 4 - C 2 : ℤ[X]).map (Int.castRingHom (ZMod 5))) := by
    have := irr_mod 5 (by norm_num)
    convert this using 1
    simp
    exact (map_ofNat C 2).symm
  exact hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _ h5

lemma f_irred : Irreducible f := by
  have := (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)
    (by monicity! : (X ^ 4 - C 2 : ℤ[X]).Monic)).1 fZ_irred
  have e : f = (X ^ 4 - C 2 : ℤ[X]).map (algebraMap ℤ ℚ) := by simp [f]; rfl
  rw [e]; exact this

instance : Fact (Irreducible f) := ⟨f_irred⟩

abbrev K := AdjoinRoot f

instance : NumberField K := ⟨⟩

noncomputable def a : K := AdjoinRoot.root f

lemma ha : a ^ 4 = 2 := by
  have h : AdjoinRoot.mk f (X ^ 4 - C 2) = 0 := AdjoinRoot.mk_self
  simp at h
  unfold a
  linear_combination h

lemma a_int : IsIntegral ℤ a :=
  ⟨X ^ 4 - C 2, by monicity!, by
    rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, aeval_C, ha]; simp⟩

noncomputable def θ : 𝓞 K := ⟨a, a_int⟩

lemma θ_int : IsIntegral ℤ θ := (NumberField.RingOfIntegers.isIntegral θ)

lemma θ_root : aeval θ (X ^ 4 - C 2 : ℤ[X]) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C]
  apply NumberField.RingOfIntegers.ext
  simp only [θ, map_sub, map_pow, map_ofNat]
  exact sub_eq_zero.2 ha

lemma minpolyZ : minpoly ℤ θ = X ^ 4 - C 2 := by
  have hm : (X ^ 4 - C 2 : ℤ[X]).Monic := by monicity!
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd θ_int θ_root
  have hmm := minpoly.monic θ_int
  rcases fZ_irred.isUnit_or_isUnit hc with h | h
  · exact absurd h (minpoly.not_isUnit ℤ θ)
  · have hc1 : c = 1 := by
      have : c.Monic := by
        have := hm; rw [hc] at this
        exact hmm.of_mul_monic_left this
      exact this.eq_one_of_isUnit h
    rw [hc1, mul_one] at hc
    exact hc.symm


lemma not_galois : ¬ IsGalois ℚ K := by
  intro h
  have hs := (inferInstance : Normal ℚ K).splits a
  have hmin : minpoly ℚ a = f := by
    symm
    refine minpoly.eq_of_irreducible_of_monic f_irred ?_ f_monic
    simp only [f, map_sub, map_pow, aeval_X, aeval_C, ha, map_ofNat]
    simp
  rw [hmin] at hs
  have e : f.map (algebraMap ℚ K) = (X ^ 2 - C (a ^ 2)) * (X ^ 2 + C (a ^ 2)) := by
    have : (X ^ 2 - C (a ^ 2)) * (X ^ 2 + C (a ^ 2)) = X ^ 4 - C (a ^ 4) := by
      simp only [C_pow]; ring
    rw [this, ha]; simp [f]
  rw [e] at hs
  have hmo : ((X ^ 2 - C (a ^ 2)) * (X ^ 2 + C (a ^ 2)) : K[X]) ≠ 0 := by
    rw [← e]; exact (f_monic.map _).ne_zero
  have hs2 : Splits (X ^ 2 + C (a ^ 2) : K[X]) := hs.of_dvd hmo (dvd_mul_left _ _)
  obtain ⟨γ, hγ⟩ := hs2.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [eval_add, eval_pow, eval_X, eval_C] at hγ
  set r : ℝ := Real.sqrt (Real.sqrt 2) with hr
  have hr4 : r ^ 4 = 2 := by
    have h1 : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = 2 := by rw [hr, h1, h2]
  have hroot : aeval r f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C, hr4, map_ofNat]
    simp
  let φ : K →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℝ) r hroot
  have hφa : φ a = r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have h3 : φ γ ^ 2 + r ^ 2 = 0 := by
    have := congrArg φ hγ
    simpa [map_add, map_pow, hφa] using this
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0] at hr4; norm_num at hr4
  nlinarith [sq_nonneg (φ γ), sq_pos_of_ne_zero hr0]

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis f_irred.ne_zero

lemma pb_gen : pb.gen = a := rfl

lemma pb_dim : pb.dim = 4 := by
  rw [pb, AdjoinRoot.powerBasis_dim, f_natDegree]

lemma finrank_K : Module.finrank ℚ K = 4 := by
  exact (PowerBasis.finrank pb).trans pb_dim

lemma minpolyQ : minpoly ℚ pb.gen = f := by
  symm
  refine minpoly.eq_of_irreducible_of_monic f_irred ?_ f_monic
  simp only [f, map_sub, map_pow, aeval_X, aeval_C, map_ofNat]
  show a ^ 4 - 2 = 0
  rw [ha]; simp

lemma discr_pb : Algebra.discr ℚ pb.basis = -2048 := by
  rw [Algebra.discr_powerBasis_eq_norm, finrank_K, minpolyQ]
  have hd : derivative f = C 4 * X ^ 3 := by
    simp [f]
    rw [← C_1, ← C_add]; norm_num
  have hval : aeval pb.gen (derivative f) = algebraMap ℚ K 4 * a ^ 3 := by
    rw [hd, pb_gen]; simp
  have h1 : Algebra.norm ℚ (algebraMap ℚ K 4) = 4 ^ 4 := by
    rw [Algebra.norm_algebraMap, finrank_K]
  have h2 : Algebra.norm ℚ a = -2 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [minpolyQ, pb_dim] at this
    rw [pb_gen] at this
    rw [this]
    simp [f] <;> norm_num
  rw [hval, map_mul, map_pow, h1, h2]
  norm_num

lemma adjoin_of_coe (y : 𝓞 K) (h : (y : K) ∈ Algebra.adjoin ℤ {a}) : y ∈ Algebra.adjoin ℤ {θ} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P, hP⟩ := h
  refine ⟨P, ?_⟩
  apply NumberField.RingOfIntegers.ext
  have := Polynomial.aeval_algebraMap_apply K θ P
  rw [← hP]
  exact this.symm

lemma mem_cond (b : 𝓞 K) : (2048 : 𝓞 K) * b ∈ Algebra.adjoin ℤ {θ} := by
  apply adjoin_of_coe
  have hint : IsIntegral ℤ pb.gen := a_int
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (K := ℚ) (R := ℤ) (L := K) (B := pb) hint
    (z := (b : K)) (NumberField.RingOfIntegers.isIntegral_coe b)
  rw [discr_pb, pb_gen] at h
  have h2 := Subalgebra.neg_mem _ h
  convert h2 using 1
  simp [Rat.smul_def]
  left; exact map_ofNat _ 2048

lemma coprime_cond (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ¬ p ∣ _root_.RingOfIntegers.exponent θ := by
  rw [_root_.RingOfIntegers.not_dvd_exponent_iff]
  have hm : ((2048 : ℤ) : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro b
    have := mem_cond b
    simpa using this
  have hcop : IsCoprime (p : ℤ) 2048 := by
    have h1 : Nat.Coprime p (2 ^ 11) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes (Fact.out) Nat.prime_two).2 hp)
    have := Nat.isCoprime_iff_coprime.2 h1
    simpa using this
  obtain ⟨u, v, huv⟩ := hcop
  rw [codisjoint_iff, Ideal.eq_top_iff_one]
  have h1 : (2048 : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) (conductor ℤ θ) := by
    simpa using hm
  have h2 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
  have := Submodule.add_mem_sup (Ideal.mul_mem_left _ v h1) (Ideal.mul_mem_left _ u h2)
  rwa [show v * 2048 + u * (p : ℤ) = 1 by linarith] at this

lemma inert_of_irred (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (h : Irreducible ((X ^ 4 - C 2 : ℤ[X]).map (Int.castRingHom (ZMod p)))) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime := by
  have hI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hI' : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simp [(Fact.out : p.Prime).ne_zero]
  have hx := (_root_.RingOfIntegers.not_dvd_exponent_iff.1 (coprime_cond p hp)).eq_top
  have hf : Irreducible (Polynomial.map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)})) (minpoly ℤ θ)) := by
    rw [minpolyZ, ← Int.quotientSpanNatEquivZMod_comp_castRingHom, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv (Int.quotientSpanNatEquivZMod p).symm).toMulEquiv).2 h
  have hirr := KummerDedekind.Ideal.irreducible_map_of_irreducible_minpoly hI hI' hx θ_int hf
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span]; simp
  rw [hmap] at hirr
  exact Ideal.isPrime_of_prime (irreducible_iff_prime.1 hirr)

noncomputable def B : Module.Basis (Fin 4) ℚ K := pb.basis.reindex (finCongr pb_dim)

lemma B_apply (j : Fin 4) : B j = a ^ (j : ℕ) := by
  simp [B, pb, AdjoinRoot.powerBasis_gen, a]
  rfl

noncomputable def L : K →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℚ := Algebra.leftMulMatrix B

def Cm : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,2;1,0,0,0;0,1,0,0;0,0,1,0]

lemma repr_aux (c : Fin 4 → ℚ) (x : K) (hx : x = c 0 • (1:K) + c 1 • a + c 2 • a^2 + c 3 • a^3) (i : Fin 4) :
    B.repr x i = c i := by
  have : x = ∑ i, c i • B i := by
    simp [Fin.sum_univ_four, B_apply, hx]
  rw [this, Module.Basis.repr_sum_self]

lemma hL : L a = Cm := by
  have col0 : ∀ i, B.repr (a * B 0) i = (![0,1,0,0] : Fin 4 → ℚ) i :=
    repr_aux _ _ (by simp [B_apply])
  have col1 : ∀ i, B.repr (a * B 1) i = (![0,0,1,0] : Fin 4 → ℚ) i :=
    repr_aux _ _ (by simp [B_apply]; ring)
  have col2 : ∀ i, B.repr (a * B 2) i = (![0,0,0,1] : Fin 4 → ℚ) i :=
    repr_aux _ _ (by simp [B_apply]; ring)
  have col3 : ∀ i, B.repr (a * B 3) i = (![2,0,0,0] : Fin 4 → ℚ) i :=
    repr_aux _ _ (by simp [B_apply, Algebra.smul_def]; linear_combination ha)
  ext i j
  rw [L, Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · show B.repr (a * B 0) i = Cm i 0
    rw [col0 i]; fin_cases i <;> simp [Cm]
  · show B.repr (a * B 1) i = Cm i 1
    rw [col1 i]; fin_cases i <;> simp [Cm]
  · show B.repr (a * B 2) i = Cm i 2
    rw [col2 i]; fin_cases i <;> simp [Cm]
  · show B.repr (a * B 3) i = Cm i 3
    rw [col3 i]; fin_cases i <;> simp [Cm]

lemma tr_eq (y : K) : Algebra.trace ℚ K y = Matrix.trace (L y) :=
  Algebra.trace_eq_matrix_trace B y

lemma tr_a : Algebra.trace ℚ K a = 0 := by
  rw [tr_eq, hL]; simp [Cm, Matrix.trace, Fin.sum_univ_four]

lemma tr_a2 : Algebra.trace ℚ K (a ^ 2) = 0 := by
  rw [tr_eq, map_pow, hL]
  simp [Cm, Matrix.trace, Fin.sum_univ_four, pow_two, Matrix.mul_apply]

lemma tr_int_mul (n : ℤ) (y : K) : Algebra.trace ℚ K ((n : K) * y) = n * Algebra.trace ℚ K y := by
  rw [← zsmul_eq_mul, map_zsmul]; simp

lemma tr_one : Algebra.trace ℚ K (1 : K) = 4 := by
  have := Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  simpa [finrank_K] using this

lemma key_tr (p : ℕ) (u : 𝓞 K) (e : ℤ) (hu : Algebra.trace ℚ K (u : K) = 4 * e)
    (hz : u ∈ Ideal.span {(p : 𝓞 K)}) : (p : ℤ) ∣ 4 * e := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hz
  have h1 : Algebra.trace ℚ K (u : K) = (p : ℚ) * (Algebra.trace ℤ (𝓞 K) z : ℚ) := by
    rw [← hz]
    push_cast
    rw [mul_comm, show ((p : ℕ) : K) = ((p : ℤ) : K) by norm_cast, tr_int_mul, Algebra.coe_trace_int]
    push_cast; ring
  refine ⟨Algebra.trace ℤ (𝓞 K) z, ?_⟩
  have : ((4 * e : ℤ) : ℚ) = ((p * Algebra.trace ℤ (𝓞 K) z : ℤ) : ℚ) := by
    push_cast; rw [← hu, h1]
  exact_mod_cast this

lemma θ_pow4 : θ ^ 4 = 2 := by
  apply NumberField.RingOfIntegers.ext
  show a ^ 4 = 2
  exact ha

lemma tr_quad (a' b' : ℤ) :
    Algebra.trace ℚ K (((θ ^ 2 + (a' : 𝓞 K) * θ + (b' : 𝓞 K) : 𝓞 K)) : K) = 4 * b' := by
  have h : (((θ ^ 2 + (a' : 𝓞 K) * θ + (b' : 𝓞 K) : 𝓞 K)) : K) = a ^ 2 + (a' : K) * a + (b' : K) * 1 := by
    push_cast
    simp [θ]
    rfl
  rw [h, map_add, map_add, tr_a2, tr_int_mul, tr_int_mul, tr_a, tr_one]
  ring

lemma no_small (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℤ) (h : (p : ℤ) ∣ 4 * n) : (p : ℤ) ∣ n := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpz.dvd_or_dvd h with h4 | h4
  · exfalso
    have h2 : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow (n := 2) (by norm_num; exact h4)
    have := Int.le_of_dvd (by norm_num) h2
    have := hp.two_le
    omega
  · exact h4

lemma not_inert (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a' b' c' d' : ℤ)
    (h1 : (p : ℤ) ∣ 2 + b' * d') (h2 : (p : ℤ) ∣ a' + c') (h3 : (p : ℤ) ∣ b' + d' + a' * c')
    (h4 : (p : ℤ) ∣ a' * d' + b' * c') : ¬ (Ideal.span {(p : 𝓞 K)}).IsPrime := by
  intro hP
  have hpp : p.Prime := Fact.out
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k3, hk3⟩ := h3
  obtain ⟨k4, hk4⟩ := h4
  have c1 := congrArg (Int.cast : ℤ → 𝓞 K) hk1
  have c2 := congrArg (Int.cast : ℤ → 𝓞 K) hk2
  have c3 := congrArg (Int.cast : ℤ → 𝓞 K) hk3
  have c4 := congrArg (Int.cast : ℤ → 𝓞 K) hk4
  push_cast at c1 c2 c3 c4
  have hxy : (θ ^ 2 + (a' : 𝓞 K) * θ + (b' : 𝓞 K)) * (θ ^ 2 + (c' : 𝓞 K) * θ + (d' : 𝓞 K)) ∈
      Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨(k1 : 𝓞 K) + k2 * θ ^ 3 + k3 * θ ^ 2 + k4 * θ, ?_⟩
    linear_combination θ_pow4 + c1 + θ ^ 3 * c2 + θ ^ 2 * c3 + θ * c4
  rcases hP.mem_or_mem hxy with hx | hy
  · have := no_small p hpp hp b' (key_tr p _ b' (tr_quad a' b') hx)
    obtain ⟨m, hm⟩ := this
    have h2' : (p : ℤ) ∣ 2 := ⟨k1 - m * d', by rw [← sub_eq_zero] at hk1 ⊢; rw [hm] at hk1; linear_combination hk1⟩
    have := Int.le_of_dvd (by norm_num) h2'
    have := hpp.two_le
    omega
  · have := no_small p hpp hp d' (key_tr p _ d' (tr_quad c' d') hy)
    obtain ⟨m, hm⟩ := this
    have h2' : (p : ℤ) ∣ 2 := ⟨k1 - m * b', by rw [← sub_eq_zero] at hk1 ⊢; rw [hm] at hk1; linear_combination hk1⟩
    have := Int.le_of_dvd (by norm_num) h2'
    have := hpp.two_le
    omega

lemma two_not_inert : ¬ (Ideal.span {((2 : ℕ) : 𝓞 K)}).IsPrime := by
  intro hP
  have h4 : θ ^ 4 ∈ Ideal.span {((2 : ℕ) : 𝓞 K)} := by
    rw [θ_pow4]; push_cast; exact Ideal.mem_span_singleton_self _
  have h1 := hP.mem_of_pow_mem 4 h4
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  push_cast at hz
  have h8 : (8 : 𝓞 K) * z ^ 4 = 1 := by
    have h2z : (2 : 𝓞 K) = (z * 2) ^ 4 := by rw [hz, θ_pow4]
    have : (2 : 𝓞 K) * (8 * z ^ 4) = 2 * 1 := by
      linear_combination (-1 : 𝓞 K) * h2z
    exact mul_left_cancel₀ (by norm_num) this
  have h8K : (8 : K) * ((z : 𝓞 K) : K) ^ 4 = 1 := by
    have h := congrArg (algebraMap (𝓞 K) K) h8
    simp only [map_mul, map_pow, map_ofNat, map_one] at h
    exact h
  have hint : IsIntegral ℤ (algebraMap ℚ K (1 / 8)) := by
    have : algebraMap ℚ K (1 / 8) = ((z : 𝓞 K) : K) ^ 4 := by
      rw [map_div₀, map_one]
      have : ((algebraMap ℚ K) 8) = 8 := map_ofNat _ 8
      rw [this, div_eq_iff (by norm_num)]; linear_combination -h8K
    rw [this]
    exact (NumberField.RingOfIntegers.isIntegral_coe z).pow 4
  have hint2 := (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).1 hint
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hint2
  simp at hy
  have : (8 : ℚ) * y = 1 := by rw [hy]; norm_num
  have : (8 : ℤ) * y = 1 := by exact_mod_cast this
  omega

lemma map_eq (p : ℕ) : (X ^ 4 - C 2 : ℤ[X]).map (Int.castRingHom (ZMod p)) = X ^ 4 - C 2 := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rw [map_ofNat]

lemma dvd_of_cast (p : ℕ) (m : ℤ) (h : ((m : ℤ) : ZMod p) = 0) : (p : ℤ) ∣ m :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h

lemma sq_or (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) (t : ZMod p) (ht : -2 = t * t) :
    IsSquare (2 * t) ∨ IsSquare (-(2 * t)) := by
  have hp2 : p ≠ 2 := by omega
  by_contra hcon
  push_neg at hcon
  have h2 : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have e1 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hcon.1
  have e2 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hcon.2
  have e3 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 h2
  have hm : (2 * t) * (-(2 * t)) = 2 * 2 * 2 := by linear_combination (-4 : ZMod p) * (-ht) + 0
  have := congrArg (quadraticChar (ZMod p)) hm
  rw [map_mul, e1, e2, map_mul, map_mul, e3] at this
  norm_num at this

lemma inert_iff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime ↔ p % 8 = 5 := by
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  constructor
  · intro hP
    by_contra hne
    have hodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h | h
      · exact absurd h hp
      · exact h
    have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 7 := by omega
    have hlift : ∀ s : ZMod p, ((s.val : ℕ) : ZMod p) = s := ZMod.natCast_zmod_val
    rcases hcases with h | h | h
    · obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff (p := p) hp).2 (by omega)
      have hS := hlift s
      refine not_inert p hp 0 (-(s.val : ℤ)) 0 (s.val : ℤ) ?_ ?_ ?_ ?_ hP
      · apply dvd_of_cast; push_cast; rw [hS]; linear_combination hs
      · apply dvd_of_cast; push_cast; ring
      · apply dvd_of_cast; push_cast; ring
      · apply dvd_of_cast; push_cast; ring
    · obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp).2 (by omega)
      have hT := hlift t
      rcases sq_or p h t ht with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hU := hlift u
        refine not_inert p hp (u.val : ℤ) (t.val : ℤ) (-(u.val : ℤ)) (t.val : ℤ) ?_ ?_ ?_ ?_ hP
        · apply dvd_of_cast; push_cast; rw [hT]; linear_combination (-1 : ZMod p) * ht
        · apply dvd_of_cast; push_cast; ring
        · apply dvd_of_cast; push_cast; rw [hT, hU]; linear_combination hu
        · apply dvd_of_cast; push_cast; ring
      · have hU := hlift u
        refine not_inert p hp (u.val : ℤ) (-(t.val : ℤ)) (-(u.val : ℤ)) (-(t.val : ℤ)) ?_ ?_ ?_ ?_ hP
        · apply dvd_of_cast; push_cast; rw [hT]; linear_combination (-1 : ZMod p) * ht
        · apply dvd_of_cast; push_cast; ring
        · apply dvd_of_cast; push_cast; rw [hT, hU]; linear_combination hu
        · apply dvd_of_cast; push_cast; ring
    · obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff (p := p) hp).2 (by omega)
      have hS := hlift s
      refine not_inert p hp 0 (-(s.val : ℤ)) 0 (s.val : ℤ) ?_ ?_ ?_ ?_ hP
      · apply dvd_of_cast; push_cast; rw [hS]; linear_combination hs
      · apply dvd_of_cast; push_cast; ring
      · apply dvd_of_cast; push_cast; ring
      · apply dvd_of_cast; push_cast; ring
  · intro h
    apply inert_of_irred p hp
    rw [map_eq]
    exact irr_mod p h

end T7

theorem OMA.solution : type_of% @OMA.S_mo_483756.main := by
  intro hP
  have key := hP T7.K
  dsimp only at key
  have hcong : ∀ p : ℕ, p.Prime →
      ((Ideal.span {(p : NumberField.RingOfIntegers T7.K)}).IsPrime ↔ (p : ZMod 8) ∈ ({5} : Set (ZMod 8))) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p = 2
    · subst h2
      constructor
      · intro h; exact absurd h T7.two_not_inert
      · intro h
        exfalso
        have : ((2 : ℕ) : ZMod 8) = 5 := h
        revert this; decide
    · rw [T7.inert_iff p h2]
      simp only [Set.mem_singleton_iff]
      rw [show (5 : ZMod 8) = ((5 : ℕ) : ZMod 8) by norm_num, ZMod.natCast_eq_natCast_iff]
      unfold Nat.ModEq
      omega
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : (∃ p : ℕ, p.Prime ∧ (Ideal.span {(p : NumberField.RingOfIntegers T7.K)}).IsPrime) :=
    ⟨5, by norm_num, (T7.inert_iff 5 (by norm_num)).2 (by norm_num)⟩
  have := key h5 ⟨8, by norm_num, {5}, hcong⟩
  exact T7.not_galois this.1
