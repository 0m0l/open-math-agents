import OMAStatements.S_mo_239490
import Mathlib

open Polynomial

namespace MO239490

noncomputable def f : ℚ[X] := X^3 - X^2 - 2*X - 8

lemma f_monic : f.Monic := by unfold f; monicity!

lemma f_natDegree : f.natDegree = 3 := by unfold f; compute_degree!

lemma f_irred : Irreducible f := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [f_natDegree]; simp)
  intro x hx
  have hx' : x^3 - x^2 - 2*x - 8 = 0 := by simpa [f, IsRoot] using hx
  have hint : IsIntegral ℤ x := by
    refine ⟨X^3 - X^2 - 2*X - 8, by monicity!, ?_⟩
    simp [← hx', eval₂_eq_eval_map]
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hint
  have h : y^3 - y^2 - 2*y - 8 = 0 := by
    simp only [algebraMap_int_eq, eq_intCast] at hx'
    exact_mod_cast hx'
  have h1 : y ≤ 3 := by nlinarith [sq_nonneg (y-1), sq_nonneg y]
  have h2 : -3 ≤ y := by nlinarith [sq_nonneg (y-1), sq_nonneg y]
  interval_cases y <;> omega

instance : Fact (Irreducible f) := ⟨f_irred⟩

abbrev K := AdjoinRoot f

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis f_irred.ne_zero

instance : NumberField K := ⟨⟩


noncomputable def a : K := AdjoinRoot.root f

lemma ha : a^3 = a^2 + 2*a + 8 := by
  have h : AdjoinRoot.mk f (X^3 - X^2 - 2*X - 8) = 0 := AdjoinRoot.mk_self
  have : a^3 - a^2 - 2*a - 8 = 0 := by
    have h2 : (AdjoinRoot.root f)^3 - (AdjoinRoot.root f)^2 - 2*(AdjoinRoot.root f) - 8 = 0 := by
      simpa only [map_sub, map_pow, map_mul, AdjoinRoot.mk_X, map_ofNat] using h
    exact h2
  linear_combination this

lemma pb_dim : pb.dim = 3 := by
  rw [pb, AdjoinRoot.powerBasis_dim, f_natDegree]

noncomputable def B : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr pb_dim)

lemma B_apply (j : Fin 3) : B j = a ^ (j : ℕ) := by
  simp [B, pb, AdjoinRoot.powerBasis_gen, a]
  rfl


noncomputable def L : K →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ := Algebra.leftMulMatrix B

def Cm : Matrix (Fin 3) (Fin 3) ℚ := !![0,0,8;1,0,2;0,1,1]

lemma repr_aux (c : Fin 3 → ℚ) (x : K) (hx : x = c 0 • (1:K) + c 1 • a + c 2 • a^2) (i : Fin 3) :
    B.repr x i = c i := by
  have : x = ∑ i, c i • B i := by
    simp [Fin.sum_univ_three, B_apply, hx]
  rw [this, Module.Basis.repr_sum_self]

lemma hL : L a = Cm := by
  have col0 : ∀ i, B.repr (a * B 0) i = (![0,1,0] : Fin 3 → ℚ) i :=
    repr_aux _ _ (by simp [B_apply])
  have col1 : ∀ i, B.repr (a * B 1) i = (![0,0,1] : Fin 3 → ℚ) i :=
    repr_aux _ _ (by simp [B_apply]; ring)
  have col2 : ∀ i, B.repr (a * B 2) i = (![8,2,1] : Fin 3 → ℚ) i :=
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

noncomputable def e : Fin 3 → K := ![1, a, (1/2:ℚ) • (a^2 + a)]

noncomputable def E : Fin 3 → Matrix (Fin 3) (Fin 3) ℚ := ![1, Cm, (1/2:ℚ) • (Cm^2 + Cm)]

lemma hLe (i : Fin 3) : L (e i) = E i := by
  fin_cases i
  · simp [e, E]
  · simp [e, E, hL]
  · simp [e, E, hL, map_add, map_pow]

lemma tr_eq (y : K) : Algebra.trace ℚ K y = Matrix.trace (L y) :=
  Algebra.trace_eq_matrix_trace B y

lemma discr_e : Algebra.discr ℚ e = -503 := by
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tr_eq, map_mul, hLe]
  simp [E, Cm, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, pow_two]
  norm_num


open NumberField

lemma hv : (2:K) * e 2 = a^2 + a := by
  simp [e, Rat.smul_def]
  ring

lemma hv' : e 2 = (a^2 + a) / 2 := by
  field_simp
  linear_combination hv

lemma t1 : a^2 = 2 * e 2 - a := by linear_combination -hv
lemma t2 : a * e 2 = 2 * e 2 + 4 := by
  rw [hv']; linear_combination (1/2 : K) * ha
lemma t3 : e 2 ^ 2 = 3 * e 2 + 2 * a + 6 := by
  rw [hv']; linear_combination ((a+3)/4) * ha

lemma a_int : IsIntegral ℤ a :=
  ⟨X^3 - X^2 - 2*X - 8, by monicity!, by
    rw [← Polynomial.aeval_def]; simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat]; linear_combination ha⟩

lemma e2_int : IsIntegral ℤ (e 2) :=
  ⟨X^3 - 3*X^2 - 10*X - 8, by monicity!, by
    rw [← Polynomial.aeval_def]; simp only [map_sub, map_pow, map_mul, aeval_X, map_ofNat]
    rw [hv']
    linear_combination (1 + 3/8 * a + 1/2 * a^2 + 1/8 * a^3) * ha⟩

noncomputable def eO : Fin 3 → 𝓞 K := ![1, ⟨a, a_int⟩, ⟨e 2, e2_int⟩]

lemma coe_eO (i : Fin 3) : ((eO i : 𝓞 K) : K) = e i := by
  fin_cases i <;> simp [eO, e] <;> rfl

lemma discr_cast (v : Fin 3 → 𝓞 K) :
    ((Algebra.discr ℤ v : ℤ) : ℚ) = Algebra.discr ℚ (fun i => (v i : K)) := by
  rw [Algebra.discr_def, Algebra.discr_def]
  have := RingHom.map_det (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ v)
  simp only [eq_intCast] at this
  rw [this]
  congr 1
  ext i j
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.coe_trace_int]

lemma discr_eO : Algebra.discr ℤ eO = -503 := by
  have h := discr_cast eO
  have h2 : (fun i => ((eO i : 𝓞 K) : K)) = e := funext coe_eO
  rw [h2, discr_e] at h
  exact_mod_cast h


lemma finrank_K : Module.finrank ℚ K = 3 := by
  exact (PowerBasis.finrank pb).trans pb_dim

lemma hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 3 := by
  rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_K]

noncomputable def b3 : Module.Basis (Fin 3) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)

lemma discrK : NumberField.discr K = Algebra.discr ℤ b3 := by
  rw [NumberField.discr, b3, Module.Basis.coe_reindex, Algebra.discr_reindex]

lemma key : (b3.toMatrix eO).det ^ 2 * NumberField.discr K = -503 := by
  have h := Algebra.discr_of_matrix_vecMul (⇑b3) (b3.toMatrix eO)
  rw [Module.Basis.toMatrix_map_vecMul, discr_eO] at h
  rw [discrK]; exact h.symm

lemma det_unit : IsUnit (b3.toMatrix eO).det := by
  have h := key
  set d := (b3.toMatrix eO).det
  set D := NumberField.discr K
  have hD : D ≠ 0 := by rintro hD; rw [hD] at h; simp at h
  have h1 : d ^ 2 ≤ 503 := by
    have : 1 ≤ |D| := Int.one_le_abs hD
    have h3 : |d ^ 2 * D| = 503 := by rw [h]; norm_num
    rw [abs_mul, abs_of_nonneg (sq_nonneg d)] at h3
    nlinarith [sq_nonneg d]
  have h2 : d ≤ 22 := by nlinarith
  have h3 : -22 ≤ d := by nlinarith
  rw [Int.isUnit_iff]
  clear_value d D
  interval_cases d <;> omega

lemma hodd : ¬ (2:ℤ) ∣ NumberField.discr K := by
  have h := key
  intro ⟨k, hk⟩
  rw [hk] at h
  have : (2:ℤ) ∣ -503 := ⟨(b3.toMatrix eO).det ^ 2 * k, by rw [← h]; ring⟩
  omega

lemma span_eO : Submodule.span ℤ (Set.range eO) = ⊤ := by
  have := (b3.is_basis_iff_det (v := eO)).2 (by rw [Module.Basis.det_apply]; exact det_unit)
  exact this.2


lemma even_poly (y z : ℤ) : (2:ℤ) ∣ 2*y^3 + 5*y^2*z + 3*y*z^2 - 2*z^3 := by
  have h : ∀ y z : ZMod 2, (2*y^3 + 5*y^2*z + 3*y*z^2 - 2*z^3 : ZMod 2) = 0 := by decide
  have := h (y : ZMod 2) (z : ZMod 2)
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*y^3 + 5*y^2*z + 3*y*z^2 - 2*z^3) 2).1
    (by push_cast; exact this)
  exact_mod_cast h2

lemma even_aux (n : ℕ) (hn : n = 3) (θ : 𝓞 K) :
    (2:ℤ) ∣ Algebra.discr ℤ (fun i : Fin n => θ ^ (i : ℕ)) := by
  subst hn
  have hmem : θ ∈ Submodule.span ℤ (Set.range eO) := by rw [span_eO]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  have hθ : θ = c 0 • eO 0 + c 1 • eO 1 + c 2 • eO 2 := by rw [← hc, Fin.sum_univ_three]
  have h0 : ((eO 0 : 𝓞 K) : K) = 1 := by simpa [e] using coe_eO 0
  have h1 : ((eO 1 : 𝓞 K) : K) = a := by simpa [e] using coe_eO 1
  have h2 : ((eO 2 : 𝓞 K) : K) = e 2 := coe_eO 2
  have hθK : (θ : K) = c 0 + c 1 * a + c 2 * e 2 := by
    rw [hθ]; simp [h0, h1, h2]
  set x := c 0
  set y := c 1
  set z := c 2
  let N : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; x, y, z; x^2 + 6*z^2 + 8*y*z, 2*x*y - y^2 + 2*z^2, 2*x*z + 2*y^2 + 3*z^2 + 4*y*z]
  have hvec : (fun i : Fin 3 => θ ^ (i : ℕ)) = Matrix.mulVec (N.map (algebraMap ℤ (𝓞 K))) eO := by
    funext i
    apply NumberField.RingOfIntegers.ext
    fin_cases i
    · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [h0]
    · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      push_cast [h0, h1, h2, hθK]
      ring
    · simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      push_cast [h0, h1, h2, hθK]
      simp only [map_ofNat]
      linear_combination (y:K)^2 * t1 + 2 * (y:K) * (z:K) * t2 + (z:K)^2 * t3
  have hdet : N.det = 2*y^3 + 5*y^2*z + 3*y*z^2 - 2*z^3 := by
    simp [N, Matrix.det_fin_three]
    ring
  have := Algebra.discr_of_matrix_mulVec eO N
  rw [← hvec, discr_eO, hdet] at this
  rw [this]
  exact Dvd.dvd.mul_right (Dvd.dvd.pow (even_poly y z) (by norm_num)) _


end MO239490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239490.main) := by
  intro h
  obtain ⟨θ, -, hθ⟩ := h MO239490.K 2 Nat.prime_two (by exact_mod_cast MO239490.hodd)
  apply hθ
  have := MO239490.even_aux (Module.finrank ℚ MO239490.K) MO239490.finrank_K θ
  exact_mod_cast this
