import OMAStatements.S_mo_398172
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_398172
open scoped nonZeroDivisors
open FractionalIdeal IsDedekindDomain

section val
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem val_eq_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-count K v (spanSingleton R⁰ x)) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have hr : r ≠ 0 := by
    rintro rfl; simp at hx
  have hs : (s : R) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have h0 : spanSingleton R⁰ (IsLocalization.mk' K r s) ≠ 0 := by
    rwa [Ne, spanSingleton_eq_zero_iff]
  have hJ : spanSingleton R⁰ (IsLocalization.mk' K r s) =
      spanSingleton R⁰ ((algebraMap R K) s)⁻¹ * ↑(Ideal.span {r} : Ideal R) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div,
      div_eq_inv_mul]
  rw [count_well_defined K v h0 hJ, HeightOneSpectrum.valuation_of_mk',
    v.intValuation_if_neg hr, v.intValuation_if_neg hs, ← WithZero.exp_sub]
  congr 1
  ring

theorem val_le_of_mem (v : HeightOneSpectrum R) {T : FractionalIdeal R⁰ K}
    {x : K} (hx : x ∈ T) : v.valuation K x ≤ WithZero.exp (-count K v T) := by
  by_cases h : x = 0
  · simp [h]
  rw [val_eq_count v h, WithZero.exp_le_exp, neg_le_neg_iff]
  exact count_mono K v (by rwa [Ne, spanSingleton_eq_zero_iff])
    (spanSingleton_le_iff_mem.2 hx)

end val

theorem sq_lt_of_odd {x : WithZero (Multiplicative ℤ)} {k : ℤ} (hk : Odd k)
    (h : x ^ 2 ≤ WithZero.exp k) : x ^ 2 < WithZero.exp k := by
  refine lt_of_le_of_ne h ?_
  intro he
  by_cases hx : x = 0
  · simp [hx] at he
    exact WithZero.exp_ne_zero he.symm
  rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul, WithZero.exp_inj] at he
  obtain ⟨m, hm⟩ := hk
  simp at he
  omega
section conj
variable {K : Type*} [Field K]

theorem conj_eq (g : GL (Fin 2) K) (M : Matrix (Fin 2) (Fin 2) K) :
    (g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ •
        ((g : Matrix (Fin 2) (Fin 2) K) * M *
          !![(g : Matrix (Fin 2) (Fin 2) K) 1 1, -(g : Matrix (Fin 2) (Fin 2) K) 0 1;
             -(g : Matrix (Fin 2) (Fin 2) K) 1 0, (g : Matrix (Fin 2) (Fin 2) K) 0 0]) := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv',
    Matrix.mul_smul]

theorem conj_apply (g : GL (Fin 2) K) (M : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    ((g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) i j =
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ *
        ((g : Matrix (Fin 2) (Fin 2) K) i 0 * (M 0 0 * (if j = 0 then g.1 1 1 else -g.1 0 1) +
            M 0 1 * (if j = 0 then -g.1 1 0 else g.1 0 0)) +
         (g : Matrix (Fin 2) (Fin 2) K) i 1 * (M 1 0 * (if j = 0 then g.1 1 1 else -g.1 0 1) +
            M 1 1 * (if j = 0 then -g.1 1 0 else g.1 0 0))) := by
  rw [conj_eq]
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp

theorem det_ne (g : GL (Fin 2) K) : Matrix.det (g : Matrix (Fin 2) (Fin 2) K) ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero

end conj
theorem exp_shift {x : WithZero (Multiplicative ℤ)} {a b : ℤ}
    (h : WithZero.exp a * x ≤ WithZero.exp b) : x ≤ WithZero.exp (b - a) := by
  have := mul_le_mul_right h (WithZero.exp (-a))
  rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
    ← WithZero.exp_add, neg_add_eq_sub] at this

theorem lt_mul_lt {x y z w : WithZero (Multiplicative ℤ)} (h1 : x < y) (h2 : z < w) :
    x * z < y * w := by
  by_cases hx : x = 0
  · rw [hx, zero_mul]
    exact zero_lt_iff.2 (mul_ne_zero (ne_of_gt (lt_of_le_of_lt zero_le h1))
      (ne_of_gt (lt_of_le_of_lt zero_le h2)))
  calc x * z < x * w := by
        by_contra hc
        have := mul_le_mul_right (not_lt.1 hc) x⁻¹
        rw [inv_mul_cancel_left₀ hx, inv_mul_cancel_left₀ hx] at this
        exact absurd h2 (not_lt.2 this)
    _ ≤ y * w := mul_le_mul_left h1.le w

section part3c
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem part3c (N : R) (I : FractionalIdeal R⁰ K) (g : GL (Fin 2) K)
    (hN : N ≠ 0) (hI : I ≠ 0)
    (h : ∀ M : Matrix (Fin 2) (Fin 2) K,
      M ∈ eichlerOrderSet N (1 : FractionalIdeal R⁰ K) ↔
      (g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ∈
        eichlerOrderSet N I)
    (v : HeightOneSpectrum R)
    (hev : Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N)))) :
    Even (FractionalIdeal.count K v I -
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (g.det : K))) := by
  have hNK : algebraMap R K N ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hN
  have hsN : spanSingleton R⁰ (algebraMap R K N) ≠ 0 := by
    rwa [Ne, spanSingleton_eq_zero_iff]
  have hΔ := det_ne g
  set n := count K v (spanSingleton R⁰ (algebraMap R K N)) with hn
  set t := count K v I with ht
  have hdet : ((g.det : Kˣ) : K) = Matrix.det (g : Matrix (Fin 2) (Fin 2) K) := rfl
  rw [hdet]
  set D := count K v (spanSingleton R⁰ (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))) with hD
  have hvΔ : v.valuation K (Matrix.det (g : Matrix (Fin 2) (Fin 2) K)) = WithZero.exp (-D) :=
    val_eq_count v hΔ
  have hvN : v.valuation K (algebraMap R K N) = WithZero.exp (-n) := val_eq_count v hNK
  have hcI : count K v (spanSingleton R⁰ (algebraMap R K N) * I) = n + t :=
    count_mul K v hsN hI
  have hcInv : count K v I⁻¹ = -t := count_inv K v I
  have m1 := (h !![0, 1; 0, 0]).1 (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [inv_one, FractionalIdeal.zero_mem])
  have m2 := (h !![0, 0; algebraMap R K N, 0]).1 (by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [inv_one, FractionalIdeal.zero_mem]; exact ⟨1, one_smul _ _⟩)
  obtain ⟨-, m1a, m1c, -⟩ := m1
  obtain ⟨-, m2a, m2c, -⟩ := m2
  rw [conj_apply] at m1a m1c m2a m2c
  simp at m1a m1c m2a m2c
  have e1 := val_le_of_mem v m1a
  have e2 := val_le_of_mem v m1c
  have e3 := val_le_of_mem v m2a
  have e4 := val_le_of_mem v m2c
  rw [hcInv] at e1 e3
  rw [hcI] at e2 e4
  simp only [map_mul, map_inv₀, Valuation.map_neg, hvΔ, hvN] at e1 e2 e3 e4
  set a := v.valuation K ((g : Matrix (Fin 2) (Fin 2) K) 0 0)
  set b := v.valuation K ((g : Matrix (Fin 2) (Fin 2) K) 0 1)
  set c := v.valuation K ((g : Matrix (Fin 2) (Fin 2) K) 1 0)
  set d := v.valuation K ((g : Matrix (Fin 2) (Fin 2) K) 1 1)
  rw [← WithZero.exp_neg, neg_neg] at e1 e2 e3 e4
  have f1 : WithZero.exp D * a ^ 2 ≤ WithZero.exp t := by rw [neg_neg] at e1; rw [sq]; exact e1
  have f2 : WithZero.exp D * c ^ 2 ≤ WithZero.exp (-(n + t)) := by rw [sq]; exact e2
  have f3 : WithZero.exp (D + -n) * b ^ 2 ≤ WithZero.exp t := by
    rw [neg_neg] at e3; rw [WithZero.exp_add]; convert e3 using 1; rw [sq]; ac_rfl
  have f4 : WithZero.exp (D + -n) * d ^ 2 ≤ WithZero.exp (-(n + t)) := by
    rw [WithZero.exp_add]; convert e4 using 1; rw [sq]; ac_rfl
  have ha := exp_shift f1
  have hb := exp_shift f3
  have hc := exp_shift f2
  have hd := exp_shift f4
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨k, hk⟩ := hev
  have sa := sq_lt_of_odd ⟨m, by omega⟩ ha
  have sb := sq_lt_of_odd ⟨m + k, by omega⟩ hb
  have sc := sq_lt_of_odd ⟨-k - D - m - 1, by omega⟩ hc
  have sd := sq_lt_of_odd ⟨-D - m - 1, by omega⟩ hd
  have pad : (a * d) ^ 2 < WithZero.exp (-D) ^ 2 := by
    rw [mul_pow, ← WithZero.exp_nsmul]
    have := lt_mul_lt sa sd
    rw [← WithZero.exp_add] at this
    convert this using 2
    simp; ring
  have pbc : (b * c) ^ 2 < WithZero.exp (-D) ^ 2 := by
    rw [mul_pow, ← WithZero.exp_nsmul]
    have := lt_mul_lt sb sc
    rw [← WithZero.exp_add] at this
    convert this using 2
    simp; ring
  have lad := lt_of_pow_lt_pow_left₀ 2 zero_le pad
  have lbc := lt_of_pow_lt_pow_left₀ 2 zero_le pbc
  have key := Valuation.map_sub (v.valuation K)
    ((g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1)
    ((g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 0)
  rw [← Matrix.det_fin_two, hvΔ, map_mul, map_mul] at key
  rcases le_max_iff.1 key with h' | h'
  · exact absurd lad (not_lt.2 h')
  · exact absurd lbc (not_lt.2 h')

end part3c
theorem exp_cancel {x y : WithZero (Multiplicative ℤ)} (k : ℤ) :
    x * WithZero.exp k ≤ y * WithZero.exp k ↔ x ≤ y := by
  constructor
  · intro h
    have := mul_le_mul_left h (WithZero.exp (-k))
    simpa [mul_assoc, ← WithZero.exp_add] using this
  · intro h
    exact mul_le_mul_left h _

section part3a
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem diag_conj (t : K) (ht : t ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) :
    ((Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, t] (by simp [ht]) :
      GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * M *
      (((Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, t] (by simp [ht]) :
      GL (Fin 2) K)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![M 0 0, M 0 1 * t⁻¹; t * M 1 0, M 1 1] := by
  ext i j
  rw [conj_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero] <;> field_simp

theorem part3a (v : HeightOneSpectrum R) (N : R) (I : FractionalIdeal R⁰ K) :
    IsConjugateOrder (eichlerOrderLocal v N (1 : FractionalIdeal R⁰ K))
        (eichlerOrderLocal v N I) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  set k := count K v I
  have hπ0 : π ≠ 0 := by
    intro h; rw [h, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have ht : π ^ k ≠ 0 := zpow_ne_zero _ hπ0
  have hvt : v.valuation K (π ^ k) = WithZero.exp (-k) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]; congr 1; simp
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, π ^ k] (by simp [ht]), ?_⟩
  intro M
  rw [diag_conj _ ht]
  simp only [eichlerOrderLocal, Set.mem_ofPred_eq, count_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, map_mul, map_inv₀, hvt, neg_zero, WithZero.exp_zero, mul_one]
  rw [← WithZero.exp_neg, neg_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · have := (exp_cancel (y := 1) k).2 h2
      rwa [one_mul] at this
    · rw [mul_comm]; exact (exp_cancel (-k)).2 h3
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · exact (exp_cancel (y := 1) k).1 (by rwa [one_mul])
    · rw [mul_comm] at h3; exact (exp_cancel (-k)).1 h3

end part3a
section part1
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem mem_of_mul_le {A B C : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ A) (hy : y ∈ B)
    (h : A * B ≤ C) : x * y ∈ C := h (mul_mem_mul hx hy)

theorem spanN_le_one (N : R) : spanSingleton R⁰ (algebraMap R K N) ≤ 1 := by
  rw [spanSingleton_le_iff_mem]; exact (mem_one_iff R⁰).2 ⟨N, rfl⟩

theorem mem_scale {x c : K} (hc : c ≠ 0) (A : FractionalIdeal R⁰ K) :
    x ∈ A ↔ c * x ∈ spanSingleton R⁰ c * A := by
  constructor
  · intro hx; exact mul_mem_mul (mem_spanSingleton_self _ _) hx
  · intro hx
    have := mul_mem_mul (mem_spanSingleton_self R⁰ c⁻¹) hx
    rwa [← mul_assoc, spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hc, spanSingleton_one,
      one_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at this

theorem fadd {A : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ A) (hy : y ∈ A) : x + y ∈ A :=
  Submodule.add_mem (A : Submodule R K) hx hy

theorem fneg {A : FractionalIdeal R⁰ K} {x : K} (hx : x ∈ A) : -x ∈ A :=
  Submodule.neg_mem (A : Submodule R K) hx

end part1

section part1D
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem idealLattice_mem (I : FractionalIdeal R⁰ K) (x : Fin 2 → K) :
    x ∈ idealLattice R K I ↔ x 0 ∈ (1 : FractionalIdeal R⁰ K) ∧ x 1 ∈ I := Iff.rfl

theorem eichler_mem (N : R) (I : FractionalIdeal R⁰ K) (M : Matrix (Fin 2) (Fin 2) K) :
    M ∈ eichlerOrderSet N I ↔ (M 0 0 ∈ (1 : FractionalIdeal R⁰ K) ∧ M 0 1 ∈ I⁻¹ ∧
        M 1 0 ∈ FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I ∧
        M 1 1 ∈ (1 : FractionalIdeal R⁰ K)) := Iff.rfl

theorem part1 (N : R) (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    (∃ S : Subring (Matrix (Fin 2) (Fin 2) K),
        (S : Set (Matrix (Fin 2) (Fin 2) K)) = eichlerOrderSet N I) ∧
      eichlerOrderSet N I =
        latticeEndSet (idealLattice R K I) ∩
        latticeEndSet (idealLattice R K
          (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I)) := by
  have hN1 := spanN_le_one (K := K) N
  have hII : I⁻¹ * I = 1 := inv_mul_cancel₀ hI
  have l1 : I⁻¹ * (spanSingleton R⁰ (algebraMap R K N) * I) ≤ 1 := by
    rw [mul_left_comm, hII, mul_one]; exact hN1
  have l2 : (spanSingleton R⁰ (algebraMap R K N) * I) * I⁻¹ ≤ 1 := by
    rw [mul_comm]; exact l1
  have l3 : (spanSingleton R⁰ (algebraMap R K N) * I) * 1 ≤
      spanSingleton R⁰ (algebraMap R K N) * I := by rw [mul_one]
  have l4 : (1 : FractionalIdeal R⁰ K) * (spanSingleton R⁰ (algebraMap R K N) * I) ≤
      spanSingleton R⁰ (algebraMap R K N) * I := by rw [one_mul]
  have l5 : I⁻¹ * I ≤ 1 := hII.le
  have l6 : (spanSingleton R⁰ (algebraMap R K N) * I) * 1 ≤ I := by
    rw [mul_one]; calc _ ≤ 1 * I := mul_le_mul_left hN1 I
      _ = I := one_mul I
  refine ⟨⟨{ carrier := eichlerOrderSet N I,
              mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_,
              neg_mem' := ?_ }, rfl⟩, ?_⟩
  · intro A B hA hB
    rw [eichler_mem] at hA hB ⊢
    obtain ⟨a1, b1, c1, d1⟩ := hA
    obtain ⟨a2, b2, c2, d2⟩ := hB
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨fadd (mem_of_mul_le a1 a2 (by rw [one_mul])) (mem_of_mul_le b1 c2 l1),
      fadd (mem_of_mul_le a1 b2 (by rw [one_mul])) (mem_of_mul_le b1 d2 (by rw [mul_one])),
      fadd (mem_of_mul_le c1 a2 l3) (mem_of_mul_le d1 c2 l4),
      fadd (mem_of_mul_le c1 b2 l2) (mem_of_mul_le d1 d2 (by rw [one_mul]))⟩
  · rw [eichler_mem]
    simp [one_mem_one, FractionalIdeal.zero_mem]
  · intro A B hA hB
    rw [eichler_mem] at hA hB ⊢
    simp only [Matrix.add_apply]
    exact ⟨fadd hA.1 hB.1, fadd hA.2.1 hB.2.1, fadd hA.2.2.1 hB.2.2.1,
      fadd hA.2.2.2 hB.2.2.2⟩
  · rw [eichler_mem]; simp [FractionalIdeal.zero_mem]
  · intro A hA
    change A ∈ eichlerOrderSet N I at hA
    change -A ∈ eichlerOrderSet N I
    rw [eichler_mem] at hA ⊢
    simp only [Matrix.neg_apply]
    exact ⟨fneg hA.1, fneg hA.2.1, fneg hA.2.2.1, fneg hA.2.2.2⟩
  · ext M
    simp only [Set.mem_inter_iff, latticeEndSet, Set.mem_ofPred_eq, idealLattice_mem,
      eichler_mem, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · rintro ⟨a, b, c, d⟩
      refine ⟨fun x hx => ⟨fadd (mem_of_mul_le a hx.1 (by rw [one_mul]))
          (mem_of_mul_le b hx.2 l5),
          fadd (mem_of_mul_le c hx.1 l6) (mem_of_mul_le d hx.2 (by rw [one_mul]))⟩,
        fun x hx => ⟨fadd (mem_of_mul_le a hx.1 (by rw [one_mul]))
          (mem_of_mul_le b hx.2 l1),
          fadd (mem_of_mul_le c hx.1 l3) (mem_of_mul_le d hx.2 l4)⟩⟩
    · rintro ⟨h1, h2⟩
      have e10 := h1 ![1, 0] ⟨by simp [one_mem_one], by simp [FractionalIdeal.zero_mem]⟩
      have e20 := h2 ![1, 0] ⟨by simp [one_mem_one], by simp [FractionalIdeal.zero_mem]⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
        mul_zero, add_zero] at e10 e20
      refine ⟨e10.1, ?_, e20.2, ?_⟩
      · rw [inv_eq, mem_div_iff_of_ne_zero hI]
        intro y hy
        have := (h1 ![0, y] ⟨by simp [FractionalIdeal.zero_mem], by simpa using hy⟩).1
        simpa using this
      · rw [← div_self hI, mem_div_iff_of_ne_zero hI]
        intro y hy
        have := (h1 ![0, y] ⟨by simp [FractionalIdeal.zero_mem], by simpa using hy⟩).2
        simpa using this

end part1D
theorem part2a {R K : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (N : R) (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    IsConjugateOrder (eichlerOrderSet N (1 : FractionalIdeal R⁰ K)) (eichlerOrderSet N I) := by
  set c := Submodule.IsPrincipal.generator (I : Submodule R K)
  have hIc : I = spanSingleton R⁰ c := eq_spanSingleton_of_principal I
  have hc : c ≠ 0 := by
    intro h; rw [h, spanSingleton_zero] at hIc; exact hI hIc
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, c] (by simp [hc]), ?_⟩
  intro M
  rw [diag_conj _ hc, hIc]
  simp only [eichlerOrderSet, Set.mem_ofPred_eq, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, inv_one, spanSingleton_inv]
  rw [mem_scale (x := M 0 1) (inv_ne_zero hc) (1 : FractionalIdeal R⁰ K),
    mem_scale (x := M 1 0) hc (spanSingleton R⁰ (algebraMap R K N) * 1), mul_one, mul_one, mul_comm (M 0 1),
    mul_comm (spanSingleton R⁰ c)]
theorem fneg_iff {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {A : FractionalIdeal R⁰ K} {x : K} : -x ∈ A ↔ x ∈ A :=
  Submodule.neg_mem_iff (A : Submodule R K)

section part3b
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem eichler_one (T : FractionalIdeal R⁰ K) (M : Matrix (Fin 2) (Fin 2) K) :
    M ∈ eichlerOrderSet (1 : R) T ↔ (M 0 0 ∈ (1 : FractionalIdeal R⁰ K) ∧ M 0 1 ∈ T⁻¹ ∧
        M 1 0 ∈ T ∧ M 1 1 ∈ (1 : FractionalIdeal R⁰ K)) := by
  rw [eichler_mem, map_one, spanSingleton_one, one_mul]

theorem quad {T : FractionalIdeal R⁰ K} {d p p' q q' : K} (h1 : d * (p * q) ∈ T)
    (h2 : d * (p * q') ∈ T) (h3 : d * (p' * q) ∈ T) (h4 : d * (p' * q') ∈ T) :
    spanSingleton R⁰ d * (spanSingleton R⁰ p + spanSingleton R⁰ p') *
      (spanSingleton R⁰ q + spanSingleton R⁰ q') ≤ T := by
  have e : spanSingleton R⁰ d * (spanSingleton R⁰ p + spanSingleton R⁰ p') *
      (spanSingleton R⁰ q + spanSingleton R⁰ q') =
      (spanSingleton R⁰ (d * (p * q)) + spanSingleton R⁰ (d * (p * q'))) +
      (spanSingleton R⁰ (d * (p' * q)) + spanSingleton R⁰ (d * (p' * q'))) := by
    simp only [← spanSingleton_mul_spanSingleton]; ring
  rw [e]
  exact sup_le (sup_le (spanSingleton_le_iff_mem.2 h1) (spanSingleton_le_iff_mem.2 h2))
    (sup_le (spanSingleton_le_iff_mem.2 h3) (spanSingleton_le_iff_mem.2 h4))

theorem part3b_fwd (I : FractionalIdeal R⁰ K) (hI : I ≠ 0)
    (h : IsConjugateOrder (eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K))
        (eichlerOrderSet (1 : R) I)) :
    ∃ (J : FractionalIdeal R⁰ K) (c : Kˣ),
          J ≠ 0 ∧ I = FractionalIdeal.spanSingleton R⁰ (c : K) * J ^ 2 := by
  obtain ⟨g, hg⟩ := h
  have hΔ := det_ne g
  have mem : ∀ i j : Fin 2, Matrix.single i j (1 : K) ∈ eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K) := by
    intro i j
    rw [eichler_one, inv_one]
    fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply, one_mem_one, FractionalIdeal.zero_mem]
  have m00 := (eichler_one _ _).1 ((hg _).1 (mem 0 0))
  have m01 := (eichler_one _ _).1 ((hg _).1 (mem 0 1))
  have m10 := (eichler_one _ _).1 ((hg _).1 (mem 1 0))
  have m11 := (eichler_one _ _).1 ((hg _).1 (mem 1 1))
  simp only [conj_apply, Matrix.single_apply] at m00 m01 m10 m11
  simp [-FractionalIdeal.mem_one_iff, fneg_iff] at m00 m01 m10 m11
  set α := (g : Matrix (Fin 2) (Fin 2) K) 0 0
  set β := (g : Matrix (Fin 2) (Fin 2) K) 0 1
  set γ := (g : Matrix (Fin 2) (Fin 2) K) 1 0
  set δ := (g : Matrix (Fin 2) (Fin 2) K) 1 1
  set Δ := Matrix.det (g : Matrix (Fin 2) (Fin 2) K) with hΔdef
  set A := spanSingleton R⁰ α + spanSingleton R⁰ β
  set J := spanSingleton R⁰ γ + spanSingleton R⁰ δ
  set s := spanSingleton R⁰ Δ⁻¹
  have hP : s * A * J ≤ 1 := quad m01.1 m00.1 m11.1 m10.1
  have hX : s * J * J ≤ I := quad m01.2.2.1 m00.2.2.1 m11.2.2.1 m10.2.2.1
  have hY : s * A * A ≤ I⁻¹ := quad m01.2.1 m00.2.1 m11.2.1 m10.2.1
  have hαA : α ∈ A := (le_sup_left : spanSingleton R⁰ α ≤ A) (mem_spanSingleton_self _ _)
  have hβA : β ∈ A := (le_sup_right : spanSingleton R⁰ β ≤ A) (mem_spanSingleton_self _ _)
  have hγJ : γ ∈ J := (le_sup_left : spanSingleton R⁰ γ ≤ J) (mem_spanSingleton_self _ _)
  have hδJ : δ ∈ J := (le_sup_right : spanSingleton R⁰ δ ≤ J) (mem_spanSingleton_self _ _)
  have h1P : 1 ≤ s * A * J := by
    rw [← spanSingleton_one, spanSingleton_le_iff_mem]
    have e1 := mul_mem_mul (mul_mem_mul (mem_spanSingleton_self R⁰ Δ⁻¹) hαA) hδJ
    have e2 := mul_mem_mul (mul_mem_mul (mem_spanSingleton_self R⁰ Δ⁻¹) hβA) hγJ
    have e3 := Submodule.sub_mem _ e1 e2
    have e4 : Δ⁻¹ * α * δ - Δ⁻¹ * β * γ = 1 := by
      have hd : α * δ - β * γ = Δ := by rw [hΔdef, Matrix.det_fin_two]
      calc Δ⁻¹ * α * δ - Δ⁻¹ * β * γ = Δ⁻¹ * (α * δ - β * γ) := by ring
        _ = 1 := by rw [hd, inv_mul_cancel₀ hΔ]
    rw [e4] at e3
    exact e3
  have hP1 : s * A * J = 1 := le_antisymm hP h1P
  have hXY : (s * J * J) * (s * A * A) = 1 := by
    calc (s * J * J) * (s * A * A) = (s * A * J) * (s * A * J) := by ring
      _ = 1 := by rw [hP1, one_mul]
  have hJ : J ≠ 0 := by
    intro hJ; rw [hJ] at hXY; simp at hXY
  have hIX : I = s * J * J := by
    refine le_antisymm ?_ hX
    calc I = I * ((s * J * J) * (s * A * A)) := by rw [hXY, mul_one]
      _ = (s * J * J) * (I * (s * A * A)) := by ring
      _ ≤ (s * J * J) * (I * I⁻¹) := mul_le_mul_right (mul_le_mul_right hY I) _
      _ = s * J * J := by rw [mul_inv_cancel₀ hI, mul_one]
  refine ⟨J, Units.mk0 Δ⁻¹ (inv_ne_zero hΔ), hJ, ?_⟩
  rw [hIX, sq, mul_assoc]
  rfl

end part3b
section part3bR
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem conj_inv_apply (g : GL (Fin 2) K) (X : Matrix (Fin 2) (Fin 2) K) (i j : Fin 2) :
    (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X * (g : Matrix (Fin 2) (Fin 2) K)) i j =
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ *
        ((!![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] : Matrix (Fin 2) (Fin 2) K) i 0 *
            (X 0 0 * g.1 0 j + X 0 1 * g.1 1 j) +
         (!![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] : Matrix (Fin 2) (Fin 2) K) i 1 *
            (X 1 0 * g.1 0 j + X 1 1 * g.1 1 j)) := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem comb1 {T : FractionalIdeal R⁰ K} {d x0 x1 a0 a1 m00 m01 m10 m11 : K}
    (hm00 : m00 ∈ (1 : FractionalIdeal R⁰ K)) (hm01 : m01 ∈ (1 : FractionalIdeal R⁰ K))
    (hm10 : m10 ∈ (1 : FractionalIdeal R⁰ K)) (hm11 : m11 ∈ (1 : FractionalIdeal R⁰ K))
    (h00 : d * (x0 * a0) ∈ T) (h01 : d * (x0 * a1) ∈ T) (h10 : d * (x1 * a0) ∈ T)
    (h11 : d * (x1 * a1) ∈ T) :
    d * (x0 * (m00 * a0 + m01 * a1) + x1 * (m10 * a0 + m11 * a1)) ∈ T := by
  have e : d * (x0 * (m00 * a0 + m01 * a1) + x1 * (m10 * a0 + m11 * a1)) =
      (m00 * (d * (x0 * a0)) + m01 * (d * (x0 * a1))) +
      (m10 * (d * (x1 * a0)) + m11 * (d * (x1 * a1))) := by ring
  have l : (1 : FractionalIdeal R⁰ K) * T ≤ T := by rw [one_mul]
  rw [e]
  exact fadd (fadd (mem_of_mul_le hm00 h00 l) (mem_of_mul_le hm01 h01 l))
    (fadd (mem_of_mul_le hm10 h10 l) (mem_of_mul_le hm11 h11 l))

theorem comb2 {T : FractionalIdeal R⁰ K} (hT : T ≠ 0) {d b0 b1 y0 y1 x00 x01 x10 x11 : K}
    (hx00 : x00 ∈ (1 : FractionalIdeal R⁰ K)) (hx01 : x01 ∈ T⁻¹)
    (hx10 : x10 ∈ T) (hx11 : x11 ∈ (1 : FractionalIdeal R⁰ K))
    (h00 : d * (b0 * y0) ∈ (1 : FractionalIdeal R⁰ K)) (h01 : d * (b0 * y1) ∈ T)
    (h10 : d * (b1 * y0) ∈ T⁻¹) (h11 : d * (b1 * y1) ∈ (1 : FractionalIdeal R⁰ K)) :
    d * (b0 * (x00 * y0 + x01 * y1) + b1 * (x10 * y0 + x11 * y1)) ∈
      (1 : FractionalIdeal R⁰ K) := by
  have e : d * (b0 * (x00 * y0 + x01 * y1) + b1 * (x10 * y0 + x11 * y1)) =
      (x00 * (d * (b0 * y0)) + x01 * (d * (b0 * y1))) +
      (x10 * (d * (b1 * y0)) + x11 * (d * (b1 * y1))) := by ring
  rw [e]
  exact fadd (fadd (mem_of_mul_le hx00 h00 (by rw [one_mul]))
      (mem_of_mul_le hx01 h01 (by rw [inv_mul_cancel₀ hT])))
    (fadd (mem_of_mul_le hx10 h10 (by rw [mul_inv_cancel₀ hT]))
      (mem_of_mul_le hx11 h11 (by rw [one_mul])))

theorem conj_of_facts (g : GL (Fin 2) K) (T A J : FractionalIdeal R⁰ K) (hT : T ≠ 0)
    (hα : g.1 0 0 ∈ A) (hβ : g.1 0 1 ∈ A) (hγ : g.1 1 0 ∈ J) (hδ : g.1 1 1 ∈ J)
    (hAJ : ∀ p ∈ A, ∀ q ∈ J,
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ * (p * q) ∈ (1 : FractionalIdeal R⁰ K))
    (hJJ : ∀ q ∈ J, ∀ q' ∈ J, (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ * (q * q') ∈ T)
    (hAA : ∀ p ∈ A, ∀ p' ∈ A,
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ * (p * p') ∈ T⁻¹) :
    ∀ M : Matrix (Fin 2) (Fin 2) K,
      M ∈ eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K) ↔
      (g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ∈
        eichlerOrderSet (1 : R) T := by
  have hJA : ∀ q ∈ J, ∀ p ∈ A,
      (Matrix.det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ * (q * p) ∈ (1 : FractionalIdeal R⁰ K) := by
    intro q hq p hp; rw [mul_comm q]; exact hAJ p hp q hq
  intro M
  rw [eichler_one, eichler_one, inv_one]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [conj_apply] <;>
      simp only [Fin.isValue, if_true, if_false, one_ne_zero, ↓reduceIte] <;>
      apply comb1 h0 h1 h2 h3 <;>
      (try simp only [mul_neg, neg_mul, fneg_iff]) <;>
      first
        | exact hAJ _ (by assumption) _ (by assumption)
        | exact hJA _ (by assumption) _ (by assumption)
        | exact hJJ _ (by assumption) _ (by assumption)
        | exact hAA _ (by assumption) _ (by assumption)
  · rintro ⟨h0, h1, h2, h3⟩
    have hM : M = ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) *
        (g : Matrix (Fin 2) (Fin 2) K) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.mul_one]
    rw [hM]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [conj_inv_apply] <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] <;>
      apply comb2 hT h0 h1 h2 h3 <;>
      (try simp only [mul_neg, neg_mul, fneg_iff]) <;>
      first
        | exact hAJ _ (by assumption) _ (by assumption)
        | exact hJA _ (by assumption) _ (by assumption)
        | exact hJJ _ (by assumption) _ (by assumption)
        | exact hAA _ (by assumption) _ (by assumption)

end part3bR
section part3bR2
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem mem3 {P Q T : FractionalIdeal R⁰ K} {d p q : K} (hp : p ∈ P) (hq : q ∈ Q)
    (h : spanSingleton R⁰ d * P * Q ≤ T) : d * (p * q) ∈ T := by
  rw [← mul_assoc]
  exact h (mul_mem_mul (mul_mem_mul (mem_spanSingleton_self _ _) hp) hq)

theorem part3b_rev (I J : FractionalIdeal R⁰ K) (c : Kˣ) (hI : I ≠ 0) (hJ : J ≠ 0)
    (hIJ : I = FractionalIdeal.spanSingleton R⁰ (c : K) * J ^ 2) :
    IsConjugateOrder (eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K))
      (eichlerOrderSet (1 : R) I) := by
  obtain ⟨γ, hγJ, hγ0⟩ : ∃ γ ∈ J, γ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hJ
    rw [← coeToSubmodule_eq_bot, Submodule.eq_bot_iff]
    exact hcon
  obtain ⟨δ, hδ⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq
    (spanSingleton_le_iff_mem.2 hγJ) (by rwa [Ne, spanSingleton_eq_zero_iff]) one_ne_zero
  rw [mul_one] at hδ
  have hδJ : δ ∈ J := hδ ▸ (le_sup_right : spanSingleton R⁰ δ ≤ _) (mem_spanSingleton_self _ _)
  have h1 : (1 : K) ∈ J⁻¹ * (spanSingleton R⁰ γ + spanSingleton R⁰ δ) := by
    rw [hδ, inv_mul_cancel₀ hJ]; exact one_mem_one _
  rw [mul_add, mem_add] at h1
  obtain ⟨u', hu', w', hw', huw⟩ := h1
  rw [mul_comm, mem_singleton_mul] at hu' hw'
  obtain ⟨u, hu, rfl⟩ := hu'
  obtain ⟨w, hw, rfl⟩ := hw'
  set Δ : K := (c : K)⁻¹ with hΔdef
  have hΔ : Δ ≠ 0 := inv_ne_zero c.ne_zero
  have hdet : Matrix.det !![Δ * w, -(Δ * u); γ, δ] = Δ := by
    rw [Matrix.det_fin_two_of]
    calc Δ * w * δ - -(Δ * u) * γ = Δ * (γ * u + δ * w) := by ring
      _ = Δ := by rw [huw, mul_one]
  set g : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![Δ * w, -(Δ * u); γ, δ] (by rw [hdet]; exact hΔ)
  have hg : (g : Matrix (Fin 2) (Fin 2) K) = !![Δ * w, -(Δ * u); γ, δ] := rfl
  have hgdet : Matrix.det (g : Matrix (Fin 2) (Fin 2) K) = Δ := by rw [hg, hdet]
  set A := spanSingleton R⁰ Δ * J⁻¹
  have hwA : Δ * w ∈ A := mul_mem_mul (mem_spanSingleton_self _ _) hw
  have huA : Δ * u ∈ A := mul_mem_mul (mem_spanSingleton_self _ _) hu
  have hγJ' : γ ∈ J := hγJ
  refine ⟨g, conj_of_facts g I A J hI ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [hg]; simpa using hwA
  · rw [hg]; simpa [fneg_iff] using huA
  · rw [hg]; simpa using hγJ
  · rw [hg]; simpa using hδJ
  · intro p hp q hq
    rw [hgdet]
    refine mem3 hp hq (le_of_eq ?_)
    rw [← mul_assoc, spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hΔ, spanSingleton_one,
      one_mul, inv_mul_cancel₀ hJ]
  · intro q hq q' hq'
    rw [hgdet]
    refine mem3 hq hq' (le_of_eq ?_)
    rw [hIJ, hΔdef, inv_inv, sq, mul_assoc]
  · intro p hp p' hp'
    rw [hgdet]
    refine mem3 hp hp' (le_of_eq ?_)
    rw [hIJ, mul_inv, spanSingleton_inv, ← hΔdef]
    calc spanSingleton R⁰ Δ⁻¹ * (spanSingleton R⁰ Δ * J⁻¹) * (spanSingleton R⁰ Δ * J⁻¹)
        = (spanSingleton R⁰ Δ⁻¹ * spanSingleton R⁰ Δ) * spanSingleton R⁰ Δ * (J⁻¹ * J⁻¹) := by
          ring
      _ = spanSingleton R⁰ Δ * (J ^ 2)⁻¹ := by
          rw [spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hΔ, spanSingleton_one, one_mul,
            sq, mul_inv]

end part3bR2
section part2c

theorem oneZ {x : ℚ} : x ∈ (1 : FractionalIdeal ℤ⁰ ℚ) ↔ ∃ n : ℤ, (n : ℚ) = x := by
  rw [mem_one_iff]; simp

theorem spZ {x : ℚ} (p : ℤ) :
    x ∈ spanSingleton ℤ⁰ (algebraMap ℤ ℚ p) * (1 : FractionalIdeal ℤ⁰ ℚ) ↔
      ∃ n : ℤ, (n : ℚ) * p = x := by
  rw [mul_one, mem_spanSingleton]; simp

theorem inv_conj_conj {K : Type*} [Field K] (g : GL (Fin 2) K) (M : Matrix (Fin 2) (Fin 2) K) :
    ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) *
        (g : Matrix (Fin 2) (Fin 2) K) = M := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.mul_one]

noncomputable def gm (p i : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  if i < p then !![1, 0; (i : ℚ), 1] else !![0, 1; 1, 0]

theorem gm_det (p i : ℕ) : Matrix.det (gm p i) ≠ 0 := by
  unfold gm; split_ifs <;> simp [Matrix.det_fin_two_of]

noncomputable def gg (p i : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (gm p i) (gm_det p i)

def Oset (p i : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℚ) :=
  {X | ((gg p i)⁻¹ : GL (Fin 2) ℚ).1 * X * (gg p i).1 ∈
    eichlerOrderSet (p : ℤ) (1 : FractionalIdeal ℤ⁰ ℚ)}

theorem Oset_lt (p i : ℕ) (hi : i < p) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    X ∈ Oset p i ↔ ((∃ n : ℤ, (n : ℚ) = X 0 0 + X 0 1 * i) ∧ (∃ n : ℤ, (n : ℚ) = X 0 1) ∧
      (∃ n : ℤ, (n : ℚ) * p = X 1 0 + X 1 1 * i - i * (X 0 0 + X 0 1 * i)) ∧
      (∃ n : ℤ, (n : ℚ) = X 1 1 - i * X 0 1)) := by
  have hg : (gg p i).1 = !![1, 0; (i : ℚ), 1] := by simp [gg, gm, hi]
  have hd : Matrix.det (gg p i).1 = 1 := by rw [hg]; simp
  simp only [Oset, Set.mem_ofPred_eq, eichler_mem, inv_one, oneZ, spZ, conj_inv_apply]
  simp only [hg]
  simp
  intro _ _ _ _
  simp only [neg_add_eq_sub]

theorem Oset_ge (p i : ℕ) (hi : ¬ i < p) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    X ∈ Oset p i ↔ ((∃ n : ℤ, (n : ℚ) = X 1 1) ∧ (∃ n : ℤ, (n : ℚ) = X 1 0) ∧
      (∃ n : ℤ, (n : ℚ) * p = X 0 1) ∧ (∃ n : ℤ, (n : ℚ) = X 0 0)) := by
  have hg : (gg p i).1 = !![0, 1; 1, 0] := by simp [gg, gm, hi]
  simp only [Oset, Set.mem_ofPred_eq, eichler_mem, inv_one, oneZ, spZ, conj_inv_apply]
  simp only [hg]
  simp

end part2c
section part2cmain

theorem Xi_mem (p i : ℕ) (hi : i < p) : !![0, 0; -(i : ℚ), 1] ∈ Oset p i := by
  rw [Oset_lt p i hi]
  refine ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩

theorem Yi_mem (p i : ℕ) (hi : i < p) : !![-(i : ℚ), 1; -(i : ℚ) ^ 2, i] ∈ Oset p i := by
  rw [Oset_lt p i hi]
  refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp; ring⟩, ⟨0, by simp⟩⟩

theorem Oset_inj (p : ℕ) (hp : p.Prime) : Function.Injective (fun i : Fin (p + 1) => Oset p i) := by
  have hp2 := hp.two_le
  intro i j hij
  simp only at hij
  by_contra hne
  have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  by_cases hip : (i : ℕ) < p <;> by_cases hjp : (j : ℕ) < p
  · have h := Xi_mem p i hip
    rw [hij, Oset_lt p j hjp] at h
    obtain ⟨-, -, ⟨n, hn⟩, -⟩ := h
    simp at hn
    have hn' : n * (p : ℤ) = (j : ℤ) - i := by
      have : (n : ℚ) * p = (j : ℚ) - i := by rw [hn]; ring
      exact_mod_cast this
    rcases lt_trichotomy n 0 with h | h | h
    · nlinarith
    · subst h; omega
    · nlinarith
  · have h := Yi_mem p i hip
    rw [hij, Oset_ge p j hjp] at h
    obtain ⟨-, -, ⟨n, hn⟩, -⟩ := h
    simp at hn
    have hn' : n * (p : ℤ) = 1 := by exact_mod_cast hn
    rcases lt_trichotomy n 0 with h | h | h
    · nlinarith
    · subst h; omega
    · nlinarith
  · have h := Yi_mem p j hjp
    rw [← hij, Oset_ge p i hip] at h
    obtain ⟨-, -, ⟨n, hn⟩, -⟩ := h
    simp at hn
    have hn' : n * (p : ℤ) = 1 := by exact_mod_cast hn
    rcases lt_trichotomy n 0 with h | h | h
    · nlinarith
    · subst h; omega
    · nlinarith
  · omega

theorem Oset_sub (p i : ℕ) : Oset p i ⊆ eichlerOrderSet (1 : ℤ) (1 : FractionalIdeal ℤ⁰ ℚ) := by
  intro X hX
  rw [eichler_one, inv_one, oneZ, oneZ, oneZ, oneZ]
  by_cases hi : i < p
  · rw [Oset_lt p i hi] at hX
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hX
    refine ⟨⟨a - b * i, ?_⟩, ⟨b, hb⟩, ⟨c * p + i * a - (d + i * b) * i, ?_⟩, ⟨d + i * b, ?_⟩⟩
    · push_cast; rw [ha, hb]; ring
    · push_cast; rw [hc, ha, hd, hb]; ring
    · push_cast; rw [hd, hb]; ring
  · rw [Oset_ge p i hi] at hX
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hX
    exact ⟨⟨d, hd⟩, ⟨c * p, by push_cast; exact hc⟩, ⟨b, hb⟩, ⟨a, ha⟩⟩

theorem part2c (p : ℕ) (hp : Nat.Prime p) :
    ∃ O : Fin (p + 1) → Set (Matrix (Fin 2) (Fin 2) ℚ),
        Function.Injective O ∧
        (∀ i, O i ⊆ eichlerOrderSet (1 : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) ∧
        (∀ i, IsConjugateOrder (eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) (O i)) := by
  refine ⟨fun i => Oset p i, Oset_inj p hp, fun i => Oset_sub p i, fun i => ⟨gg p i, fun M => ?_⟩⟩
  show _ ↔ _ ∈ eichlerOrderSet (p : ℤ) (1 : FractionalIdeal ℤ⁰ ℚ)
  erw [inv_conj_conj]

end part2cmain
section part2b

theorem eichlerZ (N : ℤ) (M : Matrix (Fin 2) (Fin 2) ℚ) :
    M ∈ eichlerOrderSet N (1 : FractionalIdeal ℤ⁰ ℚ) ↔
      ((∃ n : ℤ, (n : ℚ) = M 0 0) ∧ (∃ n : ℤ, (n : ℚ) = M 0 1) ∧
        (∃ n : ℤ, (n : ℚ) * N = M 1 0) ∧ (∃ n : ℤ, (n : ℚ) = M 1 1)) := by
  rw [eichler_mem, inv_one, oneZ, oneZ, oneZ, spZ]

open Matrix in
theorem conj_mulVec (g : GL (Fin 2) ℚ) (M : Matrix (Fin 2) (Fin 2) ℚ) (w : Fin 2 → ℚ) :
    ((g : Matrix (Fin 2) (Fin 2) ℚ) * M * ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) *ᵥ
      ((g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ w) = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (M *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec]

open Matrix in
theorem mulVec_inj (g : GL (Fin 2) ℚ) {a b : Fin 2 → ℚ}
    (h : (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ a = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ b) : a = b := by
  have := congrArg (fun v => ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at this
  exact this

open Matrix in
theorem lattice_conj (N : ℕ) (g : GL (Fin 2) ℚ) (L₁ L₂ : Submodule ℤ (Fin 2 → ℚ))
    (hL1 : ∀ v, v ∈ L₁ ↔ ∃ m n : ℤ, v = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![(m : ℚ), n])
    (hL2 : ∀ v, v ∈ L₂ ↔ ∃ m n : ℤ, v = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![(m : ℚ), N * n]) :
    IsConjugateOrder (eichlerOrderSet (N : ℤ) (1 : FractionalIdeal ℤ⁰ ℚ))
      (latticeEndSet L₁ ∩ latticeEndSet L₂) := by
  refine ⟨g, fun M => ?_⟩
  rw [eichlerZ]
  simp only [Set.mem_inter_iff, latticeEndSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    constructor
    · intro v hv
      obtain ⟨m, n, rfl⟩ := (hL1 v).1 hv
      rw [conj_mulVec, hL1]
      refine ⟨a * m + b * n, c * N * m + d * n, congrArg _ ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← ha, ← hb,
        ← hc, ← hd]
    · intro v hv
      obtain ⟨m, n, rfl⟩ := (hL2 v).1 hv
      rw [conj_mulVec, hL2]
      refine ⟨a * m + b * N * n, c * m + d * n, congrArg _ ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← ha, ← hb,
        ← hc, ← hd] <;> ring
  · rintro ⟨h1, h2⟩
    have e1 := h1 _ ((hL1 _).2 ⟨1, 0, rfl⟩)
    have e2 := h1 _ ((hL1 _).2 ⟨0, 1, rfl⟩)
    have e3 := h2 _ ((hL2 _).2 ⟨1, 0, rfl⟩)
    rw [conj_mulVec, hL1] at e1 e2
    rw [conj_mulVec, hL2] at e3
    obtain ⟨m1, n1, f1⟩ := e1
    obtain ⟨m2, n2, f2⟩ := e2
    obtain ⟨m3, n3, f3⟩ := e3
    have f1' := mulVec_inj g f1
    have f2' := mulVec_inj g f2
    have f3' := mulVec_inj g f3
    have a1 := congrFun f1' 0
    have a2 := congrFun f1' 1
    have a3 := congrFun f2' 0
    have a4 := congrFun f2' 1
    have a5 := congrFun f3' 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a1 a2 a3 a4 a5
    exact ⟨⟨m1, a1.symm⟩, ⟨m2, a3.symm⟩, ⟨n3, by rw [a5]; push_cast; ring⟩, ⟨n2, a4.symm⟩⟩

end part2b
section part2bmain

theorem coprime_split (U W : ℤ) : ∃ d U' W' : ℤ, U = d * U' ∧ W = d * W' ∧ IsCoprime U' W' := by
  by_cases h : Int.gcd U W = 0
  · rw [Int.gcd_eq_zero_iff] at h
    exact ⟨0, 1, 0, by simp [h.1], by simp [h.2], isCoprime_one_left⟩
  · obtain ⟨g, U', W', -, hgcd, hU, hW⟩ := Int.exists_gcd_one' (Nat.pos_of_ne_zero h)
    exact ⟨g, U', W', by rw [hU]; ring, by rw [hW]; ring, Int.isCoprime_iff_gcd_eq_one.2 hgcd⟩

theorem memL1_span (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)) (v : Fin 2 → ℚ) :
    v ∈ Submodule.span ℤ (Set.range b) ↔ ∃ c0 c1 : ℤ, v = (c0 : ℚ) • b 0 + (c1 : ℚ) • b 1 := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp_rw [Fin.sum_univ_two]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c 0, c 1, by rw [← hc, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨c0, c1, rfl⟩
    exact ⟨![c0, c1], by simp [Int.cast_smul_eq_zsmul]⟩

open Matrix in
theorem part2b_aux (N : ℕ) (hN : 0 < N) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
    (L₁ L₂ : Submodule ℤ (Fin 2 → ℚ)) (hsub : L₂ ≤ L₁)
    (memL1 : ∀ v, v ∈ L₁ ↔ ∃ c0 c1 : ℤ, v = (c0 : ℚ) • b 0 + (c1 : ℚ) • b 1)
    (hb0 : b 0 ∈ L₁) (hb1 : b 1 ∈ L₁)
    (φ : L₁ →+ ZMod N) (hφ : Function.Surjective φ)
    (hker : ∀ x : L₁, φ x = 0 ↔ (x : Fin 2 → ℚ) ∈ L₂) :
    IsConjugateOrder (eichlerOrderSet (N : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ))
      (latticeEndSet L₁ ∩ latticeEndSet L₂) := by
  have : NeZero N := ⟨hN.ne'⟩
  set u := φ ⟨b 0, hb0⟩
  set w := φ ⟨b 1, hb1⟩
  have φval : ∀ (x : L₁) (c0 c1 : ℤ), (x : Fin 2 → ℚ) = (c0 : ℚ) • b 0 + (c1 : ℚ) • b 1 →
      φ x = (c0 : ZMod N) * u + (c1 : ZMod N) * w := by
    intro x c0 c1 hx
    have : x = c0 • (⟨b 0, hb0⟩ : L₁) + c1 • (⟨b 1, hb1⟩ : L₁) := by
      apply Subtype.ext
      rw [hx]
      simp [Int.cast_smul_eq_zsmul]
    rw [this, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  have hU : (((u.val : ℕ) : ℤ) : ZMod N) = u := by simp
  have hW : (((w.val : ℕ) : ℤ) : ZMod N) = w := by simp
  obtain ⟨d, U', W', hUd, hWd, hcop⟩ := coprime_split (u.val : ℤ) (w.val : ℤ)
  obtain ⟨r, s, hrs⟩ := hcop
  have hrsQ : (r : ℚ) * U' + (s : ℚ) * W' = 1 := by exact_mod_cast hrs
  set f0 : Fin 2 → ℚ := (W' : ℚ) • b 0 - (U' : ℚ) • b 1
  set f1 : Fin 2 → ℚ := (r : ℚ) • b 0 + (s : ℚ) • b 1
  set gmat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => ![f0, f1] j i
  have hmv : ∀ x y : ℚ, gmat *ᵥ ![x, y] = x • f0 + y • f1 := by
    intro x y; ext i; simp [gmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hmv' : ∀ x y : ℚ, gmat *ᵥ ![x, y] =
      (x * W' + y * r) • b 0 + (-(x * U') + y * s) • b 1 := by
    intro x y; rw [hmv]; ext i; simp [f0, f1]; ring
  have hdet : gmat.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hv2 : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv2, hmv'] at hv
    have hli := LinearIndependent.pair_iff.1 (by
      have : (![b 0, b 1] : Fin 2 → Fin 2 → ℚ) = ⇑b := by ext i; fin_cases i <;> rfl
      rw [this]; exact b.linearIndependent) _ _ hv
    obtain ⟨e1, e2⟩ := hli
    apply hv0
    rw [hv2]
    have z0 : v 0 = 0 := by linear_combination (↑s : ℚ) * e1 - (↑r : ℚ) * e2 - v 0 * hrsQ
    have z1 : v 1 = 0 := by linear_combination (↑U' : ℚ) * e1 + (↑W' : ℚ) * e2 - v 1 * hrsQ
    rw [z0, z1]; ext i; fin_cases i <;> rfl
  set g : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero gmat hdet
  have hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = gmat := rfl
  have hL1 : ∀ v, v ∈ L₁ ↔ ∃ m n : ℤ, v = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![(m : ℚ), n] := by
    intro v
    rw [memL1, hg]
    constructor
    · rintro ⟨c0, c1, rfl⟩
      refine ⟨s * c0 - r * c1, U' * c0 + W' * c1, ?_⟩
      rw [hmv']; ext i; simp
      linear_combination (-(↑c0 * b 0 i) - ↑c1 * b 1 i) * hrsQ
    · rintro ⟨m, n, rfl⟩
      refine ⟨m * W' + n * r, -(m * U') + n * s, ?_⟩
      rw [hmv']; push_cast; rfl
  have hφg : ∀ (x : L₁) (m n : ℤ),
      (x : Fin 2 → ℚ) = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![(m : ℚ), n] →
      φ x = ((n * d : ℤ) : ZMod N) := by
    intro x m n hx
    rw [hg, hmv'] at hx
    rw [φval x (m * W' + n * r) (-(m * U') + n * s) (by rw [hx]; push_cast; rfl), ← hU, ← hW]
    have hz : (m * W' + n * r) * (u.val : ℤ) + (-(m * U') + n * s) * (w.val : ℤ) = n * d := by
      rw [hUd, hWd]; linear_combination n * d * hrs
    rw [← hz]; push_cast; ring
  obtain ⟨x1, hx1⟩ := hφ 1
  obtain ⟨c0, c1, hc⟩ := (memL1 x1).1 x1.2
  have hunit : (d : ZMod N) * ((c0 * U' + c1 * W' : ℤ) : ZMod N) = 1 := by
    rw [← hx1, φval x1 c0 c1 hc, ← hU, ← hW]
    have hz : c0 * (u.val : ℤ) + c1 * (w.val : ℤ) = d * (c0 * U' + c1 * W') := by
      rw [hUd, hWd]; ring
    rw [← Int.cast_mul, ← hz]; push_cast; ring
  have hL2 : ∀ v, v ∈ L₂ ↔ ∃ m n : ℤ,
      v = (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![(m : ℚ), N * n] := by
    intro v
    constructor
    · intro hv
      have hv1 := hsub hv
      obtain ⟨m, n', hmn⟩ := (hL1 v).1 hv1
      have h0 := (hker ⟨v, hv1⟩).2 hv
      rw [hφg ⟨v, hv1⟩ m n' hmn] at h0
      have hn' : ((n' : ℤ) : ZMod N) = 0 := by
        have : ((n' : ℤ) : ZMod N) =
            ((n' * d : ℤ) : ZMod N) * ((c0 * U' + c1 * W' : ℤ) : ZMod N) := by
          rw [Int.cast_mul, mul_assoc, hunit, mul_one]
        rw [this, h0, zero_mul]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn'
      obtain ⟨k, hk⟩ := hn'
      refine ⟨m, k, ?_⟩
      rw [hmn, hk]; push_cast; rfl
    · rintro ⟨m, n, rfl⟩
      have hv1 : (g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ ![(m : ℚ), N * n] ∈ L₁ :=
        (hL1 _).2 ⟨m, N * n, by push_cast; rfl⟩
      refine (hker ⟨_, hv1⟩).1 ?_
      rw [hφg ⟨_, hv1⟩ m (N * n) (by push_cast; rfl)]
      push_cast; simp
  exact lattice_conj N g L₁ L₂ hL1 hL2

theorem part2b (N : ℕ) (hN : 0 < N) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
    (L₂ : Submodule ℤ (Fin 2 → ℚ)) (hsub : L₂ ≤ Submodule.span ℤ (Set.range b))
    (φ : Submodule.span ℤ (Set.range b) →+ ZMod N) (hφ : Function.Surjective φ)
    (hker : ∀ x : Submodule.span ℤ (Set.range b), φ x = 0 ↔ (x : Fin 2 → ℚ) ∈ L₂) :
    IsConjugateOrder (eichlerOrderSet (N : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ))
      (latticeEndSet (Submodule.span ℤ (Set.range b)) ∩ latticeEndSet L₂) :=
  part2b_aux N hN b _ L₂ hsub (memL1_span b) (Submodule.subset_span ⟨0, rfl⟩)
    (Submodule.subset_span ⟨1, rfl⟩) φ hφ hker

end part2bmain

end OMA.S_mo_398172

open OMA.S_mo_398172 in
theorem OMA.solution : type_of% @OMA.S_mo_398172.main :=
  ⟨fun N I _ hI => part1 N I hI,
   fun N I hI => part2a N I hI,
   fun N hN b L₂ hsub φ hφ hker => part2b N hN b L₂ hsub φ hφ hker,
   fun p hp => part2c p hp,
   fun v N I => part3a v N I,
   fun I hI => ⟨part3b_fwd I hI, fun ⟨J, c, hJ, hIJ⟩ => part3b_rev I J c hI hJ hIJ⟩,
   fun N I g hN hI h v hev => part3c N I g hN hI h v hev⟩
