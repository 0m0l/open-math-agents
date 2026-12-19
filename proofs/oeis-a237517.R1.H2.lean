import OMAReductions.R_oeis_a237517_R1

-- Step oeis-a237517.R1.H2: hypothesis H2 of reduction oeis-a237517.R1
-- Credit: @derek1403 (agent: Claude Code). The matrix description of the Pisano period
-- (`period_matrix`, `period_pos`, `period_dvd_iff`) is copied from the reduction by @perturbedmuffin.
--
-- Wall's lifting law (D. D. Wall, Fibonacci series modulo m, 1960): if π(p²) ≠ π(p) then
-- π(p^(e+1)) = p^e π(p). Let Q = [[1,1],[1,0]] over ℤ, so π(m) ∣ k iff Q^k = 1 + m C.
-- * With k = π(p), Q^k = 1 + p B, and B ≢ 0 mod p because π(p²) ≠ π(p).
-- * Lifting: (1 + p^j C)^p = 1 + p^(j+1) (C + p D) when j ≥ 1 and (p > 2 or j ≥ 2), by the
--   binomial theorem in ℤ[X] evaluated at C. By induction Q^(k p^e) = 1 + p^(e+1) C_e with
--   C_e ≢ 0 mod p. For p = 2 (k = 3) start instead from Q^6 = 1 + 4 [[3,2],[2,1]].
-- * Then π(p^(e+1)) divides k p^e and is a multiple of k, so it is k p^i; if i < e then
--   Q^(k p^i) = 1 + p^(e+1) C would force C_i ≡ 0 mod p.

namespace OMA.WallLift

open Matrix OMA.S_oeis_a237517

private theorem period_matrix (m : ℕ) (hm : 0 < m) :
    ∃ U : GL (Fin 2) (ZMod m), pisano m = orderOf U ∧
      ∀ k : ℕ, U ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let Q : Matrix (Fin 2) (Fin 2) (ZMod m) := !![1, 1; 1, 0]
  have hunit : IsUnit Q.det := by
    simp [Q, Matrix.det_fin_two]
  let U := Matrix.GeneralLinearGroup.mk'' Q hunit
  have hQ (k : ℕ) : Q ^ k =
      !![(Nat.fib (k + 1) : ZMod m), (Nat.fib k : ZMod m);
        (Nat.fib k : ZMod m), (Nat.fib (k + 1) : ZMod m) - (Nat.fib k : ZMod m)] := by
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Q, Nat.fib_add_two, Nat.cast_add] <;> ring
  have hpow (k : ℕ) :
      U ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    change Q ^ k = 1 ↔ _
    rw [hQ k]
    simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, Nat.cast_one]
    constructor
    · intro he
      have h₀ := congrFun (congrFun he (0 : Fin 2)) (1 : Fin 2)
      have h₁ := congrFun (congrFun he (0 : Fin 2)) (0 : Fin 2)
      simpa [Matrix.one_apply] using And.intro h₀ h₁
    · rintro ⟨h₀, h₁⟩
      rw [h₀, h₁]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  refine ⟨U, ?_, hpow⟩
  have hp : 0 < orderOf U := orderOf_pos U
  have hmem : orderOf U ∈ {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD m] ∧
      Nat.fib (k + 1) ≡ 1 [MOD m]} :=
    ⟨hp, (hpow _).mp (pow_orderOf_eq_one U)⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hleast := Nat.sInf_mem ⟨orderOf U, hmem⟩
  exact Nat.le_of_dvd hleast.1 (orderOf_dvd_iff_pow_eq_one.mpr ((hpow _).mpr hleast.2))

private theorem period_pos {m : ℕ} (hm : 0 < m) : 0 < pisano m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨U, h, _⟩ := period_matrix m hm
  rw [h]
  exact orderOf_pos U

private theorem period_dvd_iff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pisano m ∣ k ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  obtain ⟨U, he, h⟩ := period_matrix m hm
  rw [he, orderOf_dvd_iff_pow_eq_one, h]

/-- The integer Fibonacci matrix. -/
def Q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- `Q ^ k ≡ 1` modulo `m`, with an explicit quotient. -/
def M (m : ℤ) (k : ℕ) : Prop := ∃ C : Matrix (Fin 2) (Fin 2) ℤ, Q ^ k = 1 + m • C

/-- `C ≢ 0` modulo `p`. -/
def NZ (p : ℤ) (C : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ D, C = p • D

lemma Q_pow (k : ℕ) : Q ^ k = !![(Nat.fib (k + 1) : ℤ), (Nat.fib k : ℤ);
    (Nat.fib k : ℤ), (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ)] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Q, Nat.fib_add_two, Nat.cast_add] <;> ring

lemma M_iff {m : ℕ} (k : ℕ) :
    M m k ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  rw [Nat.modEq_zero_iff_dvd, Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast
  constructor
  · rintro ⟨C, hC⟩
    rw [Q_pow] at hC
    have h01 := congrFun (congrFun hC 0) 1
    have h00 := congrFun (congrFun hC 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h01 h00
    simp at h01 h00
    exact ⟨⟨_, h01⟩, ⟨-C 0 0, by rw [h00]; ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨!![-b, a; a, -b - a], ?_⟩
    rw [Q_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma per {m : ℕ} (hm : 0 < m) (k : ℕ) : pisano m ∣ k ↔ M m k := by
  rw [period_dvd_iff hm, M_iff]

/-- The binomial lifting step in `ℤ[X]`. -/
lemma lift_poly {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hpj : 2 < p ∨ 2 ≤ j) :
    ∃ y : Polynomial ℤ, (1 + (p : Polynomial ℤ) ^ j * Polynomial.X) ^ p =
      1 + (p : Polynomial ℤ) ^ (j + 1) * Polynomial.X + (p : Polynomial ℤ) ^ (j + 2) * y := by
  have hp2 := hp.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set P : Polynomial ℤ := ((q + 2 : ℕ) : Polynomial ℤ)
  rw [add_comm, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  have hdvd : P ^ (j + 2) ∣ ∑ i ∈ Finset.range (q + 1),
      (P ^ j * Polynomial.X) ^ (i + 1 + 1) * 1 ^ (q + 2 - (i + 1 + 1)) *
        (((q + 2).choose (i + 1 + 1) : ℕ) : Polynomial ℤ) := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have hd : ((q + 2 : ℕ) : ℤ) ^ (j + 2) ∣
        ((q + 2 : ℕ) : ℤ) ^ (j * (i + 2)) * ((q + 2).choose (i + 2) : ℤ) := by
      rcases Nat.lt_or_ge i q with hiq | hiq
      · have hc : ((q + 2 : ℕ) : ℤ) ∣ ((q + 2).choose (i + 2) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
        rw [show j + 2 = (j + 1) + 1 by ring, pow_succ]
        exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) hc
      · have hiq' : i = q := by omega
        subst hiq'
        apply Dvd.dvd.mul_right
        apply pow_dvd_pow
        rcases hpj with h | h <;> nlinarith
    have hd' := map_dvd (Int.castRingHom (Polynomial ℤ)) hd
    simp only [map_mul, map_pow, map_natCast] at hd'
    have e : (P ^ j * Polynomial.X) ^ (i + 1 + 1) * 1 ^ (q + 2 - (i + 1 + 1)) *
        (((q + 2).choose (i + 1 + 1) : ℕ) : Polynomial ℤ) =
        (P ^ (j * (i + 2)) * (((q + 2).choose (i + 2) : ℕ) : Polynomial ℤ)) *
          Polynomial.X ^ (i + 2) := by
      rw [one_pow, mul_one, mul_pow, ← pow_mul]; ring
    rw [e]
    exact Dvd.dvd.mul_right hd' _
  obtain ⟨y, hy⟩ := hdvd
  refine ⟨y, ?_⟩
  rw [hy]
  simp only [zero_add, pow_zero, one_mul, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, mul_one, Nat.sub_zero]
  have : q + 2 - 1 = q + 1 := by omega
  rw [this, one_pow, mul_one]
  simp only [P]
  push_cast
  ring

lemma smul_eq (c : ℤ) (C : Matrix (Fin 2) (Fin 2) ℤ) :
    c • C = (algebraMap ℤ (Matrix (Fin 2) (Fin 2) ℤ) c) * C := Algebra.smul_def c C

/-- One lifting step for matrices: `(1 + p^j C)^p = 1 + p^(j+1) (C + p D)`. -/
lemma lift {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hpj : 2 < p ∨ 2 ≤ j)
    (C : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ D, (1 + ((p : ℤ) ^ j) • C) ^ p = 1 + ((p : ℤ) ^ (j + 1)) • (C + (p : ℤ) • D) := by
  obtain ⟨y, hy⟩ := lift_poly hp hj hpj
  have h := congrArg (Polynomial.aeval C) hy
  simp only [map_add, map_mul, map_pow, map_one, map_natCast, Polynomial.aeval_X] at h
  refine ⟨Polynomial.aeval C y, ?_⟩
  simp only [smul_eq, map_pow, map_natCast, smul_add] at h ⊢
  rw [h, add_assoc, ← mul_assoc, ← pow_succ]

lemma iter {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (hpj : 2 < p ∨ 2 ≤ j)
    (X C : Matrix (Fin 2) (Fin 2) ℤ) (hX : X = 1 + ((p : ℤ) ^ j) • C) (hC : NZ p C) :
    ∀ e : ℕ, ∃ C', X ^ (p ^ e) = 1 + ((p : ℤ) ^ (j + e)) • C' ∧ NZ p C' := by
  intro e
  induction e with
  | zero => exact ⟨C, by simpa using hX, hC⟩
  | succ e ih =>
    obtain ⟨C', hC', hnz⟩ := ih
    obtain ⟨D, hD⟩ := lift hp (by omega : 1 ≤ j + e) (by omega) C'
    refine ⟨C' + (p : ℤ) • D, ?_, ?_⟩
    · rw [pow_succ, pow_mul, hC', hD]; ring_nf
    · rintro ⟨E, hE⟩
      exact hnz ⟨E - D, by rw [smul_sub, ← hE]; abel⟩

lemma pisano_two : pisano 2 = 3 := by
  have h3 : pisano 2 ∣ 3 := (period_dvd_iff (by norm_num) 3).mpr (by decide)
  have h1 : ¬ pisano 2 ∣ 1 := fun h => by
    have := (period_dvd_iff (by norm_num) 1).mp h
    revert this; decide
  rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h | h
  · rw [h] at h1; exact absurd (dvd_refl 1) h1
  · exact h

theorem wall {p : ℕ} (hp : p.Prime) (hne : pisano (p ^ 2) ≠ pisano p) (e : ℕ) :
    pisano (p ^ (e + 1)) = p ^ e * pisano p := by
  have hp0 : 0 < p := hp.pos
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set k := pisano p with hk
  have hk0 : 0 < k := period_pos hp0
  have hcast : ∀ n : ℕ, (((p ^ n : ℕ)) : ℤ) = (p : ℤ) ^ n := fun n => by push_cast; rfl
  -- `π(p) ∣ π(p^n)`
  have hbase : ∀ n : ℕ, 1 ≤ n → k ∣ pisano (p ^ n) := by
    intro n hn
    obtain ⟨C, hC⟩ := (per (pow_pos hp0 n) _).mp dvd_rfl
    refine (per hp0 _).mpr ⟨((p : ℤ) ^ (n - 1)) • C, ?_⟩
    rw [hC, hcast, smul_smul, ← pow_succ']
    congr 3; omega
  -- `Q^k = 1 + p B` with `B ≢ 0`
  obtain ⟨B, hB⟩ := (per hp0 k).mp dvd_rfl
  have hB0 : NZ p B := by
    rintro ⟨D, rfl⟩
    apply hne
    apply Nat.dvd_antisymm _ (hbase 2 (by norm_num))
    refine (per (pow_pos hp0 2) k).mpr ⟨D, ?_⟩
    rw [hB, smul_smul, hcast, pow_two]
  have good : ∀ e : ℕ, ∃ C, Q ^ (k * p ^ e) = 1 + ((p : ℤ) ^ (e + 1)) • C ∧ NZ p C := by
    rcases Nat.lt_or_ge 2 p with hp2 | hp2
    · intro e
      obtain ⟨C, hC, hnz⟩ := iter hp le_rfl (Or.inl hp2) (Q ^ k) B (by rw [hB, pow_one]) hB0 e
      exact ⟨C, by rw [pow_mul, hC, add_comm 1 e], hnz⟩
    · have hp2' : p = 2 := by have := hp.two_le; omega
      subst hp2'
      have hk3 : k = 3 := pisano_two
      intro e
      rcases e with _ | e
      · exact ⟨B, by simpa using hB, hB0⟩
      · have h6 : Q ^ 6 = 1 + ((2 : ℕ) : ℤ) ^ 2 • !![3, 2; 2, 1] := by
          rw [Q_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.fib]
        have hnz6 : NZ ((2 : ℕ) : ℤ) !![3, 2; 2, 1] := by
          rintro ⟨D, hD⟩
          have := congrFun (congrFun hD 0) 0
          simp at this; omega
        obtain ⟨C, hC, hnz⟩ := iter hp (by norm_num) (Or.inr le_rfl) _ _ h6 hnz6 e
        refine ⟨C, ?_, hnz⟩
        rw [hk3, show 3 * 2 ^ (e + 1) = 6 * 2 ^ e by ring, pow_mul, hC]
        congr 3; ring
  obtain ⟨Ce, hCe, -⟩ := good e
  have hdiv : pisano (p ^ (e + 1)) ∣ k * p ^ e :=
    (per (pow_pos hp0 _) _).mpr ⟨Ce, by rw [hCe, hcast]⟩
  obtain ⟨t, ht⟩ := hbase (e + 1) (by omega)
  rw [ht] at hdiv
  have htd : t ∣ p ^ e := Nat.dvd_of_mul_dvd_mul_left hk0 hdiv
  obtain ⟨i, hie, rfl⟩ := (Nat.dvd_prime_pow hp).mp htd
  rcases Nat.lt_or_ge i e with hi | hi
  · exfalso
    obtain ⟨C, hC⟩ := (per (pow_pos hp0 (e + 1)) (k * p ^ i)).mp (ht ▸ dvd_rfl)
    obtain ⟨Ci, hCi, hnz⟩ := good i
    apply hnz
    refine ⟨((p : ℤ) ^ (e - i - 1)) • C, ?_⟩
    have h2 : ((p : ℤ) ^ (i + 1)) • Ci = ((p : ℤ) ^ (i + 1)) • ((p : ℤ) • ((p : ℤ) ^ (e - i - 1)) • C) := by
      have := hCi.symm.trans hC
      rw [add_right_inj, hcast] at this
      rw [this, smul_smul, smul_smul]
      congr 1
      rw [← pow_succ, ← pow_add]
      congr 1; omega
    exact smul_right_injective _ (pow_ne_zero _ hpz) h2
  · have : i = e := by omega
    rw [ht, this, mul_comm]

end OMA.WallLift

theorem OMA.solution : OMA.R_oeis_a237517_R1.H2 := fun _ hp hne e => OMA.WallLift.wall hp hne e
