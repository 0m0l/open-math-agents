import OMAStatements.S_mo_301487
import Mathlib

/-! Take a relation `Q(F) = 0` of least degree, so `Q'(F) ≠ 0`. Past a truncation of `F` the tail
solves `H = a - X Φ(H)` with data of geometric growth, and the ultrametric inequality propagates
a geometric bound along this recursion. -/

open PowerSeries Finset

namespace Mo301487

variable {p : ℕ} [Fact p.Prime]

/-- The coefficients up to index `n` are bounded by `B * C ^ j`. -/
def Bd (B C : ℝ) (n : ℕ) (S : PowerSeries ℚ_[p]) : Prop := ∀ j ≤ n, ‖coeff j S‖ ≤ B * C ^ j

lemma mul {B B' C : ℝ} {n : ℕ} {S T : PowerSeries ℚ_[p]} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hC : 0 ≤ C)
    (hS : Bd B C n S) (hT : Bd B' C n T) : Bd (B * B') C n (S * T) := by
  intro j hj
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
  have h := mem_antidiagonal.1 hx
  calc ‖coeff x.1 S * coeff x.2 T‖ = ‖coeff x.1 S‖ * ‖coeff x.2 T‖ := norm_mul _ _
    _ ≤ (B * C ^ x.1) * (B' * C ^ x.2) :=
        mul_le_mul (hS _ (by omega)) (hT _ (by omega)) (norm_nonneg _) (by positivity)
    _ = B * B' * C ^ j := by rw [← h, pow_add]; ring

lemma one (C : ℝ) (hC : 0 ≤ C) (n : ℕ) : Bd 1 C n (1 : PowerSeries ℚ_[p]) := by
  intro j _
  rw [coeff_one]
  split_ifs with h
  · simp [h]
  · simp [pow_nonneg hC]

lemma pow {B C : ℝ} {n : ℕ} {S : PowerSeries ℚ_[p]} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hS : Bd B C n S) (k : ℕ) : Bd (B ^ k) C n (S ^ k) := by
  induction k with
  | zero => simpa using one C hC n
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact mul (pow_nonneg hB k) hB hC ih hS

/-- Uniformly bounded coefficients. -/
def Bounded (S : PowerSeries ℚ_[p]) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ j, ‖coeff j S‖ ≤ M

def boundedRing : Subring (PowerSeries ℚ_[p]) where
  carrier := {S | Bounded S}
  one_mem' := ⟨1, zero_le_one, fun j => by simpa using one 1 zero_le_one j j le_rfl⟩
  zero_mem' := ⟨0, le_rfl, fun j => by simp⟩
  add_mem' := by
    rintro S T ⟨M, hM, hS⟩ ⟨N, hN, hT⟩
    refine ⟨M + N, add_nonneg hM hN, fun j => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hS j) (hT j))
  neg_mem' := by
    rintro S ⟨M, hM, hS⟩
    exact ⟨M, hM, fun j => by simpa using hS j⟩
  mul_mem' := by
    rintro S T ⟨M, hM, hS⟩ ⟨N, hN, hT⟩
    refine ⟨M * N, mul_nonneg hM hN, fun j => ?_⟩
    have := mul (n := j) (C := 1) hM hN zero_le_one (S := S) (T := T)
      (fun i _ => by simpa using hS i) (fun i _ => by simpa using hT i) j le_rfl
    simpa using this

lemma inverse (U : PowerSeries ℚ_[p]) (hU : Bounded U) (h0 : constantCoeff U ≠ 0) :
    ∃ V : PowerSeries ℚ_[p], V * U = 1 ∧ ∃ B C : ℝ, 0 ≤ B ∧ 1 ≤ C ∧ ∀ n, Bd B C n V := by
  obtain ⟨M, hM, hU⟩ := hU
  refine ⟨U⁻¹, PowerSeries.inv_mul_cancel U h0, ?_⟩
  set B := ‖(constantCoeff U)⁻¹‖ with hB
  set C := max 1 (B * M) with hC
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have key : ∀ n, ‖coeff n U⁻¹‖ ≤ B * C ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [PowerSeries.coeff_inv]
      split_ifs with hn
      · subst hn; simp [hB]
      · rw [norm_mul, norm_neg, ← hB]
        refine mul_le_mul_of_nonneg_left ?_ hB0
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hC0 n)
          fun x hx => ?_
        have h := mem_antidiagonal.1 hx
        split_ifs with hlt
        · rw [norm_mul]
          have e : x.2 + 1 ≤ n := by omega
          calc ‖coeff x.1 U‖ * ‖coeff x.2 U⁻¹‖ ≤ M * (B * C ^ x.2) :=
                mul_le_mul (hU _) (ih _ hlt) (norm_nonneg _) hM
            _ = (B * M) * C ^ x.2 := by ring
            _ ≤ C * C ^ x.2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hC0 _)
            _ = C ^ (x.2 + 1) := by rw [pow_succ]; ring
            _ ≤ C ^ n := pow_le_pow_right₀ hC1 e
        · simp [pow_nonneg hC0]
  exact ⟨B, C, hB0, hC1, fun n j _ => key j⟩

lemma growth (F : PowerSeries ℚ_[p]) (Q : Polynomial (PowerSeries ℚ_[p]))
    (hQ : ∀ i, Bounded (Q.coeff i)) (h0 : Q.eval F = 0) (h1 : Q.derivative.eval F ≠ 0) :
    ∃ B C : ℝ, 0 ≤ B ∧ 1 ≤ C ∧ ∀ n, ‖coeff n F‖ ≤ B * C ^ n := by
  set G := Q.derivative.eval F with hG
  obtain ⟨m, hm, hlow⟩ : ∃ m, coeff m G ≠ 0 ∧ ∀ i < m, coeff i G = 0 := by
    classical
    have : ∃ i, coeff i G ≠ 0 := by
      by_contra h
      push Not at h
      exact h1 (PowerSeries.ext fun i => by simpa using h i)
    exact ⟨Nat.find this, Nat.find_spec this, fun i hi => not_not.1 (Nat.find_min this hi)⟩
  set N := m + 1 with hN
  set FN : PowerSeries ℚ_[p] := ∑ i ∈ range N, monomial i (coeff i F) with hFN
  set H : PowerSeries ℚ_[p] := PowerSeries.mk fun i => coeff (i + N) F with hH
  have split : F = FN + X ^ N * H := by
    ext n
    rw [map_add, hFN, map_sum, coeff_X_pow_mul']
    simp only [coeff_monomial, sum_ite_eq, mem_range, hH, coeff_mk]
    by_cases h : n < N
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]
  -- the Taylor coefficients at the truncation are bounded
  have FNb : FN ∈ boundedRing (p := p) := by
    refine sum_mem fun i _ => ⟨‖coeff i F‖, norm_nonneg _, fun j => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · exact le_rfl
    · simp
  set T := Polynomial.taylor FN Q with hT
  have Tb : ∀ k, Bounded (T.coeff k) := by
    intro k
    change T.coeff k ∈ boundedRing (p := p)
    rw [hT, Polynomial.taylor_coeff, Polynomial.eval_eq_sum]
    refine sum_mem fun i _ => mul_mem ?_ (pow_mem FNb i)
    rw [Polynomial.hasseDeriv_coeff]
    exact mul_mem (natCast_mem _ _) (hQ _)
  set d := T.natDegree + 2 with hd
  obtain ⟨Mt, hMt, hTM⟩ : ∃ Mt : ℝ, 0 ≤ Mt ∧ ∀ k < d, ∀ j, ‖coeff j (T.coeff k)‖ ≤ Mt := by
    choose f hf0 hf using Tb
    refine ⟨∑ k ∈ range d, f k, sum_nonneg fun k _ => hf0 k, fun k hk j => (hf k j).trans ?_⟩
    exact single_le_sum (fun i _ => hf0 i) (mem_range.2 hk)
  -- the expanded relation
  have rel : ∑ k ∈ range d, T.coeff k * (X ^ N * H) ^ k = 0 := by
    rw [← Polynomial.eval_eq_sum_range' (by omega : T.natDegree < d), hT, Polynomial.taylor_eval,
      add_comm, ← split, h0]
  set R : PowerSeries ℚ_[p] :=
    ∑ k ∈ range T.natDegree.succ, T.coeff (k + 2) * X ^ (N * k) * H ^ (k + 2) with hR
  have rel' : T.coeff 0 + T.coeff 1 * (X ^ N * H) + X ^ (N + m) * (X * R) = 0 := by
    rw [← rel, hd, sum_range_succ', sum_range_succ']
    have : ∑ k ∈ range T.natDegree, T.coeff (k + 1 + 1) * (X ^ N * H) ^ (k + 1 + 1)
        = X ^ (N + m) * (X * ∑ k ∈ range T.natDegree,
            T.coeff (k + 2) * X ^ (N * k) * H ^ (k + 2)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have e : (X ^ N : PowerSeries ℚ_[p]) ^ (k + 2) = X ^ (N + m) * X * X ^ (N * k) := by
        rw [← pow_mul, ← pow_succ, ← pow_add]
        congr 1
        rw [hN]; ring
      rw [mul_pow, e]; ring
    rw [this]
    have top : T.coeff (T.natDegree + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hR, sum_range_succ, top]
    ring
  -- the linear coefficient has order exactly `m`
  have t1 : (X : PowerSeries ℚ_[p]) ^ N ∣ T.coeff 1 - G := by
    rw [hT, Polynomial.taylor_coeff_one, hG]
    refine dvd_trans ?_ (Polynomial.sub_dvd_eval_sub FN F Q.derivative)
    have : FN - F = -(X ^ N * H) := by
      conv_lhs => arg 2; rw [split]
      ring
    rw [this]
    exact (dvd_mul_right _ _).neg_right
  have c1 : ∀ i < N, coeff i (T.coeff 1) = coeff i G := by
    intro i hi
    have := X_pow_dvd_iff.1 t1 i hi
    rwa [map_sub, sub_eq_zero] at this
  obtain ⟨U, hU⟩ : (X : PowerSeries ℚ_[p]) ^ m ∣ T.coeff 1 :=
    X_pow_dvd_iff.2 fun i hi => by rw [c1 i (by omega), hlow i hi]
  have coeffU : ∀ j, coeff j U = coeff (j + m) (T.coeff 1) := by
    intro j; rw [hU, coeff_X_pow_mul]
  have U0 : constantCoeff U ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeffU, zero_add, c1 m (by omega)]
    exact hm
  have Ub : Bounded U := ⟨Mt, hMt, fun j => by rw [coeffU]; exact hTM 1 (by omega) _⟩
  obtain ⟨s, hs⟩ : (X : PowerSeries ℚ_[p]) ^ (N + m) ∣ T.coeff 0 := by
    have : T.coeff 0 = X ^ (N + m) * (-(U * H) - X * R) := by
      have := eq_neg_of_add_eq_zero_left (show T.coeff 0 +
        (T.coeff 1 * (X ^ N * H) + X ^ (N + m) * (X * R)) = 0 by rw [← add_assoc]; exact rel')
      rw [this, hU, pow_add]; ring
    exact ⟨_, this⟩
  have sb : ∀ j, ‖coeff j s‖ ≤ Mt := by
    intro j
    have : coeff j s = coeff (j + (N + m)) (T.coeff 0) := by rw [hs, coeff_X_pow_mul]
    rw [this]; exact hTM 0 (by omega) _
  have main : U * H = -s - X * R := by
    have : (X : PowerSeries ℚ_[p]) ^ (N + m) * (s + U * H + X * R) = 0 := by
      rw [← rel', hs, hU, pow_add]; ring
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ X_ne_zero)
    linear_combination this
  obtain ⟨V, hV, Bv, Cv, hBv, hCv, Vb⟩ := inverse U Ub U0
  have solve : H = -(V * s) - X * (V * R) := by
    calc H = V * U * H := by rw [hV, one_mul]
      _ = V * (-s - X * R) := by rw [mul_assoc, main]
      _ = _ := by ring
  set B := max 1 (Bv * Mt) with hB
  set C := max Cv (Bv * Mt * B ^ d) with hC
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hC1 : 1 ≤ C := hCv.trans (le_max_left _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have Vb' : ∀ n, Bd Bv C n V := fun n j hj =>
    (Vb n j hj).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hCv) (le_max_left _ _) _) hBv)
  have flat : ∀ (S : PowerSeries ℚ_[p]) (M : ℝ), 0 ≤ M → (∀ j, ‖coeff j S‖ ≤ M) →
      ∀ n, Bd M C n S := fun S M hM h n j _ =>
    (h j).trans (le_mul_of_one_le_right hM (one_le_pow₀ hC1))
  have Hb : ∀ n, ‖coeff n H‖ ≤ B * C ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have first : ‖coeff n (V * s)‖ ≤ B * C ^ n := by
        refine (mul hBv hMt hC0 (Vb' n) (flat s Mt hMt sb n) n le_rfl).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hC0 _)
      have second : ‖coeff n (X * (V * R))‖ ≤ B * C ^ n := by
        cases n with
        | zero => simpa using mul_nonneg hB0 (pow_nonneg hC0 0)
        | succ n =>
          rw [coeff_succ_X_mul, hR, mul_sum, map_sum]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (mul_nonneg hB0 (pow_nonneg hC0 _)) fun k hk => ?_
          by_cases hk' : k + 2 < d
          swap
          · have : T.coeff (k + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simpa [this] using mul_nonneg hB0 (pow_nonneg hC0 (n + 1))
          have Hn : Bd B C n H := fun j hj => ih j (by omega)
          have xb : Bd 1 C n ((X : PowerSeries ℚ_[p]) ^ (N * k)) :=
            flat _ 1 zero_le_one (fun j => by
              rw [coeff_X_pow]; split_ifs <;> simp) n
          have t := mul hBv (mul_nonneg (mul_nonneg hMt zero_le_one) (pow_nonneg hB0 (k + 2))) hC0
            (Vb' n) (mul (mul_nonneg hMt zero_le_one) (pow_nonneg hB0 _) hC0
              (mul hMt zero_le_one hC0 (flat _ Mt hMt (hTM _ hk') n) xb)
              (pow hB0 hC0 Hn (k + 2))) n le_rfl
          refine t.trans ?_
          have e : Bv * (Mt * 1 * B ^ (k + 2)) ≤ B * C := by
            calc Bv * (Mt * 1 * B ^ (k + 2)) = Bv * Mt * B ^ (k + 2) := by ring
              _ ≤ Bv * Mt * B ^ d :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hk'.le) (mul_nonneg hBv hMt)
              _ ≤ C := le_max_right _ _
              _ ≤ B * C := le_mul_of_one_le_left hC0 hB1
          calc Bv * (Mt * 1 * B ^ (k + 2)) * C ^ n ≤ B * C * C ^ n :=
                mul_le_mul_of_nonneg_right e (pow_nonneg hC0 _)
            _ = B * C ^ (n + 1) := by rw [pow_succ]; ring
      have : coeff n H = -(coeff n (V * s)) + -(coeff n (X * (V * R))) := by
        conv_lhs => rw [solve]
        rw [map_sub, map_neg, sub_eq_add_neg]
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rwa [norm_neg]
      · rwa [norm_neg]
  set B' := B + ∑ i ∈ range N, ‖coeff i F‖ with hB'
  have s0 : 0 ≤ ∑ i ∈ range N, ‖coeff i F‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B', C, add_nonneg hB0 s0, hC1, fun n => ?_⟩
  by_cases h : n < N
  · have : ‖coeff n F‖ ≤ B' :=
      (single_le_sum (f := fun i => ‖coeff i F‖) (fun _ _ => norm_nonneg _)
        (mem_range.2 h)).trans (le_add_of_nonneg_left hB0)
    exact this.trans (le_mul_of_one_le_right (add_nonneg hB0 s0) (one_le_pow₀ hC1))
  · have := Hb (n - N)
    rw [hH, coeff_mk, Nat.sub_add_cancel (by omega)] at this
    refine this.trans (mul_le_mul (le_add_of_nonneg_right s0)
      (pow_le_pow_right₀ hC1 (Nat.sub_le _ _)) (pow_nonneg hC0 _) (add_nonneg hB0 s0))

end Mo301487

theorem OMA.solution : type_of% @OMA.S_mo_301487.main := by
  intro p _ F hF
  classical
  set ι := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) with hι
  obtain ⟨P, hP, hP0⟩ := hF
  have ex : ∃ n, ∃ Q : Polynomial (PowerSeries ℤ_[p]), Q ≠ 0 ∧ Q.eval₂ ι F = 0 ∧ Q.natDegree = n :=
    ⟨_, P, hP.ne_zero, hP0, rfl⟩
  obtain ⟨Q, hQ0, hQF, hQn⟩ := Nat.find_spec ex
  have inj : Function.Injective ι :=
    PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
  have deg : Q.natDegree ≠ 0 := by
    intro h
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 h
    rw [Polynomial.eval₂_C, ← map_zero ι] at hQF
    exact hQ0 (by rw [inj hQF, map_zero])
  have der : Q.derivative.eval₂ ι F ≠ 0 := by
    intro h
    have d0 : Q.derivative ≠ 0 := by
      intro e
      have c := congrArg (fun q => Polynomial.coeff q (Q.natDegree - 1)) e
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at c
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 deg), ← Nat.cast_add_one,
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 deg)] at c
      rcases mul_eq_zero.1 c with h' | h'
      · exact (Polynomial.leadingCoeff_ne_zero.2 hQ0) h'
      · have := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) h'
        rw [map_natCast, map_zero] at this
        exact deg (Nat.cast_eq_zero.1 this)
    exact Nat.find_min ex (hQn ▸ Polynomial.natDegree_derivative_lt deg) ⟨_, d0, h, rfl⟩
  have bd : ∀ i, Mo301487.Bounded ((Q.map ι).coeff i) := by
    intro i
    refine ⟨1, zero_le_one, fun j => ?_⟩
    rw [Polynomial.coeff_map, hι, PowerSeries.coeff_map]
    exact PadicInt.norm_le_one _
  obtain ⟨B, C, hB, hC, h⟩ := Mo301487.growth F (Q.map ι) bd
    (by rw [Polynomial.eval_map]; exact hQF)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact der)
  have p1 : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt C p1
  refine ⟨r, B, ?_⟩
  rintro x ⟨n, rfl⟩
  have pos : (0:ℝ) < (p:ℝ) ^ (r * n) := pow_pos (zero_lt_one.trans p1) _
  have e : (p : ℝ) ^ (-((r : ℤ) * n)) = ((p:ℝ) ^ (r * n))⁻¹ := by
    rw [zpow_neg]; norm_cast
  change (p : ℝ) ^ (-((r : ℤ) * n)) * ‖coeff n F‖ ≤ B
  rw [e, inv_mul_le_iff₀ pos]
  refine (h n).trans ?_
  rw [mul_comm, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hC) hr.le n) hB
