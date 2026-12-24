import OMAStatements.S_mo_149560

/-!
# Greedy irreducible polynomial extensions

A dominating prime leading coefficient gives an admissible extension of every
seed. Two further arguments settle constant tails and restrict the remaining
mixed and nonmonic cases.

Problem by Wolfgang (https://mathoverflow.net/questions/149560).
Published statement by @wtho704. Lean proof by @UlteriorAI.
The prime-dominance argument reverses Problem 2 in Yufei Zhao's
Integer Polynomials (MOP 2007, https://www.ime.usp.br/~kashuba/intpoly.pdf).
-/

open Polynomial OMA.S_mo_149560

namespace OMA.R_mo_149560_R1

/-- Reciprocal Eisenstein. A factor with unit leading coefficient keeps its
degree modulo the prime, where the entire product is a nonzero constant. -/
theorem irreducible_of_prime_leading_const_mod (F : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (hd : F.natDegree ≠ 0) (hl : F.leadingCoeff = (p : ℤ))
    (hmod : IsUnit (F.map (Int.castRingHom (ZMod p)))) :
    Irreducible (F.map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  have unitFactor (G : ℤ[X]) (hlG : IsUnit G.leadingCoeff) (hmG : IsUnit (G.map φ)) :
      IsUnit G := by
    have hdeg := natDegree_map_of_leadingCoeff_ne_zero φ (hlG.map φ).ne_zero
    have hG : G.natDegree = 0 := hdeg ▸ natDegree_eq_zero_of_isUnit hmG
    have heq : G = C G.leadingCoeff := by
      conv_rhs => rw [← coeff_natDegree, hG]
      exact eq_C_of_natDegree_eq_zero hG
    exact heq ▸ hlG.map C
  have hirr : Irreducible F := by
    refine ⟨fun hu => hd (natDegree_eq_zero_of_isUnit hu), ?_⟩
    intro G H h
    have leads : (p : ℤ) = G.leadingCoeff * H.leadingCoeff := by
      rw [← hl, h, leadingCoeff_mul]
    rw [h, Polynomial.map_mul, IsUnit.mul_iff] at hmod
    rcases (Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit leads with hg | hh
    · exact Or.inl (unitFactor G hg hmod.1)
    · exact Or.inr (unitFactor H hh hmod.2)
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hirr.isPrimitive hd)).mp hirr

theorem append_degree {R : Type*} [Semiring R] (P : R[X]) {d : ℕ}
    (hd : P.natDegree < d) {b : R} (hb : b ≠ 0) :
    (P + C b * X ^ d).natDegree = d := by
  have h := natDegree_C_mul_X_pow d b hb
  have hlt : P.natDegree < (C b * X ^ d).natDegree := by rwa [h]
  rw [natDegree_add_eq_right_of_natDegree_lt hlt, h]

theorem append_lead (P : ℤ[X]) {d : ℕ} (hd : P.natDegree < d)
    {b : ℤ} (hb : b ≠ 0) : (P + C b * X ^ d).leadingCoeff = b := by
  rw [← coeff_natDegree, append_degree P hd hb, coeff_add, coeff_eq_zero_of_natDegree_lt hd,
    C_mul_X_pow_eq_monomial]
  simp

/-- If a prefix is a unit modulo two and takes the value (-1)^d at -1,
every subsequent minimum is 2. -/
theorem constant_two_tail (P : ℤ[X]) (hd : 0 < P.natDegree)
    (hmod : IsUnit (P.map (Int.castRingHom (ZMod 2))))
    (heval : P.eval (-1) = (-1 : ℤ) ^ P.natDegree) :
    ∀ j, 0 < (2 : ℕ) ∧ Irreducible (partialPolynomial P (fun _ => 2) (j + 1)) ∧
      ∀ b : ℕ, 0 < b → b < 2 →
        ¬ Irreducible (partialPolynomial P (fun _ => 2) j +
          C (b : ℚ) * X ^ (P.natDegree + j + 1)) := by
  let Q (j : ℕ) := P + ∑ i ∈ Finset.range j, C (2 : ℤ) * X ^ (P.natDegree + i + 1)
  have hz : Q 0 = P := by simp [Q]
  have hs (j : ℕ) : Q (j + 1) = Q j + C (2 : ℤ) * X ^ (P.natDegree + j + 1) := by
    simp [Q, Finset.sum_range_succ, add_assoc]
  have hq (j : ℕ) : (Q j).map (Int.castRingHom ℚ) = partialPolynomial P (fun _ => 2) j := by
    have ht : Int.castRingHom ℚ (2 : ℤ) = (2 : ℚ) := by norm_num
    simp only [Q, partialPolynomial, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, ht, Nat.cast_ofNat]
  have inv (j : ℕ) : (Q j).natDegree = P.natDegree + j ∧
      IsUnit ((Q j).map (Int.castRingHom (ZMod 2))) ∧
      (Q j).eval (-1) = (-1 : ℤ) ^ (P.natDegree + j) := by
    induction j with
    | zero => simp [hz, hmod, heval]
    | succ j ih =>
      rw [hs]
      refine ⟨append_degree _ (by omega) (by norm_num), ?_, ?_⟩
      · have he : Int.castRingHom (ZMod 2) (2 : ℤ) = 0 := by decide
        simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
          he, C_0, zero_mul, add_zero] using ih.2.1
      · rw [eval_add, eval_mul, eval_C, eval_pow, eval_X, ih.2.2, ← Nat.add_assoc, pow_succ]
        ring
  intro j
  have h := inv j
  have hj : (Q j).natDegree < P.natDegree + j + 1 := by omega
  refine ⟨by decide, ?_, ?_⟩
  · rw [← hq]
    apply irreducible_of_prime_leading_const_mod _ 2 Nat.prime_two
    · rw [(inv _).1]; omega
    · rw [hs]; exact append_lead _ hj (by norm_num)
    · exact (inv _).2.1
  · intro b hb hlt hirr
    have hb1 : b = 1 := by omega
    subst b
    rw [← hq] at hirr
    apply hirr.not_isRoot_of_natDegree_ne_one (x := (-1 : ℚ))
    · rw [append_degree _ _ (by norm_num : ((1 : ℕ) : ℚ) ≠ 0)]
      · omega
      · rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
        exact hj
    · change eval (-1 : ℚ) _ = 0
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, Nat.cast_one, one_mul]
      rw [show (-1 : ℚ) = Int.castRingHom ℚ (-1) by simp, eval_map_apply, h.2.2]
      simp [pow_succ]

/-- A polynomial with integer coefficients, nonzero constant term and unit
leading coefficient cannot have positive degree and all roots strictly inside
the unit disk. -/
theorem unit_of_roots_inside (G : ℤ[X]) (h0 : G.coeff 0 ≠ 0)
    (hl : IsUnit G.leadingCoeff)
    (hr : ∀ z : ℂ, (G.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < 1) : IsUnit G := by
  let φ := Int.castRingHom ℂ
  let T := G.map φ
  have hinj := (Int.castRingHom ℂ).injective_int
  have hd : T.natDegree = G.natDegree := natDegree_map_eq_of_injective hinj _
  have hl' : ‖T.leadingCoeff‖ = 1 := by
    rw [show T.leadingCoeff = φ G.leadingCoeff from leadingCoeff_map_of_injective hinj _]
    rcases Int.isUnit_iff.mp hl with hu | hu <;> simp [φ, hu]
  have hc : 1 ≤ ‖T.coeff 0‖ := by
    rw [show T.coeff 0 = (G.coeff 0 : ℂ) from coeff_map _ _, Complex.norm_intCast]
    exact_mod_cast (show (1 : ℤ) ≤ |G.coeff 0| by exact Int.add_one_le_iff.mpr (abs_pos.mpr h0))
  by_cases d0 : G.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero d0]
    apply IsUnit.map
    simpa [leadingCoeff, d0] using hl
  have hs : T.roots ≠ 0 := by
    intro hm
    have h := (IsAlgClosed.splits T).natDegree_eq_card_roots
    simp [hm, hd, d0] at h
  have hprod := Multiset.prod_map_lt_prod_map hs (fun z : ℂ => ‖z‖) (fun _ => (1 : ℝ))
    (fun z hz => norm_pos_iff.mpr (by
      rintro rfl
      have h := (mem_roots'.mp hz).2
      change T.eval 0 = 0 at h
      rw [← coeff_zero_eq_eval_zero] at h
      simp [h] at hc
      linarith)) (fun z hz => hr z (mem_roots'.mp hz).2)
  have hn (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih => simp [ih]
  rw [(IsAlgClosed.splits T).coeff_zero_eq_leadingCoeff_mul_prod_roots] at hc
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, hl', one_mul, hn] at hc
  simpa using lt_of_le_of_lt hc hprod

/-- A prime larger than the sum of absolute values of all existing
coefficients gives an admissible positive extension in every higher degree. -/
theorem dominant_prime_extension (P : ℤ[X]) {n p : ℕ} (hn : P.natDegree < n)
    (h0 : P.coeff 0 ≠ 0) (hp : p.Prime)
    (hsize : ∑ i ∈ Finset.range n, (P.coeff i).natAbs < p) :
    Irreducible ((P + C (p : ℤ) * X ^ n).map (Int.castRingHom ℚ)) := by
  let F := P + C (p : ℤ) * X ^ n
  have hn0 : n ≠ 0 := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd : F.natDegree = n := append_degree _ hn hp0
  have hl : F.leadingCoeff = p := append_lead _ hn hp0
  have hc : F.coeff 0 ≠ 0 := by
    simpa [F, C_mul_X_pow_eq_monomial, coeff_monomial, hn0, Ne.symm hn0] using h0
  let φ := Int.castRingHom ℂ
  have roots (z : ℂ) (hz : (F.map φ).IsRoot z) : ‖z‖ < 1 := by
    by_contra! hlarge
    have hzero : P.eval₂ φ z + (p : ℂ) * z ^ n = 0 := by
      simpa [F, IsRoot, eval_map, eval₂_add, eval₂_mul, φ] using hz
    have he : (p : ℝ) * ‖z‖ ^ n = ‖P.eval₂ φ z‖ := by
      have heq : (p : ℂ) * z ^ n = -P.eval₂ φ z := by linear_combination hzero
      simpa [norm_mul, norm_pow] using congrArg (fun w : ℂ => ‖w‖) heq
    have hbound : ‖P.eval₂ φ z‖ ≤ (∑ i ∈ Finset.range n, ((P.coeff i).natAbs : ℝ)) * ‖z‖ ^ n := by
      rw [eval₂_eq_sum_range' φ hn z, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, norm_pow]
      have hnorm : ‖φ (P.coeff i)‖ = ((P.coeff i).natAbs : ℝ) := by
        simp [φ]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlarge (Finset.mem_range.mp hi).le)
        (Nat.cast_nonneg _)
    have hcast : (∑ i ∈ Finset.range n, ((P.coeff i).natAbs : ℝ)) < p := by exact_mod_cast hsize
    exact (not_lt_of_ge (he ▸ hbound)) (mul_lt_mul_of_pos_right hcast (pow_pos (by linarith) _))
  have hF : Irreducible F := by
    refine ⟨fun hu => hn0 (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
    intro G H h
    have hlp : (p : ℤ) = G.leadingCoeff * H.leadingCoeff := by rw [← hl, h, leadingCoeff_mul]
    rw [h, mul_coeff_zero, mul_ne_zero_iff] at hc
    rw [h, Polynomial.map_mul] at roots
    rcases (Nat.prime_iff_prime_int.mp hp).irreducible.isUnit_or_isUnit hlp with hg | hh
    · exact Or.inl (unit_of_roots_inside G hc.1 hg fun z hz => roots z (by simpa [IsRoot, eval_mul] using Or.inl (b := (H.map φ).eval z = 0) hz))
    · exact Or.inr (unit_of_roots_inside H hc.2 hh fun z hz => roots z (by simpa [IsRoot, eval_mul] using Or.inr (a := (G.map φ).eval z = 0) hz))
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hF.isPrimitive (hd ▸ hn0))).mp hF

/-- Construct the infinite greedy path from any allowed seed. -/
theorem exists_greedy_path (P : ℤ[X]) (hP : P.coeff 0 ≠ 0) :
    ∃ (Q : ℕ → ℤ[X]) (a : ℕ → ℕ), Q 0 = P ∧ ∀ j,
      0 < a j ∧ Q (j+1) = Q j + C (a j : ℤ) * X ^ ((Q j).natDegree + 1) ∧
      Irreducible ((Q (j+1)).map (Int.castRingHom ℚ)) ∧
      ∀ b : ℕ, 0 < b → b < a j →
        ¬ Irreducible ((Q j + C (b : ℤ) * X ^ ((Q j).natDegree + 1)).map (Int.castRingHom ℚ)) := by
  classical
  let S := {T : ℤ[X] // T.coeff 0 ≠ 0}
  have ex (T : S) : ∃ b : ℕ, 0 < b ∧
      Irreducible ((T.val + C (b : ℤ) * X ^ (T.val.natDegree + 1)).map (Int.castRingHom ℚ)) := by
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes
      ((∑ i ∈ Finset.range (T.val.natDegree + 1), (T.val.coeff i).natAbs) + 1)
    exact ⟨p, hp.pos, dominant_prime_extension T.val (by omega) T.property hp (by omega)⟩
  let digit (T : S) := Nat.find (ex T)
  let step (T : S) : S := ⟨T.val + C (digit T : ℤ) * X ^ (T.val.natDegree + 1), by
    simpa [coeff_C_mul_X_pow] using T.property⟩
  let state (j : ℕ) : S := step^[j] ⟨P, hP⟩
  refine ⟨fun j => (state j).val, fun j => digit (state j), rfl, ?_⟩
  intro j
  have hs : state (j+1) = step (state j) := Function.iterate_succ_apply' _ _ _
  dsimp only
  rw [hs]
  refine ⟨(Nat.find_spec (ex (state j))).1, rfl, (Nat.find_spec (ex (state j))).2, ?_⟩
  intro b hb hlt hi
  exact Nat.find_min (ex (state j)) hlt ⟨hb, hi⟩

/-- Appending a positive coefficient preserves a nonzero constant reduction
modulo a prime exactly when that prime divides the appended coefficient. -/
theorem append_mod_unit_iff (P : ℤ[X]) (p b : ℕ) (hp : p.Prime) :
    IsUnit ((P + C (b : ℤ) * X ^ (P.natDegree + 1)).map (Int.castRingHom (ZMod p))) ↔
      IsUnit (P.map (Int.castRingHom (ZMod p))) ∧ p ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  change IsUnit ((P + C (b : ℤ) * X ^ (P.natDegree + 1)).map φ) ↔ _
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
  have hcast : φ (b : ℤ) = (b : ZMod p) := by simp [φ]
  rw [hcast]
  by_cases hb : p ∣ b
  · have hb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).2 hb
    simp [hb0, hb, φ]
  · have hb0 : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b p).1 hb
    have hlt : (P.map φ).natDegree < P.natDegree + 1 :=
      Nat.lt_succ_of_le (natDegree_map_le ..)
    have hd := append_degree _ hlt hb0
    have hnu := not_isUnit_of_natDegree_pos _ (by rw [hd]; omega)
    exact ⟨fun h => (hnu h).elim, fun h => (hb h.2).elim⟩

/-- Two consecutive trials of coefficient one differ by a power of X times
a linear polynomial. Their only possible common root is 1-b. -/
theorem monic_trials_coprime_iff (P : ℚ[X]) (b : ℚ) {n : ℕ} (hn : 0 < n)
    (hc : P.coeff 0 ≠ 0) :
    IsCoprime (P + X ^ n) (P + C b * X ^ n + X ^ (n+1)) ↔
      ¬ (P + X ^ n).IsRoot (1-b) := by
  let V := P + X ^ n
  let W : ℚ[X] := X ^ n * (X - C (1-b))
  have hnext : P + C b * X ^ n + X ^ (n+1) = V + W := by
    simp only [V, W, pow_succ, map_sub, map_one]
    ring
  have hcop : IsCoprime V (V+W) ↔ IsCoprime V W := by
    constructor
    · rintro ⟨u, v, h⟩
      exact ⟨u+v, v, by linear_combination h⟩
    · rintro ⟨u, v, h⟩
      exact ⟨u-v, v, by linear_combination h⟩
  have hx : IsCoprime V X := by
    apply IsCoprime.symm
    apply irreducible_X.coprime_iff_not_dvd.mpr
    simpa [X_dvd_iff, V, coeff_X_pow, Ne.symm hn.ne'] using hc
  rw [hnext, hcop]
  dsimp only [W]
  rw [IsCoprime.mul_right_iff, and_iff_right (show IsCoprime V (X ^ n) from hx.pow_right),
    isCoprime_comm, (irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot]

/-- Replacing the last digit by one gives consecutive trial values whose
difference at r is r^(D+j) times (a_j-1+r). Cofinal zeros at the negative of
the largest recurring digit minus one force all subsequent digits to agree. -/
theorem constant_of_trial_roots (Q : ℕ → ℤ[X]) (a : ℕ → ℕ) (D : ℕ)
    (hD : 0 < D) (hc : (Q 0).coeff 0 ≠ 0)
    (hs : ∀ j, Q (j+1) = Q j + C (a j : ℤ) * X ^ (D+j))
    (ha : ∀ j, 0 < a j) (htwo : ∃ K, ∀ j ≥ K, 1 < a j)
    (hroots : ∃ N, ∀ j ≥ N, (Q j + X ^ (D+j)).IsRoot (1 - (a j : ℤ))) :
    ∃ N c : ℕ, ∀ j ≥ N, a j = c := by
  classical
  let u (j : ℕ) := a j - 1
  obtain ⟨K, hK⟩ := htwo
  have hu (j : ℕ) (hj : K ≤ j) : 0 < u j := by dsimp [u]; have := hK j hj; omega
  have hcast (j : ℕ) : (u j : ℤ) = (a j : ℤ) - 1 := by
    dsimp [u]; rw [Nat.cast_sub (by have := ha j; omega)]; norm_num
  let V (j : ℕ) := Q j + X ^ (D+j)
  have hconst (j : ℕ) : (Q j).coeff 0 = (Q 0).coeff 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hs, coeff_add, coeff_C_mul_X_pow, if_neg (by omega), add_zero, ih]
  obtain ⟨N, hN⟩ := hroots
  have hr (j : ℕ) (hj : N ≤ j) : (V j).IsRoot (-(u j : ℤ)) := by
    simpa [V, hcast, neg_sub] using hN j hj
  have hbound : ∃ d : ℕ, ∃ T, ∀ j ≥ T, u j ≤ d := by
    refine ⟨((Q 0).coeff 0).natAbs, N, ?_⟩
    intro j hj
    have hdiv := (hr j hj).dvd_coeff_zero
    have hj0 : D+j ≠ 0 := by omega
    simp [V, coeff_X_pow, Ne.symm hj0, hconst] at hdiv
    have hdvd := Int.natAbs_dvd_natAbs.mpr hdiv
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (by simpa using hdvd)
  let d := Nat.find hbound
  obtain ⟨T, hT⟩ := Nat.find_spec hbound
  change ∀ j ≥ T, u j ≤ d at hT
  have hd : 0 < d := lt_of_lt_of_le (hu (max K T) (le_max_left ..)) (hT _ (le_max_right ..))
  have hfreq (M : ℕ) : ∃ j ≥ M, u j = d := by
    by_contra! h
    have hsmaller : ∃ K, ∀ j ≥ K, u j ≤ d-1 := by
      refine ⟨max T M, fun j hj => ?_⟩
      have := hT j ((le_max_left ..).trans hj)
      have := h j ((le_max_right ..).trans hj)
      omega
    have : d ≤ d-1 := Nat.find_min' hbound hsmaller
    omega
  let r : ℤ := -(d : ℤ)
  have hr0 : r ≠ 0 := by dsimp [r]; exact neg_ne_zero.mpr (by exact_mod_cast hd.ne')
  let v (j : ℕ) := (V j).eval r
  have step (j : ℕ) : v (j+1) = v j + r ^ (D+j) * ((u j : ℤ) + r) := by
    simp only [v, V, hs, eval_add, eval_X, eval_pow, eval_mul, eval_C, hcast,
      ← Nat.add_assoc, pow_succ]
    ring
  have later (j m : ℕ) (hjm : j ≤ m) : r ^ (D+j) ∣ v m - v j := by
    induction m, hjm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [step]
      have hpow : r ^ (D+j) ∣ r ^ (D+m) := pow_dvd_pow _ (by omega)
      rw [add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left hpow _)
  obtain ⟨J, hJ, heJ⟩ := hfreq (max K (max N T))
  have hzero (j : ℕ) (hj : N ≤ j) (hj' : u j = d) : v j = 0 := by
    simpa only [v, r, ← hj'] using (hr j hj).eq_zero
  have advance (j : ℕ) (hj : J ≤ j) (hv : v j = 0) : u j = d := by
    obtain ⟨m, hm, hem⟩ := hfreq (j+1)
    have hvm := hzero m (by omega) hem
    have hdiv := later (j+1) m hm
    rw [hvm, zero_sub, dvd_neg, step, hv, zero_add, ← Nat.add_assoc, pow_succ] at hdiv
    have hru := (mul_dvd_mul_iff_left (pow_ne_zero _ hr0)).mp hdiv
    have hdvd : r ∣ (u j : ℤ) := (dvd_add_left (dvd_refl r)).mp hru
    have hnat : d ∣ u j := by
      simpa [r] using (Int.natAbs_dvd_natAbs.mpr hdvd)
    exact le_antisymm (hT j (by omega)) (Nat.le_of_dvd (hu j (by omega)) hnat)
  have allZero (j : ℕ) (hj : J ≤ j) : v j = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact hzero J (by omega) heJ
    | succ j hj ih => simp [step, ih, advance j hj ih, r]
  refine ⟨J, d+1, fun j hj => ?_⟩
  have := advance j hj (allZero j hj)
  dsimp [u] at this
  have := ha j
  omega

/-- After the first extension all primes giving a unit reduction divide the
first digit. Their finite set decreases. A surviving prime is both a divisor
of every subsequent digit and an admissible choice for that digit. -/
theorem prime_tail_or_no_constant_reduction (Q : ℕ → ℤ[X]) (a : ℕ → ℕ)
    (ha : ∀ j, 0 < a j)
    (hs : ∀ j, Q (j+1) = Q j + C (a j : ℤ) * X ^ ((Q j).natDegree + 1))
    (hmin : ∀ j (b : ℕ), 0 < b → b < a j →
        ¬ Irreducible ((Q j + C (b : ℤ) * X ^ ((Q j).natDegree + 1)).map (Int.castRingHom ℚ))) :
    (∃ N p : ℕ, p.Prime ∧ ∀ j ≥ N, a j = p) ∨
      ∃ t, ∀ p : ℕ, p.Prime → ¬ IsUnit ((Q (t+1)).map (Int.castRingHom (ZMod p))) := by
  classical
  let good (t p : ℕ) := IsUnit ((Q t).map (Int.castRingHom (ZMod p)))
  have next (t p : ℕ) (hp : p.Prime) : good (t+1) p ↔ good t p ∧ p ∣ a t := by
    simpa only [good, hs t] using append_mod_unit_iff (Q t) p (a t) hp
  have down (p : ℕ) (hp : p.Prime) {i j : ℕ} (hij : i ≤ j) : good j p → good i p := by
    induction j, hij using Nat.le_induction with
    | base => exact id
    | succ j hj ih => exact fun h => ih ((next j p hp).mp h).1
  let S (t : ℕ) := (a 0).primeFactors.filter (good (t+1))
  have mem (t p : ℕ) : p ∈ S t ↔ p.Prime ∧ good (t+1) p := by
    change p ∈ (a 0).primeFactors.filter (good (t+1)) ↔ _
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hp, hg⟩ => ⟨⟨hp, ?_, (ha 0).ne'⟩, hg⟩⟩
    exact ((next 0 p hp).mp (down p hp (by omega : 1 ≤ t+1) hg)).2
  let t := Function.argmin fun n => (S n).card
  have stable (j : ℕ) (hj : t ≤ j) : S j = S t := by
    apply Finset.eq_of_subset_of_card_le _ (Function.argmin_le (fun n => (S n).card) j)
    intro p h
    obtain ⟨hp, hgood⟩ := (mem j p).mp h
    exact (mem t p).mpr ⟨hp, down p hp (by omega) hgood⟩
  by_cases hne : (S t).Nonempty
  · obtain ⟨p, hpS⟩ := hne
    have hp := ((mem t p).mp hpS).1
    refine Or.inl ⟨t+1, p, hp, ?_⟩
    intro j hj
    have hg := ((mem j p).mp (by rwa [stable j (by omega)])).2
    obtain ⟨hnow, hdvd⟩ := (next j p hp).mp hg
    apply le_antisymm _ (Nat.le_of_dvd (ha j) hdvd)
    by_contra! hlt
    apply hmin j p hp.pos hlt
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply irreducible_of_prime_leading_const_mod _ p hp
    · rw [append_degree _ (by omega) hp0]; omega
    · exact append_lead _ (by omega) hp0
    · exact (append_mod_unit_iff (Q j) p p hp).mpr ⟨hnow, dvd_refl _⟩
  · exact Or.inr ⟨t, fun p hp hg => hne ⟨p, (mem t p).mpr ⟨hp, hg⟩⟩⟩

/-- Mixed tails reached from a monic, irreducible seed. Both coefficient one
and coefficients greater than one occur arbitrarily late. -/
def H1 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → P.Monic → Irreducible (P.map (Int.castRingHom ℚ)) →
    ∀ a : ℕ → ℕ,
      (∀ j, 0 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) →
      (∀ N, ∃ j ≥ N, a j = 1) → (∀ N, ∃ j ≥ N, 1 < a j) →
      ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (j + k) = a j

/-- The remaining case has digits at least two and no prime for which the
starting polynomial becomes a nonzero constant. The linear-root test
requires coprime consecutive trials of coefficient one arbitrarily late. -/
def H2 : Prop :=
  ∀ P : ℤ[X], P.coeff 0 ≠ 0 → 1 < P.leadingCoeff → Irreducible (P.map (Int.castRingHom ℚ)) →
    (∀ p : ℕ, p.Prime → ¬ IsUnit (P.map (Int.castRingHom (ZMod p)))) →
    ∀ a : ℕ → ℕ,
      (∀ j, 1 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) →
      (∀ N, ∃ j ≥ N, ¬ (partialPolynomial P a j + X ^ (P.natDegree + j + 1)).IsRoot
        (1 - (a j : ℚ))) →
      ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (j + k) = a j

theorem main : H1 → H2 → type_of% @OMA.S_mo_149560.main := by
  classical
  intro hMonic hOther P hP
  obtain ⟨Q, a, hstart, path⟩ := exists_greedy_path P hP
  have digitPos (j : ℕ) := (path j).1
  have step (j : ℕ) := (path j).2.1
  have irr (j : ℕ) := (path j).2.2.1
  have minimal (j : ℕ) := (path j).2.2.2
  have nz (j : ℕ) : (a j : ℤ) ≠ 0 := by exact_mod_cast (digitPos j).ne'
  have deg (j : ℕ) : (Q j).natDegree = P.natDegree + j := by
    induction j with
    | zero => simp [hstart]
    | succ j ih =>
      rw [step, append_degree _ (by omega) (nz j), ih]
      omega
  have lead (j : ℕ) : (Q (j+1)).leadingCoeff = a j := by
    rw [step]; exact append_lead _ (by omega) (nz j)
  have c0 (j : ℕ) : (Q j).coeff 0 ≠ 0 := by
    induction j with
    | zero => rwa [hstart]
    | succ j ih => simpa [step j, coeff_C_mul_X_pow] using ih
  let φ := Int.castRingHom ℚ
  have dshift (t j : ℕ) : (Q (t+j)).natDegree = (Q t).natDegree + j := by
    rw [deg, deg]; omega
  have mapShift (t j : ℕ) : partialPolynomial (Q t) (fun i => a (t+i)) j = (Q (t+j)).map φ := by
    induction j with
    | zero => simp [partialPolynomial, φ]
    | succ j ih =>
      rw [show t + (j+1) = (t+j)+1 by omega, step (t+j), Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, dshift, ← ih]
      simp [partialPolynomial, Finset.sum_range_succ, φ, add_assoc]
  have valid (t j : ℕ) : 0 < a (t+j) ∧
      Irreducible (partialPolynomial (Q t) (fun i => a (t+i)) (j+1)) ∧
      ∀ b : ℕ, 0 < b → b < a (t+j) →
        ¬ Irreducible (partialPolynomial (Q t) (fun i => a (t+i)) j +
          C (b : ℚ) * X ^ ((Q t).natDegree+j+1)) := by
    rw [mapShift, mapShift, show t+(j+1) = (t+j)+1 by omega]
    refine ⟨digitPos _, irr _, ?_⟩
    intro b hb hlt
    have hcast : Int.castRingHom ℚ (b : ℤ) = (b : ℚ) := by simp
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      dshift, hcast, φ] using minimal (t+j) b hb hlt
  refine ⟨a, ?_, ?_⟩
  · simpa [hstart] using valid 0
  have liftPeriod (t : ℕ)
      (h : ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (t+(j+k)) = a (t+j)) :
      ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (j+k) = a j := by
    obtain ⟨N, k, hk, hr⟩ := h
    refine ⟨t+N, k, hk, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ j)
    simpa only [Nat.add_assoc] using hr i (by omega)
  have ofConstant {N c : ℕ} (h : ∀ j ≥ N, a j = c) :
      ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (j+k) = a j :=
    ⟨N, 1, by decide, fun j hj => (h (j+1) (by omega)).trans (h j hj).symm⟩
  have shiftOften (E : ℕ → Prop) (h : ∀ N, ∃ j ≥ N, E (a j)) (t N : ℕ) :
      ∃ j ≥ N, E (a (t+j)) := by
    obtain ⟨m, hm, he⟩ := h (t+N)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ m)
    exact ⟨j, by omega, he⟩
  by_cases large : ∀ N, ∃ j ≥ N, 1 < a j
  case neg =>
    push Not at large
    obtain ⟨N, hN⟩ := large
    exact ofConstant (c := 1) (fun j hj => le_antisymm (hN j hj) (digitPos j))
  by_cases ones : ∀ N, ∃ j ≥ N, a j = 1
  · obtain ⟨j, _, hj⟩ := ones 0
    apply liftPeriod (j+1)
    exact hMonic _ (c0 _) (by simp [Monic, lead, hj]) (irr j) _ (valid _)
      (shiftOften (fun b => b = 1) ones (j+1)) (shiftOften (fun b => 1 < b) large (j+1))
  push Not at ones
  obtain ⟨K, hK⟩ := ones
  have two (j : ℕ) (hj : K ≤ j) : 1 < a j := by
    have := digitPos j
    have := hK j hj
    omega
  obtain ⟨N, p, _, h⟩ | ⟨s, hmod⟩ :=
    prime_tail_or_no_constant_reduction Q a digitPos step minimal
  · exact ofConstant h
  let w := max K s
  let t := w+1
  have hKt : K ≤ w := le_max_left ..
  have hst : s+1 ≤ t := Nat.succ_le_succ (le_max_right ..)
  have hmodTail (p : ℕ) (hp : p.Prime) : ¬ IsUnit ((Q t).map (Int.castRingHom (ZMod p))) := by
    have forward (m : ℕ) (hm : s+1 ≤ m) : ¬ IsUnit ((Q m).map (Int.castRingHom (ZMod p))) := by
      induction m, hm using Nat.le_induction with
      | base => exact hmod p hp
      | succ m _ ih =>
        rw [step, append_mod_unit_iff _ _ _ hp]
        exact fun h => ih h.1
    exact forward t hst
  by_cases roots : ∃ N, ∀ j ≥ N, (Q j + X ^ (P.natDegree+1+j)).IsRoot (1 - (a j : ℤ))
  · obtain ⟨N, c, h⟩ := constant_of_trial_roots Q a _ (Nat.succ_pos _) (c0 0)
      (fun j => by rw [step j, deg, show P.natDegree+j+1 = P.natDegree+1+j by omega])
      digitPos ⟨K, two⟩ roots
    exact ofConstant h
  push Not at roots
  apply liftPeriod t
  refine hOther (Q t) (c0 _) (by dsimp [t]; rw [lead]; exact_mod_cast two w hKt)
    (irr w) hmodTail (fun j => a (t+j)) (fun j => ⟨two _ (by dsimp [t]; omega), (valid t j).2⟩) ?_
  intro N
  obtain ⟨k, hk, hnon⟩ := roots (t+N)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ k)
  refine ⟨j, by omega, ?_⟩
  rw [mapShift]
  have hexp : (Q t).natDegree + j + 1 = P.natDegree+1+(t+j) := by rw [deg]; omega
  rw [hexp]
  intro hh
  apply hnon
  apply (Polynomial.isRoot_map_iff (f := φ) (Int.castRingHom ℚ).injective_int).mp
  simpa [Polynomial.map_add, Polynomial.map_pow, φ] using hh

end OMA.R_mo_149560_R1
