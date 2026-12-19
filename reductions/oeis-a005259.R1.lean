import OMAStatements.S_oeis_a005259

/-!
Sun's Apéry-polynomial conjecture reduces to excluding short integral factors of the monic
reciprocal. For a prime n < q ≤ 2n with q ≡ 3 mod 4, the coefficient squares and the
nonsquareness of −1 ensure that a single side of every factorization has degree at least
2n+1−q. Taking the least eligible prime bounds the other factor by q−n−1.
Cullinan and Hajir, Primes of Prescribed Congruence Class in Short Intervals, Integers 12 (2012),
https://math.colgate.edu/~integers/m56/m56.pdf, prove the interval assertion in H1 for n≥7.
The prime 7 also serves n=4,5,6. Theorem 1 and Table 1 give q ≤ 1.048n for n≥887.
In that range H2 only needs to exclude degrees strictly below 0.048n. The binary Newton polygon gives
the complementary lower bound 2^(v₂(n)−1) for each positive factor degree, with truncated
subtraction for odd n. The coefficient proof below derives this endpoint slope bound from
the binary digit sums in the central binomial coefficients.
For every auxiliary prime r ≡ 3 mod 4 in the same interval, a divisor of degree d < 2n+1−r
reduces to a divisor of the degree-(r−1−n) complementary reciprocal over ZMod r.
Consequently H2 only examines degrees present in all the applicable complementary polynomials.
-/

namespace OMA.R_oeis_a005259_R1
open Polynomial OMA.S_oeis_a005259

/-- Prime supply in the indicated dyadic interval. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ n < q ∧ q ≤ 2*n

/-- The nearest admissible prime bounds the factor degree from above, and half the largest
power of two dividing an even index bounds it from below. At odd indices the lower bound is one.
Each auxiliary prime tests this candidate degree against a smaller polynomial. -/
def H2 : Prop := ∀ n q : ℕ, 4 ≤ n → q.Prime → q % 4 = 3 → n < q → q ≤ 2*n →
  (∀ r : ℕ, r.Prime → r % 4 = 3 → n < r → r ≤ 2*n → q ≤ r) →
  ∀ D : ℤ[X], D.Monic → 2 ^ (padicValNat 2 n - 1) ≤ D.natDegree → D.natDegree < q-n →
  (∀ r : ℕ, r.Prime → r % 4 = 3 → n < r → r ≤ 2*n → D.natDegree < 2*n+1-r →
    let m := r-1-n
    ∃ E : (ZMod r)[X], E.Monic ∧ E.natDegree = D.natDegree ∧
      E ∣ ((∑ k ∈ Finset.range (m+1), C ((m.choose k : ℤ)^2 * ((m+k).choose k : ℤ)^2) * X^k : ℤ[X]).reverse.map
        (Int.castRingHom (ZMod r)))) →
    ¬ D ∣ (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X]).reverse

theorem crossed_endpoints {q m : ℕ} (G H : ℤ[X]) (hm : 0 < m)
    (hg : ∀ j < m, (q : ℤ) ∣ G.coeff j) (hh : ∀ j < m, (q : ℤ) ∣ H.coeff j)
    (hfull : (q : ℤ)^2 ∣ (G*H).coeff m) :
    (q : ℤ)^2 ∣ G.coeff 0 * H.coeff m + G.coeff m * H.coeff 0 := by
  classical
  let S := Finset.HasAntidiagonal.antidiagonal m
  let E : Finset (ℕ × ℕ) := {(0, m), (m, 0)}
  let term := fun v : ℕ × ℕ => G.coeff v.1 * H.coeff v.2
  have sub : E ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [S]
    · have := Finset.mem_singleton.mp hx
      subst x; simp [S]
  have inner : (q : ℤ)^2 ∣ ∑ v ∈ S \ E, term v := by
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain ⟨hij, he⟩ := Finset.mem_sdiff.mp hij
    have eq : i+j=m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have ilo : i < m := by
      by_contra! hi
      have : (i,j) = (m,0) := Prod.ext (by omega) (by omega)
      exact he (by simp [E, this])
    have jlo : j < m := by
      by_contra! hj
      have : (i,j) = (0,m) := Prod.ext (by omega) (by omega)
      exact he (by simp [E, this])
    rw [pow_two]; exact mul_dvd_mul (hg _ ilo) (hh _ jlo)
  have outer : (q : ℤ)^2 ∣ ∑ v ∈ E, term v := by
    apply (dvd_add_right inner).mp
    rw [Finset.sum_sdiff sub]
    simpa only [Polynomial.coeff_mul, S, term] using hfull
  simpa [E, term, Nat.ne_of_gt hm, Ne.symm (Nat.ne_of_gt hm)] using outer

private theorem no_square_cross {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    {g h b d v w : ZMod q} (hv : v ≠ 0) (hw : w ≠ 0)
    (hconst : b*d = v^2) (hfirst : g*h = w^2) (hmid : b*h + g*d = 0) : False := by
  have relation : (g*d)^2 = -(v*w)^2 := by
    calc
      (g*d)^2 = -(b*h)*(g*d) := by linear_combination (g*d)*hmid
      _ = -(b*d)*(g*h) := by ring
      _ = -(v*w)^2 := by rw [hconst, hfirst]; ring
  have square : IsSquare (-1 : ZMod q) := by
    use (g*d)/(v*w)
    rw [← pow_two, div_pow, relation]
    field_simp
  have bad := (FiniteField.isSquare_neg_one_iff.mp square)
  exact bad (by simpa using hq3)

/-- Only one factor can account for the whole zero at X=0 of the reduction.
The first surviving coefficient and the constant coefficient divided by q²
must both be squares nonzero modulo q. -/
theorem trailing_dichotomy (q L : ℕ) (hq : q.Prime) (hq3 : q % 4 = 3)
    (P G H : ℤ[X]) (hfac : P = G * H)
    (hlow : ∀ i < L, (q : ℤ)^2 ∣ P.coeff i)
    (h0 : ∃ b : ℤ, P.coeff 0 = (q : ℤ)^2 * b^2 ∧ ¬ (q : ℤ) ∣ b)
    (htop : ∃ b : ℤ, P.coeff L = b^2 ∧ ¬ (q : ℤ) ∣ b) :
    (G.map (Int.castRingHom (ZMod q))).natTrailingDegree = L ∨
    (H.map (Int.castRingHom (ZMod q))).natTrailingDegree = L := by
  let : Fact q.Prime := ⟨hq⟩
  let red := Int.castRingHom (ZMod q)
  let g := G.map red
  let h := H.map red
  let r := g.natTrailingDegree
  let s := h.natTrailingDegree
  obtain ⟨v, hv, vnd⟩ := h0
  obtain ⟨w, hw, wnd⟩ := htop
  have vne : (v : ZMod q) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr vnd
  have wne : (w : ZMod q) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr wnd
  have cap : (P.map red).coeff L = (w : ZMod q)^2 := by simp [red, hw]
  have capne := cap.trans_ne (pow_ne_zero _ wne)
  have rne : P.map red ≠ 0 := by intro eq; simp [eq] at capne
  have decomp : P.map red = g*h := by rw [hfac, Polynomial.map_mul]
  have gne : g ≠ 0 := by intro eq; simp [eq, decomp] at rne
  have hne : h ≠ 0 := by intro eq; simp [eq, decomp] at rne
  have len : r+s = L := by
    change g.natTrailingDegree + h.natTrailingDegree = L
    rw [← Polynomial.natTrailingDegree_mul gne hne, ← decomp]
    refine le_antisymm (natTrailingDegree_le_of_ne_zero capne) (le_natTrailingDegree rne ?_)
    intro j hj
    rw [coeff_map]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self (q:ℤ) (by decide : 2≠0)).trans (hlow j hj))
  change r = L ∨ s = L
  by_cases r0 : r = 0
  · right; omega
  by_cases s0 : s = 0
  · left; omega
  exfalso
  have lowG (i : ℕ) (hi : i < r) : (q:ℤ) ∣ G.coeff i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      simpa [g, red] using (coeff_eq_zero_of_lt_natTrailingDegree (p := g) hi))
  have lowH (i : ℕ) (hi : i < s) : (q:ℤ) ∣ H.coeff i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      simpa [h, red] using (coeff_eq_zero_of_lt_natTrailingDegree (p := h) hi))
  obtain ⟨b, hb⟩ := lowG 0 (by omega)
  obtain ⟨d, hd⟩ := lowH 0 (by omega)
  have qne : (q:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne_zero
  have bdz : b*d = v^2 := by
    rw [hfac, mul_coeff_zero, hb, hd] at hv
    apply mul_left_cancel₀ (pow_ne_zero 2 qne)
    linear_combination hv
  have bd : (b : ZMod q)*d = (v : ZMod q)^2 := by simpa using congrArg (fun z : ℤ => (z : ZMod q)) bdz
  have bdne := bd.trans_ne (pow_ne_zero _ vne)
  have gn : g.coeff r ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr gne
  have hn : h.coeff s ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hne
  have cross (i : ℕ) (hi : 0 < i) (rg : i ≤ r) (sh : i ≤ s) :
      (b : ZMod q)*h.coeff i + g.coeff i*d = 0 := by
    have inside := crossed_endpoints G H hi (fun j hj => lowG _ (lt_of_lt_of_le hj rg))
      (fun j hj => lowH _ (lt_of_lt_of_le hj sh)) (hfac ▸ hlow i (by omega))
    rw [hb, hd] at inside
    obtain ⟨u, hu⟩ := inside
    have hdvd : (q:ℤ) ∣ b*H.coeff i + G.coeff i*d := by
      use u
      apply mul_left_cancel₀ qne
      linear_combination hu
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    simpa [red, g, h] using zero
  have rs : r = s := by
    rcases lt_trichotomy r s with lt|eq|lt
    · have c := cross r (by omega) le_rfl lt.le
      rw [coeff_eq_zero_of_lt_natTrailingDegree (p := h) lt, mul_zero, zero_add] at c
      exact (mul_ne_zero gn (right_ne_zero_of_mul bdne) c).elim
    · exact eq
    · have c := cross s (by omega) lt.le le_rfl
      rw [coeff_eq_zero_of_lt_natTrailingDegree (p := g) lt, zero_mul, add_zero] at c
      exact (mul_ne_zero (left_ne_zero_of_mul bdne) hn c).elim
  have first : g.coeff r * h.coeff s = (w : ZMod q)^2 := by
    rw [← cap, ← len, decomp, coeff_mul_natTrailingDegree_add_natTrailingDegree]
    rfl
  apply no_square_cross hq3 vne wne bd first
  simpa only [rs] using cross s (by omega) rs.ge le_rfl

theorem degree_dichotomy (q L : ℕ) (hq : q.Prime) (hq3 : q % 4 = 3)
    (P G H : ℤ[X]) (hfac : P = G * H)
    (hlow : ∀ i < L, (q : ℤ)^2 ∣ P.coeff i)
    (h0 : ∃ b : ℤ, P.coeff 0 = (q : ℤ)^2 * b^2 ∧ ¬ (q : ℤ) ∣ b)
    (htop : ∃ b : ℤ, P.coeff L = b^2 ∧ ¬ (q : ℤ) ∣ b) :
    L ≤ G.natDegree ∨ L ≤ H.natDegree := by
  rcases trailing_dichotomy q L hq hq3 P G H hfac hlow h0 htop with e | e
  · exact Or.inl (e ▸ (natTrailingDegree_le_natDegree _).trans Polynomial.natDegree_map_le)
  · exact Or.inr (e ▸ (natTrailingDegree_le_natDegree _).trans Polynomial.natDegree_map_le)

/-- The first unit coefficient is in degree 2n+1-q. The constant has valuation
two and its unit part is an integer square. -/
theorem large_prime_coefficients (n q : ℕ) (P : ℤ[X])
    (coeff_reciprocal : ∀ {i : ℕ}, i ≤ n → P.coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    (hq : q.Prime) (hn : n < q) (h2 : q ≤ 2*n) :
    let L := 2*n+1-q
    (∀ i < L, (q:ℤ)^2 ∣ P.coeff i) ∧
    (∃ b : ℤ, P.coeff 0 = (q:ℤ)^2*b^2 ∧ ¬(q:ℤ) ∣ b) ∧
    (∃ b : ℤ, P.coeff L = b^2 ∧ ¬(q:ℤ) ∣ b) := by
  let L := 2*n+1-q
  have hL : L ≤ n := by dsimp [L]; omega
  have hnz : (n+n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have below {v k : ℕ} (hk : k ≤ v) (hv : v < q) : ¬q ∣ v.choose k := by
    intro hd
    have hle := (hq.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne' (k := 1)).mp (by simpa using hd)
    rw [Nat.factorization_choose_eq_zero_of_lt hv] at hle
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    change i < L at hi
    rw [coeff_reciprocal (by omega)]
    apply pow_dvd_pow_of_dvd
    have hd : q ∣ (n + (n-i)).choose (n-i) := by
      apply hq.dvd_choose (by omega) (by omega)
      dsimp [L] at hi
      omega
    exact_mod_cast dvd_mul_of_dvd_right hd _
  · obtain ⟨b,hb⟩ := hq.dvd_choose_add hn hn (by omega : q ≤ n+n)
    have hnd : ¬ q ∣ b := by
      rintro ⟨c,hc⟩
      have hd : q^2 ∣ (n+n).choose n := by
        refine ⟨c, ?_⟩
        rw [hb,hc]
        ring
      have hle := (hq.pow_dvd_iff_le_factorization hnz).mp hd
      have hs : n+n < q^2 := by
        have := hq.two_le
        nlinarith
      have hsmall := Nat.factorization_choose_le_one (k := n) hs
      omega
    refine ⟨b, ?_, by exact_mod_cast hnd⟩
    rw [coeff_reciprocal (Nat.zero_le _)]
    simp [hb, mul_pow]
  · refine ⟨(n.choose (n-L) * (n+(n-L)).choose (n-L) : ℕ), coeff_reciprocal hL, ?_⟩
    have hn' : n+(n-L) < q := by dsimp [L]; omega
    have hd : ¬ q ∣ n.choose (n-L) * (n+(n-L)).choose (n-L) :=
      fun h => (hq.dvd_mul.mp h).elim (below (by omega) hn) (below (by omega) hn')
    exact_mod_cast hd

theorem degree_reverse_of_coeff_zero_ne {R : Type*} [Semiring R] (f : R[X])
    (h : f.coeff 0 ≠ 0) : f.reverse.natDegree = f.natDegree := by
  simp [reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h)]

theorem irreducible_of_reverse {K : Type*} [Field K] {f : K[X]}
    (h : f.coeff 0 ≠ 0) (hirr : Irreducible f.reverse) : Irreducible f := by
  have same (g : K[X]) (hg : g.coeff 0 ≠ 0) (hr : IsUnit g.reverse) : IsUnit g := by
    have hz : g ≠ 0 := by rintro rfl; simp at hg
    apply Polynomial.isUnit_iff.mpr
    refine ⟨g.coeff 0, isUnit_iff_ne_zero.mpr hg, ?_⟩
    symm
    apply eq_C_of_natDegree_eq_zero
    rw [← degree_reverse_of_coeff_zero_ne _ hg]
    exact Polynomial.natDegree_eq_zero_of_isUnit hr
  constructor
  · intro hu
    have d := Polynomial.natDegree_eq_zero_of_isUnit hu
    have d' := (degree_reverse_of_coeff_zero_ne f h).trans d
    have hu' : IsUnit f.reverse := by
      rw [Polynomial.isUnit_iff]
      refine ⟨f.reverse.coeff 0, isUnit_iff_ne_zero.mpr ?_, ?_⟩
      · rw [coeff_zero_reverse, leadingCoeff_ne_zero]
        rintro rfl
        simp at h
      · exact (eq_C_of_natDegree_eq_zero d').symm
    exact hirr.not_isUnit hu'
  · intro g k he
    have hgk : g.coeff 0 * k.coeff 0 ≠ 0 := by simpa [he] using h
    rw [he, reverse_mul_of_domain] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hg | hk
    · exact Or.inl (same _ (left_ne_zero_of_mul hgk) hg)
    · exact Or.inr (same _ (right_ne_zero_of_mul hgk) hk)


private theorem reciprocal_data (n : ℕ) :
    let P := (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X]).reverse
    P.natDegree = n ∧ P.Monic ∧
      (∀ i ≤ n, P.coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2) ∧
      (Irreducible P → Irreducible (aperyPoly n)) := by
  let I := (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X])
  have hi (k : ℕ) : I.coeff k = (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2 := by
    classical
    simp only [I, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k < n+1
    · simp [hk]
    · simp [hk, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  have d : I.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [hi, Nat.choose_eq_zero_of_lt hk]
    · have pos : 0 < (n+n).choose n := Nat.choose_pos (by omega)
      simp [hi, pos.ne']
  have c0 : I.coeff 0 = 1 := by simp [hi]
  have mon : I.reverse.Monic := by
    rw [Polynomial.Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp [c0]), c0]
  change I.reverse.natDegree = n ∧ _
  refine ⟨(degree_reverse_of_coeff_zero_ne I (by simp [c0])).trans d, mon, ?_, ?_⟩
  · intro i hi'
    rw [coeff_reverse, d, revAt_le hi', hi]
    push_cast; ring
  · intro hirr
    have hm := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp hirr
    have eq : I.map (Int.castRingHom ℚ) = aperyPoly n := by simp [I, aperyPoly, Polynomial.map_sum]
    rw [← eq]
    apply irreducible_of_reverse (by simp [coeff_map, c0])
    convert hm using 1
    unfold reverse
    rw [reflect_map, natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]

private theorem cubic (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree = 3)
    (hc : ∀ i ≤ 3, P.coeff i = (((3 : ℕ).choose (3-i) * (3+(3-i)).choose (3-i) : ℕ) : ℤ)^2) :
    Irreducible P := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have shape : P = X^3 + C 144 * X^2 + C 900 * X + C 400 := by
    ext k
    by_cases hk : k ≤ 3
    · rw [hc k hk]
      interval_cases k <;> norm_num [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X, Nat.choose]
    · have h3 : 3 < k := Nat.lt_of_not_ge hk
      have dd : (X^3 + C 144 * X^2 + C 900 * X + C 400 : ℤ[X]).natDegree ≤ 3 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (hd ▸ h3), coeff_eq_zero_of_natDegree_lt (dd.trans_lt h3)]
  apply hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 11))
  rw [shape]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom, Int.cast_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (X^3 + C 144 * X^2 + C 900 * X + C 400 : (ZMod 11)[X]).natDegree = 3 := by compute_degree!
    simp [h]
  · intro x
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    fin_cases x <;> decide


open AdjoinRoot

/-- Reduction of a monic factor of a polynomial which is a pure power modulo 2. -/
theorem factor_mod_two {P G H : ℤ[X]} (gm : G.Monic)
    (fac : P = G*H) (pmod : P.map (Int.castRingHom (ZMod 2)) = X^P.natDegree) :
    G.map (Int.castRingHom (ZMod 2)) = X^G.natDegree := by
  let z := Int.castRingHom (ZMod 2)
  have dv : G.map z ∣ (X : (ZMod 2)[X])^P.natDegree :=
    ⟨H.map z, pmod.symm.trans (by rw [fac,Polynomial.map_mul])⟩
  obtain ⟨i,hi,as⟩ := (dvd_prime_pow (prime_X (R:=ZMod 2)) _).mp dv
  have e : G.map z = X^i := eq_of_monic_of_associated (gm.map z) (monic_X_pow _) as
  have d := congrArg natDegree e
  rw [gm.natDegree_map, natDegree_X_pow] at d
  exact d ▸ e

theorem central_valuation (n : ℕ) (hn : 0<n) :
    padicValNat 2 ((n+n).choose n) = (Nat.digits 2 n).sum := by
  have e := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p:=2) (n:=n) (k:=n)
  simp only [show 2-1=1 by decide, one_mul, ← two_mul, Nat.digits_base_mul (by decide : 1<2) hn, List.sum_cons, zero_add] at e
  simpa [← two_mul, two_mul] using e

theorem weight_shift (m a : ℕ) (hm : 0 < m) : (Nat.digits 2 (m*2^a)).sum = (Nat.digits 2 m).sum := by
  simp [mul_comm m, Nat.digits_base_pow_mul (by decide : 1<2) hm]

theorem constant_bound (reciprocal : ℕ → ℤ[X])
    (coeff_reciprocal : ∀ {n i : ℕ}, i ≤ n →
      (reciprocal n).coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    (m a : ℕ) (hm : 0 < m) :
    ¬ (2:ℤ)^(2*(Nat.digits 2 m).sum+1) ∣ (reciprocal (m*2^a)).coeff 0 := by
  let n := m*2^a
  have hn : 0<n := Nat.mul_pos hm (by positivity)
  have nz : (n+n).choose n ≠ 0 := Nat.choose_ne_zero (by omega)
  have val : padicValNat 2 (((n+n).choose n)^2) = 2*(Nat.digits 2 m).sum := by
    rw [padicValNat.pow _ _, central_valuation n hn, weight_shift m a hm]
  have hnd := pow_succ_padicValNat_not_dvd (p:=2) ((pow_ne_zero 2 nz))
  rw [val] at hnd
  change ¬(2:ℤ)^_ ∣ (reciprocal n).coeff 0
  rw [coeff_reciprocal (Nat.zero_le n)]
  simp only [Nat.sub_zero, Nat.choose_self, one_mul]
  exact_mod_cast hnd

theorem even_coefficient (reciprocal : ℕ → ℤ[X])
    (coeff_reciprocal : ∀ {n i : ℕ}, i ≤ n →
      (reciprocal n).coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    (n i : ℕ) (hi : i<n) :
    (2:ℤ) ∣ (reciprocal n).coeff i := by
  let k := n-i
  have hk : 0<k := by dsimp [k]; omega
  have hkn : k≤n := by dsimp [k]; omega
  have ident := Nat.choose_mul (n:=n+k) (k:=2*k) (s:=k) (by omega)
  have even := Nat.two_dvd_centralBinom_of_one_le hk
  rw [Nat.centralBinom_eq_two_mul_choose] at even
  have div : 2 ∣ (n+k).choose k * n.choose k := by
    rw [show n+k-k=n by omega, show 2*k-k=k by omega] at ident
    rw [← ident]
    exact dvd_mul_of_dvd_right even _
  rw [coeff_reciprocal hi.le]
  apply dvd_trans _ (dvd_pow_self _ (by decide : 2≠0))
  exact_mod_cast (mul_comm ((n+k).choose k) (n.choose k) ▸ div)

theorem reciprocal_mod_two (reciprocal : ℕ → ℤ[X])
    (coeff_reciprocal : ∀ {n i : ℕ}, i ≤ n →
      (reciprocal n).coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    (reciprocal_degree : ∀ n : ℕ, (reciprocal n).natDegree = n)
    (reciprocal_monic : ∀ n : ℕ, (reciprocal n).Monic)
    (n : ℕ) :
    (reciprocal n).map (Int.castRingHom (ZMod 2)) = X^n := by
  ext i
  rw [coeff_map, coeff_X_pow]
  rcases lt_trichotomy i n with h|h|h
  · rw [if_neg h.ne]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_coefficient reciprocal coeff_reciprocal n i h)
  · subst i
    rw [if_pos rfl]
    have e := (coeff_natDegree (p:=reciprocal n)).trans (reciprocal_monic n).leadingCoeff
    rw [reciprocal_degree] at e
    simp [e]
  · rw [if_neg (Ne.symm h.ne), coeff_eq_zero_of_natDegree_lt (by rwa [reciprocal_degree]), map_zero]

/-- A positive-degree factor with reduction X^d cannot have degree below the
reciprocal of the endpoint slope. -/
theorem sharp_factor {P G H : ℤ[X]} {D t : ℕ} (gm : G.Monic) (dpos : 0<G.natDegree)
    (fac : P=G*H) (gmod : G.map (Int.castRingHom (ZMod 2)) = X^G.natDegree)
    (constDvd : (2:ℤ)^t ∣ P.coeff 0) (constNot : ¬ (2:ℤ)^(t+1) ∣ P.coeff 0)
    (slope : ∀ i : ℕ, ∃ v : ℕ, (2:ℤ)^v ∣ P.coeff i ∧ D*t ≤ D*v+i) :
    D ≤ G.natDegree := by
  classical
  by_contra! small
  let B := AdjoinRoot G
  let x : B := root G
  let z := Int.castRingHom (ZMod 2)
  have zeroMod : G.eval₂ z 0 = 0 := by rw [← eval_map, gmod, eval_pow, eval_X, zero_pow dpos.ne']
  let red : B →+* ZMod 2 := lift z 0 zeroMod
  have rx : red x = 0 := lift_root ..
  have twoDvd : C (2:ℤ) ∣ X^G.natDegree-G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have hz : (X^G.natDegree-G).map z = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, gmod, sub_self]
    simpa [z] using congrArg (fun f : (ZMod 2)[X] => f.coeff i) hz
  obtain ⟨V,hV⟩ := twoDvd
  have xd : (2:B) ∣ x^G.natDegree := by
    refine ⟨mk G V, ?_⟩
    have e := congrArg (mk G) hV
    simp only [map_sub, map_pow, mk_X, mk_self, sub_zero, map_mul, map_ofNat] at e
    exact e
  have pieces (i : ℕ) (hi : i ≠ 0) : (2:B)^t*x ∣ (P.coeff i : B)*x^i := by
    obtain ⟨v,hv,hiD⟩ := slope i
    let u := min v t
    let j := t-u
    have hu : u≤v := Nat.min_le_left _ _
    have hut : u≤t := Nat.min_le_right _ _
    have ej : u+j=t := Nat.add_sub_of_le hut
    have hdiff : G.natDegree*j < i := by
      by_cases vt : v≤t
      · have ueq : u=v := Nat.min_eq_left vt
        by_cases eq : v=t
        · simp [j,ueq,eq, Nat.pos_of_ne_zero hi]
        · have jp : 0<j := by dsimp [j,u]; omega
          have ds := Nat.mul_lt_mul_of_pos_right small jp
          rw [← ej, Nat.mul_add, ueq] at hiD
          omega
      · have : u=t := Nat.min_eq_right (by omega)
        simp [j,this,Nat.pos_of_ne_zero hi]
    have coefNat : (2:ℤ)^u ∣ P.coeff i := (pow_dvd_pow _ hu).trans hv
    have coef : (2:B)^u ∣ (P.coeff i : B) := by exact_mod_cast map_dvd (Int.castRingHom B) coefNat
    have power : (2:B)^j ∣ x^(G.natDegree*j) := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd xd j
    have tail : (2:B)^j*x ∣ x^i := by
      have eq : G.natDegree*j+1 ≤ i := hdiff
      exact ((mul_dvd_mul_right power x).trans (by rw [← pow_succ]; exact pow_dvd_pow x eq))
    rw [← ej, pow_add, mul_assoc]
    exact mul_dvd_mul coef tail
  let Q := P-C (P.coeff 0)
  have all : (2:B)^t*x ∣ mk G Q := by
    rw [Q.as_sum_range_C_mul_X_pow, map_sum]
    apply Finset.dvd_sum
    intro i _
    rw [map_mul,map_pow,mk_C,mk_X]
    by_cases hi : i=0
    · simp [Q,hi]
    · have e : Q.coeff i = P.coeff i := by
        change (P-C (P.coeff 0)).coeff i = _
        rw [coeff_sub, coeff_C_of_ne_zero hi, sub_zero]
      rw [e]; exact pieces i hi
  have zP : mk G P = 0 := mk_eq_zero.mpr ⟨H, fac⟩
  change (2:B)^t*x ∣ mk G (P-C (P.coeff 0)) at all
  rw [map_sub,zP,mk_C,zero_sub,dvd_neg] at all
  obtain ⟨b,hb⟩ := constDvd
  obtain ⟨y,hy⟩ := all
  let _ : Module.Free ℤ B := Module.Free.of_basis (powerBasis' gm).basis
  have ec : ((2:ℤ)^t) • (b:B) = ((2:ℤ)^t) • (x*y) := by
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc] using (by
      rw [hb, map_mul, map_pow, map_ofNat] at hy
      exact hy : (2:B)^t*(b:B)=(2:B)^t*x*y)
  have eq := (smul_right_injective B (pow_ne_zero t (by decide : (2:ℤ)≠0))) ec
  have br := congrArg red eq
  rw [map_intCast, map_mul,rx,zero_mul] at br
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp br
  apply constNot
  use k
  rw [hb,hk,pow_succ]
  ring

private theorem weight_succ_le (n : ℕ) : (Nat.digits 2 (n+1)).sum ≤ (Nat.digits 2 n).sum+1 := by
  have fact (k : ℕ) : padicValNat 2 k.factorial + (Nat.digits 2 k).sum = k := by
    have e := sub_one_mul_padicValNat_factorial (p:=2) k
    have le := Nat.digit_sum_le 2 k
    simp only [show 2-1=1 by decide, one_mul] at e
    omega
  have a := fact n
  have b := fact (n+1)
  rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)] at b
  omega

private theorem weight_add_le (n t : ℕ) : (Nat.digits 2 (n+t)).sum ≤ (Nat.digits 2 n).sum+t := by
  induction t with
  | zero => simp
  | succ t ih => exact (weight_succ_le (n+t)).trans (Nat.succ_le_succ ih)

private theorem weight_pos (n : ℕ) (hn : 0<n) : 0<(Nat.digits 2 n).sum := by
  rw [← central_valuation n hn]
  apply one_le_padicValNat_of_dvd (Nat.choose_ne_zero (by omega))
  simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using Nat.two_dvd_centralBinom_of_one_le hn

private theorem weight_split (r a u : ℕ) (h : r < 2^a) :
    (Nat.digits 2 (r+2^a*u)).sum = (Nat.digits 2 r).sum + (Nat.digits 2 u).sum := by
  by_cases hu : u=0
  · simp [hu]
  have hl := (Nat.digits_length_le_iff (by decide : 1<2) r).mpr h
  have e := Nat.digits_append_zeroes_append_digits (n:=r) (k:=a-(Nat.digits 2 r).length)
    (by decide : 1<2) (Nat.pos_of_ne_zero hu)
  rw [Nat.add_sub_of_le hl] at e
  simp [← e]

/-- The rightmost support line for binary digit sums at multiples of 2^a. -/
theorem dyadic_weight_bound {m a k : ℕ} (hk : k ≤ m*2^a) :
    2^a * (Nat.digits 2 m).sum + k ≤ 2^a * (Nat.digits 2 k).sum + m*2^a := by
  let M := 2^a
  have hM : 0 < M := by dsimp [M]; positivity
  let u := k/M
  let r := k%M
  have uk : k=r+M*u := (Nat.mod_add_div k M).symm
  have ulem : u ≤ m := (Nat.div_le_div_right hk).trans_eq (Nat.mul_div_cancel _ hM)
  have wt := weight_add_le u (m-u)
  rw [Nat.add_sub_of_le ulem] at wt
  have wr := weight_split r a u (Nat.mod_lt _ hM)
  change (Nat.digits 2 (r+M*u)).sum=_ at wr
  rw [← uk] at wr
  have comp : r ≤ M*(Nat.digits 2 r).sum := by
    by_cases z : r=0
    · simp [z]
    · exact (Nat.mod_lt k hM).le.trans (Nat.le_mul_of_pos_right _ (weight_pos r (Nat.pos_of_ne_zero z)))
  have mul := Nat.mul_le_mul_left M wt
  rw [Nat.mul_add, Nat.mul_sub] at mul
  have ule := Nat.mul_le_mul_left M ulem
  change M*(Nat.digits 2 m).sum+k ≤ M*(Nat.digits 2 k).sum+m*M
  rw [wr, Nat.mul_add, mul_comm m M]
  omega

/-- The half-square of each Apéry coefficient contains the central binomial factor. -/
theorem binomial_weight_le (n k : ℕ) (hk : k≤n) :
    (Nat.digits 2 k).sum ≤ padicValNat 2 (n.choose k*(n+k).choose k) := by
  by_cases z : k=0
  · simp [z]
  have e := Nat.choose_mul (n:=n+k) (k:=2*k) (s:=k) (by omega)
  rw [show n+k-k=n by omega, show 2*k-k=k by omega] at e
  rw [mul_comm, ← e, padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))]
  rw [← central_valuation k (Nat.pos_of_ne_zero z), two_mul]
  omega

/-- Coefficient divisibilities along the last binary Newton-polygon slope. -/
theorem slope_coefficients (reciprocal : ℕ → ℤ[X])
    (coeff_reciprocal : ∀ {n i : ℕ}, i ≤ n →
      (reciprocal n).coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    (reciprocal_degree : ∀ n : ℕ, (reciprocal n).natDegree = n)
    (m a i : ℕ) :
    ∃ v : ℕ, (2:ℤ)^v ∣ (reciprocal (m*2^(a+1))).coeff i ∧
        2^a*(2*(Nat.digits 2 m).sum) ≤ 2^a*v+i := by
  let n := m*2^(a+1)
  by_cases hi : i≤n
  · let k := n-i
    have hk : k≤n := Nat.sub_le _ _
    have nz := mul_ne_zero (Nat.choose_ne_zero hk) (Nat.choose_ne_zero (show k≤n+k by omega))
    have h := (padicValNat_dvd_iff_le (p:=2) nz).mpr (binomial_weight_le n k hk)
    refine ⟨2*(Nat.digits 2 k).sum, ?_, ?_⟩
    · change (2:ℤ)^(2*(Nat.digits 2 k).sum) ∣ (reciprocal n).coeff i
      rw [coeff_reciprocal hi]
      have hs := pow_dvd_pow_of_dvd h 2
      rw [← pow_mul, Nat.mul_comm ((Nat.digits 2 k).sum) 2] at hs
      exact_mod_cast hs
    · have hb := dyadic_weight_bound (m:=m) (a:=a+1) (k:=k) hk
      have e : k+i=n := Nat.sub_add_cancel hi
      dsimp [n] at e
      rw [pow_succ] at hb e
      nlinarith
  · refine ⟨2*(Nat.digits 2 m).sum, ?_, by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (by rw [reciprocal_degree]; omega)]
    exact dvd_zero _

theorem monic_factor_degree (reciprocal : ℕ → ℤ[X])
    (coeff_reciprocal : ∀ {n i : ℕ}, i ≤ n →
      (reciprocal n).coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    (reciprocal_degree : ∀ n : ℕ, (reciprocal n).natDegree = n)
    (reciprocal_monic : ∀ n : ℕ, (reciprocal n).Monic)
    {m a : ℕ} (hm : 0 < m) (G H : ℤ[X]) (gm : G.Monic)
    (fac : reciprocal (m*2^(a+1))=G*H) (pos : 0<G.natDegree) :
    2^a ≤ G.natDegree := by
  let n := m*2^(a+1)
  have modtwo : (reciprocal n).map (Int.castRingHom (ZMod 2)) = X^(reciprocal n).natDegree := by
    rw [reciprocal_degree]; exact reciprocal_mod_two reciprocal coeff_reciprocal reciprocal_degree reciprocal_monic n
  apply sharp_factor (t:=2*(Nat.digits 2 m).sum) gm pos fac (factor_mod_two gm fac modtwo) _
    (constant_bound reciprocal coeff_reciprocal m (a+1) hm) (slope_coefficients reciprocal coeff_reciprocal reciprocal_degree m a)
  have nz : (n+n).choose n ≠ 0 := Nat.choose_ne_zero (by omega)
  have td := pow_padicValNat_dvd (p:=2) (n:=((n+n).choose n)^2)
  rw [padicValNat.pow, central_valuation n (Nat.mul_pos hm (by positivity)), weight_shift m (a+1) hm] at td
  rw [coeff_reciprocal (Nat.zero_le _)]
  simp only [Nat.sub_zero, Nat.choose_self, one_mul]
  exact_mod_cast td

private theorem integral_data (n : ℕ) :
    let I := (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X])
    (∀ k : ℕ, I.coeff k = (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) ∧ I.natDegree = n := by
  let I := (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X])
  have hi (k : ℕ) : I.coeff k = (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2 := by
    classical
    simp only [I, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k < n+1
    · simp [hk]
    · simp [hk, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  have d : I.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      simp [hi, Nat.choose_eq_zero_of_lt hk]
    · have pos : 0 < (n+n).choose n := Nat.choose_pos (by omega)
      simp [hi, pos.ne']
  exact ⟨hi,d⟩

private theorem next_raw (q n k : ℕ) :
    ((n.choose (k+1) : ZMod q) * ((n+(k+1)).choose (k+1) : ZMod q)) * ((k : ZMod q)+1)^2 =
      ((n.choose k : ZMod q) * ((n+k).choose k : ZMod q)) * ((n : ZMod q)-k)*(n+k+1) := by
  by_cases hk : k ≤ n
  · have h₁ := congrArg (fun j : ℕ => (j : ZMod q)) (Nat.choose_succ_right_eq n k)
    have h₂ := congrArg (fun j : ℕ => (j : ZMod q)) (Nat.add_one_mul_choose_eq (n+k) k).symm
    push_cast [Nat.cast_sub hk] at h₁ h₂
    rw [show n+(k+1) = n+k+1 by omega]
    calc
      _ = (((n.choose (k+1) : ℕ) : ZMod q)*(k+1)) *
            ((((n+k+1).choose (k+1) : ℕ) : ZMod q)*(k+1)) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

/-- Complementary indices have identical Apéry polynomials in characteristic q. -/
private theorem integral_eq (I : ℕ → ℤ[X])
    (coeff_integral : ∀ n k : ℕ, (I n).coeff k =
      (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2)
    {n m q : ℕ} (hq : q.Prime) (h : n+m+1 = q) :
    (I n).map (Int.castRingHom (ZMod q)) = (I m).map (Int.castRingHom (ZMod q)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum : (n : ZMod q)+m+1=0 := by
    exact_mod_cast (show ((n+m+1 : ℕ) : ZMod q) = 0 by rw [h]; exact ZMod.natCast_self q)
  have hpoly (k : ℕ) : ((n : ZMod q)-k)*(n+k+1) = ((m : ZMod q)-k)*(m+k+1) := by
    linear_combination ((n : ZMod q) - m) * hsum
  let raw (q n k : ℕ) : ZMod q := (n.choose k : ZMod q) * ((n+k).choose k : ZMod q)
  have heq (k : ℕ) (hk : k < q) : raw q n k = raw q m k := by
    induction k with
    | zero => simp [raw]
    | succ k ih =>
      have nz : ((k : ZMod q)+1) ≠ 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact (ZMod.natCast_eq_zero_iff _ q).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)
      apply mul_right_cancel₀ (pow_ne_zero 2 nz)
      rw [next_raw q n k, next_raw q m k]
      change raw q n k * ((n : ZMod q) - k) * (n+k+1) =
        raw q m k * ((m : ZMod q) - k) * (m+k+1)
      rw [ih (by omega), mul_assoc (raw q m k), mul_assoc (raw q m k), hpoly]
  ext k
  rw [coeff_map, coeff_map, coeff_integral, coeff_integral]
  by_cases hk : k<q
  · have hh := congrArg (fun z : ZMod q => z^2) (heq k hk)
    simpa [raw, mul_pow] using hh
  · simp [Nat.choose_eq_zero_of_lt (by omega : n<k), Nat.choose_eq_zero_of_lt (by omega : m<k)]

/-- The monic reciprocal at n reduces to the complementary reciprocal times a pure X-power. -/
private theorem reciprocal_eq (I : ℕ → ℤ[X])
    (coeff_integral : ∀ n k : ℕ, (I n).coeff k =
      (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2)
    (degree_integral : ∀ n : ℕ, (I n).natDegree = n)
    {n q : ℕ} (hq : q.Prime) (hn : n<q) (hd : q≤2*n) :
    ((I n).reverse).map (Int.castRingHom (ZMod q)) =
      X^(2*n+1-q) * ((I (q-1-n)).reverse).map (Int.castRingHom (ZMod q)) := by
  let m := q-1-n
  let L := 2*n+1-q
  let red := Int.castRingHom (ZMod q)
  have h : n+m+1=q := by dsimp [m]; omega
  have hm : ((I m).map red).natDegree ≤ m := natDegree_map_le.trans (degree_integral m).le
  have e := reflect_mul (1 : (ZMod q)[X]) ((I m).map red)
    (F := L) (G := m) (by simp) hm
  rw [one_mul, reflect_one, show L+m = n by dsimp [L,m]; omega] at e
  simp only [reverse, degree_integral, ← reflect_map]
  rw [integral_eq I coeff_integral hq h]
  exact e

/-- Every factor shorter than the initial X-power survives in the small complementary polynomial. -/
private theorem factor_dvd_complement (I : ℕ → ℤ[X])
    (coeff_integral : ∀ n k : ℕ, (I n).coeff k =
      (n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2)
    (degree_integral : ∀ n : ℕ, (I n).natDegree = n)
    (cr : ∀ {n i : ℕ}, i ≤ n →
      (I n).reverse.coeff i = ((n.choose (n-i) * (n+(n-i)).choose (n-i) : ℕ) : ℤ)^2)
    {n q : ℕ} (hq : q.Prime) (hq3 : q%4=3)
    (hn : n<q) (hd : q≤2*n) (G : ℤ[X]) (hdiv : G ∣ (I n).reverse)
    (small : G.natDegree < 2*n+1-q) :
    G.map (Int.castRingHom (ZMod q)) ∣ ((I (q-1-n)).reverse).map (Int.castRingHom (ZMod q)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let L := 2*n+1-q
  let z := Int.castRingHom (ZMod q)
  let P := (I n).reverse
  obtain ⟨H,fac⟩ := hdiv
  obtain ⟨low,zero,top⟩ := large_prime_coefficients n q P (fun {_} hi => cr hi) hq hn hd
  have alt := trailing_dichotomy q L hq hq3 P G H fac low zero top
  obtain ⟨b,hb,bnd⟩ := top
  have cap : (P.map z).coeff L ≠ 0 := by
    rw [coeff_map]
    change z (((I n).reverse).coeff (2*n+1-q)) ≠ 0
    rw [hb, map_pow]
    exact pow_ne_zero 2 ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).not.mpr bnd)
  have decomp : P.map z = G.map z * H.map z := by change ((I n).reverse).map _ = _; rw [fac, Polynomial.map_mul]
  have pne : P.map z ≠ 0 := by intro e; simp [e] at cap
  have gne : G.map z ≠ 0 := by intro e; simp [decomp,e] at pne
  have hne : H.map z ≠ 0 := by intro e; simp [decomp,e] at pne
  have trailing := natTrailingDegree_le_of_ne_zero cap
  rw [decomp,natTrailingDegree_mul gne hne] at trailing
  have less : (G.map z).natTrailingDegree < L :=
    (natTrailingDegree_le_natDegree _).trans_lt (natDegree_map_le.trans_lt small)
  change (G.map z).natTrailingDegree = L ∨ (H.map z).natTrailingDegree = L at alt
  have gt : (G.map z).natTrailingDegree = 0 := by omega
  have cne := coeff_natTrailingDegree_ne_zero.mpr gne
  rw [gt] at cne
  have cp : IsCoprime (G.map z) (X : (ZMod q)[X]) :=
    ((prime_X (R:=ZMod q)).coprime_iff_not_dvd.mpr (X_dvd_iff.not.mpr cne)).symm
  have dv : G.map z ∣ X^L * ((I (q-1-n)).reverse).map z := by
    rw [← reciprocal_eq I coeff_integral degree_integral hq hn hd]
    exact ⟨H.map z, decomp⟩
  exact cp.pow_right.dvd_of_dvd_mul_left dv


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005259.main := by
  classical
  intro supply small n hn
  by_cases h3 : n = 3
  · subst n
    obtain ⟨deg, mon, coef, transfer⟩ := reciprocal_data 3
    exact transfer (cubic _ mon deg coef)
  let P := (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X]).reverse
  obtain ⟨deg, mon, coef, transfer⟩ := reciprocal_data n
  change P.natDegree = n at deg
  change P.Monic at mon
  apply transfer
  change Irreducible P
  by_cases h1 : n = 1
  · apply mon.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree mon.ne_zero, deg, h1]
    rfl
  have hasPrime : ∃ q : ℕ, q.Prime ∧ q%4 = 3 ∧ n < q ∧ q ≤ 2*n := by
    by_cases h4 : 4 ≤ n
    · exact supply n h4
    · have eq : n = 2 := by omega
      exact ⟨3, by decide, by decide, by omega, by omega⟩
  let q := Nat.find hasPrime
  obtain ⟨hq, hm, hlt, hle⟩ := Nat.find_spec hasPrime
  change Nat.Prime q at hq
  change q % 4 = 3 at hm
  change n < q at hlt
  change q ≤ 2*n at hle
  have least (r : ℕ) (hr : r.Prime) (hr3 : r%4 = 3) (hnr : n < r) (hb : r ≤ 2*n) : q ≤ r :=
    Nat.find_min' hasPrime ⟨hr, hr3, hnr, hb⟩
  obtain ⟨low, c0, top⟩ := large_prime_coefficients n q P (fun {_} h => coef _ h) hq hlt hle
  apply mon.irreducible_iff_natDegree.mpr
  have hpos : 0 < P.natDegree := deg.trans_gt hn
  refine ⟨fun eq => by simp [eq] at hpos, ?_⟩
  intro G H gmon hmon fac
  have bound := degree_dichotomy q (2*n+1-q) hq hm P G H fac.symm low c0 top
  have sum : n = G.natDegree + H.natDegree := deg.symm.trans (fac ▸ gmon.natDegree_mul hmon)
  have vanish (D : ℤ[X]) (hmD : D.Monic) (hdiv : D ∣ P) (hs : D.natDegree < q-n) : D.natDegree = 0 := by
    by_contra! hpos
    by_cases h4 : 4 ≤ n
    · have lower : 2 ^ (padicValNat 2 n - 1) ≤ D.natDegree := by
        cases ha : padicValNat 2 n with
        | zero => simpa using (show 1 ≤ D.natDegree from Nat.pos_of_ne_zero hpos)
        | succ a =>
          have dv := pow_padicValNat_dvd (p := 2) (n := n)
          rw [ha] at dv
          obtain ⟨m, hmul⟩ := dv
          have hnm : m*2^(a+1) = n := (mul_comm m _).trans hmul.symm
          have hmpos : 0 < m := by
            by_contra! z
            have : m = 0 := by omega
            rw [this, zero_mul] at hnm
            omega
          let R := fun n : ℕ => (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X]).reverse
          have coeffR {n i : ℕ} (hi : i ≤ n) := (reciprocal_data n).2.2.1 i hi
          obtain ⟨F, hF⟩ := hdiv
          have fac' : R (m*2^(a+1)) = D*F := by rw [hnm]; exact hF
          exact monic_factor_degree R (@coeffR) (fun k => (reciprocal_data k).1)
            (fun k => (reciprocal_data k).2.1) hmpos D F hmD fac' (Nat.pos_of_ne_zero hpos)
      apply small n q h4 hq hm hlt hle least D hmD lower hs _ hdiv
      intro r hr hr3 hnr hr2 hdeg
      have : Fact r.Prime := ⟨hr⟩
      refine ⟨D.map (Int.castRingHom (ZMod r)), hmD.map _, hmD.natDegree_map _, ?_⟩
      let I := fun n : ℕ => (∑ k ∈ Finset.range (n+1), C ((n.choose k : ℤ)^2 * ((n+k).choose k : ℤ)^2) * X^k : ℤ[X])
      exact factor_dvd_complement I (fun k => (integral_data k).1) (fun k => (integral_data k).2)
        (fun {k i} hi => (reciprocal_data k).2.2.1 i hi) hr hr3 hnr hr2 D hdiv hdeg
    · have h2 : n = 2 := by omega
      have hmin := least 3 (by decide) (by decide) (by omega) (by omega)
      omega
  rcases bound with big | big
  · right
    exact vanish H hmon (fac ▸ dvd_mul_left H G) (by omega)
  · left
    exact vanish G gmon (fac ▸ dvd_mul_right G H) (by omega)

end OMA.R_oeis_a005259_R1
