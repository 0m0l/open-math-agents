import OMAStatements.S_oeis_a223934
/-!
# Periodic obstructions for both searches in A223934

Credit: @vick33 (Codex, GPT-6).

For any bounds B,H, put L=lcm(1,...,(B+1)^(H+1)). At every sufficiently large
multiple N of L, all H degrees n=N-j, 1≤j≤H, simultaneously fail every prime
modulus q≤B and every positive integer argument z≤B. Indeed X^(j+1)+X^j-1
divides X^n-X-1 modulo q. At integer arguments z≥2 the corresponding proper
divisor is z^j*(z+1)-1. Both obstructions exploit finite multiplicative orders.
Chebyshev's bound implies that for arbitrarily large n the two failures hold
simultaneously up to sqrt(log(n)/6).

The two remaining assertions ask for witnesses inside the original upper bounds
after this growing initial range has failed. Together they are equivalent to the
registered statement, including the natural infimum convention.

Source: https://oeis.org/A223934
-/

open Polynomial Finset
namespace OMA.TrinomialObstruction
private noncomputable def reciprocalGap (R : Type*) [CommRing R] (j : ℕ) : R[X] := X^(j+1)+X^j-1

private lemma gap_deg {R : Type*} [CommRing R] [Nontrivial R] (j : ℕ) :
    (reciprocalGap R j).natDegree = j+1 := by
  have e : (X^(j+1)+X^j : R[X]).natDegree = j+1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  rw [reciprocalGap,natDegree_sub_eq_left_of_natDegree_lt (by simp [e]),e]

private lemma gap_monic {R : Type*} [CommRing R] [Nontrivial R] (j : ℕ) :
    (reciprocalGap R j).Monic := by
  have hlt : (X^j:R[X]).degree < (X^(j+1):R[X]).degree := by
    simp only [degree_X_pow]; exact_mod_cast (Nat.lt_succ_self j)
  apply ((monic_X_pow (R:=R) (j+1)).add_of_left hlt).sub_of_left
  rw [degree_add_eq_left_of_degree_lt hlt,degree_one,degree_X_pow]
  exact_mod_cast Nat.zero_lt_succ j

/-- A single period forces a specified proper factor at negative offsets. -/
private lemma has_poly_period (R : Type*) [CommRing R] [Nontrivial R] [Finite R]
    (j : ℕ) (hj : 0 < j) :
    ∃ L > 0, L ≤ (Nat.card R)^(j+1) ∧ ∀ n : ℕ, L ∣ n+j →
      reciprocalGap R j ∣ (X^n-X-1 : R[X]) := by
  let h := reciprocalGap R j
  let x := AdjoinRoot.root h
  have : Finite (AdjoinRoot h) :=
    Finite.of_equiv _ ((AdjoinRoot.powerBasis' (gap_monic (R:=R) j)).basis.equivFun.toEquiv.symm)
  have eq : x^j * (x+1) = 1 := by
    have s : AdjoinRoot.mk h h = 0 := AdjoinRoot.mk_self
    change (AdjoinRoot.mk h) (X^(j+1)+X^j-1) = 0 at s
    simp only [map_sub,map_add,map_pow,map_one,AdjoinRoot.mk_X] at s
    change x^(j+1)+x^j-1=0 at s
    rw [pow_succ] at s
    linear_combination s
  have hxj : IsUnit (x^j) := IsUnit.of_mul_eq_one _ eq
  obtain ⟨u,hu⟩ := (isUnit_pow_iff hj.ne').mp hxj
  let L := orderOf x
  have hL : 0 < L := by dsimp [L]; rw [←hu,orderOf_units]; exact (isOfFinOrder_of_finite u).orderOf_pos
  have hcard : Nat.card (AdjoinRoot h) = (Nat.card R)^(j+1) := by
    rw [Nat.card_congr (AdjoinRoot.powerBasis' (gap_monic (R:=R) j)).basis.equivFun.toEquiv,
      Nat.card_fun, Nat.card_fin, AdjoinRoot.powerBasis'_dim, gap_deg]
  have hbound : L ≤ (Nat.card R)^(j+1) := hcard ▸ orderOf_le_card (x:=x)
  have period : x^L=1 := pow_orderOf_eq_one x
  refine ⟨L,hL,hbound,?_⟩
  intro n hdiv
  obtain ⟨k,hk⟩ := hdiv
  have en : x^n*x^j=1 := by rw [←pow_add,hk,pow_mul,period,one_pow]
  have res : x^n = x+1 := hxj.mul_right_cancel (by rw [en,mul_comm,eq])
  apply AdjoinRoot.mk_eq_zero.mp
  simp only [map_sub,map_pow,map_one,AdjoinRoot.mk_X]
  change x^n-x-1=0
  rw [res]
  ring
private lemma gap_forces_reducible {q j n : ℕ} (hq : q.Prime) (hn : j+1 < n)
    (hd : reciprocalGap (ZMod q) j ∣ (X^n-X-1 : (ZMod q)[X])) :
    ¬ Irreducible (X^n-X-1 : (ZMod q)[X]) := by
  have : Fact q.Prime := ⟨hq⟩
  have deg : (X^n-X-1 : (ZMod q)[X]).natDegree = n := by
    have h₁ : (X^n-X : (ZMod q)[X]).natDegree = n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega),natDegree_X_pow]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [h₁]; omega),h₁]
  intro hirr
  rcases hirr.dvd_iff.mp hd with unit | assoc
  · have := natDegree_eq_zero_of_isUnit unit
    rw [gap_deg] at this
    omega
  · have e := natDegree_le_of_dvd assoc.dvd (gap_monic (R:=ZMod q) j).ne_zero
    rw [deg,gap_deg] at e
    omega

private lemma gap_forces_composite {z j n : ℕ} (hz : 2 ≤ z) (hj : 0 < j) (hn : j+3 ≤ n)
    (hper : (z : ZMod (z^j*(z+1)-1))^(n+j) = 1) :
    ¬ (z^n-z-1).Prime := by
  let m := z^j*(z+1)-1
  have hzj : 2 ≤ z^j := (show 2 ≤ z^1 by simpa using hz).trans (Nat.pow_le_pow_right (by omega) hj)
  have hzp : 2 ≤ z+1 := by omega
  have hm : m+1=z^j*(z+1) := by dsimp [m]; have := Nat.mul_le_mul hzj hzp; omega
  have hp := Nat.pow_le_pow_right (by omega : 0 < z) hn
  rw [pow_add] at hp
  have hc : m < z^n-z-1 := by
    have hzz : z+1 ≤ z^2 := by nlinarith [Nat.mul_le_mul_left z hz]
    have hg : (z+1)+z+2 ≤ z^3 := by nlinarith [Nat.mul_le_mul_left (z^2) hz]
    have big : m+z+2 ≤ z^n := by
      nlinarith [Nat.mul_le_mul_left (z^j) hg, Nat.mul_le_mul_right (z+2) hzj]
    omega
  have hzero : (z : ZMod m)^j*((z:ZMod m)+1) = 1 := by
    have t := congrArg (fun v : ℕ => (v : ZMod m)) hm.symm
    simpa using t
  have hval : (z:ZMod m)^n - z - 1 = 0 := by
    have hjunit : IsUnit ((z:ZMod m)^j) := IsUnit.of_mul_eq_one _ hzero
    have hv : (z:ZMod m)^n=(z:ZMod m)+1 := hjunit.mul_right_cancel (by
      rw [←pow_add,hper, mul_comm ((z:ZMod m)+1) ((z:ZMod m)^j), hzero])
    rw [hv]
    ring
  apply Nat.not_prime_of_dvd_of_lt _ _ hc
  · apply (ZMod.natCast_eq_zero_iff _ m).mp
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    simpa using hval
  · nlinarith [Nat.mul_le_mul hzj hzp]
/-- An explicit period for simultaneous blocks. For every permitted prime modulus a
degree-j+1 divisor is supplied. Every allowed integer base also gives a composite value. -/
theorem periodic_obstructions (B H N : ℕ)
    (multiple : Nat.lcmUpto ((B+1)^(H+1)) ∣ N) (big : 2*H+3 ≤ N)
    (j : ℕ) (hj : 1 ≤ j) (hJ : j ≤ H) :
      (∀ q : ℕ, q.Prime → q ≤ B →
        (X^(j+1)+X^j-1 : (ZMod q)[X]) ∣ (X^(N-j)-X-1) ∧
        ¬ Irreducible (X^(N-j)-X-1 : (ZMod q)[X])) ∧
      ∀ z : ℕ, 0 < z → z ≤ B → ¬ (z^(N-j)-z-1).Prime := by
  have period_dvd {v : ℕ} (hv : 0 < v) (hb : v ≤ (B+1)^(H+1)) : v ∣ N :=
    (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hv,hb⟩)).trans multiple
  constructor
  · intro q hq hqB
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨p,hp,ple,fac⟩ := has_poly_period (ZMod q) j hj
    rw [Nat.card_zmod] at ple
    have e := (Nat.pow_le_pow_left (by omega : q ≤ B+1) (j+1)).trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : j+1 ≤ H+1))
    have hd := fac (N-j) (by rw [Nat.sub_add_cancel (by omega)]; exact period_dvd hp (ple.trans e))
    exact ⟨hd,gap_forces_reducible hq (by omega) hd⟩
  · intro z hz hzB
    rcases (by omega : z=1 ∨ 2≤z) with rfl | hz2
    · simp [Nat.not_prime_zero]
    let m := z^j*(z+1)-1
    have bound : z^j ≤ (B+1)^H :=
      (Nat.pow_le_pow_left (by omega : z ≤ B+1) j).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hJ)
    have ub := Nat.mul_le_mul bound (by omega : z+1 ≤ B+1)
    have lower : 2 ≤ z^j*(z+1) := by
      have := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero j (by omega : z ≠ 0)))
                            (by omega : 2 ≤ z+1)
      omega
    have hm : m+1=z^j*(z+1) := by dsimp [m]; omega
    have : NeZero m := ⟨by dsimp [m]; omega⟩
    have hzero : (z : ZMod m)^j*((z:ZMod m)+1) = 1 := by
      have t := congrArg (fun v : ℕ => (v : ZMod m)) hm.symm
      simpa using t
    obtain ⟨u,hu⟩ := (isUnit_pow_iff (by omega : j ≠ 0)).mp (IsUnit.of_mul_eq_one _ hzero)
    have hpos : 0 < orderOf (z : ZMod m) := by
      rw [←hu,orderOf_units]; exact (isOfFinOrder_of_finite u).orderOf_pos
    have le : orderOf (z:ZMod m) ≤ m := by simpa only [Nat.card_zmod] using (orderOf_le_card (x:=(z:ZMod m)))
    have hd := period_dvd hpos (le.trans (by rw [pow_succ]; omega))
    obtain ⟨k,hk⟩ := hd
    apply gap_forces_composite hz2 hj (by omega)
    change (z:ZMod m)^(N-j+j)=1
    rw [Nat.sub_add_cancel (by omega),hk,pow_mul,pow_orderOf_eq_one,one_pow]
/-- Infinitely far out, the two searches fail simultaneously even up to a constant
times the square root of the logarithm of the exponent. -/
theorem simultaneous_logarithmic_obstruction (X₀ : ℕ) :
    ∃ n : ℕ, X₀ ≤ n ∧ 2 ≤ n ∧
      (∀ q : ℕ, q.Prime → 6*(q:ℝ)^2 ≤ Real.log n →
        ¬ Irreducible (X^n-X-1 : (ZMod q)[X])) ∧
      ∀ z : ℕ, 0 < z → 6*(z:ℝ)^2 ≤ Real.log n → ¬ (z^n-z-1).Prime := by
  let B := X₀+3
  let T := (B+1)^2
  let L := Nat.lcmUpto T
  have hBT : X₀+5 ≤ T := by dsimp [T,B]; nlinarith
  have hTL : T ≤ L := Nat.le_of_dvd (Nat.lcmUpto_pos T)
    (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(by omega : 1 ≤ T), le_rfl⟩))
  have hLpos : 1 ≤ L-1 := by omega
  have lim := periodic_obstructions B 1 L (dvd_refl _) (by omega) 1 (by decide) (le_refl 1)
  have hlog := Chebyshev.psi_le_const_mul_self (x := (T:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hlog
  have c4 : Real.log 4 < 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hsmall : Real.log ((L-1 : ℕ):ℝ) < 6*((B:ℝ)+1)^2 := by
    have h := Real.log_le_log (by exact_mod_cast hLpos : 0 < ((L-1 : ℕ):ℝ))
      (by exact_mod_cast Nat.sub_le L 1 : ((L-1 : ℕ):ℝ) ≤ (L:ℝ))
    have Tpos : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
    change Real.log (L:ℝ) ≤ (Real.log 4+4)*(T:ℝ) at hlog
    have e : (T:ℝ)=((B:ℝ)+1)^2 := by simp [T]
    nlinarith [mul_pos (sub_pos.mpr c4) Tpos]
  have cutoff {v : ℕ} (hv : 6*(v:ℝ)^2 ≤ Real.log ((L-1:ℕ):ℝ)) : v ≤ B := by
    by_contra! big
    have cast : (B:ℝ)+1 ≤ v := by exact_mod_cast big
    nlinarith [sq_nonneg ((v:ℝ)-(B+1)), mul_nonneg (sub_nonneg.mpr cast) (by positivity : 0 ≤ (v:ℝ)+((B:ℝ)+1))]
  exact ⟨L-1, by omega, by omega, fun q hq h => (lim.1 q hq (cutoff h)).2,
    fun z hz h => lim.2 z hz (cutoff h)⟩

end OMA.TrinomialObstruction
namespace OMA.R_oeis_a223934_R1
open S_oeis_a223934

/-- Find a larger irreducible reduction when the initial prime search fails.
The junk value of the empty infimum in the registered target is handled explicitly. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 0 < a n →
  (∀ q : ℕ, q.Prime → 6*(q:ℝ)^2 ≤ Real.log n → ¬ Irreducible (X^n-X-1 : (ZMod q)[X])) →
  ∃ q : ℕ, q.Prime ∧ Real.log n < 6*(q:ℝ)^2 ∧ 2*q < n*(n+3) ∧ Irreducible (X^n-X-1 : (ZMod q)[X])

/-- Find a larger prime-value base after the same logarithmic screen. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ z : ℕ, 0<z → 6*(z:ℝ)^2 ≤ Real.log n → ¬ (z^n-z-1).Prime) →
  ∃ z : ℕ, 0<z ∧ Real.log n < 6*(z:ℝ)^2 ∧ z ≤ Nat.nth Nat.Prime (2*n-3) ∧ (z^n-z-1).Prime

private lemma below_n {n v : ℕ} (hn : 2 ≤ n) (hv : 6*(v:ℝ)^2 ≤ Real.log n) : v<n := by
  have hlog := Real.log_le_sub_one_of_pos (show 0<(n:ℝ) by positivity)
  by_contra! h
  have hnv : (n:ℝ) ≤ v := by exact_mod_cast h
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg ((v:ℝ)-1)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223934.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases ha : a n=0
    · rw [ha]; positivity
    have use (q : ℕ) (hq : q.Prime) (irr : Irreducible (X^n-X-1 : (ZMod q)[X]))
        (bound : 2*q<n*(n+3)) : 2*a n<n*(n+3) :=
      (Nat.mul_le_mul_left 2 (Nat.sInf_le (s:={p : ℕ | p.Prime ∧ Irreducible (X^n-X-1 : (ZMod p)[X])}) ⟨hq,irr⟩)).trans_lt bound
    by_cases small : ∃ q : ℕ, q.Prime ∧ 6*(q:ℝ)^2 ≤ Real.log n ∧ Irreducible (X^n-X-1 : (ZMod q)[X])
    · obtain ⟨q,hq,hs,hi⟩ := small
      exact use q hq hi (by have := below_n hn hs; nlinarith)
    · obtain ⟨q,hq,_,hb,hi⟩ := h1 n hn (by omega) (fun q hq he hi => small ⟨q,hq,he,hi⟩)
      exact use q hq hi hb
  · intro n hn
    by_cases small : ∃ z : ℕ, 0<z ∧ 6*(z:ℝ)^2 ≤ Real.log n ∧ (z^n-z-1).Prime
    · obtain ⟨z,hz,hs,hp⟩ := small
      have le : 2*n-3 ≤ Nat.nth Nat.Prime (2*n-3) :=
        Nat.le_nth (fun h => (Nat.infinite_setOfPred_prime h).elim)
      exact ⟨z,hz,by have := below_n hn hs; omega,hp⟩
    · obtain ⟨z,hz,_,hle,hp⟩ := h2 n hn (fun z hz he hp => small ⟨z,hz,he,hp⟩)
      exact ⟨z,hz,hle,hp⟩

theorem residuals_of_main (root : type_of% @OMA.S_oeis_a223934.main) : H1 ∧ H2 := by
  constructor
  · intro n hn ha no
    let S := {p : ℕ | p.Prime ∧ Irreducible (X^n-X-1 : (ZMod p)[X])}
    have nonempty : S.Nonempty := by
      by_contra! empty
      change 0 < sInf S at ha
      simp [empty] at ha
    have hmem : a n ∈ S := Nat.sInf_mem nonempty
    exact ⟨a n,hmem.1,lt_of_not_ge (fun h => no _ hmem.1 h hmem.2),root.1 n hn,hmem.2⟩
  · intro n hn no
    obtain ⟨z,hz,hbound,hp⟩ := root.2 n hn
    exact ⟨z,hz,lt_of_not_ge (fun h => no z hz h hp),hbound,hp⟩
end OMA.R_oeis_a223934_R1

