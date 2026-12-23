import OMAStatements.S_mo_302181

open Polynomial
namespace Lacunary

private theorem prime_two_mod_three (N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 3 = 2 := by
  have aux : ∀ n : ℕ, n % 3 = 2 → ∃ p, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain ⟨q, hq, j, hj⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      by_cases hq2 : q % 3 = 2
      · exact ⟨q, hq, hq2, j, hj⟩
      have hmod : q % 3 * (j % 3) % 3 = 2 := by
        rw [← Nat.mul_mod, ← hj, hn]
      have hq1 : q % 3 = 1 := by
        have hlt : q % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases h : q % 3 <;> simp_all
      have hj2 : j % 3 = 2 := by simpa [hq1, Nat.mod_mod] using hmod
      have hjn : j < n := by
        have hjpos : 0 < j := by
          by_contra! h
          have : j = 0 := by omega
          simp [this] at hj2
        have := Nat.mul_lt_mul_of_pos_right hq.one_lt hjpos
        rw [one_mul, ← hj] at this
        exact this
      obtain ⟨p, hp, hp2, hpd⟩ := ih j hjn hj2
      exact ⟨p, hp, hp2, hj ▸ dvd_mul_of_dvd_right hpd q⟩
  let n := 3 * N.factorial - 1
  have hn : n % 3 = 2 := by
    dsimp [n]
    have := Nat.factorial_pos N
    omega
  obtain ⟨p, hp, hp2, hpd⟩ := aux n hn
  refine ⟨p, ?_, hp, hp2⟩
  by_contra! h
  have h₁ := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) 3
  have h₂ : p ∣ 3 * N.factorial - n := Nat.dvd_sub h₁ hpd
  have h₃ : 3 * N.factorial - n = 1 := by
    dsimp [n]
    have := Nat.factorial_pos N
    omega
  rw [h₃] at h₂
  exact hp.ne_one (Nat.dvd_one.mp h₂)

variable {p : ℕ} [Fact p.Prime]

private theorem mo_cast_ne (n : ℕ) (hn : 0 < n) (hp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd hn h)

private theorem mo_Dder : derivative ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) = -1 := by
  simp [derivative_X_pow]

private theorem mo_Ddeg (hp : 1 < p) : ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])).natDegree = p := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa using hp

private theorem mo_root_bound {f : ((ZMod p)[X])} (s : Finset (ZMod p)) (hf : f ≠ 0)
    (hs : ∀ x ∈ s, f.eval x = 0) : s.card ≤ f.natDegree := by
  classical
  calc
    s.card ≤ f.roots.toFinset.card := Finset.card_le_card (by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (hs x hx)))
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' _

private theorem mo_zeros {f : ((ZMod p)[X])} (hf : f ≠ 0) :
    (Finset.univ.filter fun x : ZMod p => f.eval x = 0).card ≤ f.natDegree :=
  mo_root_bound _ hf (fun _ hx => (Finset.mem_filter.mp hx).2)

private theorem mo_D_eval (x : ZMod p) : ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])).eval x = 0 := by
  simp [ZMod.pow_card]

private theorem mo_dvd_derivative_prod (s : Multiset (ZMod p)) :
    let F := (s.map fun x => (X - C x : ((ZMod p)[X]))).prod
    F ∣ (X ^ p - X : ((ZMod p)[X])) * derivative F := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    dsimp only at ih
    obtain ⟨q, hq⟩ := ih
    have hx : X - C x ∣ ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) := dvd_iff_isRoot.mpr (mo_D_eval x)
    obtain ⟨r, hr⟩ := hx
    refine ⟨r + q, ?_⟩
    rw [mul_add, show (X ^ p - X : ((ZMod p)[X])) * ((X - C x) * derivative (Multiset.map (fun x => X - C x) s).prod)
      = (X - C x) * ((X ^ p - X : ((ZMod p)[X])) * derivative (Multiset.map (fun x => X - C x) s).prod) by ring, hq]
    rw [hr]
    ring

private theorem mo_dvd_derivative {F : ((ZMod p)[X])} (hs : F.Splits) :
    F ∣ (X ^ p - X : ((ZMod p)[X])) * derivative F := by
  obtain ⟨q, hq⟩ := mo_dvd_derivative_prod F.roots
  refine ⟨q, ?_⟩
  nth_rw 1 2 [hs.eq_prod_roots]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  rw [← mul_assoc, mul_comm (X ^ p - X : ((ZMod p)[X])) (C F.leadingCoeff), mul_assoc, hq]
  ring

private theorem mo_cube_injective (hp : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  intro x y he
  change x ^ 3 = y ^ 3 at he
  by_cases hy : y = 0
  · simpa [hy] using he
  have hx : x ≠ 0 := by
    intro h
    exact hy (by simpa [h, eq_comm] using he)
  have he' : (x / y) ^ 3 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  have he'' := ZMod.pow_card_sub_one_eq_one (div_ne_zero hx hy)
  have hcop : (3 : ℕ).Coprime (p - 1) := by
    apply (Nat.prime_three.coprime_iff_not_dvd).mpr
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    have hp0 := (Fact.out : p.Prime).pos
    omega
  have hh := (pow_gcd_eq_one (a := x / y) (m := 3) (n := p - 1)).mpr ⟨he', he''⟩
  rw [hcop.gcd_eq_one, pow_one] at hh
  exact (div_eq_one_iff_eq hy).mp hh


private theorem mo_deriv_bound (f : ((ZMod p)[X])) (n : ℕ)
    (hf : f.natDegree < 2 * p) (hc : f.coeff p = 0)
    (hd : (derivative f).natDegree ≤ n) : f.natDegree ≤ n + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases hjp : j = p
  · simpa [hjp] using hc
  by_cases hjf : f.natDegree < j
  · exact coeff_eq_zero_of_natDegree_lt hjf
  have hj0 : 0 < j := by omega
  have hjt : j < 2 * p := by omega
  have hcast : (j : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp_all
    have hk1 : k ≠ 1 := by rintro rfl; simp_all
    have := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega
  have hz : (derivative f).coeff (j-1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_derivative, Nat.sub_add_cancel hj0] at hz
  have hcast' : ((j-1 : ℕ) : ZMod p) + 1 = (j : ZMod p) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hj0]
  rw [hcast'] at hz
  exact (mul_eq_zero.mp hz).resolve_right hcast

private theorem mo_const (f : ((ZMod p)[X])) (hf : f.natDegree < p) (hd : derivative f = 0) :
    f = C (f.coeff 0) := by
  have he := expand_contract p hd (Fact.out : p.Prime).ne_zero
  have h := congrArg natDegree he
  rw [natDegree_expand] at h
  apply eq_C_of_natDegree_eq_zero
  by_contra hn
  have hpos : 1 ≤ (contract p f).natDegree := by
    by_contra! hsmall
    rw [show (contract p f).natDegree = 0 by omega, zero_mul] at h
    omega
  have := Nat.mul_le_mul_right p hpos
  omega

private theorem mo_primitive (u : ((ZMod p)[X])) (hu : u.natDegree + 1 < p) :
    ∃ v : ((ZMod p)[X]), v.natDegree ≤ u.natDegree + 1 ∧ derivative v = u := by
  classical
  let v : ((ZMod p)[X]) := ∑ i ∈ Finset.range (u.natDegree + 1),
    monomial (i+1) (u.coeff i / ((i+1 : ℕ) : ZMod p))
  refine ⟨v, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have := Finset.mem_range.mp hi
    exact natDegree_monomial_le _ |>.trans (by omega)
  · ext n
    rw [coeff_derivative]
    have hcast : ((n+1 : ℕ) : ZMod p) = (n : ZMod p) + 1 := Nat.cast_add_one n
    rw [← hcast]
    dsimp [v]
    rw [finsetSum_coeff]
    by_cases hn : n ∈ Finset.range (u.natDegree + 1)
    · rw [Finset.sum_eq_single_of_mem n hn]
      · rw [coeff_monomial_same, div_mul_cancel₀ _ (mo_cast_ne _ (by omega) (by
          have := Finset.mem_range.mp hn
          omega))]
      · intro i hi hin
        rw [coeff_monomial, if_neg (by omega)]
    · have hnc : u.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by
        rw [Finset.mem_range] at hn
        omega)
      rw [hnc, Finset.sum_eq_zero]
      · simp
      · intro i hi
        rw [coeff_monomial, if_neg (by
          have := Finset.mem_range.mp hi
          rw [Finset.mem_range] at hn
          omega)]

-- For split F, its logarithmic derivative has simple poles at field elements.
-- Comparing degrees identifies the polynomial obtained after multiplication by X^p - X.
private theorem mo_log_identity (g h : ((ZMod p)[X])) (d : ℕ)
    (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ 2*d) (hd : 3*d < 2*p)
    (hd' : 2*d < p)
    (hs : (X^(2*p) + g * X^p + h).Splits) :
    ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) * derivative (X^(2*p) + g*X^p + h) =
      derivative g * (X^(2*p) + g*X^p + h) := by
  let F : ((ZMod p)[X]) := X^(2*p) + g * X^p + h
  have hgX : (g * (X : ((ZMod p)[X]))^p + h).natDegree < 2*p := by compute_degree; omega
  have hF : F.natDegree = 2*p := by
    dsimp [F]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by simpa using hgX),
      natDegree_X_pow]
  have hFn : F ≠ 0 := by intro he; simp [he] at hF; omega
  have hp := (Fact.out : p.Prime).one_lt
  have hgd := natDegree_derivative_le (p := g)
  have hhd := natDegree_derivative_le (p := h)
  have hF' : derivative F = derivative g * X^p + derivative h := by
    dsimp [F]
    simp [derivative_mul, derivative_X_pow, Nat.cast_mul]
  obtain ⟨q, hq⟩ := mo_dvd_derivative hs
  change ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) * derivative F = F * q at hq
  have hqdeg : q.natDegree ≤ d := by
    by_cases h0 : q = 0
    · simp [h0]
    · have hb : (((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) * derivative F).natDegree ≤ 2*p+d := by
        rw [hF']
        compute_degree; omega
      rw [hq, natDegree_mul hFn h0, hF] at hb
      omega
  have hhq : (derivative g - q) * (X : ((ZMod p)[X]))^(2*p) =
      (X * derivative g + q*g - derivative h) * X^p + (X * derivative h + q*h) := by
    rw [hF'] at hq
    dsimp [F] at hq
    have hpow : (X : ((ZMod p)[X]))^(2*p) = (X^p)^2 := by rw [Nat.mul_comm, pow_mul]
    rw [hpow] at hq ⊢
    linear_combination hq
  have hqeq : q = derivative g := by
    by_contra hne
    have hneq : derivative g - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hhdeg := congrArg natDegree hhq
    rw [natDegree_mul hneq (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hhdeg
    have hr : ((X * derivative g + q*g - derivative h) * X^p +
        (X * derivative h + q*h) : ((ZMod p)[X])).natDegree < 2*p := by
      compute_degree; omega
    omega
  change ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) * derivative F = derivative g * F
  rw [hq, hqeq, mul_comm]


private theorem mo_small_dvd (A B : ((ZMod p)[X])) (h : B.natDegree < A.natDegree)
    (hd : A ∣ B) : B = 0 := by
  by_contra hn
  exact (not_le_of_gt h) (natDegree_le_of_dvd hd hn)

private theorem mo_cubic_coeff (A a b c e : ((ZMod p)[X])) (hA : A ≠ 0)
    (hb : b.natDegree < A.natDegree) (hc : c.natDegree < A.natDegree)
    (he : e.natDegree < A.natDegree)
    (h : a*A^3+b*A^2+c*A+e=0) : a = 0 ∧ b = 0 := by
  have he0 := mo_small_dvd A e he ⟨-(a*A^2+b*A+c), by linear_combination h⟩
  have h1 : A*(a*A^2+b*A+c) = 0 := by linear_combination h-he0
  have h1 := (mul_eq_zero.mp h1).resolve_left hA
  have hc0 := mo_small_dvd A c hc ⟨-(a*A+b), by linear_combination h1⟩
  have h2 : A*(a*A+b) = 0 := by linear_combination h1-hc0
  have h2 := (mul_eq_zero.mp h2).resolve_left hA
  have hb0 := mo_small_dvd A b hb ⟨-a, by linear_combination h2⟩
  have h3 : a*A=0 := by linear_combination h2-hb0
  exact ⟨(mul_eq_zero.mp h3).resolve_right hA, hb0⟩

-- Differentiating the cubic relation and eliminating its right hand side
-- gives a homogeneous equation for the polynomial obtained by shifting A.
set_option maxHeartbeats 1000000 in
private theorem mo_homogeneous (A a b c q3 q2 q1 q0 w : ((ZMod p)[X])) (m : ℕ)
    (hA : A ≠ 0) (hw : w ≠ 0) (hm : 3*m < A.natDegree)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m)
    (h3 : q3.natDegree ≤ m) (h2 : q2.natDegree ≤ m)
    (h1 : q1.natDegree ≤ m) (h0 : q0.natDegree ≤ m) (hw' : w.natDegree ≤ m)
    (hlin : a * derivative A = b*A+c)
    (hcub : q3*A^3+q2*A^2+q1*A+q0 = w*(X ^ p - X : ((ZMod p)[X]))) :
    a*q3*derivative (3*q3*A+q2) =
      (b*q3+a*derivative q3)*(3*q3*A+q2) := by
  let k := a*w
  let l := a*derivative w
  let i3 := k*derivative q3 + (3*w*b-l)*q3
  let i2 := k*derivative q2 + (2*w*b-l)*q2+3*w*c*q3
  let i1 := k*derivative q1 + (w*b-l)*q1+2*w*c*q2
  let i0 := k*derivative q0-l*q0+w*c*q1+a*w^2
  have hk : k.natDegree ≤ 2*m := by dsimp [k]; compute_degree; omega
  have hl : l.natDegree ≤ 2*m := by
    have := natDegree_derivative_le (p := w)
    dsimp [l]
    compute_degree; omega
  have hd0 := natDegree_derivative_le (p := q0)
  have hd1 := natDegree_derivative_le (p := q1)
  have hd2 := natDegree_derivative_le (p := q2)
  have hi2 : i2.natDegree < A.natDegree := by dsimp [i2]; compute_degree; omega
  have hi1 : i1.natDegree < A.natDegree := by dsimp [i1]; compute_degree; omega
  have hi0 : i0.natDegree < A.natDegree := by dsimp [i0]; compute_degree; omega
  have hder := congrArg derivative hcub
  simp only [derivative_add, derivative_mul, derivative_pow, mo_Dder, Nat.cast_ofNat,
    C_ofNat, show 3-1=2 by decide, show 2-1=1 by decide, pow_one] at hder
  have hi : i3*A^3 + i2*A^2 + i1*A + i0 = 0 := by
    dsimp [i3, i2, i1, i0, k, l]
    linear_combination a*w*hder - a*derivative w*hcub -
      w*(3*q3*A^2+2*q2*A+q1)*hlin
  obtain ⟨hi3, hi2⟩ := mo_cubic_coeff A i3 i2 i1 i0 hA hi2 hi1 hi0 hi
  have hj : w*(a*q3*derivative q2 + 3*c*q3^2 - (b*q3+a*derivative q3)*q2) = 0 := by
    dsimp [i3, i2, k, l] at hi3 hi2
    linear_combination q3*hi2 - q2*hi3
  have hj := (mul_eq_zero.mp hj).resolve_left hw
  simp only [derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add]
  linear_combination hj + 3*q3^2*hlin

private theorem mo_frob_ratio (B Z : ((ZMod p)[X])) (hp : 2 < p)
    (hr : Z * derivative (B^3) = derivative Z * B^3) :
    ∃ Q : ((ZMod p)[X]), p * Q.natDegree ≤ 3*B.natDegree + (p-1)*Z.natDegree ∧
       ∀ x : ZMod p, Z.eval x ≠ 0 → B.eval x ^ 3 = Q.eval x := by
  let F := B^3*Z^(p-1)
  have he : p-1 = p-2+1 := by omega
  have hcast : ((p-1 : ℕ) : ZMod p) = -1 := by
    have hz : ((p-1 : ℕ) : ZMod p)+1 = 0 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    linear_combination hz
  have hd : derivative F = 0 := by
    dsimp [F]
    rw [derivative_mul, derivative_pow Z (p-1), hcast, map_neg, C_1,
      show p-1-1=p-2 by omega, show Z^(p-1)=Z^(p-2)*Z by rw [he, pow_succ]]
    linear_combination Z^(p-2)*hr
  let Q := contract p F
  have hQ : expand (ZMod p) p Q = F := expand_contract p hd (by omega)
  refine ⟨Q, ?_, ?_⟩
  · have hh := congrArg natDegree hQ
    rw [natDegree_expand] at hh
    dsimp [F] at hh
    rw [Nat.mul_comm]
    rw [hh]
    exact natDegree_mul_le.trans (by rw [natDegree_pow, natDegree_pow])
  · intro x hx
    have hh := congrArg (eval x) hQ
    simp [F, expand_eq_comp_X_pow, eval_comp, ZMod.pow_card,
      ZMod.pow_card_sub_one_eq_one hx] at hh
    exact hh.symm


private theorem mo_two_ne (hp : 3 < p) : (2 : ((ZMod p)[X])) ≠ 0 := by
  rw [← C_ofNat]
  exact C_ne_zero.mpr (mo_cast_ne 2 (by decide) (by omega))

private theorem mo_three_ne (hp : 3 < p) : (3 : ((ZMod p)[X])) ≠ 0 := by
  rw [← C_ofNat]
  exact C_ne_zero.mpr (mo_cast_ne 3 (by decide) hp)

set_option maxHeartbeats 1500000 in
private theorem mo_linear (A G H U : ((ZMod p)[X])) (d k : ℕ)
    (hpbig : 10000*k < p) (hk : 5 ≤ k)
    (hd : 3*d ≤ p+3*k) (hdu : 3*k+3 ≤ d)
    (hAd : A.natDegree ≤ d) (hGd : G.natDegree ≤ d)
    (hHd : H.natDegree ≤ 2*d) (hUd : U.natDegree ≤ 3*k)
    (ha : derivative A = G+2)
    (hh : derivative H = A*(G+1)+U)
    (hrel : H*G = (X ^ p - X : ((ZMod p)[X]))*U)
    (hAn : A ≠ 0) (hlow : d ≤ A.natDegree + 3*k) :
    ∃ v E : ((ZMod p)[X]), v.natDegree ≤ 4*k ∧ E.natDegree ≤ 10*k ∧
      (2*H-A^2).natDegree ≤ d+1 ∧ derivative v = U ∧ 3*v*derivative A = U*A+E := by
  let W := 2*H-A^2
  have hp3 : 3 < p := by omega
  have hsix : (6 : ZMod p) ≠ 0 := mo_cast_ne 6 (by decide) (by omega)
  have hW' : derivative W = 2*(U-A) := by
    dsimp [W]
    simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_pow, Nat.cast_ofNat, C_ofNat, show 2-1=1 by decide, pow_one]
    rw [ha, hh]
    ring
  have hWd0 : W.natDegree ≤ 2*d := by
    dsimp [W]
    compute_degree; omega
  have hWd : W.natDegree ≤ d+1 := by
    apply mo_deriv_bound W d (by omega) (coeff_eq_zero_of_natDegree_lt (by omega))
    rw [hW']
    compute_degree; omega
  obtain ⟨v0, hv0, hv0'⟩ := mo_primitive U (by omega)
  let Y : ((ZMod p)[X]) := X^p
  let u0 := (A^3-6*v0*Y).coeff p / (6 : ZMod p)
  let v := v0 + C u0
  have hv : v.natDegree ≤ U.natDegree + 1 := by
    dsimp [v]
    compute_degree; omega
  have hv' : derivative v = U := by simp [v, hv0']
  -- The constant of integration in v cancels the coefficient of X^p in T.
  let T := A^3-6*v*Y
  have hY' : derivative Y = 0 := by simp [Y, derivative_X_pow]
  have hT' : derivative T = 6*A^2-3*W*G-6*X*U := by
    dsimp [T]
    simp only [derivative_sub, derivative_pow, derivative_mul, derivative_ofNat, zero_mul,
      zero_add, Nat.cast_ofNat, C_ofNat, show 3-1=2 by decide, hY', mul_zero, add_zero, ha, hv']
    dsimp [W, Y]
    linear_combination 6*hrel
  have hTc : T.coeff p = 0 := by
    have he : T = A^3-6*v0*Y-(C (6*u0))*Y := by
      dsimp [T, v]
      rw [C_mul, C_ofNat]
      ring
    rw [he, coeff_sub, show Y = (X : ((ZMod p)[X]))^p by rfl, coeff_mul_X_pow', if_pos (le_refl p),
      Nat.sub_self, coeff_C_zero]
    change (A^3-6*v0*X^p).coeff p - 6*((A^3-6*v0*X^p).coeff p / 6) = 0
    apply sub_eq_zero.mpr
    exact ((mul_comm (6 : ZMod p) (_ / 6)).trans (div_mul_cancel₀ _ hsix)).symm
  have hTd0 : T.natDegree < 2*p := by
    dsimp [T, Y]
    compute_degree; omega
  have hTd' : (derivative T).natDegree ≤ 2*d+1 := by
    rw [hT']
    compute_degree; omega
  have hTd : T.natDegree ≤ 2*d+2 := mo_deriv_bound _ _ hTd0 hTc hTd'
  let E := 3*v*derivative A-U*A
  have hE : E*A^2 = v*derivative T-U*T := by
    dsimp [E, T]
    simp only [derivative_sub, derivative_pow, derivative_mul, derivative_ofNat, zero_mul,
      zero_add, Nat.cast_ofNat, C_ofNat, show 3-1=2 by decide, hY', mul_zero, add_zero, hv']
    ring
  have hEd : E.natDegree ≤ 10*k := by
    by_cases h0 : E = 0
    · simp [h0]
    · have hdeg := congrArg natDegree hE
      rw [natDegree_mul h0 (pow_ne_zero _ hAn), natDegree_pow] at hdeg
      have hb : (v*derivative T-U*T).natDegree ≤ 2*A.natDegree+10*k := by
        compute_degree; omega
      omega
  exact ⟨v,E,by omega,hEd,hWd,hv',by dsimp [E]; ring⟩


set_option maxHeartbeats 700000 in
private theorem mo_cubic_impossible (A G H U v R q3 q2 : ((ZMod p)[X])) (d k : ℕ)
    (hpbig : 10000*k < p) (hk : 5 ≤ k) (hpmod : p % 3 = 2)
    (hd : 3*d ≤ p+3*k) (hAd : A.natDegree ≤ d) (hGd : G.natDegree ≤ d)
    (hHd : H.natDegree ≤ 2*d) (hUd : U.natDegree ≤ 3*k)
    (hv : v.natDegree ≤ 4*k) (hR : R.natDegree ≤ 10*k)
    (hq3 : q3.natDegree ≤ 100*k) (hq2 : q2.natDegree ≤ 100*k)
    (hv' : derivative v = U) (hvn : v ≠ 0) (hq3n : q3 ≠ 0)
    (hHn : H ≠ 0) (hGn : G ≠ 0)
    (hrel : H*G = (X ^ p - X : ((ZMod p)[X]))*U)
    (hRrel : 3*v*G=U*A-R)
    (hB : 3*v*q3*derivative (3*q3*A+q2) =
      (U*q3+3*v*derivative q3)*(3*q3*A+q2)) : False := by
  classical
  have hp3 : 3 < p := by omega
  let a := 3*v
  let m := 100*k
  let B := 3*q3*A+q2
  let Z := v*q3^3
  change a*q3*derivative B = (U*q3+a*derivative q3)*B at hB
  have hratio : Z*derivative (B^3) = derivative Z*B^3 := by
    dsimp [Z]
    simp only [derivative_mul, derivative_pow, Nat.cast_ofNat, C_ofNat,
      show 3-1=2 by decide, hv']
    dsimp [a] at hB
    linear_combination q3^2*B^2*hB
  have hZn : Z ≠ 0 := mul_ne_zero hvn (pow_ne_zero _ hq3n)
  have hZd : Z.natDegree ≤ 4*m := by dsimp [Z,m]; compute_degree; omega
  have hBd : B.natDegree ≤ d+m := by dsimp [B]; compute_degree; omega
  obtain ⟨Q,hQ,hQeval⟩ := mo_frob_ratio B Z (by omega) hratio
  have hQd : Q.natDegree ≤ Z.natDegree+2 := by
    apply Nat.le_of_mul_le_mul_left _ (show p > 0 by omega)
    calc
      p*Q.natDegree ≤ 3*B.natDegree+(p-1)*Z.natDegree := hQ
      _ ≤ 2*p+p*Z.natDegree := Nat.add_le_add (by dsimp [m] at hBd; omega)
        (Nat.mul_le_mul_right _ (by omega))
      _ = p*(Z.natDegree+2) := by ring
  let M := 3*q3*R+q2*U
  let T := Q*U^3-M^3
  have hM : M.natDegree ≤ m+10*k := by dsimp [M]; compute_degree; omega
  have hT : T.natDegree ≤ 5*m := by dsimp [T]; compute_degree; (dsimp [m] at hZd hQd hM hq2 hq3 ⊢; omega)
  have hBM : B*U-M = 3*q3*a*G := by
    dsimp [B,M]
    linear_combination -3*q3*hRrel
  -- First count the roots where G vanishes. The cube map then extends
  -- that vanishing to every field element where Z is nonzero.
  have hT0 : T = 0 := by
    by_contra ht
    have hb : (H*Z*T).natDegree < p := by compute_degree; (dsimp [m] at hZd hQd hM hq2 hq3 ⊢; omega)
    have hAll := mo_root_bound (Finset.univ : Finset (ZMod p))
      (mul_ne_zero (mul_ne_zero hHn hZn) ht)
    have hhAll := hAll (by
      intro x _
      simp only [eval_mul]
      by_cases hh0 : H.eval x = 0
      · simp [hh0]
      by_cases hz0 : Z.eval x = 0
      · simp [hz0]
      have hG0 : G.eval x = 0 := by
        have h := congrArg (eval x) hrel
        simp only [eval_mul, mo_D_eval, zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left hh0
      have hMB : B.eval x * U.eval x = M.eval x := by
        have h := congrArg (eval x) hBM
        simp only [eval_sub, eval_mul, hG0, mul_zero] at h
        exact sub_eq_zero.mp h
      have ht0 : T.eval x = 0 := by
        simp only [T, eval_pow, eval_mul, eval_sub, ← hQeval x hz0, ← mul_pow, hMB, sub_self]
      simp [ht0])
    rw [Finset.card_univ,ZMod.card] at hhAll
    omega
  have hall := mo_root_bound (Finset.univ : Finset (ZMod p)) (mul_ne_zero hZn hGn)
  have hcard := hall (by
    intro x _
    rw [eval_mul]
    by_cases hz : Z.eval x = 0
    · simp [hz]
    have h := congrArg (eval x) hT0
    simp only [T, eval_pow, eval_mul, eval_sub, eval_zero, ← hQeval x hz, ← mul_pow] at h
    have hMB := mo_cube_injective hpmod (sub_eq_zero.mp h)
    have h' := congrArg (eval x) hBM
    simp only [eval_sub, eval_mul, hMB, sub_self, eval_ofNat] at h'
    have hz' : v.eval x * q3.eval x^3 ≠ 0 := by simpa [Z] using hz
    have hv' : v.eval x ≠ 0 := fun he => hz' (by simp [he])
    have hq' : q3.eval x ≠ 0 := fun he => hz' (by simp [he])
    have h3 : (3 : ZMod p) ≠ 0 := mo_cast_ne 3 (by decide) hp3
    have ha' : a.eval x ≠ 0 := by simp [a, h3, hv']
    have hg : G.eval x = 0 :=
      (mul_eq_zero.mp h'.symm).resolve_left (mul_ne_zero (mul_ne_zero h3 hq') ha')
    simp [hg])
  rw [Finset.card_univ,ZMod.card] at hcard
  have hb : (Z*G).natDegree < p := by compute_degree; (dsimp [m] at hZd hQd hM hq2 hq3 ⊢; omega)
  omega


set_option maxHeartbeats 750000 in
private theorem mo_nonzero_impossible (A G H U : ((ZMod p)[X])) (d k : ℕ)
    (hpbig : 10000*k < p) (hk : 5 ≤ k) (hpmod : p % 3 = 2)
    (hd : 3*d ≤ p+3*k) (hAd : A.natDegree ≤ d) (hGd : G.natDegree ≤ d)
    (hHd : H.natDegree ≤ 2*d) (hUn : U ≠ 0)
    (ha : derivative A = G+2)
    (hh : derivative H = A*(G+1)+U)
    (hrel : H*G = (X ^ p - X : ((ZMod p)[X]))*U) : False := by
  classical
  have hp3 : 3 < p := by omega
  have h2n := mo_two_ne (p := p) hp3
  have h3n := mo_three_ne (p := p) hp3
  have hDn : ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) ≠ 0 := by
    intro he
    have := mo_Ddeg (p := p) (by omega)
    simp [he] at this
    omega
  have hHG : H*G ≠ 0 := by rw [hrel]; exact mul_ne_zero hDn hUn
  have hHn : H ≠ 0 := fun h => hHG (by simp [h])
  have hGn : G ≠ 0 := fun h => hHG (by simp [h])
  have hdeg := congrArg natDegree hrel
  rw [natDegree_mul hHn hGn, natDegree_mul hDn hUn, mo_Ddeg (by omega)] at hdeg
  have hUd : U.natDegree ≤ 3*k := by omega
  have hGlo : p ≤ 2*d+G.natDegree := by omega
  have hGAd : G.natDegree ≤ A.natDegree := by
    have he : G = derivative A-2 := by rw [ha]; ring
    have := natDegree_derivative_le (p := A)
    rw [he]
    compute_degree; omega
  have hAn : A ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hGAd
    omega
  obtain ⟨v,E,hv,hE,hW,hv',hlin⟩ :=
    mo_linear A G H U d k hpbig hk hd (by omega) hAd hGd hHd hUd ha hh hrel hAn (by omega)
  have hvn : v ≠ 0 := by intro he; simp [he] at hv'; exact hUn hv'.symm
  let R := 6*v-E
  let S := derivative U*R+2*U^2-U*derivative R
  let W := 2*H-A^2
  have hR : R.natDegree ≤ 10*k := by dsimp [R]; compute_degree; omega
  have hUd' := natDegree_derivative_le (p := U)
  have hRd' := natDegree_derivative_le (p := R)
  have hS : S.natDegree ≤ 13*k := by dsimp [S]; compute_degree; omega
  have hRrel : 3*v*G=U*A-R := by rw [ha] at hlin; dsimp [R]; linear_combination hlin
  have hGrel : 3*v*U*derivative G =
      S+G*(3*v*derivative U-2*U^2) := by
    have h := congrArg derivative hRrel
    simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add, ha, hv'] at h
    dsimp [S]
    linear_combination U*h - derivative U*hRrel
  have hHrel : U*H*derivative G+U^2 = G*(H*derivative U-U*derivative H) := by
    have h := congrArg derivative hrel
    simp only [derivative_mul, mo_Dder] at h
    linear_combination U*h - derivative U*hrel
  let K := 3*v*(H*derivative U-U*derivative H)-H*(3*v*derivative U-2*U^2)
  have hK : S*H+3*v*U^2=G*K := by
    dsimp [K]
    linear_combination 3*v*hHrel-H*hGrel
  have hSn : S ≠ 0 := by
    intro hz
    have hdvd : G ∣ 3*v*U^2 := ⟨K, by simpa [hz] using hK⟩
    have hb : (3*v*U^2).natDegree < G.natDegree := by compute_degree; omega
    exact (mul_ne_zero (mul_ne_zero h3n hvn) (pow_ne_zero _ hUn))
      (mo_small_dvd _ _ hb hdvd)
  -- Express 2H - A^2 modulo G with coefficients of bounded degree.
  let L := U^2*S
  let N := -6*v*U^4-S*R^2
  let J := 2*U^2*K-3*v*S*(U*A+R)
  have hL : L.natDegree ≤ 19*k := by dsimp [L]; compute_degree; omega
  have hN : N.natDegree ≤ 33*k := by dsimp [N]; compute_degree; omega
  have hLn : L ≠ 0 := mul_ne_zero (pow_ne_zero _ hUn) hSn
  have hJ : L*W=N+G*J := by
    dsimp [L,W,N,J]
    linear_combination 2*U^2*hK + S*(U*A+R)*hRrel
  have hJd : J.natDegree ≤ 37*k := by
    by_cases h0 : J = 0
    · simp [h0]
    · have hJ' : G*J=L*W-N := by linear_combination -hJ
      have hh := congrArg natDegree hJ'
      rw [natDegree_mul hGn h0] at hh
      have hb : (L*W-N).natDegree ≤ G.natDegree + 37*k := by
        change W.natDegree ≤ d+1 at hW
        compute_degree; omega
      omega
  let a := 3*v
  let q3 := a*L*U
  let q2 := U^2*J-a*L*R
  let q1 := U*(a*N-R*J)-R*U*J
  let q0 := -R*(a*N-R*J)
  let w := 2*a^2*L*U
  let m := 100*k
  have haD : a.natDegree ≤ 4*k := by dsimp [a]; compute_degree; omega
  have haN : a ≠ 0 := mul_ne_zero h3n hvn
  have hq3 : q3.natDegree ≤ m := by dsimp [q3,m]; compute_degree; omega
  have hq2 : q2.natDegree ≤ m := by dsimp [q2,m]; compute_degree; omega
  have hq1 : q1.natDegree ≤ m := by dsimp [q1,m]; compute_degree; omega
  have hq0 : q0.natDegree ≤ m := by dsimp [q0,m]; compute_degree; omega
  have hw : w.natDegree ≤ m := by dsimp [w,m]; compute_degree; omega
  have hq3n : q3 ≠ 0 := mul_ne_zero (mul_ne_zero haN hLn) hUn
  have hwn : w ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2n (pow_ne_zero _ haN)) hLn) hUn
  have hcub : q3*A^3+q2*A^2+q1*A+q0 = w*(X ^ p - X : ((ZMod p)[X])) := by
    dsimp [q3,q2,q1,q0,w]
    change a*G=U*A-R at hRrel
    change L*(2*H-A^2)=N+G*J at hJ
    linear_combination 2*a^2*L*hrel - (2*a*L*H+(U*A-R)*J)*hRrel -
      a*(U*A-R)*hJ
  have hB := mo_homogeneous A a U E q3 q2 q1 q0 w m hAn hwn (by dsimp [m]; omega)
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega)
    hq3 hq2 hq1 hq0 hw hlin hcub
  exact mo_cubic_impossible A G H U v R q3 q2 d k hpbig hk hpmod hd hAd hGd hHd hUd
    hv hR hq3 hq2 hv' hvn hq3n hHn hGn hrel hRrel hB

private theorem mo_linear_pow (t : ZMod p) : (X-C t)^p = (X : ((ZMod p)[X]))^p-C t := by
  rw [sub_pow_char, ← map_pow, ZMod.pow_card]

private theorem mo_constant_case (g h : ((ZMod p)[X])) (hg : g.natDegree < p) (hh : h.natDegree < p)
    (hg' : derivative g = 0) (hh' : derivative h = 0)
    (hs : (X^(2*p)+g*X^p+h).Splits) :
    ∃ t s : ZMod p, X^(2*p)+g*X^p+h = (X-C t)^p*(X-C s)^p := by
  let F : ((ZMod p)[X]) := X^(2*p)+g*X^p+h
  have hp := (Fact.out : p.Prime).pos
  have hb : (g*(X : ((ZMod p)[X]))^p+h).natDegree < 2*p := by compute_degree; omega
  have hdeg : F.natDegree = 2*p := by
    dsimp [F]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (by simpa using hb), natDegree_X_pow]
  have hFn : F ≠ 0 := by intro hz; simp [hz] at hdeg; omega
  have hcard : F.roots.card = 2*p := hs.natDegree_eq_card_roots.symm.trans hdeg
  obtain ⟨t,ht⟩ : ∃ t, t ∈ F.roots := by
    apply Multiset.card_pos_iff_exists_mem.mp
    omega
  let a := g.coeff 0
  let b := h.coeff 0
  have hge : g = C a := mo_const _ hg hg'
  have hhe : h = C b := mo_const _ hh hh'
  have hroot : t^2+a*t+b = 0 := by
    have hr : F.eval t = 0 := (mem_roots hFn).mp ht
    simpa [F, hge, hhe, pow_mul, ZMod.pow_card] using hr
  let s := -a-t
  have hts : t*s = b := by dsimp [s]; linear_combination -hroot
  have hsum : t+s = -a := by dsimp [s]; ring
  refine ⟨t,s,?_⟩
  rw [mo_linear_pow, mo_linear_pow, hge, hhe, show (X : ((ZMod p)[X]))^(2*p) = (X^p)^2 by
    rw [Nat.mul_comm, pow_mul]]
  have ha := congrArg (C : ZMod p →+* ((ZMod p)[X])) hsum
  have hb := congrArg (C : ZMod p →+* ((ZMod p)[X])) hts
  simp only [map_add, map_neg, map_mul] at ha hb
  linear_combination (X : ((ZMod p)[X]))^p*ha-hb

set_option maxHeartbeats 1500000 in
private theorem mo_classify (g h : ((ZMod p)[X])) (d k : ℕ)
    (hpbig : 10000*k < p) (hk : 5 ≤ k) (hpmod : p % 3 = 2)
    (hd : 3*d ≤ p+3*k) (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ 2*d)
    (hs : (X^(2*p)+g*X^p+h).Splits) :
    (X^(2*p)+g*X^p+h = (X ^ p - X : ((ZMod p)[X]))^2) ∨
    (∃ t s : ZMod p, X^(2*p)+g*X^p+h = (X-C t)^p*(X-C s)^p) ∨
    (∃ t : ZMod p, X^(2*p)+g*X^p+h = (X ^ p - X : ((ZMod p)[X]))*(X-C t)^p) := by
  have hp3 : 3 < p := by omega
  let G := derivative g
  let A := 2*X+g
  let H := X^2+X*g+h
  let U := derivative h-(X+g)*G
  let F : ((ZMod p)[X]) := X^(2*p)+g*X^p+h
  let Y : ((ZMod p)[X]) := X^p
  have hpow : (X : ((ZMod p)[X]))^(2*p) = Y^2 := by dsimp [Y]; rw [Nat.mul_comm, pow_mul]
  have hY' : derivative Y = 0 := by simp [Y, derivative_X_pow]
  have hFe : F = (X ^ p - X : ((ZMod p)[X]))^2+A*(X ^ p - X : ((ZMod p)[X]))+H := by
    dsimp only [F,A,H]
    rw [hpow]
    dsimp [Y]
    ring
  have hF' : derivative F = G*Y+derivative h := by
    dsimp only [F]
    rw [hpow]
    change derivative (Y^2+g*Y+h) = G*Y+derivative h
    rw [derivative_add, derivative_add, derivative_mul, derivative_pow Y 2, hY']
    simp [G]
  have hlog := mo_log_identity g h d hg hh (by omega) (by omega) hs
  change ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X]))*derivative F = G*F at hlog
  have hrel : H*G = (X ^ p - X : ((ZMod p)[X]))*U := by
    rw [hF'] at hlog
    change ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X]))*(G*Y+derivative h) = G*(X^(2*p)+g*Y+h) at hlog
    rw [hpow] at hlog
    dsimp only [H,U,Y] at hlog ⊢
    linear_combination -hlog
  have hA' : derivative A = G+2 := by simp [A, G, derivative_mul]; ring
  have hH' : derivative H = A*(G+1)+U := by
    dsimp [H,A,U,G]
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, Nat.cast_ofNat,
      C_ofNat, show 2-1=1 by decide, pow_one]
    ring
  have hDn : ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X])) ≠ 0 := by
    intro he
    have := mo_Ddeg (p := p) (by omega)
    simp [he] at this
    omega
  by_cases hG : G = 0
  · right
    left
    rw [hF', hG, zero_mul, zero_add] at hlog
    have h0 : (X ^ p - X : ((ZMod p)[X]))*derivative h = 0 := by simpa [hG] using hlog
    exact mo_constant_case g h (by omega) (by omega) hG
      ((mul_eq_zero.mp h0).resolve_left hDn) hs
  have hU : U = 0 := by
    by_contra hn
    have hdd : 1 ≤ d := by
      by_contra! hsmall
      have hh0 : g.natDegree = 0 := by omega
      apply hG
      change derivative g = 0
      rw [eq_C_of_natDegree_eq_zero hh0, derivative_C]
    have hAd : A.natDegree ≤ d := by dsimp [A]; compute_degree <;> omega
    have hGd : G.natDegree ≤ d := by
      dsimp [G]
      exact (natDegree_derivative_le (p := g)).trans (by omega)
    have hHd : H.natDegree ≤ 2*d := by dsimp [H]; compute_degree <;> omega
    exact mo_nonzero_impossible A G H U d k hpbig hk hpmod hd hAd hGd hHd hn hA' hH' hrel
  have hH : H = 0 := by
    rw [hU, mul_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hG
  have hcases : A*(G+1) = 0 := by simpa [hH,hU] using hH'.symm
  rcases mul_eq_zero.mp hcases with hA | hG1
  · left
    simpa [hA, hH] using hFe
  · right
    right
    have hder : derivative (g+X) = 0 := by simpa [G] using hG1
    have hgd : (g+X).natDegree < p := by compute_degree <;> omega
    have hc := mo_const (g+X) hgd hder
    let t := -(g+X).coeff 0
    refine ⟨t,?_⟩
    change F = (X ^ p - X : ((ZMod p)[X]))*(X-C t)^p
    rw [hFe,hH,add_zero,mo_linear_pow]
    have hDA : ((X ^ p - X : ((ZMod p)[X])) : ((ZMod p)[X]))+A = X^p-C t := by
      dsimp [A,t]
      rw [map_neg]
      linear_combination hc
    rw [← hDA]
    ring

end Lacunary

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302181.main) := by
  intro he
  obtain ⟨c,hc⟩ := he
  let k := c+5
  obtain ⟨p,hpbig,hp,hmod⟩ := Lacunary.prime_two_mod_three (10000*k)
  have hp2 : p ≠ 2 := by dsimp [k] at hpbig; omega
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,h,hg,hh,hs,h1,h2,h3⟩ := hc p hp hp2
  let d := p/3+k
  have hd : 3*d ≤ p+3*k := by dsimp [d]; omega
  have hgd : g.natDegree ≤ d := by dsimp [d,k]; omega
  have hhd : h.natDegree ≤ 2*d := by dsimp [d,k]; omega
  rcases Lacunary.mo_classify g h d k hpbig (by dsimp [k]; omega) hmod hd hgd hhd hs with
    ha | ⟨t,s,hb⟩ | ⟨t,he⟩
  · exact h1 ha
  · exact h2 t s hb
  · exact h3 t he
