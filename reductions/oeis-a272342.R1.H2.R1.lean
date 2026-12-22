import OMAReductions.R_oeis_a272342_R1

/-!
# Four-bit cubes with leading exponent not divisible by three

Credit: @cheniverse
Source: https://oeis.org/A272342
Target: https://lefttosolve.com/p/oeis-a272342.R1.H2

We reduce the second step of @marbin2050's reduction (#115911).
Write the four positions as 0 < b < c < d. All solutions with d-c < 89
have y = 3. All remaining candidates have d >= 180 and either b <= 4,
or b >= 92 and 3*c < 7*floor(d/3).

* A sieve lifts exponent residues from modulus 3 to modulus 180.
  Every local cube test and the final table are verified in the kernel.
* The low-bit estimate uses the weighted finite difference from our sibling
  proof #269848. Here it is evaluated only modulo powers of two.
* For small d-c, the remaining equations have the form y^3 - A*z^3 = B.
  We treat all four by the same argument in three cubic orders.

Neither of the two unbounded ranges below is assumed to be empty
except as an explicit hypothesis of the reduction.
-/

namespace OMA.R_oeis_a272342_R1_H2_R1
open Finset

/-- A bounded low bit and a large gap between the leading bits. -/
def H1 : Prop := ∀ y b c d : ℕ,
  Odd y → 0 < b → b < c → c < d → 3*b ≤ d → d%3 ≠ 0 →
  89 ≤ d-c → 180 ≤ d → b ≤ 4 →
  y^3 = 1+2^b+2^c+2^d → False

/-- A large low bit, with the third bit strictly below the low-bit bound. -/
def H2 : Prop := ∀ y b c d : ℕ,
  Odd y → 0 < b → b < c → c < d → 3*b ≤ d → d%3 ≠ 0 →
  89 ≤ d-c → 180 ≤ d → 92 ≤ b → 3*c < 7*(d/3) →
  y^3 = 1+2^b+2^c+2^d → False

set_option maxRecDepth 14000 in
set_option maxHeartbeats 24000000 in
lemma filter_exponents (b c t y k : ℕ) (e : y^3 = 1+2^b+2^c+2^t)
    (hb : 0 < b) (hbc : b < c) (hct : c < t) (he : c+k=t) (hd : t%3 ≠ 0) :
    (89 ≤ k ∧ 180 ≤ t ∧ (b ≤ 4 ∨ 92 ≤ b)) ∨
    (1 ≤ k ∧ k ≤ 4 ∧ (88 ≤ b ∨ (b=1 ∧ k=2 ∧ c%180=0) ∨ (b=2 ∧ k=1 ∧ c%180=0) ∨
          (b=1 ∧ k=1 ∧ (c%180=3 ∨ c%180=177)) ∨ (b=3 ∧ k=3 ∧ c%180=1))) := by
  /- The triples store the exponents of the two middle bits and the highest bit. -/
  let Row := ℕ × ℕ × ℕ

  let bits (r : Row) : ℕ := 1 + 2^r.1 + 2^r.2.1 + 2^r.2.2

  let cubeTest (p x : ℕ) : Bool :=
    let u := x % p
    decide (u = 0 ∨ u^((p-1)/3) % p = 1)

  let accepts (ps : List ℕ) (r : Row) : Bool :=
    ps.all (fun p => cubeTest p (bits r))

  let liftRows (m k : ℕ) (ps : List ℕ) (rs : List Row) : List Row :=
    (rs.flatMap fun r => (List.range k).flatMap fun i => (List.range k).flatMap fun j =>
      (List.range k).map fun s =>
        (r.1 + 3*m*i, r.2.1 + 3*m*j, r.2.2 + 3*m*s)).filter (accepts ps)

  let proj (m b c t : ℕ) : Row := (b % (3*m), c % (3*m), t%(3*m))

  have periodic (p m v : ℕ) (h : 2^m % p = 1) (hp : 1 < p) :
      2^v % p = 2^(v%m) % p := by
    have h' : 2^m ≡ 1 [MOD p] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using h
    have he := (h'.pow (v/m)).mul_left (2^(v%m))
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at he
    exact he

  let validFor (m p : ℕ) : Prop :=
    1 < p ∧ 2^(3*m) % p = 1 ∧ ∀ j : Fin p, cubeTest p (j.val^3)

  have accept_true {m b c t y : ℕ} {ps : List ℕ} (e : y^3 = bits (b,c,t))
      (h : ∀ p ∈ ps, validFor m p) : accepts ps (proj m b c t) := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨hp1, hpw, hv⟩ := h p hp
    have hc : bits (proj m b c t) % p = (y%p)^3 % p := by
      rw [← Nat.pow_mod, e]
      unfold proj bits
      dsimp
      have et : 2^t ≡ 2^(t%(3*m)) [MOD p] := periodic p (3*m) t hpw hp1
      have eb : 2^b ≡ 2^(b%(3*m)) [MOD p] := periodic p (3*m) b hpw hp1
      have ec : 2^c ≡ 2^(c%(3*m)) [MOD p] := periodic p (3*m) c hpw hp1
      exact (((eb.add_left 1).add ec).add et).symm
    have hh := hv ⟨y%p, Nat.mod_lt _ (by omega)⟩
    unfold cubeTest at *
    rw [hc]
    exact hh

  have lift_index (x m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
      ∃ j ∈ List.range k, x%(m*k) = x%m + m*j := by
    refine ⟨(x%(m*k))/m, List.mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm k]
      exact Nat.mod_lt _ (by positivity)
    · have he := Nat.mod_add_div (x%(m*k)) m
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m k)] at he
      exact he.symm

  have lift_good {m k b c t y : ℕ} {rs : List Row} {ps : List ℕ}
      (hm : 0 < m) (hk : 0 < k) (e : y^3 = bits (b,c,t))
      (h : ∀ p ∈ ps, validFor (m*k) p) (hr : proj m b c t ∈ rs) :
      proj (m*k) b c t ∈ liftRows m k ps rs := by
    refine List.mem_filter.mpr ⟨?_, accept_true e h⟩
    obtain ⟨i,hi,hb⟩ := lift_index b (3*m) k (by omega) hk
    obtain ⟨j,hj,hc⟩ := lift_index c (3*m) k (by omega) hk
    obtain ⟨s,hs,ht⟩ := lift_index t (3*m) k (by omega) hk
    refine List.mem_flatMap.mpr ⟨_,hr,List.mem_flatMap.mpr
      ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨s,hs,?_⟩⟩⟩⟩
    simp [proj,← Nat.mul_assoc,hb,hc,ht]

  let initial : List Row := (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    (List.range 3).map fun l => (i,j,l)
  let level2 := liftRows 1 2 [7,9] initial
  let level4 := liftRows 2 2 [13] level2
  let level12 := liftRows 4 3 [19,37,73,109] level4
  let level60 := liftRows 12 5 [31,61,151,181,331,631,1321] level12

  have certificate :
      level60.all (fun r =>
        let b := r.1
        let c := r.2.1
        let d := r.2.2
        let k := (d+180-c)%180
        decide (d%3 = 0 ∨ ((b ≤ 4 ∨ 92 ≤ b) ∧
          (¬ (0 < b ∧ b < c ∧ c < d) ∨ k = 1) ∧
          (89 ≤ k ∨ (1 ≤ k ∧ k ≤ 4 ∧
          (b=0 ∨ 88 ≤ b ∨ (b=1 ∧ k=2 ∧ c=0) ∨ (b=2 ∧ k=1 ∧ c=0) ∨
            (b=1 ∧ k=1 ∧ (c=3 ∨ c=177)) ∨ (b=3 ∧ k=3 ∧ c=1))))))) := by
    dsimp only [level60,level12,level4,level2,initial,liftRows,accepts,cubeTest,bits,Row]
    decide +kernel

  change y^3 = bits (b,c,t) at e
  have h : proj 1 b c t ∈ initial := by
    exact List.mem_flatMap.mpr ⟨b%3,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨c%3,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨t%3,List.mem_range.mpr (by omega),by simp [proj]⟩⟩⟩
  have h2 : proj 2 b c t ∈ level2 := lift_good (m:=1) (k:=2) (ps:=[7,9])
    (by decide) (by decide) e (by simp only [List.mem_cons,List.not_mem_nil,or_false]; intro p hp; rcases hp with rfl | rfl <;> (unfold validFor cubeTest; decide +kernel)) h
  have h4 : proj 4 b c t ∈ level4 := lift_good (m:=2) (k:=2) (ps:=[13])
    (by decide) (by decide) e (by simp only [List.mem_singleton]; intro p hp; subst p; (unfold validFor cubeTest; decide +kernel)) h2
  have h12 : proj 12 b c t ∈ level12 := lift_good (m:=4) (k:=3) (ps:=[19,37,73,109])
    (by decide) (by decide) e (by simp only [List.mem_cons,List.not_mem_nil,or_false]; intro p hp; rcases hp with rfl | rfl | rfl | rfl <;> (unfold validFor cubeTest; decide +kernel)) h4
  have h60 : proj 60 b c t ∈ level60 := lift_good (m:=12) (k:=5) (ps:=[31,61,151,181,331,631,1321])
    (by decide) (by decide) e (by simp only [List.mem_cons,List.not_mem_nil,or_false]; intro p hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold validFor cubeTest; decide +kernel)) h12
  have ans := List.all_eq_true.mp certificate _ h60
  have ha := of_decide_eq_true ans
  have hm : (t%180+180-c%180)%180 = k%180 := by omega
  simp only [proj, show 3*60=180 by decide, hm] at ha
  have dd : t%180%3 ≠ 0 := by omega
  obtain ⟨bb,cc,kk⟩ := ha.resolve_left dd
  have hb' : b ≤ 4 ∨ 92 ≤ b := by omega
  by_cases hkg : 89 ≤ k
  · have ht : 180 ≤ t := by
      by_contra! hh
      have hl := Nat.mod_eq_of_lt hh
      have hl' := Nat.mod_eq_of_lt (show b < 180 by omega)
      have hl'' := Nat.mod_eq_of_lt (show c < 180 by omega)
      rw [hl,hl',hl''] at cc
      omega
    exact Or.inl ⟨hkg,ht,hb'⟩
  · rw [Nat.mod_eq_of_lt (by omega : k < 180)] at kk
    right
    omega

lemma root_exists (a : ℝ) (ha : 1 < a) : ∃ z : ℝ, 1 < z ∧ z^3 = a := by
  refine ⟨a ^ ((1:ℝ)/3), Real.one_lt_rpow ha (by norm_num), ?_⟩
  rw [← Real.rpow_mul_natCast (by linarith)]
  norm_num

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 5000 in
lemma low_large (y b c d t : ℕ) (hb : 88 ≤ b) (ht : b ≤ t)
    (hy : 0 < y) (hu : y < 2^(t+1)) (hc : 7*t ≤ 3*c) (hcd : c < d)
    (hd : 2^b ∣ y-1) (h : y^3 = 1+2^b+2^c+2^d) : False := by
  /- The missing exponents form an arithmetic progression of difference three. -/
  let grid (n a i : ℕ) : ℤ := ∏ j ∈ range n, ((a : ℤ) + 3*j - i)

  let coeff (m n a i : ℕ) : ℤ :=
    (-1)^i * (m.choose i : ℤ) * grid n a i

  let form {R : Type} [CommRing R] (m n a : ℕ) (z : R) : R :=
    ∑ i ∈ range (m+1), (coeff m n a i : R) * z^(m-i)

  have grid_next (n a i : ℕ) :
      grid (n+1) a i = grid n (a+3) i * ((a:ℤ)-i) := by
    unfold grid
    rw [prod_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    congr 1
    apply prod_congr rfl
    intro j _
    push_cast
    ring

  have grid_shift (n a i : ℕ) :
      grid n (a+3) (i+1) = grid n (a+2) i := by
    unfold grid
    apply prod_congr rfl
    intro j _
    push_cast
    ring

  have form_zero {R : Type} [CommRing R] (m a : ℕ) (z : R) :
      form m 0 a z = (z-1)^m := by
    rw [show z-1 = -1+z by ring, add_pow]
    unfold form
    apply sum_congr rfl
    intro i _
    simp [coeff, grid]
    ring

  /- Finite differences with one more omitted exponent. -/
  have form_succ {R : Type} [CommRing R] (m n a : ℕ) (z : R) :
      form (m+1) (n+1) a z =
      (a : R) * form (m+1) n (a+3) z + ((m:R)+1) * form m n (a+2) z := by
    unfold form
    rw [Finset.mul_sum, Finset.mul_sum, sum_range_succ', sum_range_succ' _ (m+1)]
    rw [add_right_comm _ _ (∑ i ∈ range (m+1), ((m:R)+1) * _), ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      have e : ((m:R)+1) * m.choose i =
          ((m+1).choose (i+1) : R) * ((i:R)+1) := by
        have hc := congrArg (fun v : ℕ => (v:R)) (Nat.add_one_mul_choose_eq m i)
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc
      simp only [coeff,grid_next,grid_shift, Nat.add_sub_add_right]
      push_cast
      rw [pow_succ (-1 : R)]
      linear_combination (-1:R)^i * (grid n (a+2) i : R) * z^(m-i) * (-e)
    · simp [coeff,grid_next]
      ring

  have form_multiple (m n a : ℕ) (hn : n ≤ m) (z : ℤ) :
      (z-1)^(m-n) ∣ form m n a z := by
    induction n generalizing m a with
    | zero => simp [form_zero]
    | succ n ih =>
      obtain _|m := m
      · omega
      rw [form_succ, Nat.add_sub_add_right]
      apply dvd_add
      · exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow (z-1) (show m-n ≤ m+1-n by omega))
            (ih (m+1) (a+3) (by omega))) _
      · exact dvd_mul_of_dvd_right (ih m (a+2) (by omega)) _

  /- The part of the factorial prime to three divides the product along the grid. -/
  have grid_coprime (n i N : ℕ) (h : Nat.Coprime 3 N) (hN : N ∣ n.factorial) :
      (N : ℤ) ∣ grid n 2 i := by
    have h0 : 0 < N := Nat.pos_of_dvd_of_pos hN (Nat.factorial_pos _)
    have g := Nat.gcd_eq_gcd_ab 3 N
    rw [h.gcd_eq_one] at g
    push_cast at g
    let u : ℤ := Nat.gcdA 3 N * (2 - (i:ℤ))
    let r : ℕ := (u % (N:ℤ)).toNat
    have hu : (r:ℤ) ≡ u [ZMOD (N:ℤ)] := by
      dsimp [r]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact Int.emod_emod _ _
    have hr : 3*(r:ℤ) ≡ 2-i [ZMOD (N:ℤ)] := by
      refine (hu.mul_left 3).trans (Int.modEq_iff_dvd.mpr ?_)
      refine ⟨Nat.gcdB 3 N * (2 - (i:ℤ)), ?_⟩
      dsimp [u]
      linear_combination (2 - (i:ℤ))*g
    have he : ((∏ j ∈ range n, (3:ℤ) * ((r:ℤ)+j))) ≡ grid n 2 i [ZMOD (N:ℤ)] := by
      apply Int.ModEq.prod
      intro j _
      convert hr.add_right (3*(j:ℤ)) using 1 <;> push_cast <;> ring
    apply he.dvd_iff.mp
    rw [prod_mul_distrib]
    apply dvd_mul_of_dvd_right
    have hd := hN.trans (Nat.factorial_dvd_ascFactorial r n)
    rw [Nat.ascFactorial_eq_prod_range] at hd
    exact_mod_cast hd

  have coeff_dvd (m n i : ℕ) :
      (n.factorial:ℤ) ∣ 3^n * coeff m n 2 i := by
    let r := n.factorial.factorization 3
    let N := n.factorial / 3^r
    have eq : 3^r * N = n.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hr : r ≤ n := (Nat.factorization_factorial_le_div_pred
      (by decide : Nat.Prime 3) n).trans (Nat.div_le_self _ _)
    have hN := grid_coprime n i N
      (Nat.coprime_ordCompl (by decide : Nat.Prime 3) (Nat.factorial_ne_zero _))
      (by rw [← eq]; exact dvd_mul_left _ _)
    have eq' : (n.factorial:ℤ) = 3^r * (N:ℤ) := by exact_mod_cast eq.symm
    rw [eq']
    exact mul_dvd_mul (pow_dvd_pow _ hr) (dvd_mul_of_dvd_right hN _)

  /- The weights of the terms multiplying the cube root are nonnegative. -/
  have coeff_sign (n i : ℕ) (hi : i ≤ 3*n+1) (h : i%3=0) :
      0 ≤ coeff (3*n+1) n 2 i := by
    have hh : 0 ≤ (-1:ℤ)^i * grid n 2 i := by
      induction n generalizing i with
      | zero =>
        have : i = 0 := by omega
        simp [this,grid]
      | succ n ih =>
        by_cases h0 : i = 0
        · subst i
          simp only [pow_zero, one_mul, grid, Nat.cast_zero, sub_zero]
          exact prod_nonneg fun j _ => by positivity
        obtain ⟨j,hj⟩ : ∃ j, i = j+3 := ⟨i-3, by omega⟩
        subst i
        have hp := ih j (by omega) (by omega)
        have e : grid n (2+3) (j+3) = grid n 2 j := by
          unfold grid
          apply prod_congr rfl
          intro a _
          push_cast
          ring
        rw [grid_next, e, pow_add]
        push_cast
        have hh := mul_nonneg hp (show (0:ℤ) ≤ (j:ℤ)+1 by positivity)
        linarith only [hh]
    unfold coeff
    rw [mul_right_comm]
    exact mul_nonneg hh (by positivity)

  have coeff_vanish (n i : ℕ) (hi : i ≤ 3*n+1) (h : i%3=2) :
      coeff (3*n+1) n 2 i = 0 := by
    unfold coeff grid
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_range.mpr (show i/3 < n by omega))
    omega

  have grid_bound (n i : ℕ) (hi : i ≤ 3*n+1) :
      |(grid n 2 i : ℝ)| ≤ (3*(n:ℝ)+1)^n := by
    unfold grid
    rw [Int.cast_prod, Finset.abs_prod]
    calc
      _ ≤ ∏ _j ∈ range n, (3*(n:ℝ)+1) := by
        apply prod_le_prod (fun _ _ => abs_nonneg _)
        intro j hj
        have hj' := mem_range.mp hj
        push_cast
        have hi' : (i:ℝ) ≤ 3*(n:ℝ)+1 := by exact_mod_cast hi
        have hj'' : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hj'
        apply abs_le.mpr
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) i]
      _ = _ := by simp

  have factorial_upper (n : ℕ) :
      (3*(n:ℝ)+1)^n ≤ (n.factorial:ℝ) * 16^n := by
    have e : (3*n+1)^n ≤ n.factorial * 16^n := by
      calc
        _ = ∏ _i ∈ range n, (3*n+1) := by simp
        _ ≤ ∏ i ∈ range n, (3*n+1+i) :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_add_right _ _)
        _ = n.factorial * (3*n+n).choose n := by
          rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
        _ ≤ n.factorial * 2^(3*n+n) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
        _ = n.factorial * 16^n := by rw [show 3*n+n=4*n by omega, pow_mul]; norm_num
    exact_mod_cast e

  let deg (n i : ℕ) : ℕ := (3*n+1-i)/3

  let piece (n i : ℕ) (A V : ℤ) : ℤ :=
    coeff (3*n+1) n 2 i * (V^(n-deg n i) * A^deg n i)

  /- A homogeneous version of the two integer polynomials in the approximation. -/
  let lin (n : ℕ) (A V s y : ℤ) : ℤ :=
    ∑ i ∈ range (3*n+1+1), piece n i A V * (if i%3=0 then y else s)

  let slope (n : ℕ) (A V : ℤ) : ℤ :=
    ∑ i ∈ range (3*n+1+1), if i%3=0 then piece n i A V else 0

  have slope_nn (n : ℕ) {A V : ℤ} (ha : 0 ≤ A) (hv : 0 ≤ V) :
      0 ≤ slope n A V := by
    apply sum_nonneg
    intro i hi
    split
    next hh =>
      have hp := coeff_sign n i (Nat.le_of_lt_succ (mem_range.mp hi)) hh
      unfold piece
      positivity
    next => exact le_refl _

  have lin_dvd (n : ℕ) (A V s y : ℤ) :
      (n.factorial:ℤ) ∣ 3^n * lin n A V s y := by
    unfold lin
    rw [Finset.mul_sum]
    apply dvd_sum
    intro i _
    unfold piece
    rw [← mul_assoc, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (coeff_dvd _ _ _) _) _

  have lin_identity {R : Type} [CommRing R] (n : ℕ) (A V s y : ℤ) (z : R)
      (hz : (A:R) = (V:R)*z^3) :
      (lin n A V s y : R) = (s:R) * (V:R)^n * form (3*n+1) n 2 z +
        ((y:R)-(s:R)*z) * (slope n A V : R) := by
    unfold lin slope form
    rw [Int.cast_sum, Int.cast_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ 3*n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hpow : (piece n i A V : R) =
        (coeff (3*n+1) n 2 i:R) * ((V:R)^n * z^(3*deg n i)) := by
      unfold piece
      simp only [Int.cast_mul, Int.cast_pow, hz]
      rw [mul_pow,
        ← mul_assoc ((V:R)^_), ← pow_add, Nat.sub_add_cancel (by unfold deg; omega : deg n i ≤ n), pow_mul]
    rw [Int.cast_mul, hpow]
    by_cases h : i%3=0
    · rw [if_pos h, if_pos h, hpow, show 3*n+1-i=3*deg n i+1 by unfold deg; omega, pow_succ]
      ring
    · rw [if_neg h, if_neg h, Int.cast_zero]
      by_cases hh : i%3=2
      · rw [coeff_vanish n i hi' hh, Int.cast_zero]
        ring
      · rw [show 3*n+1-i=3*deg n i by unfold deg; omega]
        ring

  have lin_mod (n : ℕ) {A y M : ℤ} (h : A ≡ y^3 [ZMOD M]) :
      lin n A 1 1 y ≡ form (3*n+1) n 2 y [ZMOD M] := by
    have e : lin n (y^3) 1 1 y = form (3*n+1) n 2 y := by
      simpa using (lin_identity n (y^3) 1 1 y y (by simp))
    rw [← e]
    apply Int.ModEq.sum
    intro i _
    exact (((h.pow (deg n i)).mul_left ((1:ℤ)^(n-deg n i))).mul_left _).mul_right _

  have form_pos (m n a : ℕ) (hn : n ≤ m) (ha : 0 < a) (z : ℝ) (hz : 1 < z) :
      0 < form m n a z := by
    induction n generalizing m a with
    | zero =>
      rw [form_zero]
      exact pow_pos (by linarith) _
    | succ n ih =>
      obtain _|m := m
      · omega
      rw [form_succ]
      have h := ih (m+1) (a+3) (by omega) (by omega)
      have h' := ih m (a+2) (by omega) (by omega)
      positivity

  have lin_positive (n : ℕ) (A V s y : ℤ) (z : ℝ)
      (ha : 0 ≤ A) (hv : 0 < V) (hs : 0 < s) (hz : (A:ℝ) = (V:ℝ)*z^3)
      (h1 : 1 < z) (hy : (s:ℝ)*z < y) : 0 < lin n A V s y := by
    have hp := form_pos (3*n+1) n 2 (by omega) (by decide) z h1
    have hq := slope_nn n ha hv.le
    have he : 0 < (lin n A V s y : ℝ) := by
      rw [lin_identity n A V s y z hz]
      have : 0 < (y:ℝ) - (s:ℝ)*z := by linarith
      positivity
    exact_mod_cast he

  have piece_bound (n i : ℕ) (A V : ℤ) (hi : i ≤ 3*n+1)
      (hv : 0 ≤ V) (ha : V ≤ A) :
      |(piece n i A V : ℝ)| ≤ ((3*n+1).choose i:ℝ) * ((3*(n:ℝ)+1)^n * (A:ℝ)^n) := by
    have he : (V:ℝ)^(n-deg n i) * (A:ℝ)^deg n i ≤ (A:ℝ)^n := by
      have ha' : (V:ℝ) ≤ (A:ℝ) := by exact_mod_cast ha
      have h1 : (0:ℝ) ≤ V := by exact_mod_cast hv
      have h2 := h1.trans ha'
      calc
        _ ≤ (A:ℝ)^(n-deg n i) * (A:ℝ)^deg n i := by gcongr
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by unfold deg; omega : deg n i ≤ n)]
    have ha0 := hv.trans ha
    unfold piece coeff
    push_cast
    rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (show 0 ≤ ((3*n+1).choose i:ℝ) by positivity),
      abs_of_nonneg (show (0:ℝ) ≤ (V:ℝ)^(n-deg n i) * (A:ℝ)^deg n i by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (grid_bound n i hi) he (by positivity) (by positivity)) (by positivity)

  have total_bound (n : ℕ) (A V : ℤ) (hv : 0 ≤ V) (ha : V ≤ A) :
      (3:ℝ)^n * (∑ i ∈ range (3*n+1+1), |(piece n i A V : ℝ)|) ≤
        (n.factorial:ℝ) * 2 * 384^n * (A:ℝ)^n := by
    have ha0 := hv.trans ha
    have hs := sum_le_sum (s:=range (3*n+1+1)) fun i hi =>
      piece_bound n i A V (Nat.le_of_lt_succ (mem_range.mp hi)) hv ha
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose] at hs
    push_cast at hs
    refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 3^n)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (factorial_upper n) (by positivity : (0:ℝ) ≤ (A:ℝ)^n))
        (by positivity : (0:ℝ) ≤ 2^(3*n+1))) (by positivity : (0:ℝ) ≤ 3^n)).trans ?_
    rw [pow_succ (2:ℝ), pow_mul, show (384:ℝ)=3*2^3*16 by norm_num, mul_pow, mul_pow]
    exact le_of_eq (by ring)

  have lin_bound (n : ℕ) (A B y : ℤ) (hb : 1 ≤ B) (ha : A = 1+B) (hy : 1 ≤ y) :
      (3:ℝ)^n * (lin n A 1 1 y : ℝ) ≤ (n.factorial:ℝ)*2*(1024*(B:ℝ))^n * y := by
    have hy' : 1 ≤ (y:ℝ) := by exact_mod_cast hy
    have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hb
    have ha' : (A:ℝ) = 1+(B:ℝ) := by exact_mod_cast ha
    have h0 : 0 ≤ (A:ℝ) := by linarith
    have hs : (lin n A 1 1 y : ℝ) ≤
        (∑ i ∈ range (3*n+1+1), |(piece n i A 1:ℝ)|) * y := by
      unfold lin
      rw [Int.cast_sum, Finset.sum_mul]
      apply sum_le_sum
      intro i _
      rw [Int.cast_mul]
      split
      · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      · rw [Int.cast_one, mul_one]
        exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy')
    refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 3^n)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((total_bound n A 1 (by decide) (by omega)).trans ?_) (by linarith)
    rw [mul_assoc _ ((384:ℝ)^n), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

  /- Clearing n! loses at most n binary digits. -/
  have joint_dvd (n j : ℕ) (a : ℤ) (h : (n.factorial : ℤ) ∣ a) (h2 : 2^j ∣ a) :
      (n.factorial : ℤ) * 2^j ∣ 2^n * a := by
    let r := n.factorial.factorization 2
    let D := n.factorial / 2^r
    have e : 2^r * D = n.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
    have hr : r ≤ n := (Nat.factorization_factorial_le_div_pred
      (by decide : Nat.Prime 2) n).trans (Nat.div_le_self _ _)
    have hd : D ∣ a.natAbs := dvd_trans
      (show D ∣ n.factorial by rw [← e]; exact dvd_mul_left _ _) (Int.natCast_dvd.mp h)
    have cp : Nat.Coprime 2 D := Nat.coprime_ordCompl (by decide) (Nat.factorial_ne_zero _)
    have hp : 2^j ∣ a.natAbs := Int.natCast_dvd.mp (by push_cast; exact h2)
    have hm : ((D * 2^j:ℕ):ℤ) ∣ a :=
      Int.natCast_dvd.mpr ((cp.pow_left j).symm.mul_dvd_of_dvd_of_dvd hd hp)
    rw [← e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    exact mul_dvd_mul (pow_dvd_pow _ hr) (by push_cast at hm; exact hm)

  /- The same approximation can be evaluated at the other end, modulo powers of two. -/
  have exclude_low (n j : ℕ) (B y : ℤ) (hb : 1 ≤ B) (hy : 1 ≤ y)
      (hgt : 1+B < y^3) (hme : 1+B ≡ y^3 [ZMOD (2:ℤ)^j])
      (hd : 2^j ∣ (y-1)^(2*n+1)) (hsmall : 2*(2048*B)^n*y < 2^j) : False := by
    have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hb
    have hy' : 1 ≤ (y:ℝ) := by exact_mod_cast hy
    have gt : 1+(B:ℝ) < (y:ℝ)^3 := by exact_mod_cast hgt
    obtain ⟨z,hz,hz3⟩ := root_exists (1+(B:ℝ)) (by linarith)
    have lo : (1:ℝ)*z < y := by
      rw [one_mul]
      by_contra! h
      linarith [pow_le_pow_left₀ (by linarith) h 3]
    have hpos := lin_positive n (1+B) 1 1 y z (by omega) (by decide) (by decide)
      (by push_cast; linarith) hz (by push_cast; exact lo)
    have hdiv : 2^j ∣ lin n (1+B) 1 1 y := by
      apply (lin_mod n hme).dvd_iff.mpr
      have hh := form_multiple (3*n+1) n 2 (by omega) y
      rw [show 3*n+1-n=2*n+1 by omega] at hh
      exact hd.trans hh
    have hl : (n.factorial:ℤ) * 2^j ≤ 2^n * (3^n * lin n (1+B) 1 1 y) :=
      Int.le_of_dvd (by positivity) (joint_dvd n j _ (lin_dvd _ _ _ _ _) (dvd_mul_of_dvd_right hdiv _))
    have hr : (n.factorial:ℝ) * 2^j ≤ 2^n * (3^n * (lin n (1+B) 1 1 y : ℝ)) := by
      exact_mod_cast hl
    have he := hr.trans (mul_le_mul_of_nonneg_left (lin_bound n (1+B) B y hb rfl hy) (by positivity))
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hs : 2*(2048*(B:ℝ))^n*y < 2^j := by exact_mod_cast hsmall
    rw [show 2048*(B:ℝ)=2*(1024*(B:ℝ)) by ring, mul_pow] at hs
    linarith only [he, mul_lt_mul_of_pos_left hs hf]

  /- Choose the degree to fit both height and error estimates. -/
  have degree_choice (a t : ℕ) (ha : 88 ≤ a) (_ht : a ≤ t) :
      ∃ n : ℕ, 76*n ≤ t ∧ n*a ≤ t + 12*n ∧ t+12*(n+1) < (n+1)*a := by
    let n := t/(a-12)
    have ha0 : 0 < a-12 := by omega
    have h : n*(a-12) ≤ t := Nat.div_mul_le_self _ _
    have h' : t < (n+1)*(a-12) := (Nat.div_lt_iff_lt_mul ha0).mp (Nat.lt_succ_self n)
    refine ⟨n, (show 76*n ≤ n*(a-12) from by
      rw [Nat.mul_comm 76]; exact Nat.mul_le_mul_left n (by omega)).trans h, ?_, ?_⟩
    · nlinarith [congrArg (fun x => n*x) (show a-12+12=a by omega)]
    · nlinarith [congrArg (fun x => (n+1)*x) (show a-12+12=a by omega)]

  obtain ⟨n,hn,hl,hh⟩ := degree_choice b t hb (by omega)
  rw [Nat.add_mul, one_mul] at hh
  let j := min c (b*(2*n+1))
  have hj : j ≤ c := min_le_left _ _
  have e : (y:ℤ)^3 = 1+2^b+2^c+2^d := by exact_mod_cast h
  refine exclude_low n j (2^b) y (one_le_pow₀ (by norm_num)) (by exact_mod_cast hy) ?_ ?_ ?_ ?_
  · rw [e]; linarith [show (0:ℤ)<2^c by positivity,show (0:ℤ)<2^d by positivity]
  · rw [e,Int.modEq_iff_dvd,show (1+(2:ℤ)^b+2^c+2^d)-(1+2^b) = 2^c+2^d by ring]
    exact dvd_add (pow_dvd_pow _ hj) (pow_dvd_pow _ (by omega))
  · have h1 : (2:ℤ)^b ∣ (y:ℤ)-1 := by
      have h0 : (2:ℤ)^b ∣ ((y-1:ℕ):ℤ) := by exact_mod_cast hd
      simpa [Nat.cast_sub hy] using h0
    refine (pow_dvd_pow (2:ℤ) (min_le_right c (b*(2*n+1)))).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h1 _
  · have h1 : (y:ℤ) < 2^(t+1) := by
      exact_mod_cast hu
    refine lt_trans (mul_lt_mul_of_pos_left h1 (by positivity : (0:ℤ)<2*(2048*2^b)^n)) ?_
    rw [show (2048:ℤ)=2^11 by norm_num, ← pow_add, ← pow_mul, ← pow_succ', ← pow_add]
    apply pow_lt_pow_right₀ (by norm_num)
    unfold j
    rw [Nat.add_mul, Nat.mul_comm b n, Nat.mul_add b, ← Nat.mul_assoc b, Nat.mul_comm b 2, Nat.mul_assoc 2, Nat.mul_comm b n]
    omega

/- For each fixed cubic, divide by a known small solution, reduce the resulting
unit to a bounded box, and separate its powers by a congruence modulo 10
followed by lifting at 5. The congruence restrictions on z come from z = 2^m. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
lemma four_cubics :
    (∀ y z : ℕ, 1 ≤ z → z%5=1 → y^3=5+3*z^3 → z=1) ∧
    (∀ y z : ℕ, 1 ≤ z → z%5=1 → y^3=3+5*z^3 → z=1) ∧
    (∀ y z : ℕ, 2 ≤ z → z%2=0 ∧ (z%5=2 ∨ z%5=3) → y^3=3+3*z^3 → z=2) ∧
    (∀ y z : ℕ, 1 ≤ z → z%5=1 → y^3=9+18*z^3 → z=1) := by
  /- Work in the basis 1, r, s with r² = u*s, s² = v*r and r*s = u*v. -/
  let product (u v : ℤ) (x y : (ℤ × ℤ × ℤ)) : (ℤ × ℤ × ℤ) :=
    (x.1*y.1 + u*v*(x.2.1*y.2.2+x.2.2*y.2.1),
     x.1*y.2.1 + x.2.1*y.1 + v*x.2.2*y.2.2,
     x.1*y.2.2 + u*x.2.1*y.2.1 + x.2.2*y.1)

  let unitPower (u v : ℤ) (x : (ℤ × ℤ × ℤ)) (n : ℕ) : (ℤ × ℤ × ℤ) :=
    Nat.rec (motive := fun _ => (ℤ × ℤ × ℤ)) (1,0,0) (fun _ p => product u v x p) n

  have unit_zero (u v : ℤ) (x : (ℤ × ℤ × ℤ)) : unitPower u v x 0 = (1,0,0) := rfl
  have unit_step (u v : ℤ) (x : (ℤ × ℤ × ℤ)) (n : ℕ) :
      unitPower u v x (n+1) = product u v x (unitPower u v x n) := rfl

  have assoc (u v : ℤ) (x y z : (ℤ × ℤ × ℤ)) :
      product u v (product u v x y) z = product u v x (product u v y z) := by
    simp only [product, Prod.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩

  have one_left (u v : ℤ) (x : (ℤ × ℤ × ℤ)) : product u v (1,0,0) x = x := by simp [product]

  have unit_add (u v : ℤ) (x : (ℤ × ℤ × ℤ)) (m n : ℕ) :
      unitPower u v x (m+n) = product u v (unitPower u v x m) (unitPower u v x n) := by
    induction m with
    | zero => simp [unit_zero,one_left]
    | succ m ih => rw [Nat.succ_add,unit_step,ih,unit_step,assoc]

  have unit_mul (u v : ℤ) (x : (ℤ × ℤ × ℤ)) (m n : ℕ) :
      unitPower u v x (m*n) = unitPower u v (unitPower u v x m) n := by
    induction n with
    | zero => simp [unit_zero]
    | succ n ih => rw [Nat.mul_succ,add_comm,unit_add,ih,unit_step]

  let shift (d : ℤ) (x : (ℤ × ℤ × ℤ)) : (ℤ × ℤ × ℤ) := (1+d*x.1,d*x.2.1,d*x.2.2)
  let comb (a : ℤ) (x : (ℤ × ℤ × ℤ)) (b : ℤ) (y : (ℤ × ℤ × ℤ)) : (ℤ × ℤ × ℤ) :=
    (a*x.1+b*y.1,a*x.2.1+b*y.2.1,a*x.2.2+b*y.2.2)
  let line (l m : ℤ) (x : (ℤ × ℤ × ℤ)) := l*x.2.1-m*x.2.2

  have line_comb (a b l m : ℤ) (x y : (ℤ × ℤ × ℤ)) :
      line l m (comb a x b y) = a*line l m x + b*line l m y := by
    dsimp [line,comb]; ring

  have line_shift (a l m : ℤ) (x : (ℤ × ℤ × ℤ)) : line l m (shift a x) = a*line l m x := by
    dsimp [line,shift]; ring

  /- The binomial expansion through the quadratic term, with integral remainder. -/
  have two_terms (u v d : ℤ) (x : (ℤ × ℤ × ℤ)) (n : ℕ) :
      ∃ w : (ℤ × ℤ × ℤ), unitPower u v (shift d x) n =
        shift d (comb n x d (comb (n.choose 2) (product u v x x) d w)) := by
    induction n with
    | zero => exact ⟨(0,0,0),by simp [unit_zero,shift,comb]⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      let b := comb (n.choose 2) (product u v x x) d w
      refine ⟨comb 1 w 1 (product u v x b), ?_⟩
      rw [unit_step,hw,show (n+1).choose 2 = n+n.choose 2 by
        rw [show 2=1+1 by rfl,Nat.choose_succ_succ]; simp]
      simp only [b,shift,comb,product,Prod.mk.injEq]
      push_cast
      exact ⟨by ring,by ring,by ring⟩

  have five_lift (u v e : ℤ) (x : (ℤ × ℤ × ℤ)) :
      ∃ w : (ℤ × ℤ × ℤ), unitPower u v (shift (5*e) x) 5 =
        shift (5*(5*e)) (comb 1 x 5 w) := by
    obtain ⟨w,hw⟩ := two_terms u v (5*e) x 5
    refine ⟨comb (2*e) (product u v x x) (e^2) w, ?_⟩
    rw [hw, show (5:ℕ).choose 2 = 10 by decide]
    simp only [shift,comb,Prod.mk.injEq]
    push_cast
    exact ⟨by ring,by ring,by ring⟩

  have separated (u v l m : ℤ) (n : ℕ) (hn : 0 < n) (e : ℤ) (he : 0 < e)
      (x : (ℤ × ℤ × ℤ)) (hx : ¬ 5 ∣ line l m x) :
      line l m (unitPower u v (shift (5*e) x) n) ≠ 0 := by
    induction n using Nat.strong_induction_on generalizing e x with
    | h n ih =>
      by_cases h5 : 5 ∣ n
      · obtain ⟨j,rfl⟩ := h5
        obtain ⟨w,hw⟩ := five_lift u v e x
        rw [unit_mul,hw]
        apply ih j (by omega) (by omega) (5*e) (by positivity) (comb 1 x 5 w)
        rw [line_comb]
        omega
      · obtain ⟨w,hw⟩ := two_terms u v (5*e) x n
        rw [hw,line_shift,line_comb]
        intro h
        have h' := (mul_eq_zero.mp h).resolve_left (by positivity)
        have hd : (5:ℤ) ∣ n * line l m x := by
          rw [show (n:ℤ) * line l m x = -(5*e*
            line l m (comb (n.choose 2) (product u v x x) (5*e) w)) by linarith only [h']]
          exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        have hp : Prime (5:ℤ) := by norm_num
        exact h5 (by exact_mod_cast (hp.dvd_mul.mp hd).resolve_right hx)

  /- Verify the periods of the three units and the surviving powers modulo 10. -/
  let same10 (x y : (ℤ × ℤ × ℤ)) : Prop :=
    x.1 ≡ y.1 [ZMOD 10] ∧ x.2.1 ≡ y.2.1 [ZMOD 10] ∧ x.2.2 ≡ y.2.2 [ZMOD 10]

  have prod_congr (u v : ℤ) (x y z t : (ℤ × ℤ × ℤ)) (h : same10 x y) (g : same10 z t) :
      same10 (product u v x z) (product u v y t) := by
    obtain ⟨a,b,c⟩ := h
    obtain ⟨d,e,f⟩ := g
    exact ⟨(a.mul d).add (((b.mul f).add (c.mul e)).mul_left (u*v)),
      ((a.mul e).add (b.mul d)).add (((c.mul_left v).mul f)),
      ((a.mul f).add ((b.mul_left u).mul e)).add (c.mul d)⟩

  have period (u v : ℤ) (x : (ℤ × ℤ × ℤ)) (h : ℕ) (he : same10 (unitPower u v x h) (1,0,0)) (n : ℕ) :
      same10 (unitPower u v x n) (unitPower u v x (n%h)) := by
    have aux (j i : ℕ) : same10 (unitPower u v x (h*j+i)) (unitPower u v x i) := by
      induction j with
      | zero => simp [same10]
      | succ j ih =>
        rw [show h*(j+1)+i=h+(h*j+i) by ring,unit_add]
        have hh := prod_congr u v _ _ _ _ he ih
        rwa [one_left] at hh
    have e := aux (n/h) (n%h)
    rwa [Nat.add_comm (h*(n/h)), Nat.mod_add_div] at e

  let ztest (s z : ℤ) : Prop :=
    if s=2 then z%2=0 ∧ (z%5=2 ∨ z%5=3) else z%5=1

  let pass (u Y Z : ℤ) (x : (ℤ × ℤ × ℤ)) : Prop :=
    line (u*Z) Y x % 10 = 0 ∧ ztest Z (Z*x.1-Y*x.2.1)

  have pass_congr (u Y Z : ℤ) {x y : (ℤ × ℤ × ℤ)} (h : same10 x y) (p : pass u Y Z x) : pass u Y Z y := by
    obtain ⟨a,b,c⟩ := h
    have hl : line (u*Z) Y x ≡ line (u*Z) Y y [ZMOD 10] :=
      (b.mul_left (u*Z)).sub (c.mul_left Y)
    have hz := (a.mul_left Z).sub (b.mul_left Y)
    refine ⟨Eq.trans (Int.ModEq.symm hl) p.1,?_⟩
    have h2 := Int.ModEq.of_dvd (by decide : (2:ℤ) ∣ 10) hz
    have h5 := Int.ModEq.of_dvd (by decide : (5:ℤ) ∣ 10) hz
    have pp := p.2
    unfold ztest at pp ⊢
    unfold Int.ModEq at h2 h5
    rwa [← h2, ← h5]

  let periodCertificate (u v Y Z : ℤ) (x : (ℤ × ℤ × ℤ)) (h : ℕ) (w : (ℤ × ℤ × ℤ)) : Prop :=
    0 < h ∧ same10 (unitPower u v x h) (1,0,0) ∧
    unitPower u v x h = shift (5*1) w ∧ ¬ 5 ∣ line (u*Z) Y w ∧
    ∀ i : Fin h, pass u Y Z (unitPower u v x i.val) → i.val = 0

  have period_elim {u v Y Z : ℤ} {x w : (ℤ × ℤ × ℤ)} {h : ℕ} (hc : periodCertificate u v Y Z x h w)
      (n : ℕ) (hl : line (u*Z) Y (unitPower u v x n) = 0)
      (hz : ztest Z (Z*(unitPower u v x n).1 - Y*(unitPower u v x n).2.1)) : n = 0 := by
    obtain ⟨hh,ha,hb,hd,hs⟩ := hc
    have hp := pass_congr u Y Z (period u v x h ha n) ⟨by rw [hl];decide,hz⟩
    have hm : n%h=0 := hs ⟨n%h,Nat.mod_lt _ hh⟩ hp
    obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
    rw [unit_mul,hb] at hl
    by_cases hj : j=0
    · rw [hj,mul_zero]
    · exact False.elim (separated u v (u*Z) Y j (by omega) 1 (by decide) w hd hl)

  have period_tables :
      periodCertificate 1 3 2 1 (-2,0,1) 24 (1845603014400,-330782354928,-657921709680) ∧
      periodCertificate 1 5 2 1 (1,-4,2) 5 (14000,-12924,2770) ∧
      periodCertificate 1 3 3 2 (-2,0,1) 24 (1845603014400,-330782354928,-657921709680) ∧
      periodCertificate 3 2 3 1 (1,-3,3) 4 (3240,-78,-1326) := by
    dsimp only [periodCertificate,same10,pass,ztest,line,unitPower,product,shift]
    decide +kernel

  /- In the real embedding, multiply by the inverse unit until the next
     multiplication would carry the value strictly past 1. -/
  let norm (u v : ℤ) (x : (ℤ × ℤ × ℤ)) : ℤ :=
    x.1^3 + u^2*v*x.2.1^3 + u*v^2*x.2.2^3 - 3*u*v*x.1*x.2.1*x.2.2

  let realVal (r s : ℝ) (x : (ℤ × ℤ × ℤ)) := (x.1:ℝ)+x.2.1*r+x.2.2*s

  let data (u v : ℤ) (g j : (ℤ × ℤ × ℤ)) : Prop :=
    (u=1 ∧ v=3 ∧ g=(-2,0,1) ∧ j=(4,3,2)) ∨
    (u=1 ∧ v=5 ∧ g=(1,-4,2) ∧ j=(41,24,14)) ∨
    (u=3 ∧ v=2 ∧ g=(1,-3,3) ∧ j=(55,21,24))

  let Basis (u v : ℤ) (r s : ℝ) : Prop :=
    7/5 < r ∧ r < 3 ∧ 19/10 < s ∧ s < 3 ∧
    r^2 = u*s ∧ s^2 = v*r ∧ r*s = (u:ℝ)*v ∧
    r^3 = (u:ℝ)^2*v ∧ s^3 = (u:ℝ)*v^2

  have basis_of_root {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} {r : ℝ} (h : data u v g j) (hr : 1 < r) (hr3 : r^3 = (u:ℝ)^2*v) :
      Basis u v r (r^2/u) := by
    have hu : 0 < (u:ℝ) := by rcases h with ⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩|⟨rfl,_,_,_⟩ <;> norm_num
    let s := r^2/u
    have hs : 0 < s := by dsimp [s]; exact div_pos (pow_pos (by linarith) _) hu
    have e : r^2 = u*s := by dsimp [s];field_simp
    have eq : r*s = (u:ℝ)*v := by
      apply mul_left_cancel₀ hu.ne'
      linear_combination hr3 - r*e
    have e' : s^2 = v*r := by
      apply mul_left_cancel₀ hu.ne'
      linear_combination r*eq-s*e
    have es : s^3 = (u:ℝ)*v^2 := by linear_combination s*e'+(v:ℝ)*eq
    have vals : (7/5:ℝ)^3 < (u:ℝ)^2*v ∧ (u:ℝ)^2*v < 3^3 ∧
        (19/10:ℝ)^3 < (u:ℝ)*v^2 ∧ (u:ℝ)*v^2 < 3^3 := by
      rcases h with ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩ <;> norm_num
    change Basis u v r s
    refine ⟨?_,?_,?_,?_,e,e',eq,hr3,es⟩
    · by_contra! hh
      linarith [pow_le_pow_left₀ (by linarith) hh 3]
    · by_contra! hh
      linarith [pow_le_pow_left₀ (by norm_num) hh 3]
    · by_contra! hh
      linarith [pow_le_pow_left₀ hs.le hh 3]
    · by_contra! hh
      linarith [pow_le_pow_left₀ (by norm_num) hh 3]

  have prod_val {u v : ℤ} {r s : ℝ} (h : Basis u v r s) (x y : (ℤ × ℤ × ℤ)) :
      realVal r s (product u v x y) = realVal r s x * realVal r s y := by
    dsimp only [realVal,product]
    push_cast
    linear_combination -((x.2.1:ℝ)*y.2.1)*h.2.2.2.2.1 - ((x.2.2:ℝ)*y.2.2)*h.2.2.2.2.2.1 -
      ((x.2.1:ℝ)*y.2.2+x.2.2*y.2.1)*h.2.2.2.2.2.2.1

  have scale_val {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} {r s : ℝ} (h : Basis u v r s) (hd : data u v g j) :
      1 < realVal r s j ∧ realVal r s j < 196 := by
    rcases hd with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩ <;>
      norm_num [realVal] <;> constructor <;> linarith [h.1,h.2.1,h.2.2.1,h.2.2.2.1]

  have cancel {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} (hd : data u v g j) (x : (ℤ × ℤ × ℤ)) : product u v g (product u v j x) = x := by
    rw [← assoc]
    have hg : product u v g j = (1,0,0) := by
      rcases hd with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> (dsimp only [product]; decide)
    rw [hg,one_left]

  have inc_norm {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} (hd : data u v g j) (x : (ℤ × ℤ × ℤ)) :
      norm u v (product u v j x) = norm u v x := by
    rcases hd with ⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩|⟨rfl,rfl,_,rfl⟩ <;>
      simp only [norm,product] <;> ring

  have coord (a b c : ℝ) (h : 0 < a+b+c) (hu : a+b+c ≤ 1)
      (hs : a^2+b^2+c^2-a*b-b*c-c*a < 196) : -29 < 3*a ∧ 3*a < 29 := by
    have hh : (3*a-(a+b+c))^2 < 784 := by nlinarith only [hs,sq_nonneg (b-c)]
    constructor <;> nlinarith

  let small (u v : ℤ) (g j : (ℤ × ℤ × ℤ)) : Prop :=
    ∀ a : Fin 21, ∀ b : Fin 15, ∀ c : Fin 13,
      let w : (ℤ × ℤ × ℤ) := ((a.val:ℤ)-10,(b.val:ℤ)-7,(c.val:ℤ)-6)
      norm u v w = 1 → w = (1,0,0) ∨ w = g ∨ w = product u v g g ∨ w = j

  have small_table {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} (hd : data u v g j) : small u v g j := by
    rcases hd with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      (dsimp only [small,norm,product]; decide +kernel)

  have in_box {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} {r s : ℝ} (hb : Basis u v r s) (hd : data u v g j) (w : (ℤ × ℤ × ℤ))
      (hn : norm u v w = 1) (hpos : 0 < realVal r s w) (hsmall : realVal r s w ≤ 1)
      (hbig : 1 < realVal r s j * realVal r s w) :
      ∃ n, w = unitPower u v g n := by
    obtain ⟨hgt,hlt⟩ := scale_val hb hd
    obtain ⟨a,b,c⟩ := w
    let x := (a:ℝ)
    let y := (b:ℝ)*r
    let z := (c:ℝ)*s
    change 0 < x+y+z at hpos
    change x+y+z ≤ 1 at hsmall
    change 1 < realVal r s j * (x+y+z) at hbig
    have he : (x^2+y^2+z^2-x*y-y*z-z*x)*(x+y+z)=1 := by
      rw [show (x^2+y^2+z^2-x*y-y*z-z*x)*(x+y+z) = x^3+y^3+z^3-3*x*y*z by ring]
      have hnn : (a:ℝ)^3 + u^2*(v:ℝ)*b^3 + u*(v:ℝ)^2*c^3 - 3*u*v*a*b*c = 1 := by
        dsimp [norm] at hn
        exact_mod_cast hn
      dsimp only [x,y,z]
      rw [mul_pow, mul_pow, hb.2.2.2.2.2.2.2.1,hb.2.2.2.2.2.2.2.2]
      linear_combination hnn - 3*(a:ℝ)*b*c*hb.2.2.2.2.2.2.1
    have hs : x^2+y^2+z^2-x*y-y*z-z*x < 196 := by
      apply lt_of_mul_lt_mul_right _ hpos.le
      rw [he]
      exact hbig.trans (mul_lt_mul_of_pos_right hlt hpos)
    have ha := coord x y z hpos hsmall hs
    have hb' := coord y z x (by linarith) (by linarith) (by linarith)
    have hc := coord z x y (by linarith) (by linarith) (by linarith)
    have aa : -10 < a ∧ a < 10 := by
      dsimp only [x] at ha
      exact_mod_cast (show -(10:ℝ)<a ∧ (a:ℝ)<10 by constructor <;> linarith)
    have bb : -7 < b ∧ b < 7 := by
      dsimp only [y] at hb'
      exact_mod_cast (show -(7:ℝ)<b ∧ (b:ℝ)<7 by constructor <;> nlinarith [hb.1])
    have cc : -6 < c ∧ c < 6 := by
      dsimp only [z] at hc
      exact_mod_cast (show -(6:ℝ)<c ∧ (c:ℝ)<6 by constructor <;> nlinarith [hb.2.2.1])
    have ht := small_table hd ⟨(a+10).toNat,by omega⟩ ⟨(b+7).toNat,by omega⟩ ⟨(c+6).toNat,by omega⟩
    dsimp only at ht
    rw [show ((a+10).toNat:ℤ)-10 = a by omega,show ((b+7).toNat:ℤ)-7 = b by omega,
        show ((c+6).toNat:ℤ)-6 = c by omega] at ht
    rcases ht hn with hw | hw | hw | hw
    · exact ⟨0,hw⟩
    · exact ⟨1, by rw [hw];simp [unitPower,product]⟩
    · exact ⟨2, by rw [hw, show (2:ℕ)=1+1 by rfl, unit_step]; simp [unitPower,product]⟩
    · rw [← hw] at hgt
      exact False.elim (not_lt.mpr hsmall hgt)

  have cover {u v : ℤ} {g j : (ℤ × ℤ × ℤ)} {r s : ℝ} (hb : Basis u v r s) (hd : data u v g j) (w : (ℤ × ℤ × ℤ))
      (hn : norm u v w = 1) (hp : 0 < realVal r s w) (hs : realVal r s w ≤ 1) :
      ∃ n, w = unitPower u v g n := by
    have hI := (scale_val hb hd).1
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / realVal r s w) hI
    rw [div_lt_iff₀ hp] at hm
    induction m generalizing w with
    | zero =>
      rw [pow_zero,one_mul] at hm
      exact False.elim (not_lt.mpr hs hm)
    | succ m ih =>
      by_cases h : 1 < realVal r s j * realVal r s w
      · exact in_box hb hd w hn hp hs h
      have h' : 0 < realVal r s (product u v j w) := by
        rw [prod_val hb]; exact mul_pos (by linarith) hp
      obtain ⟨n,hh⟩ := ih (product u v j w) (by rw [inc_norm hd,hn]) h'
        (by rw [prod_val hb]; exact le_of_not_gt h)
        (by rw [prod_val hb, ← mul_assoc, ← pow_succ];exact hm)
      exact ⟨n+1, by rw [unit_step,← hh,cancel hd]⟩

  have norm_pair (u v Y Z : ℤ) (w : (ℤ × ℤ × ℤ)) :
      norm u v (product u v (Y,-Z,0) w) = (Y^3-u^2*v*Z^3)*norm u v w := by
    dsimp only [norm,product]
    ring

  have cubic_decrease (a b c d : ℝ) (hc : 0 ≤ d) (hh : d ≤ b)
      (hb : 0 < a) (he : 0 < c) (hp : 0 < c^3-d^3)
      (eq : a^3-b^3 = c^3-d^3) : 0 < a-b ∧ a-b ≤ c-d := by
    have h1 : d < c := by
      by_contra! h
      linarith [pow_le_pow_left₀ he.le h 3]
    have h2 : b < a := by
      by_contra! h
      linarith [pow_le_pow_left₀ hb.le h 3]
    refine ⟨by linarith,?_⟩
    by_contra! hx
    have h0 : 0 < c-d := by linarith
    have h3 := pow_lt_pow_left₀ (by linarith : b+(c-d) < a) (by linarith) (by decide : (3:ℕ) ≠ 0)
    have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) h0.le)
      (show 0 ≤ b+c by linarith)
    linarith only [h3,hn,eq]

  have binary_unit {u v Y Z : ℤ} {g j w : (ℤ × ℤ × ℤ)} {m : ℕ}
      (hd : data u v g j) (ht : periodCertificate u v Y Z g m w)
      (y z : ℤ) (hy : 0 < y) (hz : Z ≤ z) (hY : 0 < Y) (hZ : 0 < Z)
      (h0 : 0 < Y^3-u^2*v*Z^3) (hh : y^3-u^2*v*z^3 = Y^3-u^2*v*Z^3)
      (hu : ∃ x, product u v (Y,-Z,0) x = (y,-z,0)) (hs : ztest Z z) :
      z = Z := by
    obtain ⟨x,hx⟩ := hu
    have hn : norm u v x = 1 := by
      have e := norm_pair u v Y Z x
      rw [hx] at e
      simp [norm] at e
      apply mul_left_cancel₀ h0.ne'
      dsimp only [norm]
      linarith only [hh,e]
    have hrt : (1:ℝ) < (u:ℝ)^2*v := by
      rcases hd with ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩ <;> norm_num
    obtain ⟨r,hr,hr3⟩ := root_exists _ hrt
    have basis := basis_of_root hd hr hr3
    have hr0 : 0 < r := by linarith
    have hc : (0:ℝ) < (Y:ℝ)^3-((Z:ℝ)*r)^3 := by rw [mul_pow,hr3, mul_comm ((Z:ℝ)^3)]; exact_mod_cast h0
    have he : (y:ℝ)^3-((z:ℝ)*r)^3 = (Y:ℝ)^3-((Z:ℝ)*r)^3 := by
      rw [mul_pow,mul_pow,hr3,mul_comm ((Z:ℝ)^3),mul_comm ((z:ℝ)^3)]; exact_mod_cast hh
    obtain ⟨hp,hup⟩ := cubic_decrease (y:ℝ) ((z:ℝ)*r) (Y:ℝ) ((Z:ℝ)*r)
      (by positivity) (by gcongr) (by positivity) (by positivity) hc he
    have hmul := prod_val basis (Y,-Z,0) x
    rw [hx] at hmul
    simp only [realVal,Int.cast_neg,Int.cast_zero,zero_mul,add_zero,neg_mul,← sub_eq_add_neg] at hmul
    have heq : (y:ℝ)-(z:ℝ)*r = ((Y:ℝ)-(Z:ℝ)*r)*realVal r (r^2/u) x := hmul
    have hbase : 0 < (Y:ℝ)-(Z:ℝ)*r := hp.trans_le hup
    have hpx : 0 < realVal r (r^2/u) x := pos_of_mul_pos_right (heq ▸ hp) hbase.le
    have hux : realVal r (r^2/u) x ≤ 1 := by
      apply le_of_mul_le_mul_left _ hbase
      rw [mul_one,← heq]
      exact hup
    obtain ⟨n,hpo⟩ := cover basis hd x hn hpx hux
    have hl : line (u*Z) Y x = 0 := by
      have eq := congrArg (fun t : (ℤ × ℤ × ℤ) => t.2.2) hx
      dsimp only [product] at eq
      dsimp only [line]
      linarith only [eq]
    have hz' : Z*x.1-Y*x.2.1 = z := by
      have eq := congrArg (fun t : (ℤ × ℤ × ℤ) => t.2.1) hx
      dsimp only [product] at eq
      linarith only [eq]
    have hzero := period_elim ht n (by rwa [← hpo]) (by rwa [← hpo,hz'])
    rw [hpo,hzero,unit_zero] at hz'
    simpa using hz'.symm

  have residue_linear (y z p : ℕ) (hp : p=3 ∨ p=5) (h : y^3%p = (2*z)^3%p) :
      ∃ q : ℤ, (y:ℤ) = 2*z+p*q := by
    have inj : ∀ a b : Fin p, a.val^3%p=b.val^3%p → a.val=b.val := by
      rcases hp with rfl|rfl <;> decide
    have hh : (2*z) ≡ y [MOD p] := by
      have ht := inj ⟨(2*z)%p,Nat.mod_lt _ (by omega)⟩ ⟨y%p,Nat.mod_lt _ (by omega)⟩
      dsimp only at ht
      rw [← Nat.pow_mod, ← Nat.pow_mod] at ht
      exact ht h.symm
    obtain ⟨q,hq⟩ := (Int.natCast_modEq_iff.mpr hh).dvd
    push_cast at hq
    exact ⟨q,by linarith⟩

  have case_three (y z : ℕ) (hz : 1 ≤ z) (hs : ztest 1 z)
      (h : y^3=5+3*z^3) : z = 1 := by
    have hy : 0 < y := by
      by_contra! h0
      rw [show y=0 by omega] at h
      omega
    have he : (y:ℤ)^3=5+3*z^3 := by exact_mod_cast h
    obtain ⟨q,hq⟩ := residue_linear y z 5 (by decide) (by rw [h,mul_pow];omega)
    have hx : ∃ w, product 1 3 (2,-1,0) w = ((y:ℤ),-(z:ℤ),0) := by
      refine ⟨((z:ℤ)+4*q,2*q,q),?_⟩
      rw [hq]
      simp only [product,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    have hh := binary_unit (j:=(4,3,2)) (by left;exact ⟨rfl,rfl,rfl,rfl⟩)
      period_tables.1 y z (by omega) (by omega) (by decide) (by decide)
      (by decide) (by linarith only [he]) hx hs
    exact_mod_cast hh

  have case_five (y z : ℕ) (hz : 1 ≤ z) (hs : ztest 1 z)
      (h : y^3=3+5*z^3) : z = 1 := by
    have hy : 0 < y := by
      by_contra! h0
      rw [show y=0 by omega] at h
      omega
    have he : (y:ℤ)^3=3+5*z^3 := by exact_mod_cast h
    obtain ⟨q,hq⟩ := residue_linear y z 3 (by decide) (by rw [h,mul_pow];omega)
    have hx : ∃ w, product 1 5 (2,-1,0) w = ((y:ℤ),-(z:ℤ),0) := by
      refine ⟨((z:ℤ)+4*q,2*q,q),?_⟩
      rw [hq]
      simp only [product,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    have hh := binary_unit (j:=(41,24,14)) (by right;left;exact ⟨rfl,rfl,rfl,rfl⟩)
      period_tables.2.1 y z (by omega) (by omega) (by decide) (by decide)
      (by decide) (by linarith only [he]) hx hs
    exact_mod_cast hh

  have case_twin (y z : ℕ) (hz : 2 ≤ z) (hs : ztest 2 z)
      (h : y^3=3+3*z^3) : z = 2 := by
    have hy : 0 < y := by
      by_contra! h0
      rw [show y=0 by omega] at h
      omega
    have he : (y:ℤ)^3=3+3*z^3 := by exact_mod_cast h
    have hq : (3:ℕ) ∣ y := (by decide : Nat.Prime 3).dvd_of_dvd_pow (show 3 ∣ y^3 by rw [h];omega)
    obtain ⟨q,eq⟩ := (show (3:ℤ) ∣ y by exact_mod_cast hq)
    have hx : ∃ w, product 1 3 (3,-2,0) w = ((y:ℤ),-(z:ℤ),0) := by
      refine ⟨(9*q-4*z,6*q-3*z,4*q-2*z),?_⟩
      rw [eq]
      simp only [product,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    have hh := binary_unit (j:=(4,3,2)) (by left;exact ⟨rfl,rfl,rfl,rfl⟩)
      period_tables.2.2.1 y z (by omega) (by omega) (by decide) (by decide)
      (by decide) (by linarith only [he]) hx hs
    exact_mod_cast hh

  have case_eighteen (y z : ℕ) (hz : 1 ≤ z) (hs : ztest 1 z)
      (h : y^3=9+18*z^3) : z = 1 := by
    have hy : 0 < y := by
      by_contra! h0
      rw [show y=0 by omega] at h
      omega
    have he : (y:ℤ)^3=9+18*z^3 := by exact_mod_cast h
    have hq : (3:ℕ) ∣ y := (by decide : Nat.Prime 3).dvd_of_dvd_pow (show 3 ∣ y^3 by rw [h];omega)
    obtain ⟨q,eq⟩ := (show (3:ℤ) ∣ y by exact_mod_cast hq)
    have hx : ∃ w, product 3 2 (3,-1,0) w = ((y:ℤ),-(z:ℤ),0) := by
      refine ⟨(3*q-2*z,q-z,q-z),?_⟩
      rw [eq]
      simp only [product,Prod.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    have hh := binary_unit (j:=(55,21,24)) (by right;right;exact ⟨rfl,rfl,rfl,rfl⟩)
      period_tables.2.2.2 y z (by omega) (by omega) (by decide) (by decide)
      (by decide) (by linarith only [he]) hx hs
    exact_mod_cast hh

  refine ⟨?_,?_,?_,?_⟩ <;> intro y z hz hs hh
  · exact case_three y z hz (by simp only [ztest, show ¬(1:ℤ)=2 by decide, if_false]; exact_mod_cast hs) hh
  · exact case_five y z hz (by simp only [ztest, show ¬(1:ℤ)=2 by decide, if_false]; exact_mod_cast hs) hh
  · exact case_twin y z hz (by simp only [ztest, if_true]; exact_mod_cast hs) hh
  · exact case_eighteen y z hz (by simp only [ztest, show ¬(1:ℤ)=2 by decide, if_false]; exact_mod_cast hs) hh

lemma height (y b c d : ℕ) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (h : y^3 = 1+2^b+2^c+2^d) : 0 < y ∧ y < 2^(d/3+1) := by
  have e1 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b+1 ≤ c)
  have e2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : c+1 ≤ d)
  rw [pow_succ] at e1 e2
  have e3 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d+1 ≤ (d/3+1)*3)
  rw [pow_succ,pow_mul] at e3
  have e0 := Nat.pow_lt_pow_right (by decide : 1<2) hb
  rw [pow_zero] at e0
  constructor
  · by_contra! h0
    rw [show y=0 by omega] at h
    omega
  · by_contra! h0
    have he := Nat.pow_le_pow_left h0 3
    omega

lemma periodic (p m v : ℕ) (h : 2^m % p = 1) (hp : 1 < p) :
    2^v % p = 2^(v%m) % p := by
  have h' : 2^m ≡ 1 [MOD p] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using h
  have he := (h'.pow (v/m)).mul_left (2^(v%m))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at he
  exact he

lemma test_one (m : ℕ) (hm : m%4 = 0) : (2:ℕ)^m%5=1 := by
  rw [periodic 5 4 m (by decide) (by decide), hm]
  decide

lemma test_two (m : ℕ) (hm : m%4 = 1 ∨ m%4 = 3) :
    (2:ℕ)^m%2=0 ∧ ((2:ℕ)^m%5=2 ∨ (2:ℕ)^m%5=3) := by
  refine ⟨Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega)), ?_⟩
  rw [periodic 5 4 m (by decide) (by decide)]
  rcases hm with a|a <;> rw [a] <;> decide

lemma powform (m : ℕ) : 2^(3*m) = ((2:ℕ)^m)^3 := by rw [Nat.mul_comm 3,pow_mul]

theorem main : H1 → H2 → OMA.R_oeis_a272342_R1.H2 := by
  intro first second y b c d odd_y hb hbc hcd h3 hr h
  have hd := OMA.R_oeis_a272342_R1.low_bit_dvd hb hbc hcd h
  obtain ⟨hy,hu⟩ := height y b c d hb hbc hcd h
  rcases filter_exponents b c d y (d-c) h hb hbc hcd (by omega) hr with
    ⟨hk,ht,hb'⟩ | ⟨_,h4,hs⟩
  · exfalso
    rcases hb' with small | large
    · exact first y b c d odd_y hb hbc hcd h3 hr hk ht small h
    by_cases hc : 7*(d/3) ≤ 3*c
    · exact low_large y b c d (d/3) (by omega) (by omega) hy hu hc hcd hd h
    exact second y b c d odd_y hb hbc hcd h3 hr hk ht large (by omega) h
  obtain ⟨case_three, case_five, case_twin, case_eighteen⟩ := four_cubics
  let m := c/3
  have em : m=c/3 := rfl
  have hz : 1 < (2:ℕ)^m := by
    have hmc : 3 ≤ c := by
      by_contra! hmc
      rcases hs with h|h|h|h|h <;> omega
    exact one_lt_pow₀ (by decide) (by omega)
  rcases hs with hbig|⟨h1,h2,h0⟩|⟨h1,h2,h0⟩|⟨h1,h2,h0⟩|⟨h1,h2,h0⟩
  · exact False.elim (low_large y b c d (d/3) hbig (by omega) hy hu
      (by omega) hcd hd h)
  · have hh : y^3=3+5*(2^m)^3 := by
      rw [h,h1,show c=3*m by omega, show d=2+3*m by omega,pow_add,powform]
      ring
    exact False.elim ((ne_of_gt hz) (case_five y _ hz.le (test_one m (by omega)) hh))
  · have hh : y^3=5+3*(2^m)^3 := by
      rw [h,h1,show c=3*m by omega, show d=1+3*m by omega,pow_add,powform]
      ring
    exact False.elim ((ne_of_gt hz) (case_three y _ hz.le (test_one m (by omega)) hh))
  · have hh : y^3=3+3*(2^m)^3 := by
      rw [h,h1,show c=3*m by omega, show d=1+3*m by omega,pow_add,powform]
      ring
    have ht := case_twin y (2^m) hz (test_two m (by omega)) hh
    rw [ht] at hh
    exact (Nat.pow_left_injective (by decide : (3:ℕ)≠0)) (by norm_num at hh ⊢; exact hh)
  · have hh : y^3=9+18*(2^m)^3 := by
      rw [h,h1,show c=1+3*m by omega, show d=4+3*m by omega,pow_add,pow_add,powform]
      ring
    exact False.elim ((ne_of_gt hz) (case_eighteen y _ hz.le (test_one m (by omega)) hh))

end OMA.R_oeis_a272342_R1_H2_R1
