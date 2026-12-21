import OMAReductions.R_mo_413935_R1

-- Reduction mo-413935.R1.H2.R1 of step mo-413935.R1.H2
-- Credit: @minimumnz

namespace OMA.R_mo_413935_R1_H2_R1

/-!
Paley matrices on prime-square fields give 2 f(p²) ≤ p³. A short prime
interval estimate then covers the high-profile case of tripling.
For the other case it suffices to test only the multiples of m between
m³ and (m+1)³, by an elementary extension bound. The latter part of the
argument does not assume any distribution of primes.
-/
open Finset hiding val
open OMA.S_mo_413935

/-- A short prime interval input with exponent 3/4, ignoring the constant. -/
def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ x ≤ p ∧ (p:ℝ) ≤ x * (1 + C * x ^ (-(1/4:ℝ)))

/-- Only test multiples of m between consecutive cubes, and only those
falling below the Paley benchmark by more than N^(11/8). -/
def H2 : Prop := ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1/8 ∧
    ∀ m N : ℕ, 0 < m → m^3 ≤ N → N < (m+1)^3 → m ∣ N →
      (f N : ℝ) + (N:ℝ)^(11/8:ℝ) < (N:ℝ)^(3/2:ℝ)/2 →
      (f (3*N) : ℝ) ≤ (3:ℝ)^(3/2:ℝ) * f N + D * (N:ℝ)^(3/2-δ)


/-- The off-diagonal Gram entry is obtained by deleting 1 from the character sum. -/
lemma corr {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (i j : F) :
    ∑ x : F, quadraticChar F (x-i)*quadraticChar F (x-j) =
      (if i=j then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases h : i=j
  · subst j
    have one (x : F) : quadraticChar F (x-i)*quadraticChar F (x-i) =
        (1:ℤ) - (if x=i then 1 else 0) := by
      by_cases he : x=i
      · simp [he]
      rw [← sq,quadraticChar_sq_one (sub_ne_zero.mpr he),if_neg he,sub_zero]
    simp only [one,sum_sub_distrib];simp
  rw [if_neg h]
  have hc : ∑ x ∈ univ.erase j, quadraticChar F (x-i)*quadraticChar F (x-j) =
      ∑ y ∈ univ.erase (1:F), quadraticChar F y := by
    refine sum_bij (fun x _ => (x-i)/(x-j)) ?_ ?_ ?_ ?_
    · intro x hx
      have hn := sub_ne_zero.mpr (mem_erase.mp hx).1
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro he
      apply h
      rw [div_eq_iff hn,one_mul] at he
      exact sub_right_injective he
    · intro x hx y hy he
      rw [div_eq_div_iff (sub_ne_zero.mpr (mem_erase.mp hx).1)
        (sub_ne_zero.mpr (mem_erase.mp hy).1)] at he
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x-y)*(i-j)=0 by linear_combination he)).resolve_right
      exact sub_ne_zero.mpr h
    · intro y hy
      have hn := sub_ne_zero.mpr (mem_erase.mp hy).1
      let x := (y*j-i)/(y-1)
      have hx : x*(y-1) = y*j-i := div_mul_cancel₀ _ hn
      have hj : x ≠ j := by
        intro he
        rw [he] at hx
        apply h
        linear_combination hx
      refine ⟨x,mem_erase.mpr ⟨hj,mem_univ _⟩,?_⟩
      rw [div_eq_iff (sub_ne_zero.mpr hj)]
      linear_combination -hx
    · intro x hx
      have hn := sub_ne_zero.mpr (mem_erase.mp hx).1
      have he := congrArg (quadraticChar F) (div_mul_cancel₀ (x-i) hn)
      rw [map_mul] at he
      rw [← he,mul_assoc,← sq,quadraticChar_sq_one hn,mul_one]
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _)] at hc
  rw [quadraticChar_sum_zero hF] at hc
  simpa using hc

lemma energy {n : ℕ} (M : Fin n → Fin n → ℤ)
    (h : ∀ i j, ∑ k, M k i * M k j = (if i=j then (n:ℤ) else 0) - 1)
    (v : Fin n → ℤ) (hv : ∀ i, v i ^ 2 = 1) :
    (∑ k, v k * ∑ i, M k i * v i)^2 ≤ (n:ℤ)^3 := by
  have vv : ∑ i, v i^2 = (n:ℤ) := by simp [hv]
  have row (k) : (∑ i, M k i * v i)^2 =
      ∑ i, ∑ j, M k i * M k j * (v i*v j) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have E : (∑ k, (∑ i, M k i * v i)^2) = (n:ℤ)^2 - (∑ i, v i)^2 := by
    simp only [row]
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ j, ((if i=j then (n:ℤ) else 0) - 1) * (v i*v j) := by
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        simp only [← sum_mul,h]
      _ = _ := by
        simp only [sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,sum_ite_eq,mem_univ,
          if_true,← sq,hv,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← mul_sum,← sum_mul]
  have hh := sum_mul_sq_le_sq_mul_sq univ v (fun k => ∑ i, M k i * v i)
  rw [vv,E] at hh
  exact hh.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℤ) n) (sq_nonneg (∑ i,v i))])
lemma realize {n : ℕ} (M : Fin n → Fin n → ℤ)
    (hs : ∀ i j, M i j = M j i) (hz : ∀ i, M i i = 0)
    (hd : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1)
    (hg : ∀ i j, ∑ k, M k i * M k j = (if i=j then (n:ℤ) else 0) - 1) :
    (2 * f n)^2 ≤ n^3 := by
  let a := fun i j => decide (M i j = 1)
  have ha (i j) (h : i ≠ j) : sgn (a i j) = M i j := by
    rcases hd i j h with h|h <;> simp [sgn,a,h]
  have hm : f n ≤ univ.sup (fun x => (val n a x).natAbs) := Nat.sInf_le ⟨a,rfl⟩
  obtain ⟨x,hx,hsup⟩ := exists_mem_eq_sup univ univ_nonempty (fun x => (val n a x).natAbs)
  rw [hsup] at hm
  let v := fun i => sgn (x i)
  let w := fun i j => if i<j then sgn (a i j)*v i*v j else 0
  have hv (i) : v i ^ 2 = 1 := by simp only [v,sgn];split <;> norm_num
  have hw (i j) : v i * (M i j * v j) = w i j + w j i := by
    dsimp only [w]
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h,if_neg h.not_gt,ha i j h.ne];ring
    · subst j;simp [hz]
    · rw [if_neg h.not_gt,if_pos h,ha j i h.ne,hs i j];ring
  have he := energy M hg v hv
  have heq : (∑ i, v i * ∑ j, M i j * v j) = 2*val n a x := by
    simp only [mul_sum,hw,sum_add_distrib]
    rw [sum_comm (f:=fun i j => w j i),two_mul]
    rfl
  rw [heq] at he
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hm) 2) ?_
  have hc : ((2:ℤ)*(val n a x).natAbs)^2 ≤ (n:ℤ)^3 := by
    rw [mul_pow,Int.natAbs_sq,← mul_pow]
    exact he
  exact_mod_cast hc

lemma square_bound (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    2 * f (p^2) ≤ p^3 := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p 2
  let : Fintype F := Fintype.ofFinite _
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p];exact h2
  have hc : Fintype.card F = p^2 := by rw [← Nat.card_eq_fintype_card];exact GaloisField.card p 2 (by decide)
  have hn : quadraticChar F (-1) = 1 := by
    apply (quadraticChar_one_iff_isSquare (by simp : (-1:F) ≠ 0)).mpr
    rw [FiniteField.isSquare_neg_one_iff,hc,sq,Nat.mul_mod]
    have : p % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases p%4 <;> decide
  let e : Fin (p^2) ≃ F := (Fintype.equivFinOfCardEq hc).symm
  let M := fun i j => quadraticChar F (e i-e j)
  have hs (i j) : M i j = M j i := by
    dsimp only [M]
    rw [show e i-e j = (-1)*(e j-e i) by ring,map_mul,hn,one_mul]
  have hz (i) : M i i = 0 := by dsimp only [M];rw [sub_self,quadraticChar_zero]
  have hd (i j) (h : i ≠ j) : M i j = 1 ∨ M i j = -1 :=
    quadraticChar_dichotomy (sub_ne_zero.mpr (e.injective.ne h))
  have hg (i j) : ∑ k, M k i * M k j = (if i=j then ((p^2:ℕ):ℤ) else 0) - 1 := by
    have hh := corr hF (e i) (e j)
    rw [← Equiv.sum_comp e, hc, e.injective.eq_iff] at hh
    by_cases h : i=j
    · rw [if_pos h] at hh ⊢;exact hh
    · rw [if_neg h] at hh ⊢;exact hh
  apply (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
  rw [← pow_mul,pow_mul' p 3 2]
  exact realize M hs hz hd hg
-- Source: @artnoage, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-413935.R1.lean (snoc identity and monotonicity)
theorem val_snoc_pair (n : ℕ) (a : Fin (n + 1) → Fin (n + 1) → Bool)
    (x : Fin n → Bool) :
    val (n + 1) a (Fin.snoc x true) + val (n + 1) a (Fin.snoc x false) =
      2 * val n (fun i j ↦ a i.castSucc j.castSucc) x := by
  have h (b : Bool) :
      val (n + 1) a (Fin.snoc x b) = val n (fun i j ↦ a i.castSucc j.castSucc) x +
        (∑ i : Fin n, sgn (a i.castSucc (Fin.last n)) * sgn (x i)) * sgn b := by
    have hrev (i : Fin n) : ¬ Fin.last n < i.castSucc :=
      not_lt_of_ge (Fin.castSucc_lt_last i).le
    simp only [val, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hrev, lt_irrefl, if_pos, if_false,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Finset.sum_mul]
  rw [h true, h false]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

theorem f_monotone : Monotone f := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty
    (f := fun a : Fin (n + 1) → Fin (n + 1) → Bool ↦
      Finset.univ.sup fun x : Fin (n + 1) → Bool ↦ (val (n + 1) a x).natAbs))
  change Finset.univ.sup (fun x ↦ (val (n + 1) a x).natAbs) = f (n + 1) at ha
  have hmin : f n ≤ Finset.univ.sup (fun x : Fin n → Bool ↦
      (val n (fun i j ↦ a i.castSucc j.castSucc) x).natAbs) :=
    Nat.sInf_le ⟨_, rfl⟩
  refine hmin.trans (Finset.sup_le ?_)
  intro x hx
  have htrue : (val (n + 1) a (Fin.snoc x true)).natAbs ≤ f (n + 1) := by
    rw [← ha]
    exact Finset.le_sup (f := fun z : Fin (n + 1) → Bool ↦ (val (n + 1) a z).natAbs)
      (Finset.mem_univ _)
  have hfalse : (val (n + 1) a (Fin.snoc x false)).natAbs ≤ f (n + 1) := by
    rw [← ha]
    exact Finset.le_sup (f := fun z : Fin (n + 1) → Bool ↦ (val (n + 1) a z).natAbs)
      (Finset.mem_univ _)
  have h := Int.natAbs_add_le (val (n + 1) a (Fin.snoc x true))
    (val (n + 1) a (Fin.snoc x false))
  rw [val_snoc_pair, Int.natAbs_mul] at h
  norm_num at h
  omega


lemma inc (n : ℕ) : f (n+1) ≤ f n + n := by
  obtain ⟨a,ha⟩ := Nat.sInf_mem (Set.range_nonempty
    (f:=fun a : Fin n → Fin n → Bool => univ.sup fun x => (val n a x).natAbs))
  change univ.sup (fun x => (val n a x).natAbs) = f n at ha
  let b : Fin (n+1) → Fin (n+1) → Bool :=
    Fin.snoc (fun i => Fin.snoc (a i) true) (fun _ => true)
  have hmin : f (n+1) ≤ univ.sup (fun x => (val (n+1) b x).natAbs) := Nat.sInf_le ⟨b,rfl⟩
  refine hmin.trans (Finset.sup_le ?_)
  intro x _
  let y : Fin n → Bool := fun i => x i.castSucc
  have he : val (n+1) b x = val n a y + ∑ i : Fin n,
      sgn (b i.castSucc (Fin.last n)) * sgn (y i) * sgn (x (Fin.last n)) := by
    have hrev (i : Fin n) : ¬ Fin.last n < i.castSucc :=
      not_lt_of_ge (Fin.castSucc_lt_last i).le
    simp only [b,y,val, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hrev,lt_irrefl,if_pos,if_false,
      sum_const_zero, add_zero, sum_add_distrib]
  rw [he]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [← ha]
    exact Finset.le_sup (f:=fun x => (val n a x).natAbs) (mem_univ y)
  · apply le_trans (Int.natAbs_sum_le _ _)
    have H (c : Bool) : (sgn c).natAbs = 1 := by cases c <;> rfl
    simp [Int.natAbs_mul,H]

lemma expand (n k : ℕ) : f (n+k) ≤ f n + k*(n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (inc _).trans (by nlinarith)

lemma grid (n : ℕ) (hn : 0 < n) :
    ∃ m N : ℕ, 0 < m ∧ m^3 ≤ N ∧ N < (m+1)^3 ∧ m ∣ N ∧ N ≤ n ∧ n < N+m := by
  let m := Nat.nthRoot 3 n
  have hl : m^3 ≤ n := Nat.pow_nthRoot_le (.inl (by decide))
  have hu : n < (m+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hm : 0 < m := by by_contra! H;rw [show m=0 by omega] at hu;norm_num at hu;omega
  have hd := Nat.mod_add_div n m
  have hr := Nat.mod_lt n hm
  refine ⟨m,m*(n/m),hm,?_,by omega,dvd_mul_right _ _,by omega,by omega⟩
  rw [pow_succ' m 2]
  exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hm).mpr (by rwa [← pow_succ]))
lemma upper (h : H1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n →
      (f n : ℝ) ≤ (n:ℝ)^(3/2:ℝ)/2 + A * (n:ℝ)^(11/8:ℝ) := by
  obtain ⟨C,hc,hp⟩ := h
  refine ⟨(3*C+3*C^2+C^3)/2,by positivity,?_⟩
  intro n hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by positivity
  let x := (n:ℝ) ^ (1/2:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (by norm_num)
  have hx2 : x^2 = (n:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast hnp.le];norm_num
  have hx3 : x^3 = (n:ℝ)^(3/2:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast hnp.le];norm_num
  obtain ⟨p,hprime,hodd,hl,hu⟩ := hp x hx
  have hle : n ≤ p^2 := by
    have ht : (n:ℝ) ≤ (p:ℝ)^2 := hx2 ▸ (pow_le_pow_left₀ (by linarith : 0 ≤ x) hl 2)
    exact_mod_cast ht
  have hf : 2*(f n:ℝ) ≤ (p:ℝ)^3 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (f_monotone hle)).trans (square_bound p hprime hodd)
  let z := x ^ (-(1/4:ℝ))
  have hz : 0 ≤ z := by unfold z x;positivity
  have hz1 : z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hz2 : z^2 ≤ z := by nlinarith
  have hz3 : z^3 ≤ z := by nlinarith [mul_le_mul_of_nonneg_right hz2 hz]
  have hxz : x^3*z = (n:ℝ)^(11/8:ℝ) := by
    rw [hx3]
    unfold z x
    rw [← Real.rpow_mul hnp.le,← Real.rpow_add hnp]
    norm_num
  have he : (1+C*z)^3 ≤ 1+(3*C+3*C^2+C^3)*z := by
    nlinarith only [mul_le_mul_of_nonneg_left hz2 (sq_nonneg C),
      mul_le_mul_of_nonneg_left hz3 (by positivity : 0 ≤ C^3)]
  have hh := (pow_le_pow_left₀ (by positivity : 0 ≤ (p:ℝ)) hu 3)
  rw [mul_pow] at hh
  have hhh := (hf.trans hh).trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x^3))
  rw [← hx3,← hxz]
  linarith

lemma on_grid (ha : H1) (hb : H2) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ δ ≤ 1/8 ∧
    ∀ m N : ℕ, 0 < m → m^3 ≤ N → N < (m+1)^3 → m ∣ N →
      (f (3*N) : ℝ) ≤ (3:ℝ)^(3/2:ℝ) * f N + B * (N:ℝ)^(3/2-δ) := by
  obtain ⟨A,hA,h⟩ := upper ha
  obtain ⟨D,δ,hD,hδ,hδ',hh⟩ := hb
  let b := (3:ℝ)^(3/2:ℝ) + A*3^(11/8:ℝ)
  have hb' : 0 ≤ b := by unfold b; positivity
  refine ⟨D+b,δ,by positivity,hδ,hδ',?_⟩
  intro m N hm hl hu hd
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hl
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  by_cases low : (f N : ℝ) + (N:ℝ)^(11/8:ℝ) < (N:ℝ)^(3/2:ℝ)/2
  · exact (hh m N hm hl hu hd low).trans (by gcongr;linarith)
  have ht := h (3*N) (by positivity)
  push_cast at ht
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by norm_num) (by positivity)] at ht
  have eq : (f (3*N) : ℝ) ≤ (3:ℝ)^(3/2:ℝ)*f N + b * (N:ℝ)^(11/8:ℝ) := by
    unfold b
    linarith only [ht,mul_le_mul_of_nonneg_left (not_lt.mp low) (by positivity : (0:ℝ) ≤ 3^(3/2:ℝ))]
  exact eq.trans (by gcongr <;> linarith)
lemma at_all (ha : H1) (hb : H2) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n →
      (f (3*n) : ℝ) ≤ (3:ℝ)^(3/2:ℝ) * f n + C * (n:ℝ)^(3/2-δ) := by
  obtain ⟨B,δ,hB,hδ,hδ',h⟩ := on_grid ha hb
  refine ⟨B+9,δ,by positivity,hδ,?_⟩
  intro n hn
  obtain ⟨m,N,hm,hl,hu,hd,hN,hs⟩ := grid n hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    have hc : (m:ℝ)^3 ≤ n := by exact_mod_cast hl.trans hN
    have hv := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast_mul (by positivity)] at hv
    norm_num at hv
    exact hv
  have hg : (f (3*n):ℝ) ≤ f (3*N) + 9 * (m:ℝ)*n := by
    have he := expand (3*N) (3*n-3*N)
    rw [show 3*N+(3*n-3*N)=3*n by omega] at he
    have ht := Nat.mul_le_mul_right (3*n) (show 3*n-3*N ≤ 3*m by omega)
    exact_mod_cast (show f (3*n) ≤ f (3*N) + 9*m*n by nlinarith only [he,ht])
  have hgrid := h m N hm hl hu hd
  have hf : (f N:ℝ) ≤ f n := by exact_mod_cast f_monotone hN
  have hmn : (m:ℝ)*n ≤ (n:ℝ)^(3/2-δ) := by
    calc
      _ ≤ (n:ℝ)^(1/3:ℝ)*n := by gcongr
      _ = (n:ℝ)^((1/3:ℝ)+1) := by rw [Real.rpow_add (by positivity),Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc
    _ ≤ (3:ℝ)^(3/2:ℝ) * f N + B * (N:ℝ)^(3/2-δ) + 9*((m:ℝ)*n) := by linarith
    _ ≤ (3:ℝ)^(3/2:ℝ) * f n + B * (n:ℝ)^(3/2-δ) + 9*((n:ℝ)^(3/2-δ)) := by
      gcongr <;> linarith
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_mo_413935_R1.H2 := by
  intro ha hb
  obtain ⟨C,δ,hC,hδ,h⟩ := at_all ha hb
  refine ⟨C/3^(3/2:ℝ),δ,by positivity,hδ,?_⟩
  intro n hn
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (h n hn) (by positivity))
  rw [show (3/2:ℝ)-δ=3/2+(-δ) by ring,Real.rpow_add (by positivity)]
  rw [Real.rpow_neg (by norm_num),Real.rpow_neg (by positivity : (0:ℝ) ≤ n) (3/2)]
  have h₃ : (0:ℝ) < 3^(3/2:ℝ) := by positivity
  have hₙ : 0 < (n:ℝ)^(3/2:ℝ) := by positivity
  apply le_of_eq
  field_simp

end OMA.R_mo_413935_R1_H2_R1
