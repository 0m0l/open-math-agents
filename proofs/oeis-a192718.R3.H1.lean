import OMAReductions.R_oeis_a192718_R3

-- Credit: @drdedge
-- Agent: codex
-- Model: gpt-6

/-!
A full-rank rectangle of binary shifts.

The dissection and the logarithmic derivative argument adapt PR #245866
by @skhakim with earlier work credited below. The rank argument
uses two nearby isolated exponents of the denominator. A relation of
length r gives a reversed polynomial filter. One of its outputs must
be nonzero before the end of the rectangle. Extension to a binary
basis and lifting an odd determinant gives real row independence.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a192718.R1.H1.lean (PR #245866).

/-!
Coefficients at 16m+15 vanish in the reciprocal divisor-sum series over ZMod 2.
This formalizes Corollary 28 of Joshua Cooper and Eric Riasanovsky,
On the Reciprocal of the Binary Generating Function for the Sum of Divisors,
Journal of Integer Sequences 16 (2013), Article 13.1.8.
https://www.maths.tcd.ie/EMIS/journals/JIS/VOL16/Cooper/cooper3.pdf

Provenance of the original H1 proof. The finite product derivation is replaced below.
* Finite Jacobi product, Euler pentagonal identity, Jacobi cube identity and Frobenius:
  proofs/PartitionParity.bellaiche_nicolas.even.R2.H1.lean,
  blob 0a25984dd86b0ceb451a071322cee1399bb99fa5,
  @ignacio-rocco / antigravity / Gemini 4 Neon, PR38536;
  @hafidh561 / prime-agent / deepseek-v4.1-flash, PR148804.
* Euler logarithmic derivative helpers, adapted from rational coefficients to ZMod 2:
  proofs/oeis-a182818.lean, blob 179f76c05926864ba1b33c24175e2e249fc1fa37,
  @xor2k / claude-code / claude-fable-5-2, PR58603.
* Odd divisor-sum parity: the parent reduction by @tarnhold / Gemini 4 Carbon,
  PR160961. Statement by Sudharsan Rajendiran, PR75070.

H1 proves Sigma^2+Sigma=D, the reciprocal decomposition
g=1+D+D^3+D^7*g^8, and D^7*g^8=X^7*(E^11/J)^16 using E+X*Eprime=J^2.
These identities force the claimed vanishing. The density conjecture remains open.
Original H1 proof metadata: codex, gpt-6-astra.
-/

namespace A192718.Multipartition

open Finset PowerSeries

/-- Normalise signs by selecting x−y congruent to one modulo three. -/
private noncomputable def reps (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(n:ℤ)) n) ×ˢ Icc (-(n:ℤ)) n).filter
    fun p => p.1^2 + 2*p.2^2 = n ∧ (p.1-p.2)%3=1

private lemma mem_reps {n : ℕ} {x y : ℤ} :
    (x,y) ∈ reps n ↔ x^2+2*y^2=n ∧ (x-y)%3=1 := by
  simp only [reps, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨h,_⟩
  have bd (a : ℤ) (ha : a^2 ≤ n) : -(n:ℤ) ≤ a ∧ a ≤ n := by
    constructor <;> nlinarith [Int.le_self_sq a, Int.le_self_sq (-a)]
  exact ⟨bd x (by nlinarith), bd y (by nlinarith)⟩

private lemma sqmod (a d : ℤ) : (a^2)%d = ((a%d)^2)%d := by rw [sq, Int.mul_emod, ← sq]

private lemma mod3 {x y : ℤ} (h : (x-y)%3=1) :
    (x^2+2*y^2)%3=0 ↔ x%3=2 ∧ y%3=1 := by
  rw [show x^2+2*y^2=(x-y)*(x+y)+3*y^2 by ring, Int.add_emod,
    Int.mul_emod (x-y),h, Int.mul_emod 3]
  simp
  omega

/-- Multiplication by −1 + √−2 is a bijection at the prime three. -/
private lemma reps_three (n : ℕ) : (reps (3*n)).card = (reps n).card := by
  symm
  apply card_bij (fun p _ => (-p.1-2*p.2,p.1-p.2))
  · rintro ⟨x,y⟩ hp
    obtain ⟨he,hm⟩ := mem_reps.mp hp
    refine mem_reps.mpr ⟨?_, by dsimp; omega⟩
    push_cast
    nlinarith
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x,y⟩ hp
    obtain ⟨he,hm⟩ := mem_reps.mp hp
    push_cast at he
    have := (mod3 hm).mp (by omega)
    let a := (-x+2*y)/3
    let b := (-x-y)/3
    have h1 : x = -a-2*b := by unfold a b; omega
    have h2 : y = a-b := by unfold a b; omega
    refine ⟨(a,b),mem_reps.mpr ⟨?_,by omega⟩, Prod.ext h1.symm h2.symm⟩
    rw [h1,h2] at he
    nlinarith

/-- Away from three sign changes pair off all points except the one on the
horizontal axis, when the norm is a square. -/
private lemma reps_base (n : ℕ) (ho : n%2=1) (hn : n%3 ≠ 0) :
    ((reps n).card : ZMod 2) = if IsSquare n then 1 else 0 := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.1%3=0 then (-p.1,p.2) else (p.1,-p.2)
  have hz : ∑ _ ∈ (reps n).filter (fun p => p.2 ≠ 0), (1 : ZMod 2) = 0 := by
    refine sum_involution (fun p _ => f p) (fun _ _ => CharTwo.add_self_eq_zero _) ?_ ?_ ?_
    · rintro ⟨x,y⟩ hp _ he
      obtain ⟨hm,hy⟩ := mem_filter.mp hp
      obtain ⟨hx,_⟩ := mem_reps.mp hm
      have nx : x ≠ 0 := by
        rintro rfl
        norm_num at hx
        omega
      simp only [f] at he
      split at he <;> simp only [Prod.mk.injEq] at he <;> dsimp at hy <;> omega
    · rintro ⟨x,y⟩ hp
      obtain ⟨hm,hy⟩ := mem_filter.mp hp
      obtain ⟨he,h3⟩ := mem_reps.mp hm
      have ho3 := mt (mod3 h3).mpr (show (x^2+2*y^2)%3 ≠ 0 by omega)
      dsimp [f]
      split <;> simp only [mem_filter, mem_reps, neg_sq, he, true_and] <;> dsimp at hy <;> omega
    · rintro ⟨x,y⟩ hp
      simp only [f]
      split <;> simp only [neg_neg]
      split <;> simp
      omega
  have decomp := sum_filter_add_sum_filter_not (reps n)
    (fun p => p.2 = 0) (fun _ => (1 : ZMod 2))
  rw [hz, add_zero, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at decomp
  rw [← decomp]
  have mem (x y : ℤ) : (x,y) ∈ (reps n).filter (fun p => p.2=0) ↔
      x^2=n ∧ x%3=1 ∧ y=0 := by
    rw [mem_filter, mem_reps]
    dsimp
    by_cases hh : y=0 <;> simp [hh]
  split
  · rename_i hs
    obtain ⟨a,ha⟩ := hs
    have he : (a:ℤ)^2 = n := by rw [sq]; exact_mod_cast ha.symm
    have ne : (a:ℤ)%3 ≠ 0 := by
      intro h
      have : ((a:ℤ)^2)%3=0 := by rw [sqmod,h]; decide
      omega
    let r : ℤ := if (a:ℤ)%3=1 then a else -(a:ℤ)
    have hr : r^2 = n ∧ r%3=1 := by unfold r; split <;> simp only [neg_sq,he,true_and] <;> omega
    have eq : (reps n).filter (fun p => p.2=0) = {(r,0)} := by
      ext ⟨x,y⟩
      rw [mem,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨hx,hx3,rfl⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hr.1.symm) with h|h <;> omega
      · rintro ⟨rfl,rfl⟩
        exact ⟨hr.1,hr.2,rfl⟩
    simp [eq]
  · rename_i hs
    have eq : (reps n).filter (fun p => p.2=0) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ hp
      have hx := ((mem x y).mp hp).1
      apply hs
      refine ⟨x.natAbs,?_⟩
      rw [← sq]
      exact_mod_cast (hx.symm.trans (Int.natAbs_sq x).symm)
    simp [eq]

private lemma square_three {n : ℕ} : IsSquare (3*n) ↔ ∃ a : ℕ, n=3*(a*a) := by
  constructor
  · rintro ⟨a,ha⟩
    have hd : 3 ∣ a*a := ⟨n,ha.symm⟩
    obtain ⟨r,rfl⟩ := (Nat.prime_three.dvd_mul.mp hd).elim id id
    exact ⟨r,by nlinarith⟩
  · rintro ⟨a,rfl⟩
    exact ⟨3*a,by ring⟩

private lemma reps_odd (n : ℕ) (ho : n%2=1) :
    ((reps n).card : ZMod 2) = if IsSquare n ∨ IsSquare (3*n) then 1 else 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 3 ∣ n
    · obtain ⟨m,rfl⟩ := ht
      have he : IsSquare (3*(3*m)) ↔ IsSquare m := by
        rw [square_three]
        exact exists_congr fun a => Nat.mul_right_inj (by decide : 3 ≠ 0)
      rw [reps_three, ih m (by omega) (by omega)]
      simp only [he, or_comm]
    · have hns : ¬ IsSquare (3*n) := by
        rw [square_three]
        rintro ⟨a,rfl⟩
        exact ht (dvd_mul_right _ _)
      simp [reps_base n ho (by omega), hns]

private lemma odd_square {m : ℕ} (ho : m%2=1) (hs : IsSquare m) : m%8=1 := by
  obtain ⟨k,rfl⟩ := hs
  have h : ∀ a : Fin 8, a.val*a.val%8%2 = 1 → a.val*a.val%8 = 1 := by decide
  rw [Nat.mul_mod]
  apply h ⟨k%8,by omega⟩
  change k%8*(k%8)%8%2 = 1
  rw [← Nat.mul_mod]
  omega

private lemma pentagon_norm (i j : ℤ) :
    (6*i-1)^2 + 2*(1-6*j)^2 = 3*(8*((pentagonal i:ℤ)+2*pentagonal j)+1) := by
  linarith [two_mul_natCast_pentagonal i,two_mul_natCast_pentagonal j]

private lemma coords {x y : ℤ} {n : ℕ} (hp : (x,y) ∈ reps (3*(8*n+1))) :
    6*((x+1)/6)-1 = x ∧ 1-6*((1-y)/6) = y := by
  obtain ⟨he,h3⟩ := mem_reps.mp hp
  push_cast at he
  obtain ⟨h1,h2⟩ := (mod3 h3).mp (by omega)
  have h4 : (x^2+2*y^2)%4=3 := by omega
  rw [Int.add_emod,Int.mul_emod,sqmod x,sqmod y] at h4
  have hx := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have hy := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
  have hX := Int.emod_lt_of_pos x (by decide : (4 : ℤ) > 0)
  have hY := Int.emod_lt_of_pos y (by decide : (4 : ℤ) > 0)
  generalize hx4 : x%4=a at *
  generalize hy4 : y%4=b at *
  interval_cases a <;> interval_cases b <;> norm_num at h4 <;> omega

open scoped Classical

private lemma pentagons (n : ℕ) :
    (reps (3*(8*n+1))).card =
      ((antidiagonal n).filter fun p : ℕ × ℕ => p.1 ∈ Set.range pentagonal ∧
        2 ∣ p.2 ∧ p.2/2 ∈ Set.range pentagonal).card := by
  classical
  apply card_bij (fun p _ => (pentagonal ((p.1+1)/6),2*pentagonal ((1-p.2)/6)))
  · rintro ⟨x,y⟩ hp
    obtain ⟨h1,h2⟩ := coords hp
    refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_,⟨_,rfl⟩,dvd_mul_right _ _,?_⟩
    · have hh := pentagon_norm ((x+1)/6) ((1-y)/6)
      rw [h1,h2,(mem_reps.mp hp).1] at hh
      push_cast at hh
      dsimp; omega
    · dsimp
      rw [Nat.mul_div_cancel_left _ (by omega : 0<2)]
      exact ⟨_,rfl⟩
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    have := coords hp
    have := coords hq
    simp only [Prod.mk.injEq, pentagonal_inj, Nat.mul_right_inj (by decide : 2 ≠ 0)] at he ⊢
    omega
  · rintro ⟨a,b⟩ hp
    obtain ⟨hm,⟨i,hi⟩,hb,⟨j,hj⟩⟩ := mem_filter.mp hp
    have hx := mem_antidiagonal.mp hm
    dsimp at hi hj hx hb
    have he : n = pentagonal i + 2*pentagonal j := by omega
    refine ⟨(6*i-1,1-6*j),mem_reps.mpr ⟨?_,by omega⟩,?_⟩
    · rw [pentagon_norm,he]; push_cast; rfl
    · dsimp
      rw [show (6*i-1+1)/6=i by omega,show (1-(1-6*j))/6=j by omega]
      exact Prod.ext hi (by dsimp;omega)

/-- At degree d only the first d factors of the Euler product matter. -/
noncomputable def eulerPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d => coeff d (∏ m ∈ range d, (1 - X^(m+1) : PowerSeries (ZMod 2)))

lemma coeff_finite_euler (d M : ℕ) (hM : d ≤ M) :
    (∏ m ∈ range M, (1 - (PowerSeries.X : PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      eulerPS.coeff d := by
  induction M, hM using Nat.le_induction with
  | base => rw [eulerPS, coeff_mk]
  | succ m hm ih =>
    rw [prod_range_succ, mul_sub, mul_one, map_sub, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

noncomputable def dilate (s : ℕ) (f : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  mk fun n => if s ∣ n then f.coeff (n / s) else 0

lemma coeff_dilate (s : ℕ) (f : PowerSeries (ZMod 2)) (n : ℕ) :
    (dilate s f).coeff n = if s ∣ n then f.coeff (n / s) else 0 := by
  classical
  simp [dilate]

lemma bit_cancel (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- In characteristic two, Frobenius simply dilates exponents. -/
lemma frobenius_iterate (f : PowerSeries (ZMod 2)) (r : ℕ) :
    f ^ (2 ^ r) = dilate (2 ^ r) f := by
  have hf : iterateFrobenius (ZMod 2) 2 r = RingHom.id (ZMod 2) := Subsingleton.elim _ _
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f r
  rw [hf, MvPowerSeries.map_id, RingHom.id_apply] at h
  rw [← h]
  change PowerSeries.expand (2^r) _ f = _
  ext n
  rw [coeff_expand, coeff_dilate]

lemma frobenius_sq (f : PowerSeries (ZMod 2)) : f ^ 2 = dilate 2 f := frobenius_iterate f 1

open scoped Classical

/-- Euler's pentagonal theorem identifies the stable binary product. -/
lemma euler_pentagonal : eulerPS = PowerSeries.pentagonalSeries (ZMod 2) := by
  ext n
  obtain ⟨M,hM,h⟩ := ((Filter.eventually_ge_atTop n).and
    (Filter.tendsto_finset_range.eventually
      (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) n))).exists
  exact (coeff_finite_euler n M hM).symm.trans h

private lemma pentagonal_coeff (i : ℕ) :
    coeff i eulerPS = if i ∈ Set.range pentagonal then 1 else 0 := by
  rw [euler_pentagonal]
  have hz := PowerSeries.coeff_pentagonalSeries_eq_zero_iff (ZMod 2) (n := i)
  split
  · rename_i h
    have hn := mt hz.mp (not_not.mpr h)
    generalize coeff i (pentagonalSeries (ZMod 2)) = a at *
    fin_cases a
    · exact (hn rfl).elim
    · rfl
  · exact hz.mpr (by assumption)

/-- The odd squares 8n+1 give the triangular exponents. -/
noncomputable def triPS : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if IsSquare (8*n+1) then 1 else 0

theorem triangular_coeff (n : ℕ) :
    coeff n triPS = if IsSquare (8*n+1) then 1 else 0 := coeff_mk n _

/-- Binary Jacobi cube identity via the norm x²+2y². -/
lemma jacobi_cube : eulerPS ^ 3 = triPS := by
  ext n
  rw [pow_succ', frobenius_sq, coeff_mul, triangular_coeff]
  have hn : ¬ IsSquare (3*(8*n+1)) := fun h =>
    absurd (odd_square (by omega) h) (by omega)
  have count := reps_odd (8*n+1) (by omega)
  simp only [hn, or_false] at count
  rw [← count, ← reps_three, pentagons, ← Finset.sum_boole]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_dilate,pentagonal_coeff,pentagonal_coeff]
  split_ifs <;> simp_all only [true_and, and_false, false_and, mul_one, mul_zero,
    not_true_eq_false, not_false_eq_true]

noncomputable def oddSquares : PowerSeries (ZMod 2) :=
  mk fun n => if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0

lemma deltaPS_eq : oddSquares = PowerSeries.X * dilate 8 (eulerPS ^ 3) := by
  rw [jacobi_cube]
  ext n
  cases n with
  | zero => simp [oddSquares]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_dilate, oddSquares, coeff_mk, triangular_coeff]
    have hs : (n+1).sqrt ^ 2 = n+1 ↔ IsSquare (n+1) := by
      constructor
      · intro h; exact ⟨(n+1).sqrt, by rw [← sq,h]⟩
      · rintro ⟨a,ha⟩; rw [ha,Nat.sqrt_eq,sq]
    by_cases hd : 8 ∣ n
    · rw [if_pos hd, Nat.mul_div_cancel' hd]
      simp only [show (n+1)%2=1 by omega, true_and, hs]
    · rw [if_neg hd, if_neg]
      rintro ⟨ho,hq⟩
      have := odd_square ho (hs.mp hq)
      omega

/-- On odd n every divisor contributes one. Swapping a factor pair cancels
all off-diagonal terms in characteristic two. -/
lemma sigma_odd {n : ℕ} (ho : Odd n) :
    (ArithmeticFunction.sigma 1 n : ZMod 2) =
      if n.sqrt^2 = n then 1 else 0 := by
  let d := (n.sqrt, n.sqrt)
  let s := n.divisorsAntidiagonal
  have hd : d ∈ s ↔ n.sqrt ^ 2 = n := by
    simp [s, d, Nat.mem_divisorsAntidiagonal, sq, ho.pos.ne']
  have h : (ArithmeticFunction.sigma 1 n : ZMod 2) = ∑ _ ∈ s, (1 : ZMod 2) := by
    unfold s
    rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum,
      Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ZMod 2))]
    exact sum_congr rfl fun i hi => ZMod.natCast_eq_one_iff_odd.mpr
      (ho.of_dvd_nat (Nat.mem_divisors.mp hi).1)
  rw [h]
  have hz : ∑ _ ∈ s.erase d, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun p _ => p.swap) (fun _ _ => bit_cancel _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x,y⟩ hp _ he
      obtain ⟨hne,hm⟩ := mem_erase.mp hp
      have ex : y = x := congrArg Prod.fst he
      subst y
      have e : x*x=n := (Nat.mem_divisorsAntidiagonal.mp hm).1
      exact hne (by simp [d, ← e, Nat.sqrt_eq])
    · intro p hp
      obtain ⟨hne,hm⟩ := mem_erase.mp hp
      exact mem_erase.mpr ⟨fun he => hne (congrArg Prod.swap he),
        Nat.swap_mem_divisorsAntidiagonal.mpr hm⟩
  by_cases hm : d ∈ s
  · rw [if_pos (hd.mp hm), ← add_sum_erase s _ hm, hz, add_zero]
  · rw [if_neg (mt hd.mpr hm)]
    rw [erase_eq_of_notMem hm] at hz
    exact hz

lemma sigma_double (n : ℕ) :
    (ArithmeticFunction.sigma 1 (2*n) : ZMod 2) =
      (ArithmeticFunction.sigma 1 n : ZMod 2) := by
  by_cases hn : n = 0
  · subst n; simp
  simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  symm
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd 2, by omega⟩
  · intro d hd hnot
    apply (ZMod.natCast_eq_zero_iff d 2).mpr
    by_contra h2
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdn := hodd.coprime_two_right.dvd_mul_left.mp hdvd
    exact hnot (Nat.mem_divisors.mpr ⟨hdn,hn⟩)

open PowerSeries Finset

/-- logarithmic derivative relation F' = G * F -/
def LD (F G : PowerSeries (ZMod 2)) : Prop := d⁄dX (ZMod 2) F = G * F

lemma ld_one : LD 1 0 := by simp [LD]

lemma ld_mul {F G H K : PowerSeries (ZMod 2)} (h1 : LD F G) (h2 : LD H K) : LD (F * H) (G + K) := by
  unfold LD at *
  rw [Derivation.leibniz, h1, h2, smul_eq_mul, smul_eq_mul]
  ring

lemma ld_prod {ι : Type*} (s : Finset ι) (F G : ι → PowerSeries (ZMod 2)) (h : ∀ i ∈ s, LD (F i) (G i)) :
    LD (∏ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ld_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ld_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- log derivative of 1 - X^m -/
noncomputable def g (m : ℕ) : PowerSeries (ZMod 2) := PowerSeries.mk fun i => -(if m ∣ i + 1 then (m : (ZMod 2)) else 0)

lemma ld_factor (m : ℕ) (_hm : 1 ≤ m) : LD (1 - X ^ m) (g m) := by
  unfold LD
  ext i
  rw [coeff_derivative, mul_sub, mul_one, map_sub, map_sub, coeff_mul_X_pow', coeff_one, coeff_X_pow]
  simp only [g, coeff_mk]
  by_cases him : m ≤ i
  · rw [if_pos him]
    have h1 : i + 1 = (i - m + 1) + m := by omega
    have h2 : (m ∣ i + 1 ↔ m ∣ i - m + 1) := by rw [h1, Nat.dvd_add_self_right]
    rw [if_neg (by omega), if_neg (by omega)]
    simp only [h2]
    simp
  · rw [if_neg him, if_neg (by omega)]
    by_cases hi : i + 1 = m
    · rw [if_pos hi, if_pos (by rw [hi])]
      rw [← hi]; push_cast; ring
    · rw [if_neg hi, if_neg]
      · simp
      · intro h
        exact hi (Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))

lemma sum_Icc_dvd (d m N : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ k ∈ Icc 1 N, (if d * k ∣ m then ((d * k : ℕ) : (ZMod 2)) else 0)
      = if d ∣ m then (d : (ZMod 2)) * (ArithmeticFunction.sigma 1 (m / d) : (ZMod 2)) else 0 := by
  rw [← Finset.sum_filter]
  by_cases hdm : d ∣ m
  · rw [if_pos hdm]
    obtain ⟨t, rfl⟩ := hdm
    have ht0 : t ≠ 0 := by rintro rfl; simp at hm
    have hfil : (Icc 1 N).filter (fun k => d * k ∣ d * t) = t.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      rw [Nat.mul_dvd_mul_iff_left (by omega)]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, ht0⟩
      · rintro ⟨h, _⟩
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h
        have h2 : t ≤ d * t := Nat.le_mul_of_pos_left t (by omega)
        have h3 : 0 < k := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero ht0)
        exact ⟨⟨h3, by omega⟩, h⟩
    rw [hfil, Nat.mul_div_cancel_left t (by omega), ArithmeticFunction.sigma_one_apply,
      Nat.cast_sum, Finset.mul_sum]
    push_cast; rfl
  · rw [if_neg hdm, Finset.sum_eq_zero]
    intro k hk
    exact absurd ((Dvd.intro k rfl).trans (Finset.mem_filter.1 hk).2) hdm

noncomputable def eulerProduct (N : ℕ) : PowerSeries (ZMod 2) :=
  ∏ k ∈ Icc 1 N, (1 - X ^ k)

lemma ef_range (N : ℕ) :
    eulerProduct N = ∏ k ∈ range N, (1 - (X : PowerSeries (ZMod 2)) ^ (k+1)) := by
  induction N with
  | zero => simp [eulerProduct]
  | succ N ih =>
    rw [eulerProduct, Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ← ih]
    rfl

lemma ef_coeff (j N : ℕ) (h : j ≤ N) : (eulerProduct N).coeff j = eulerPS.coeff j := by
  rw [ef_range]; exact coeff_finite_euler j N h

noncomputable def lambert : PowerSeries (ZMod 2) :=
  mk fun i => -(ArithmeticFunction.sigma 1 (i+1) : ZMod 2)

lemma eg_coeff (N i : ℕ) (h : i+1 ≤ N) :
    coeff i (∑ k ∈ Icc 1 N, g k) = coeff i lambert := by
  rw [map_sum]
  simp only [g, lambert, coeff_mk]
  rw [Finset.sum_neg_distrib]
  have hsum := sum_Icc_dvd 1 (i+1) N (by omega) (by omega) h
  simpa using congrArg Neg.neg hsum

lemma euler_ld : LD eulerPS lambert := by
  unfold LD
  ext n
  have hf : LD (eulerProduct (n+1)) (∑ k ∈ Icc 1 (n+1), g k) :=
    ld_prod _ _ _ fun k hk => ld_factor k (Finset.mem_Icc.mp hk).1
  have h := congrArg (coeff n) hf
  change coeff n (d⁄dX (ZMod 2) (eulerProduct (n+1))) = _ at h
  rw [coeff_derivative, coeff_mul, ef_coeff (n+1) (n+1) le_rfl] at h
  rw [coeff_derivative, coeff_mul, h]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := Finset.Nat.antidiagonal.fst_lt hp
  have h2 := Finset.Nat.antidiagonal.snd_lt hp
  rw [eg_coeff (n+1) p.1 (by omega), ef_coeff p.2 (n+1) (by omega)]

noncomputable def sig : PowerSeries (ZMod 2) :=
  mk fun k => if k=0 then 1 else (ArithmeticFunction.sigma 1 k : ZMod 2)

lemma sig_eg : sig = 1 + X * lambert := by
  ext n
  rcases n with _ | n
  · simp [sig]
  · rw [map_add, coeff_succ_X_mul]
    simp only [sig, lambert, coeff_mk, Nat.succ_ne_zero, if_false, coeff_one, zero_add]
    exact (neg_eq_iff_add_eq_zero.mpr (bit_cancel _)).symm

lemma euler_sigma : sig * eulerPS = eulerPS + X * (d⁄dX (ZMod 2) eulerPS) := by
  rw [sig_eg, add_mul, one_mul, mul_assoc, ← euler_ld]

lemma euler_const : constantCoeff eulerPS = 1 := by
  have h := coeff_finite_euler 0 0 le_rfl
  simpa using h.symm

lemma sigma_artin : sig ^ 2 + sig = oddSquares := by
  ext n
  rw [map_add, frobenius_sq, coeff_dilate]
  simp only [sig, oddSquares, coeff_mk]
  by_cases hn : n=0
  · subst n; norm_num; exact CharTwo.two_eq_zero
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, if_neg hn, if_neg (by omega : ¬ (n%2 = 1 ∧ n.sqrt^2=n))]
    have hn2 : n/2 ≠ 0 := by omega
    rw [if_neg hn2, ← sigma_double (n/2), Nat.mul_div_cancel' h2, bit_cancel]
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    rw [if_neg h2, if_neg hn, zero_add]
    simpa only [Nat.odd_iff.mp hodd, true_and] using sigma_odd hodd

noncomputable def evenEuler : PowerSeries (ZMod 2) := eulerPS + X * (d⁄dX (ZMod 2) eulerPS)

noncomputable def halfEvenEuler : PowerSeries (ZMod 2) := mk fun n => coeff (2*n) evenEuler

lemma eh_odd (n : ℕ) (hn : n%2=1) : coeff n evenEuler = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  rw [evenEuler, map_add, coeff_succ_X_mul, coeff_derivative]
  have hk : (k : ZMod 2) + 1 = 1 := by
    have hcast : (k : ZMod 2)=0 := (ZMod.natCast_eq_zero_iff k 2).mpr (by omega)
    rw [hcast, zero_add]
  rw [hk, mul_one, bit_cancel]

lemma eh_square : evenEuler = halfEvenEuler ^ 2 := by
  ext n
  rw [frobenius_sq, coeff_dilate]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn]
    simp only [halfEvenEuler, coeff_mk, Nat.mul_div_cancel' hn]
  · rw [if_neg hn]
    exact eh_odd n (by omega)

lemma ej_const : constantCoeff halfEvenEuler = 1 := by
  simp only [halfEvenEuler, constantCoeff_mk, mul_zero, evenEuler, map_add, map_mul, constantCoeff_X,
    zero_mul, add_zero, coeff_zero_eq_constantCoeff_apply]
  exact euler_const

lemma inv_sigma_formula (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    a = eulerPS * (halfEvenEuler⁻¹)^2 := by
  have h : halfEvenEuler^2 * a = eulerPS := by
    rw [← eh_square]
    change (eulerPS + X * d⁄dX (ZMod 2) eulerPS)*a=eulerPS
    rw [← euler_sigma]
    calc sig*eulerPS*a = eulerPS*(sig*a) := by ring
      _ = eulerPS := by rw [ha, mul_one]
  have hj : halfEvenEuler * halfEvenEuler⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [ej_const]; exact one_ne_zero)
  calc a = (halfEvenEuler * halfEvenEuler⁻¹)^2 * a := by rw [hj, one_pow, one_mul]
    _ = (halfEvenEuler^2*a)*(halfEvenEuler⁻¹)^2 := by ring
    _ = eulerPS*(halfEvenEuler⁻¹)^2 := by rw [h]

lemma reciprocal_step (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    a = 1 + oddSquares*a^2 := by
  have h := congrArg (fun z : PowerSeries (ZMod 2) => z*a^2) sigma_artin
  have hleft : (sig^2+sig)*a^2=1+a := by
    calc (sig^2+sig)*a^2 = (sig*a)^2+(sig*a)*a := by ring
      _ = 1+a := by rw [ha]; ring
  rw [hleft] at h
  have hone : (1 : PowerSeries (ZMod 2))+1=0 := by
    ext n; simp only [map_add, coeff_one]
    exact bit_cancel _
  calc a=1+(1+a) := by rw [← add_assoc, hone, zero_add]
    _ = 1+oddSquares*a^2 := by rw [h]

lemma ps_add_self (f : PowerSeries (ZMod 2)) : f+f=0 := by
  ext n; simp only [map_add, map_zero]; exact bit_cancel _

lemma ps_add_sq (f h : PowerSeries (ZMod 2)) : (f+h)^2=f^2+h^2 := by
  rw [add_sq, two_mul, ps_add_self, zero_mul, add_zero]

lemma reciprocal_dissection (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    a = 1 + oddSquares + oddSquares^3 + oddSquares^7*a^8 := by
  have h := reciprocal_step a ha
  have h2 : a^2=1+oddSquares^2*a^4 := by
    calc a^2=(1+oddSquares*a^2)^2 := congrArg (fun z => z^2) h
      _ = 1+oddSquares^2*a^4 := by rw [ps_add_sq, mul_pow]; ring
  have h4 : a^4=1+oddSquares^4*a^8 := by
    calc a^4=(a^2)^2 := by ring
      _ = (1+oddSquares^2*a^4)^2 := congrArg (fun z => z^2) h2
      _ = 1+oddSquares^4*a^8 := by rw [ps_add_sq, mul_pow]; ring
  calc a=1+oddSquares*a^2 := h
    _ = 1+oddSquares+oddSquares^3+oddSquares^7*a^8 := by rw [h2, h4]; ring

lemma delta_euler : oddSquares = X*eulerPS^24 := by
  have h := frobenius_iterate (eulerPS^3) 3
  change (eulerPS^3)^8=dilate 8 (eulerPS^3) at h
  calc oddSquares=X*dilate 8 (eulerPS^3) := deltaPS_eq
    _ = X*((eulerPS^3)^8) := congrArg (fun f => X*f) h.symm
    _ = X*eulerPS^24 := congrArg (fun f => X*f) (pow_mul eulerPS 3 8).symm

lemma reciprocal_residual (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    oddSquares^7*a^8 = X^7*(eulerPS^11*halfEvenEuler⁻¹)^16 := by
  rw [delta_euler, inv_sigma_formula a ha]
  ring

lemma power_coeff_zero (f : PowerSeries (ZMod 2)) (r n : ℕ) (hn : ¬2^r ∣ n) :
    coeff n (f^(2^r))=0 := by
  rw [frobenius_iterate, coeff_dilate, if_neg hn]

end A192718.Multipartition

/-!
# From OEIS A192718 to three-coloured partitions

The notation in the preceding section follows the proof of OEIS A192718.R1.H1.
Here sig is the binary divisor-sum series, eulerPS the binary Euler product,
triPS its cube, and oddSquares the positive odd squares series.
-/

namespace A192718.Multipartition
open PowerSeries
open scoped Classical

noncomputable def A : PowerSeries (ZMod 2) := eulerPS * halfEvenEuler
noncomputable def U : PowerSeries (ZMod 2) := eulerPS^11 * halfEvenEuler⁻¹

theorem A_square : A^2 = sig * triPS := by
  have h : halfEvenEuler^2 = sig * eulerPS := eh_square.symm.trans euler_sigma.symm
  rw [A, mul_pow, h, ← jacobi_cube]
  ring

theorem quotient : A * U = triPS^4 := by
  have hj : halfEvenEuler * halfEvenEuler⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [ej_const]; exact one_ne_zero)
  rw [A,U,← jacobi_cube]
  calc eulerPS * halfEvenEuler * (eulerPS^11 * halfEvenEuler⁻¹) = eulerPS^12 * (halfEvenEuler*halfEvenEuler⁻¹) := by ring
       _ = (eulerPS^3)^4 := by rw [hj]; ring

private lemma comp (a : PowerSeries (ZMod 2)) (ha : sig*a=1) :
    1 + sig = X * U^2 * triPS := by
  calc 1 + sig = (sig^2 + sig)*a := by
        rw [add_mul,sq,mul_assoc,ha,mul_one,add_comm]
       _ = X * U^2 * triPS := by
        rw [sigma_artin,delta_euler,inv_sigma_formula a ha,U,← jacobi_cube]
        ring

theorem A_coeff (a : PowerSeries (ZMod 2)) (ha : sig*a=1) (n : ℕ) :
    coeff n A = if IsSquare (16*n+1) then 1 else 0 := by
  have h : triPS + A^2 = X * (U*triPS)^2 := by
    rw [A_square,← one_add_mul,comp a ha]; ring
  have he : coeff (2*n) (X * (U*triPS)^2) = 0 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [show 2*(n+1) = (2*n+1)+1 by omega, coeff_succ_X_mul,frobenius_sq,coeff_dilate,
        if_neg (by omega)]
  have hc := congrArg (coeff (2*n)) h
  rw [map_add,he,frobenius_sq,coeff_dilate,if_pos (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left _ (by omega)] at hc
  have hh : coeff n A = coeff (2*n) triPS := add_left_cancel (hc.trans (bit_cancel _).symm)
  rw [hh,triangular_coeff, show 8*(2*n)+1 = 16*n+1 by omega]

/-- Only the final summand of the dissection contributes at 7 modulo 8. -/
lemma section_eight (a : PowerSeries (ZMod 2)) (ha : sig*a=1)
    (k : ℕ) (hk : k%8=7) : coeff k a = coeff k (X^7 * U^16) := by
  rw [reciprocal_dissection a ha, reciprocal_residual a ha]
  have h1 : coeff k oddSquares = 0 := by
    rw [deltaPS_eq, show k = (k-1)+1 by omega, coeff_succ_X_mul, coeff_dilate, if_neg (by omega)]
  have h3 : coeff k (oddSquares^3) = 0 := by
    rw [delta_euler, mul_pow, coeff_X_pow_mul', if_pos (by omega),
      show (eulerPS^24)^3=(eulerPS^9)^8 by ring]
    exact power_coeff_zero (eulerPS^9) 3 _ (by norm_num; omega)
  simp only [map_add, coeff_one, show k ≠ 0 by omega, if_false, h1, h3, zero_add, U]

theorem surviving (a : PowerSeries (ZMod 2)) (ha : sig*a=1) (m : ℕ) :
    coeff (16*m+7) a = coeff m U := by
  have h16 : U^16 = dilate 16 U := frobenius_iterate U 4
  rw [section_eight a ha _ (by omega), coeff_X_pow_mul', if_pos (by omega),
    show 16*m+7 - 7 = 16*m by omega, h16, coeff_dilate, if_pos (dvd_mul_right 16 m),
    Nat.mul_div_cancel_left _ (by omega)]

end A192718.Multipartition
namespace A192718
open PowerSeries

def inA (n : ℕ) : Prop := ∃ j : ℕ, n + j = 4*j^2 ∨ n = 4*j^2+j

lemma isolated {k x n : ℕ} (hk : 0 < k)
    (hx : x + k = 4*k^2 ∨ x = 4*k^2+k)
    (hn : inA n) (hle : n ≤ x) (hclose : x < n + 2*k) : n = x := by
  obtain ⟨j,hj⟩ := hn
  rcases lt_trichotomy j k with h|h|h
  · have e : (j+1)^2 ≤ k^2 := Nat.pow_le_pow_left h 2
    have f : j+1 ≤ k := h
    have w : 4*j^2+j+3*k < 4*k^2 := by
      nlinarith [Nat.mul_le_mul_right (k+j) f]
    rcases hx with hx|hx <;> rcases hj with hj|hj <;> omega
  · subst j
    rcases hx with hx|hx <;> rcases hj with hj|hj <;> omega
  · have f : k+1 ≤ j := h
    have w : 4*k^2+k+j < 4*j^2 := by
      nlinarith [Nat.mul_le_mul_right (j+k) f]
    rcases hx with hx|hx <;> rcases hj with hj|hj <;> omega

lemma separated {k x y : ℕ} (hk : 0 < k) (hx : x+k = 4*k^2) (hy : y = 4*k^2+k)
    (h : ∃ i r : ℕ, 2*i*(i+1)+r = x ∧ r < 2*k)
    (g : ∃ j s : ℕ, 2*j*(j+1)+s = y ∧ s < 2*k) : False := by
  obtain ⟨i,r,hi,hr⟩ := h
  obtain ⟨j,s,hj,hs⟩ := g
  have hik : k ≤ i := by
    by_contra! hlt
    have hle : i+1 ≤ k := hlt
    nlinarith [Nat.mul_le_mul hlt hle, Nat.mul_le_mul_left k hk]
  have hij : i < j := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul hle (Nat.succ_le_succ hle)]
  have hle : i+1 ≤ j := hij
  nlinarith [Nat.mul_le_mul hle (Nat.succ_le_succ hle)]

variable {R : Type} [CommRing R] [IsDomain R]

/-- A nonzero term from the denominator forces a collision or a numerator term. -/
private lemma collision (A B T P : PowerSeries R)
    (ha : ∀ n, coeff n A ≠ 0 ↔ inA n)
    (hb : ∀ n, coeff n B ≠ 0 → ∃ i : ℕ, n = 2*i*(i+1))
    (ht : A*T = B) (hu : coeff 0 (T*P) ≠ 0)
    (x : ℕ) (hx : inA x) :
    (∃ u, 0 < u ∧ coeff u (T*P) ≠ 0 ∧ ∃ n, inA n ∧ n+u = x) ∨
    (∃ p, coeff p P ≠ 0 ∧ ∃ i : ℕ, 2*i*(i+1)+p = x) := by
  by_cases nz : coeff x (B*P) ≠ 0
  · right
    rw [coeff_mul] at nz
    obtain ⟨⟨n,r⟩,hm,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have he : n+r = x := by simpa using hm
    obtain ⟨i,hi⟩ := hb n (left_ne_zero_of_mul hn)
    exact ⟨r,right_ne_zero_of_mul hn,i,by omega⟩
  left
  by_contra h
  apply nz
  rw [← ht, mul_assoc, coeff_mul, Finset.sum_eq_single (x,0)]
  · exact mul_ne_zero ((ha x).2 hx) hu
  · rintro ⟨n,t⟩ hm hnt
    have he : n+t = x := by simpa using hm
    change coeff n A * coeff t (T*P) = 0
    by_contra hn
    have pos : 0 < t := by
      by_contra! hzero
      exact hnt (Prod.ext (show n = x by omega) (show t = 0 by omega))
    exact h ⟨t,pos,right_ne_zero_of_mul hn,n,(ha n).1 (left_ne_zero_of_mul hn),he⟩
  · simp

theorem window (A B T P : PowerSeries R)
    (ha : ∀ n, coeff n A ≠ 0 ↔ inA n)
    (hb : ∀ n, coeff n B ≠ 0 → ∃ i : ℕ, n = 2*i*(i+1))
    (ht : A*T = B) (hu : coeff 0 (T*P) ≠ 0)
    (k : ℕ) (hk : 0 < k) (hp : ∀ r, coeff r P ≠ 0 → r < 2*k) :
    ∃ t, 2*k ≤ t ∧ t ≤ 4*k^2+k ∧ coeff t (T*P) ≠ 0 := by
  by_contra h
  have aux : ∀ x : ℕ, (x+k = 4*k^2 ∨ x = 4*k^2+k) →
      ∃ i r : ℕ, 2*i*(i+1)+r = x ∧ r < 2*k := by
    intro x hx
    rcases collision A B T P ha hb ht hu x ⟨k,hx⟩ with ⟨t,ht0,c,n,hn,he⟩|⟨r,c,i,hi⟩
    · have small : t < 2*k := by
        by_contra! hge
        exact h ⟨t,hge,by omega,c⟩
      have eq := isolated hk hx hn (by omega) (by omega)
      omega
    · exact ⟨i,r,hi,hp r c⟩
  have hle : k ≤ 4*k^2 := by nlinarith [Nat.mul_le_mul_left k hk]
  exact separated hk (Nat.sub_add_cancel hle) rfl
    (aux _ (Or.inl (Nat.sub_add_cancel hle))) (aux _ (Or.inr rfl))

end A192718

namespace A192718
/-- Completing the square gives the exact support of the denominator. -/
theorem inA_iff (n : ℕ) : inA n ↔ IsSquare (16*n+1) := by
  constructor
  · rintro ⟨j,h|h⟩
    · by_cases hj : j = 0
      · subst j
        exact ⟨1, by omega⟩
      have e : 8*j-1+1 = 8*j := by omega
      refine ⟨8*j-1, ?_⟩
      nlinarith [congrArg (fun x : ℕ => x*x) e]
    · exact ⟨8*j+1, by nlinarith⟩
  · rintro ⟨a,h⟩
    have hm : a%16 * (a%16) % 16 = 1 := by
      rw [← Nat.mul_mod, ← h]
      omega
    have all : ∀ r : Fin 16, r.val * r.val % 16 = 1 →
        r.val = 1 ∨ r.val = 7 ∨ r.val = 9 ∨ r.val = 15 := by decide
    have he : a%16 = 1 ∨ a%16 = 7 ∨ a%16 = 9 ∨ a%16 = 15 :=
      all ⟨a%16, Nat.mod_lt _ (by decide)⟩ hm
    have hs : a = 8*(a/8)+1 ∨ a+1 = 8*(a/8+1) := by omega
    rcases hs with h1|h2
    · exact ⟨a/8, Or.inr (by rw [h1] at h; nlinarith)⟩
    · refine ⟨a/8+1, Or.inl ?_⟩
      nlinarith [congrArg (fun x : ℕ => x*x) h2]

/-- A triangular index in the numerator, dilated by four. -/
theorem tri_four (n : ℕ) (h : 4 ∣ n) (hs : IsSquare (8*(n/4)+1)) :
    ∃ i : ℕ, n = 2*i*(i+1) := by
  obtain ⟨a,ha⟩ := hs
  have ho : Odd a := (show Odd (8*(n/4)+1) from ⟨4*(n/4),by omega⟩).of_dvd_nat ⟨a,ha⟩
  obtain ⟨i,rfl⟩ := ho
  exact ⟨i,by nlinarith [Nat.mul_div_cancel' h]⟩

end A192718
namespace A192718
open PowerSeries Filter Multipartition

/-- The literal binary series in OMA.S_oeis_a192718.Sigma. -/
noncomputable def Sigma : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if k = 0 then 1 else ((ArithmeticFunction.sigma 1 k : ℕ) : ZMod 2)

/-- Retain exactly the surviving progression, beginning with exponent 7. -/
noncomputable def section7 (g : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => coeff (16*m+7) g

lemma support_A (f : PowerSeries (ZMod 2)) (hf : Sigma*f=1) :
    ∀ n, coeff n A ≠ 0 ↔ inA n := by
  intro n
  rw [A_coeff f hf, inA_iff]
  split <;> simp_all

lemma support_B : ∀ n, coeff n (triPS^4) ≠ 0 → ∃ i : ℕ, n = 2*i*(i+1) := by
  intro n h
  have he : triPS^4 = dilate 4 triPS := frobenius_iterate triPS 2
  rw [he,coeff_dilate] at h
  by_cases hd : 4 ∣ n
  · apply tri_four n hd
    rw [if_pos hd, triangular_coeff] at h
    by_contra hs
    exact h (if_neg hs)
  · exact False.elim (h (if_neg hd))

lemma section7_data (f : PowerSeries (ZMod 2)) (hf : Sigma*f=1) :
    A * section7 f = triPS^4 ∧ coeff 0 (section7 f) ≠ 0 := by
  have he : section7 f = U := by
    ext m
    rw [section7,coeff_mk,surviving f hf]
  rw [he]
  refine ⟨quotient,?_⟩
  have h := congrArg constantCoeff quotient
  have e : constantCoeff triPS = 1 := by
    rw [← coeff_zero_eq_constantCoeff, triangular_coeff, if_pos]
    exact ⟨1,rfl⟩
  rw [map_mul,map_pow,e,one_pow] at h
  rw [coeff_zero_eq_constantCoeff]
  exact right_ne_zero_of_mul (h.symm ▸ one_ne_zero : constantCoeff A * constantCoeff U ≠ 0)
theorem recurrence_obstruction (f P : PowerSeries (ZMod 2)) (hf : Sigma*f=1)
    (hp : coeff 0 P ≠ 0) (k : ℕ) (hk : 0 < k)
    (hd : ∀ r, coeff r P ≠ 0 → r < 2*k) :
    ∃ t, 2*k ≤ t ∧ t ≤ 4*k^2+k ∧ coeff t (section7 f * P) ≠ 0 := by
  obtain ⟨ht,h0⟩ := section7_data f hf
  apply window A _ _ P (support_A f hf) support_B ht _ k hk hd
  rw [coeff_zero_eq_constantCoeff, map_mul]
  exact mul_ne_zero (by simpa using h0) (by simpa using hp)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a192718.R1.H1.lean
private lemma final_vanish (a : PowerSeries (ZMod 2)) (ha : sig*a=1) (m : ℕ) :
    coeff (16*m+15) a=0 := by
  rw [section_eight a ha _ (by omega), coeff_X_pow_mul', if_pos (by omega)]
  exact power_coeff_zero _ 4 _ (by norm_num; omega)

end A192718
namespace A192718.Split
open Filter Finset PowerSeries Multipartition
noncomputable section

def lagPoly (S : Finset ℕ) : PowerSeries (ZMod 2) := ∑ i ∈ S, X^i

lemma lag_coeff (S : Finset ℕ) (n : ℕ) :
    coeff n (lagPoly S) = if n ∈ S then 1 else 0 := by
  simp [lagPoly,coeff_X_pow]

lemma product_lag (f : PowerSeries (ZMod 2)) (S : Finset ℕ) (n : ℕ) :
    coeff n (f * lagPoly S) = ∑ i ∈ S.filter (fun i => i ≤ n), coeff (n-i) f := by
  simp only [lagPoly,Finset.mul_sum,map_sum,coeff_mul_X_pow',sum_filter]

end
end A192718.Split
namespace A192718.Split
open Finset PowerSeries Multipartition
noncomputable section
lemma binary_block (f : PowerSeries (ZMod 2)) (hf : Sigma*f=1)
    (r N : ℕ) (hN : (r+2)^2 ≤ N) :
    LinearIndependent (ZMod 2) (fun i : Fin r => fun j : Fin N =>
      coeff (16*(i.val+j.val)+7) f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  let T := Finset.univ.filter fun j : Fin r => c j ≠ 0
  let S := T.image Fin.val
  have hn : S.Nonempty :=
    ⟨i.val,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hci⟩,rfl⟩⟩
  let a := S.max' hn
  have ha : a ∈ S := max'_mem _ _
  have har : a < r := by
    obtain ⟨x,_,hx⟩ := mem_image.mp ha
    rw [← hx]
    exact x.isLt
  have hle (j : ℕ) (hj : j ∈ S) : j ≤ a := le_max' S j hj
  let U := S.image (fun i => a-i)
  have hU : 0 ∈ U := mem_image.mpr ⟨a,ha,Nat.sub_self _⟩
  have hu (j : ℕ) (hj : j ∈ U) : j ≤ a := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    omega
  let k := (r+1)/2
  have hk : 0 < k := by unfold k; omega
  have ha' : a < 2*k := by unfold k; omega
  have hd (n : ℕ) (h : coeff n (lagPoly U) ≠ 0) : n < 2*k := by
    rw [lag_coeff] at h
    split at h
    · exact lt_of_le_of_lt (hu n (by assumption)) ha'
    contradiction
  obtain ⟨t,ht,ht',he⟩ := recurrence_obstruction f (lagPoly U) hf
    (by simp [lag_coeff,hU]) k hk hd
  have hsq := Nat.pow_le_pow_left (show 2*k ≤ r+1 by unfold k; omega) 2
  have htN : t < N := by nlinarith
  let j : Fin N := ⟨t-a,by omega⟩
  have hz : ∑ s ∈ S, coeff (16*(s+j.val)+7) f = 0 := by
    have he' := congrArg (fun z : Fin N → ZMod 2 => z j) hc
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he'
    unfold S T
    rw [sum_image (fun _ _ _ _ h => Fin.ext h),sum_filter]
    refine Eq.trans ?_ he'
    refine sum_congr rfl fun s _ => ?_
    rcases (show ∀ b : ZMod 2, b=0 ∨ b=1 by decide) (c s) with h0|h1
    · simp [h0]
    · simp [h1]
  apply he
  have hu' : U.filter (fun i => i ≤ t) = U := filter_true_of_mem fun x hx =>
    (hu x hx).trans (by omega)
  rw [product_lag,hu']
  have hinj : Set.InjOn (fun i => a-i) (↑S : Set ℕ) := by
    intro x hx y hy hxy
    have := hle x hx
    have := hle y hy
    dsimp at hxy
    omega
  unfold U
  rw [sum_image hinj]
  refine Eq.trans ?_ hz
  refine sum_congr rfl fun s hs => ?_
  have := hle s hs
  rw [section7,coeff_mk,show t-(a-s)=s+j.val by dsimp [j]; omega]
end
end A192718.Split
namespace A192718.Split
open Module Matrix
noncomputable section

/-- Extend a binary independent family to a basis. A square lift to the
integers has odd determinant, hence its real image is also nonsingular. -/
lemma lift_binary {r N : ℕ} (v : Fin r → Fin N → ZMod 2)
    (h : LinearIndependent (ZMod 2) v) :
    LinearIndependent ℝ (fun i j => ((v i j).val : ℝ)) := by
  classical
  have hs : LinearIndepOn (ZMod 2) id (Set.range v) := h.linearIndepOn_id
  let I := ↥(hs.extend (Set.subset_univ _))
  let b : Basis I (ZMod 2) (Fin N → ZMod 2) := Basis.extend hs
  let _ : Fintype I := Fintype.ofFinite _
  let e : I ≃ Fin N := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis b,finrank_pi])
  let A : Matrix (Fin N) (Fin N) (ZMod 2) := Matrix.of (b.reindex e)
  have hu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.mp (b.reindex e).linearIndependent
  have hd : A.det ≠ 0 := (hu.map Matrix.detMonoidHom).ne_zero
  let B : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => (A i j).val
  have hB : (Int.castRingHom (ZMod 2)).mapMatrix B = A := by
    ext i j
    change ((↑((A i j).val : ℤ)) : ZMod 2) = A i j
    simp
  have hn : B.det ≠ 0 := by
    intro h0
    apply hd
    rw [← hB,← RingHom.map_det,h0,map_zero]
  have hR : ((Int.castRingHom ℝ).mapMatrix B).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (B.det:ℝ) ≠ 0
    exact_mod_cast hn
  let f (i : Fin r) : I := ⟨v i,hs.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun i j he => h.injective (congrArg Subtype.val he)
  have hl := (Matrix.linearIndependent_rows_of_det_ne_zero hR).comp (e ∘ f) (e.injective.comp hf)
  have he : (fun i j => ((v i j).val : ℝ)) =
      ((Int.castRingHom ℝ).mapMatrix B).row ∘ (e ∘ f) := by
    funext i j
    have he' : A (e (f i)) j = v i j := by
      change b.reindex e (e (f i)) j = _
      rw [Basis.reindex_apply,e.symm_apply_apply]
      exact congrFun (Basis.extend_apply_self hs (f i)) j
    change _ = (↑((A (e (f i)) j).val : ℤ) : ℝ)
    rw [he']
    simp
  rw [he]
  exact hl
end
end A192718.Split

open A192718 A192718.Split PowerSeries in
theorem OMA.solution : OMA.R_oeis_a192718_R3.H1 := by
  intro g hg
  refine ⟨final_vanish g hg,?_⟩
  intro s r N hN
  exact lift_binary _ (binary_block g hg r N hN)
