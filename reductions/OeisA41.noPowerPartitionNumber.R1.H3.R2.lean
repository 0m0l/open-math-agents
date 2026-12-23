import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1
import Mathlib

/-
# Bounds and two residual cases for powers among the partition numbers

Credit: @William7743 with OpenAI Codex.
The parent split by prime exponents is due to @Masterlincs. This extends
the square certificate at https://lefttosolve.com/r/101254 and adapts
the generating function and balanced tree argument from @prathameshnium:
https://github.com/lefttosolve2/open-math-agents/blob/bcf3a8555171b84eea3968d0033823ac8bfa497f/proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean

The finite theorem covers every proper power at all indices through
100000. It compares the partition series with the inverse of Euler's
pentagonal series by induction on the packed digits. A verified list
of small primes and modular residue tables bounds and tests the prime
exponents. The finite computations use kernel reduction.

For arbitrary positive k we also derive the classical estimate
p(k) ≤ exp(π sqrt(2k/3)) using finite products and the Basel sum.
If p(k) is a pth power with base at least 2^r then (rp)^2 < 14k.
In the tail we strip out the pth power of the small-prime product,
or use r = 13 when the base has no prime factor below 8192.
-/

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R2

/-- When the partition number has a prime factor below 8192,
divide out a pth power of their common squarefree product. -/
def H1 : Prop :=
  ∀ k p : ℕ, 100000 < k → p.Prime → 5 ≤ p →
    let M := Nat.partitionNumber k
    let g := M.gcd (primorial 8191)
    1 < g → g^p ∣ M → (Nat.log 2 g * p)^2 < 14*k →
    (∀ q : ℕ, q.Prime → q ∣ g → p ∣ M.factorization q) →
    ¬ ∃ b : ℕ, b^p = M / g^p

/-- If none of the small primes occurs, only these smaller
exponents and bases above the sieve threshold remain. -/
def H2 : Prop :=
  ∀ k p : ℕ, 100000 < k → p.Prime → 5 ≤ p →
    let M := Nat.partitionNumber k
    M.Coprime (primorial 8191) → (13*p)^2 < 14*k → 8192^p ≤ M →
    (∀ q : ℕ, q.Prime → p ∣ q-1 → ¬ q ∣ M → M^((q-1)/p) % q = 1) →
    ¬ ∃ b : ℕ, 8192 ≤ b ∧ b^p = M

namespace PartitionGrowth
open Finset
open scoped Real

lemma count_size {n : ℕ} (p : Nat.Partition n) :
    ∑ i : Fin n, (p.parts.count (i.val+1)) * (i.val+1) = n := by
  have sub : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    have hv := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨p.parts_pos hv,Nat.Partition.le_of_mem_parts hv⟩
  calc
    _ = ∑ i ∈ Icc 1 n, p.parts.count i * i := by
      apply sum_bij (fun i _ => i.val+1)
      · intro i _
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro i hi j hj e
        exact Fin.ext (by omega)
      · intro i hi
        obtain ⟨l,r⟩ := mem_Icc.mp hi
        exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
      exact fun _ _ => rfl
    _ = _ := by
      convert! ← p.parts_sum
      rw [Finset.sum_multiset_count]
      apply sum_subset sub
      intro i _ hi
      simp [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h))]

theorem encode (n : ℕ) :
    ∃ code : Nat.Partition n → Fin n → Fin (n+1), Function.Injective code ∧
      ∀ p, ∑ i : Fin n, (code p i).val * (i.val+1) = n := by
  have ub (p : Nat.Partition n) (i : Fin n) : p.parts.count (i.val+1) < n+1 := by
    have k := single_le_sum (s:=univ) (f:=fun j : Fin n =>
      p.parts.count (j.val+1) * (j.val+1)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [count_size] at k
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans k)
  let c (p : Nat.Partition n) (i : Fin n) : Fin (n+1) := ⟨_,ub p i⟩
  refine ⟨c,?_,fun p => count_size p⟩
  intro p q eq
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  by_cases h : 1 ≤ i ∧ i ≤ n
  · have a : p.parts.count (i-1+1) = q.parts.count (i-1+1) :=
      congrArg Fin.val (congrFun eq (⟨i-1,by omega⟩ : Fin n))
    rwa [Nat.sub_add_cancel h.1] at a
  have miss (x : Nat.Partition n) : i ∉ x.parts :=
    fun m => h ⟨x.parts_pos m,Nat.Partition.le_of_mem_parts m⟩
  simp [Multiset.count_eq_zero.mpr (miss p),Multiset.count_eq_zero.mpr (miss q)]

lemma decay_one {t : ℝ} (ht : 0 < t) (i : ℕ) :
    Real.exp (-(t*(i+1:ℝ))) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

lemma geometric_bound {x : ℝ} (hx : 0 ≤ x) (small : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x^i) ≤ 1/(1-x) := by
  simpa using (geom_sum_Ico_le_of_lt_one (m:=0) (n:=n) hx small)

lemma exponential_sum (n k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ range n, Real.exp (-(t*(i+1:ℝ)))^(k+1) / (k+1:ℝ))
      ≤ (1/(k+1:ℝ)^2) / t := by
  let u := t*(k+1:ℝ)
  let x := Real.exp (-u)
  have up : 0 < u := by unfold u;positivity
  have xp : 0 < x := Real.exp_pos _
  have small : x < 1 := decay_one ht k
  have swap (i : ℕ) : Real.exp (-(t*(i+1:ℝ)))^(k+1) = x*x^i := by
    unfold x u
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    congr 1
    ring
  have step : x * (1/(1-x)) ≤ 1/u := by
    have le : x * (u+1) ≤ 1 := by
      unfold x
      rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
      exact Real.add_one_le_exp _
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) up]
    linarith
  simp_rw [swap]
  rw [← sum_div,← mul_sum]
  calc
    _ ≤ (1/u) / (k+1:ℝ) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left (geometric_bound xp.le small n) xp.le).trans step
    _ = _ := by unfold u;rw [div_div,div_div];congr 1;ring

theorem log_product_bound (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ range n, -Real.log (1-Real.exp (-(t*(i+1:ℝ))))) ≤ (π^2/6)/t := by
  let f (i k : ℕ) := Real.exp (-(t*(i+1:ℝ)))^(k+1) / (k+1:ℝ)
  have term (i : ℕ) (_ : i ∈ range n) :
      HasSum (f i) (-Real.log (1-Real.exp (-(t*(i+1:ℝ))))) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (Real.exp_pos _)]; exact decay_one ht i)
  have series : HasSum (fun k : ℕ => (1:ℝ)/(k+1:ℝ)^2) (π^2/6) := by
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two)
  exact hasSum_le (fun k => exponential_sum n k t ht)
    (hasSum_sum (f:=f) term) (series.div_const t)

lemma weight_count {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (c : α → β → γ) (inj : Function.Injective c)
    (w : β → γ → ℝ) (nw : ∀ i j, 0 ≤ w i j)
    (q : ℝ) (same : ∀ a, (∏ i, w i (c a i)) = q) :
    (Fintype.card α : ℝ) * q ≤ ∏ i, ∑ j, w i j := by
  classical
  let W (x : β → γ) := ∏ i, w i (x i)
  calc
    _ = ∑ a : α, W (c a) := by
      simp only [W,same,sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ x ∈ univ.image c, W x := (sum_image inj.injOn).symm
    _ ≤ ∑ x, W x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => prod_nonneg (fun i _ => nw _ _))
    _ = _ := (Fintype.prod_sum (κ:=fun _ : β => γ) w).symm

lemma fixed_mass {n : ℕ} (t : ℝ) (f : Fin n → Fin (n+1))
    (size : ∑ i, (f i).val * (i.val+1) = n) :
    (∏ i, Real.exp (-(t*(i.val+1:ℝ)))^(f i).val) = Real.exp (-(t*n)) := by
  have mass : (∑ i : Fin n, ((f i).val:ℝ)*(i.val+1:ℝ)) = n := by
    exact_mod_cast size
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  rw [← mass,← neg_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma row_le (n : ℕ) (t : ℝ) (ht : 0 < t) (i : ℕ) :
    (∑ j : Fin (n+1), Real.exp (-(t*(i+1:ℝ)))^j.val) ≤
      Real.exp (-Real.log (1-Real.exp (-(t*(i+1:ℝ))))) := by
  have small := decay_one ht i
  rw [Real.exp_neg (Real.log _),Real.exp_log (by linarith),
    Fin.sum_univ_eq_sum_range (fun j => Real.exp (-(t*(i+1:ℝ)))^j) (n+1)]
  simpa only [one_div] using geometric_bound (Real.exp_pos _).le small (n+1)

lemma total_le (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∏ i : Fin n, Real.exp (-Real.log (1-Real.exp (-(t*(i.val+1:ℝ)))))) ≤
      Real.exp ((π^2/6)/t) := by
  let f (i : ℕ) := -Real.log (1-Real.exp (-(t*(i+1:ℝ))))
  rw [← Real.exp_sum,Fin.sum_univ_eq_sum_range f n]
  exact Real.exp_le_exp.mpr (log_product_bound n t ht)

theorem measure (n : ℕ) (t : ℝ) (ht : 0 < t)
    (α : Type) [Fintype α] (code : α → Fin n → Fin (n+1)) (inj : Function.Injective code)
    (size : ∀ p, ∑ i : Fin n, (code p i).val * (i.val+1) = n) :
    (Fintype.card α : ℝ) * Real.exp (-(t*n)) ≤ Real.exp ((π^2/6)/t) := by
  let w (i : Fin n) (j : Fin (n+1)) :=
    Real.exp (-(t*(i.val+1:ℝ)))^j.val
  have exact_weight (p) : (∏ i, w i (code p i)) = Real.exp (-(t*n)) := fixed_mass t _ (size p)
  let term (i : ℕ) := -Real.log (1-Real.exp (-(t*(i+1:ℝ))))
  calc
    _ ≤ ∏ i, ∑ j, w i j :=
      weight_count code inj w (fun i j => pow_nonneg (Real.exp_pos (-(t*(i.val+1:ℝ)))).le j.val) (Real.exp (-(t*n))) exact_weight
    _ ≤ ∏ i : Fin n, Real.exp (term i.val) := by
      apply Finset.prod_le_prod
      · intro i _
        apply Finset.sum_nonneg
        intro j _
        unfold w
        positivity
      · intro i _
        unfold w term
        exact row_le n t ht i.val
    _ ≤ _ := total_le n t ht

theorem bound (n : ℕ) (pos : 0 < n) :
    (Nat.partitionNumber n:ℝ) ≤ Real.exp (π * Real.sqrt (2*(n:ℝ)/3)) := by
  have hn : (0:ℝ)<n := by exact_mod_cast pos
  let u := Real.sqrt (2*(n:ℝ)/3)
  have up : 0 < u := by unfold u; positivity
  have us : u^2 = 2*(n:ℝ)/3 := Real.sq_sqrt (by positivity)
  let t := π*u / (2*n)
  have tp : 0 < t := by unfold t; positivity
  have eq : (π^2/6)/t = π*u - t*n := by
    unfold t
    have hp := Real.pi_pos
    field_simp
    nlinarith
  obtain ⟨code,inj,size⟩ := encode n
  have h := measure n t tp (Nat.Partition n) code inj size
  unfold Nat.partitionNumber
  rw [eq,Real.exp_sub,Real.exp_neg] at h
  rw [div_eq_mul_inv] at h
  exact le_of_mul_le_mul_right h
    (inv_pos.mpr (Real.exp_pos (t*n)))

/-- Every additional bit in the lower bound on the base improves
the restriction on the exponent. -/
theorem power_bound (n b p r : ℕ) (hn : 0 < n)
    (lower : 2^r ≤ b) (power : b^p = Nat.partitionNumber n) :
    (r*p)^2 < 14*n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lower' : (2:ℝ)^(r*p) ≤ (Nat.partitionNumber n:ℝ) := by
    rw [pow_mul,← power]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast lower) _
  have ex : Real.exp (((r*p:ℕ):ℝ) * Real.log 2) ≤ Real.exp (π * Real.sqrt (2*(n:ℝ)/3)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact lower'.trans (bound n hn)
  have root := Real.exp_le_exp.mp ex
  have sqr := pow_le_pow_left₀ (show 0 ≤ ((r*p:ℕ):ℝ) * Real.log 2 by positivity) root 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at sqr
  have c : π^2 * (2/3) < 14 * (Real.log 2)^2 := by
    have pi := Real.pi_lt_d4
    have lg := Real.log_two_gt_d9
    nlinarith [Real.pi_pos]
  have res : (((r*p:ℕ):ℝ))^2 < 14*(n:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (Real.log 2))
    nlinarith only [sqr,mul_lt_mul_of_pos_right c hn']
  exact_mod_cast res

end PartitionGrowth

namespace Computed
open PowerSeries PowerSeries.WithPiTopology

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

/- Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/- The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (Nat.partitionNumber n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [Nat.partitionNumber, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (Nat.partitionNumber i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

theorem next_bound (k D : ℕ) (small : ∀ i < k, Nat.partitionNumber i < D) :
    Nat.partitionNumber k ≤ k * D + 1 := by
  let P := PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ))
  let E := pentagonalSeries ℤ
  have h := congrArg (coeff k) (show P * E = 1 from gf)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i P * coeff j E),Finset.sum_range_succ,coeff_one] at h
  have c : coeff 0 E = 1 := by
    unfold E
    rw [show 0 = pentagonal (0:ℤ) by norm_num [pentagonal],coeff_pentagonalSeries_pentagonal]
    simp
  simp only [P,coeff_mk,Nat.sub_self,c,mul_one] at h
  have bound : -(k:ℤ)*D ≤ ∑ i ∈ Finset.range k,
      (Nat.partitionNumber i : ℤ) * coeff (k-i) E := by
    have b (i : ℕ) (hi : i ∈ Finset.range k) :
        -(D:ℤ) ≤ (Nat.partitionNumber i : ℤ) * coeff (k-i) E := by
      have low : (-1:ℤ) ≤ coeff (k-i) E := (abs_le.mp (abs_coeff_le_one (k-i))).1
      have less := small i (Finset.mem_range.mp hi)
      have nn := Int.natCast_nonneg (Nat.partitionNumber i)
      nlinarith
    simpa [Finset.sum_const] using (Finset.sum_le_sum b)
  have hi : (Nat.partitionNumber k : ℤ) ≤ (k:ℤ)*D + 1 := by
    split at h <;> linarith
  exact_mod_cast hi

lemma mod_pow_digit (b y h m : ℕ) (hm : m < h) : y % b ^ h / b ^ m % b = y / b ^ m % b := by
  have e : b ^ h = b ^ m * b ^ (h - m) := by rw [← pow_add, Nat.add_sub_of_le hm.le]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]

/-- It suffices to control the prefix ending at the digit being read. -/
lemma prefix_digit (b N k y : ℕ) (pos : 0 < b) (le : k ≤ N)
    (d : ℕ → ℕ)
    (cong : (∑ i ∈ Finset.range (N+1), d i * b^i) ≡ y [MOD b^(N+1)])
    (small : ∀ i ≤ k, d i < b) : y / b^k % b = d k := by
  have same := cong.of_dvd (pow_dvd_pow b (Nat.succ_le_succ le))
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ le)] at same
  have multiple : b^(k+1) ∣ ∑ i ∈ Finset.Ico (k+1) (N+1), d i * b^i := by
    apply Finset.dvd_sum
    intro i h
    exact dvd_mul_of_dvd_right (pow_dvd_pow b (Finset.mem_Ico.mp h).1) _
  have pref : (∑ i ∈ Finset.range (k+1), d i * b^i) ≡ y [MOD b^(k+1)] := by
    exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr multiple)).symm.trans same
  let z := ∑ i ∈ Finset.range (k+1), d i * b^i
  have read := (digits_aux (b:ℤ) (by exact_mod_cast pos) (k+1) (fun i => (d i:ℤ))
    (fun i hi => ⟨Int.natCast_nonneg _,by exact_mod_cast small i (by omega)⟩)).2.2
      k (Nat.lt_succ_self _)
  have dig : z / b^k % b = d k := by
    apply Int.ofNat_inj.mp
    unfold z
    push_cast
    exact read
  rw [← mod_pow_digit b y (k+1) k (by omega),← pref,
    mod_pow_digit b z (k+1) k (by omega)]
  exact dig

theorem unpack (b D N y : ℕ) (cong : (∑ i ∈ Finset.range (N+1),
      Nat.partitionNumber i * b^i) ≡ y [MOD b^(N+1)])
    (margin : N*D + 1 < b) (cert : ∀ i ≤ N, y/b^i%b < D) :
    ∀ k ≤ N, y/b^k%b = Nat.partitionNumber k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro le
    apply prefix_digit b N k y (by omega) le _ cong
    intro i hi
    have prev (j) (hj : j < i) : Nat.partitionNumber j < D := by
      rw [← ih j (by omega) (by omega)]
      exact cert j (by omega)
    apply lt_of_le_of_lt (next_bound i D prev)
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right D (hi.trans le)) _) margin


set_option maxHeartbeats 1200000 in
theorem sparse_value (N0 J0 bb : ℕ)
    (plus : N0 < pentagonal ((J0 : ℤ)+1)) (minus : N0 < pentagonal (-((J0:ℤ)+1))) :
  let sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

  /- The pentagonal number of `j`. -/
  let pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

  /- The pentagonal number of `-j`. -/
  let pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

  /- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
  let term (N b j : ℕ) : ℤ :=
    sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

  /- `term N b j`, divided by `b ^ pP j`. -/
  let leaf (N b j : ℕ) : ℤ :=
    sgn j * ((if pP j ≤ N then 1 else 0) +
      (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

  /- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
  The balanced split keeps every intermediate number small. -/
  ∀ (node : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ × ℕ),
    (∀ N b lo len, node N b 0 lo len = (∑ i ∈ Finset.range len, term N b (lo+i),0)) →
    (∀ N b d lo len, node N b (d+1) lo len =
      if len = 0 then (0,0) else
      if len = 1 then (leaf N b lo,pP lo) else
      let l := node N b d lo (len/2)
      let r := node N b d (lo+len/2) (len-len/2)
      let o := min l.2 r.2
      (l.1*((b^(l.2-o) : ℕ):ℤ) + r.1*((b^(r.2-o) : ℕ):ℤ),o)) →
  let Ev : ℤ := (node N0 bb 9 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 9 0 (J0 + 1)).2 : ℕ) : ℤ)
  Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  intro sgn pP pN term leaf node zero step Ev
  have pP_le_pN (j : ℕ) : pP j ≤ pN j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [pP, pN]
    · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

  have leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
    have h := pP_le_pN j
    have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
      rw [← pow_add, Nat.sub_add_cancel h]
    unfold leaf term
    rw [hp]
    push_cast
    split_ifs <;> ring

  have node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
      (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
        ∑ i ∈ Finset.range len, term N b (lo + i) := by
    induction d with
    | zero => intro lo len; simp [zero]
    | succ d ih =>
      intro lo len
      rw [step]
      split_ifs with h0 h1
      · simp [h0]
      · subst h1
        simpa using leaf_spec N b lo
      · dsimp only
        have hl := ih lo (len / 2)
        have hr := ih (lo + len / 2) (len - len / 2)
        set l := node N b d lo (len / 2)
        set r := node N b d (lo + len / 2) (len - len / 2)
        have hsplit : len = len / 2 + (len - len / 2) := by omega
        have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
            ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
              ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
          conv_lhs => rw [hsplit]
          rw [Finset.sum_range_add]
          simp only [add_assoc]
        rw [hsum]
        have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
            ((b ^ l.2 : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
        have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
            ((b ^ r.2 : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
        rw [← hl, ← hr]
        linear_combination l.1 * e1 + r.1 * e2

  /- The pentagonal series, truncated and evaluated -/

  have negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
    unfold sgn
    split_ifs with h
    · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
    · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

  have coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
    unfold pP
    rw [coeff_pentagonalSeries_pentagonal]
    simp [negOnePow_natCast]

  have coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
    unfold pN
    rw [coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
    simp [negOnePow_natCast]

  have pP_inj : Function.Injective pP := fun a c h => by
    have := pentagonal_injective h
    exact_mod_cast this

  have pN_inj : Function.Injective pN := fun a c h => by
    have := pentagonal_injective h
    have : (a : ℤ) = c := by linarith
    exact_mod_cast this

  /- The truncated pentagonal series at `b`, as a sparse sum. -/
  have sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
      (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
      ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
        ∑ j ∈ Finset.range (J + 1), term N b j := by
    set P := pentagonalSeries ℤ
    set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
    set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
    have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
        ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
      rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [P, coeff_pP]
    have hB : ∑ j ∈ Finset.range (J + 1),
        (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
        ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
      rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [P, coeff_pN]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
      obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
      have hc0 := (Finset.mem_filter.1 hc).2.1
      have h := pentagonal_injective hac
      omega
    have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
        (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
      intro j; unfold term; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
      ← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset
    · intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
    · intro i hi hni
      have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
      by_contra hne
      have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
      have hr : i ∈ Set.range pentagonal := by
        by_contra h
        exact hc (coeff_pentagonalSeries_eq_zero _ h)
      obtain ⟨k, rfl⟩ := hr
      rcases le_or_gt 0 k with hk | hk
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
        have hjJ : j ≤ J := by
          by_contra hjJ
          have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
            (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
          omega
        apply hni
        apply Finset.mem_union_left
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
      · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
        have hc0 : 0 < c := by omega
        have hcJ : c ≤ J := by
          by_contra hcJ
          have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
            (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
          omega
        apply hni
        apply Finset.mem_union_right
        exact Finset.mem_image.2
          ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

  have h := node_spec N0 bb 9 0 (J0 + 1)
  simp only [zero_add] at h
  change (node N0 bb 9 0 (J0+1)).1 * ((bb ^ (node N0 bb 9 0 (J0+1)).2 : ℕ):ℤ) = _
  rw [sum_reindex N0 J0 bb plus minus]
  exact h


open PowerSeries PowerSeries.WithPiTopology

set_option maxHeartbeats 600000 in
theorem read_certificate (okSq : ℕ → Bool)
    (valid : ∀ d, okSq d = true → d < 2^1152) (Ev xinv : ℤ)
    (exactE : Ev = ∑ i ∈ Finset.range (100000 + 1), coeff i (pentagonalSeries ℤ) * ((2^1184:ℕ) : ℤ) ^ i)
    (chk : ℕ → ℕ → ℕ → ℕ → Bool)
    (zero : ∀ b len y : ℕ, chk b 0 len y = false)
    (step : ∀ b f len y : ℕ, chk b (f+1) len y =
      if len ≤ 1 then okSq (y % b)
      else chk b f (len/2) (y % b^(len/2)) &&
        chk b f (len-len/2) (y / b^(len/2))) :
  let N0 : ℕ := 100000
  let bb : ℕ := 2 ^ 1184
  let BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)
  let invOK : Bool :=
    @decide _ (Int.decLe 0 xinv) && @decide _ (Int.decLt xinv BB) && @decide _ (Int.decEq (Ev*xinv % BB) 1)

  let segment (i : ℕ) : Bool :=
    let lo := i*4001
    let len := min 4001 (N0+1-lo)
    chk bb 13 len ((xinv.toNat / bb^lo) % bb^len)
  invOK = true → (∀ i : Fin 25, segment i.val = true) →
    ∀ k ≤ 100000, okSq (Nat.partitionNumber k) = true := by
  intro N0 bb BB invOK segment hInv tested
  have chk_spec (b : ℕ) : ∀ f len y, chk b f len y = true →
      ∀ m < len, okSq (y / b ^ m % b) = true := by
    intro f
    induction f with
    | zero => intro len y h; rw [zero] at h;contradiction
    | succ f ih =>
      intro len y h m hm
      rw [step] at h
      split_ifs at h with hl
      · obtain rfl : m = 0 := by omega
        simpa using h
      · rw [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        by_cases hmh : m < len / 2
        · have := ih _ _ h1 m hmh
          rwa [mod_pow_digit b y (len / 2) m hmh] at this
        · have := ih _ _ h2 (m - len / 2) (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega)] at this

  have coverage (table : ∀ i : Fin 25, segment i.val = true) :
      ∀ k ≤ N0, okSq (xinv.toNat / bb^k % bb) = true := by
    intro k hk
    let i : Fin 25 := ⟨k/4001, by unfold N0 at hk;omega⟩
    have h := table i
    let lo := i.val*4001
    let len := min 4001 (N0+1-lo)
    have le : lo ≤ k := Nat.div_mul_le_self k 4001
    have lt : k-lo < len := by
      dsimp [lo,len,i]
      omega
    have s := chk_spec bb 13 len ((xinv.toNat / bb^lo) % bb^len) h (k-lo) lt
    rw [mod_pow_digit _ _ _ _ lt,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le le] at s
    exact s

  have bb_pos : 1 < bb := by decide +kernel

  have Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := exactE
  have recover (hInv : invOK = true) (good : ∀ k ≤ N0, okSq (xinv.toNat / bb^k % bb) = true)
      (k : ℕ) (hk : k ≤ N0) :
      okSq (Nat.partitionNumber k) = true := by
    simp only [invOK,Bool.and_eq_true,decide_eq_true_eq] at hInv
    obtain ⟨⟨h0,_⟩,h2⟩ := hInv
    have hx : (xinv.toNat : ℤ) = xinv := Int.toNat_of_nonneg h0
    have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by unfold BB;rw [Nat.cast_pow]
    have hB1 : (1 : ℤ) < BB := by
      unfold BB
      exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
    let P := ∑ i ∈ Finset.range (N0+1), (Nat.partitionNumber i : ℤ) * (bb:ℤ)^i
    have e1 : P * Ev ≡ 1 [ZMOD BB] := by
      rw [hBB,Ev_eq]
      exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
    have e2 : Ev * xinv ≡ 1 [ZMOD BB] := by
      unfold Int.ModEq
      rw [h2,Int.emod_eq_of_lt (by norm_num) hB1]
    have e3 : P ≡ xinv [ZMOD BB] := by
      calc
        P = P * 1 := (mul_one _).symm
        _ ≡ P * (Ev * xinv) [ZMOD BB] := (e2.mul_left P).symm
        _ = (P * Ev) * xinv := (mul_assoc _ _ _).symm
        _ ≡ 1 * xinv [ZMOD BB] := e1.mul_right xinv
        _ = xinv := one_mul _
    have congr : (∑ i ∈ Finset.range (N0+1), Nat.partitionNumber i * bb^i)
        ≡ xinv.toNat [MOD bb^(N0+1)] := by
      apply Int.natCast_modEq_iff.mp
      rw [hx,← show BB = ((bb^(N0+1) : ℕ):ℤ) from rfl]
      push_cast
      exact e3
    have margin : N0 * 2^1152 + 1 < bb := by unfold bb N0;decide +kernel
    have eq := unpack bb (2^1152) N0 xinv.toNat congr margin
      (fun i hi => valid _ (good i hi)) k hk
    rw [← eq]
    exact good k hk
  exact recover hInv (coverage tested)

theorem all_segments (f : ℕ → Bool)
    (s0 : f 0 = true)
    (s1 : f 1 = true)
    (s2 : f 2 = true)
    (s3 : f 3 = true)
    (s4 : f 4 = true)
    (s5 : f 5 = true)
    (s6 : f 6 = true)
    (s7 : f 7 = true)
    (s8 : f 8 = true)
    (s9 : f 9 = true)
    (s10 : f 10 = true)
    (s11 : f 11 = true)
    (s12 : f 12 = true)
    (s13 : f 13 = true)
    (s14 : f 14 = true)
    (s15 : f 15 = true)
    (s16 : f 16 = true)
    (s17 : f 17 = true)
    (s18 : f 18 = true)
    (s19 : f 19 = true)
    (s20 : f 20 = true)
    (s21 : f 21 = true)
    (s22 : f 22 = true)
    (s23 : f 23 = true)
    (s24 : f 24 = true) :
    (List.range 25).all f = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have q : ∀ i : Fin 25, f i.val = true := by
    intro j
    fin_cases j <;> assumption
  exact q ⟨i,List.mem_range.mp hi⟩

set_option maxHeartbeats 5000000 in
theorem finite_case (k b m : ℕ) (hk : k ≤ 100000) (hb : 1 < b) (hm : 1 < m) :
    b^m ≠ Nat.partitionNumber k := by
  let prim : ℕ := 0x444400e079f1f2b550fc47a5eff55819f4b7555520585896b48803944de393b7faa396d6b338dab060818be2db6beb79df80057fb0eeae56159df5aa8d546c661d701b36b12213ed38187dbac4988b1c659435c912124edcd97ba9ff047fbe0bfedf5d614d39f4d539309750a71e68578d140f2b8664e902bdcccfdd0f46b08b89cc112c0186173853ef96b03ddbfc25d1ae7395a7691bfc56ed0f129b2972439a553a9ca9158245e21a28762f3802296395053a0d996883d4c8d12dea0caa23b3dbe3286826d805be3e13b14dbc90f4ef3c55ec21d7fcff4a8a99a9154ffb5865e637f18f033e851ef079031d76325c5942883df6320085a2474f6054f5581907b2d53d585d345c4a4f65e16ad98237cfb5dd68f5f49e882fd041475105355d73b3eed1e3637909240272c18897d0deb4f05d9a72599f417374e6f5cf961256d06327e9893f964fa351dbbec4f8e2dc4eb9ebd1f2b7b5016b850dbb139dcc4f867ec107e21287c43ab27b6615bf6ad0eefb286ce008c6ab0092079b65b215912535989fd83496099d3e347162b79436521116f7a9caf39ad5b64e6a9d49123ac0529175bd265f5191bddc07e9c956e21a367cccaa69299968463157a5b1396c12af0fece7c6920420a35beb0c061e9a24ba604e09052be90c9eaad0c2c58420868e6b691e733621ba0eae08cb98fb59103b04870eeaa87376923e9919e90f35d60dccf69e307bdc6cbe352c763781d4a9850e683d4fc72d2128700e3747fe222ec762cfe9bf61a329175312e6a58fc0223d01068cd764f1136e59f6f7eaa681e8f15d1a355a99fef2d346aef3081ac5b56efda4f1449dc2a94427f5acd9d605e3f7644d5950f247b542cd0d1df78805dd741a8a04bd3ebaffa99e53c0dff3de7525363f93bf35fc41e4e75127853e85d2545d9502e4764492e9d512c4109270409aea7dfa44795e26288a9dfd9058fb04f95044b06d76703588533d2f4bbe803500a9af4f72e7db5b5d6ecf391a9b75ba3d6d4f044270183ae2640962adb3e5d91a4ee2eec23cc5820adf78665b126af3ea5931d0f0294bd9bb70ca0c0544cf143382d4857e7f7d5a312b9e3cfc25918cef104e63fd76f6cce0de58a0308be78aab3d5df4e9b466a37cb79435ea34dd950a9c2de255d2a1a769f1040d0edbffaaca189e987e869651dd70923733dc6c89ed8f5c83cfe77994e9733ecadbd1b3a3ca8c4c90355a0d6fcf118a0a0b0d686c99e181b1ade49e54522e1f8682ad4d58b3cf26e323bb210d8c5a1b3ef0deb396c7bcfaa22abadacf9d8de3295f79dd59e378cfa1c6103aa21a39f4bf78dc100a7e832e452b03c001e5c152eeb0bd58e8514fa26d1fecfb7033881d70f0edacb0307b174b05fb254538a2d82addee44a7232e6b8ebdfbf181a6acc58a7079abda2a0f6a81d112db3eee6fa38faf04ae36ac0c5ad7db82172802562a1fd5bd8da7fd02b8c6326297bf5ee3918d1bb823ed4ed35189b1ab0cdc39cef21123a0223d76fe92100d93e7d6acd584bc5db42daeb0f4b39b41cad8cc9d60fabc5620bef9f44662c5d3df4ed92a5ee97eaa66e6435851850f6c8b154e326d7a0fafba89dbd4ed2a2f76671291154003884022dfac5d83d84f687eee3c44f0f8b1d84e7f49979246a22d94f0b8ce5696a4fb20414d6c41f3ed62a3247566fda87a8b984f106f06877eb5eff083c117a1b4047da30e03d64d8573445bfc8eeaabb20069080cb160dc6dd1588b5b757a381891f5c7c101c7719d27c58438cdf9483bb15806aa55bd33a6ead713ab005c1c873ecc9fff1764a64cd4fbb76e84c6ab66c1bf67e9306cfe3e38eb4a963c9264aac25d08260aa2aaf7f8de06d37cac48277ca7a48c5d50d39aeffcb0ab06c9648f24365da150cba49363ce8c56cf78c6ca36e442c3ab0b447617f378afa81e6289b00452f62e4e232e32052ca1a93bda391edf2bf0a75f1f6ec1ba61168ecc07ca83b9d6316f6d3e35cc057e5564c52e333b48575d1b9cd36657ad77650de1015d2d36058475c047218a2e19af9d9c77a5022

  let short : List (ℕ × List (ℕ × ℕ)) := [
    (2,[(64,0x202021202030213),
      (3,0x3),
      (5,0x13),
      (7,0x17),
      (11,0x23b),
      (13,0x161b),
      (17,0x1a317),
      (19,0x30af3),
      (23,0x5335f),
      (29,0x13d122f3),
      (31,0x121d47b7),
      (37,0x165e211e9b),
      (41,0x1b382b50737),
      (43,0x35883a3ee53),
      (47,0x4351b2753df)]),
    (3,[(7,0x43),
      (13,0x1123),
      (19,0x41983),
      (31,0x68818117),
      (37,0x10ac804d43),
      (43,0x68908610917),
      (61,0x1434026619900b0b),
      (67,0x54c302d000b40c32b),
      (73,0x147811a48004962078b),
      (79,0x40ab661042420866d503)]),
    (5,[(11,0x403),
      (31,0x46000063),
      (41,0x1410800420b),
      (61,0x1005810120206803),
      (71,0x40000922a544900003),
      (101,0x10889000225200129100024443),
      (131,0x400030808105180b0d018a081010c0003)]),
    (7,[(29,0x10021003),
      (43,0x430000000c3),
      (71,0x440240400002024023),
      (113,0x10004800042a20001150800048003)]),
    (11,[(23,0x400003),
      (67,0x40000006060000003),
      (89,0x10020000090002400001003),
      (199,0x40001480041000200000000c00300000000400082001280003)]),
    (13,[(53,0x10000040800003),
      (79,0x40000180000001800003),
      (131,0x400000000020042402420040000000003),
      (157,0x1003008200000800000000000004000010403003)])]

  let more : List (ℕ × List (ℕ × ℕ)) := [
    (17,[(103,0x40000000000300c00000000003),
      (137,0x10080000011000000000000022000000403),
      (239,0x402000800208000000000000280000000014000000000000104001000403),
      (307,0x40006800400204000000000400000000001000000080000000000200000000020400200160003),
      (409,0x1040000040801180080000000000010000004000000000402000001008000000000800000200000000000040062004080000083)]),
    (19,[(191,0x410000000100400000002000000400000002008000000083),
      (229,0x100008000000000000000010c004000800c20000000000000000040003),
      (419,0x400400000000001005000400020001004000008000400000000000000000002000100000200800040002000a00800000000002003)]),
    (23,[(47,0x400000000003),
      (139,0x400000000030000000000000c0000000003),
      (277,0x1000000004000002000000004000030000000000300000800000001000000800000003)]),
    (29,[(59,0x400000000000003),
      (233,0x10020000000000000000001010000000002020000000000000000001003),
      (349,0x1000002000000000000000000000000c0020000020000001000001000c000000000000000000000001000003)]),
    (31,[(311,0x420000000800080000000001000000000000000000000000000000800000000010001000000043),
      (373,0x1000000000000000010000300020000000000000000100000020000000000000000100030000200000000000000003),
      (683,0x688080008000000080000000000000008000000000100000000000000000000080000000000000000000060000000000000000000010000000000000000000008000000000100000000000000010000000100010117)]),
    (37,[(149,0x10000000000200000000000000100000000003),
      (223,0x40000000018000000000000000000000000000000000018000000003),
      (593,0x10000000000000040001080080000008000000000000000000101000000000000000000000000000000000000000000020200000000000000000004000000400420000800000000000003)]),
    (41,[(83,0x400000000000000000003),
      (739,0x40010000000000000000000000000000000000000000000004000000400000000000000000000004c00000000202040400000000320000000000000000000000200000020000000000000000000000000000000000000000000008003),
      (821,0x10000000000004000000000004000004000800001000000000000000000000000004000000400000000002004000000000000000000000000000008010000000000080000008000000000000000000000000020000040008000008000000000008000000000003)]),
    (43,[(173,0x10000000000000000000200100000000000000000003),
      (431,0x400000200000000000000001000008000000000000000020000000000000040000000000000000100000800000000000000004000003)]),
    (47,[(283,0x40000000000c00000000000000000000000000000000000000000000000300000000003),
      (659,0x400800000000010000000000000000000000800000000000000000000000004000020000000010000000000080000000040000200000000000000000000000001000000000000000000000080000000001003),
      (941,0x10000040000000000800000010000000000000000000001000000000000000000000000000000000000000010002000000000002000000080800000000040400000010000000000010002000000000000000000000000000000000000000020000000000000000000002000000040000000000800003)]),
    (53,[(107,0x400000000000000000000000003),
      (743,0x400000000000000000000000000100000000010000000000000000000080000400000000000002000080000000000000000000010000400000000000002000010000000000000000000080000000008000000000000000000000000003)]),
    (59,[(709,0x1000000000000000000000042000000000000000000000040000000006000000000000000000000000000000000000000000000000000000000000001800000000080000000000000000000001080000000000000000000003),
      (827,0x400008000000000000000000000000080000000000000000000000000000000000020000000000000000400000000000040080000010020000000000002000000000000000040000000000000000000000000000000000010000000000000000000000000100003)]),
    (61,[(367,0x40000000000000000000180000000000000000000000000000000000000000000000001800000000000000000003),
      (733,0x1000000000000000000000000000100000000000000000000000000000002000000000000000060000000000100000020000000000180000000000000001000000000000000000000000000000020000000000000000000000000003)]),
    (67,[(269,0x10000000000000000000080000000000000000000000000400000000000000000003),
      (1609,0x100000000000000000000000000000000000000000000080000000000000000c400000000000000000000000040000000000000001000000200000000000000000040000000000000000000008000080000000100000000000000000000000000000000000000000000000000000000000000000000020000000040000400000000000000000000080000000000000000010000002000000000000000080000000000000000000000008c00000000000000004000000000000000000000000000000000000000000003),
      (1877,0x10000000000000000000000000000000001000000000400000000000000000000000000000000000000000000000000000000000000800000000000000000000000008020000000000001000000000000008001000000000000000000004000000100000000000004000000002000000200000000000000000000100000010000000008000000000000200000008000000000000000000020004000000000000020000000000001004000000000000000000000000040000000000000000000000000000000000000000000000000000000000000080000000020000000000000000000000000000000003)]),
    (71,[(569,0x10000000000000000002008000000000000000000000000000000000000000000000010002000000000000000000000000000000000000000000000004010000000000000000003),
      (853,0x1000000000000000000000000800000000000000000000000000000300040000000000000000000000010000000000000000000000000000000000000000000000200000000000000000000000080030000000000000000000000000000004000000000000000000000003)]),
    (73,[(293,0x10000000000000000000000000000000000800040000000000000000000000000000000003),
      (439,0x40000000000000000000000000000000000000000018000000000000000000000018000000000000000000000000000000000000000003)]),
    (79,[(317,0x10000000000000000000000000000800000000000000000000040000000000000000000000000003),
      (1423,0x40004000000000000000000000000000000000000000000000000000000000000000000040400000000000000000000000000000000008000400000000000000000000000000000000200000000000001800000000000000000000000000000000180000000000000400000000000000000000000000000000200010000000000000000000000000000000000202000000000000000000000000000000000000000000000000000000000000000000020003)]),
    (83,[(167,0x400000000000000000000000000000000000000003),
      (499,0x40000000000000000000000000000000001800000000000000000000000000000000000000000000000000000180000000000000000000000000000000003)])]

  let excluded (row : (ℕ × List (ℕ × ℕ))) (d : ℕ) : Bool :=
    row.2.any fun m => !(m.2.testBit (d % m.1))

  let noPower (d : ℕ) : Bool :=
    let g := d.gcd prim
    if g = 1 then
      (short ++ more).all fun row => decide (d < 8192 ^ row.1) || excluded row d
    else
      d % (g*g) != 0 ||
        (d % (g^17) != 0 && short.all fun row => d % (g^row.1) != 0 || excluded row d)

  let allowed (d : ℕ) : Bool :=
    decide (d < 2^1152) && (d == 1 || noPower d)
  let sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

  /- The pentagonal number of `j`. -/
  let pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

  /- The pentagonal number of `-j`. -/
  let pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

  /- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
  let term (N b j : ℕ) : ℤ :=
    sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

  /- `term N b j`, divided by `b ^ pP j`. -/
  let leaf (N b j : ℕ) : ℤ :=
    sgn j * ((if pP j ≤ N then 1 else 0) +
      (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

  /- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
  The balanced split keeps every intermediate number small. -/
  let node (N b d : ℕ) : ℕ → ℕ → ℤ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℤ × ℕ)
      (fun lo len => (∑ i ∈ Finset.range len, term N b (lo+i),0))
      (fun _ prev lo len =>
        if len = 0 then (0,0) else
        if len = 1 then (leaf N b lo,pP lo) else
        let l := prev lo (len / 2)
        let r := prev (lo+len/2) (len-len/2)
        let o := min l.2 r.2
        (l.1 *((b^(l.2-o) : ℕ):ℤ) + r.1 *((b^(r.2-o) : ℕ):ℤ),o)) d

  let newt (e : ℤ) (b N s : ℕ) : ℕ → ℤ → ℤ :=
    Nat.rec (motive := fun _ => ℕ → ℤ → ℤ) (fun _ y => y)
      (fun _ prev m y =>
        let j := min (2*m) (N+1)
        let M : ℤ := ((b^j : ℕ):ℤ)
        prev j (y*(2-e%M*y)%M)) s

  let N0 : ℕ := 100000

  /- The number of pentagonal index pairs below the degree. -/
  let J0 : ℕ := 258

  /- The base of the substitution. -/
  let bb : ℕ := 2 ^ 1184

  /- `E(bb)`, the truncated pentagonal series at `bb`. -/
  let Ev : ℤ := (node N0 bb 9 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 9 0 (J0 + 1)).2 : ℕ) : ℤ)
  let xinv : ℤ := newt Ev bb N0 17 1 1

  let chk (b f : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive:=fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
      (fun _ prev len y =>
        if len ≤ 1 then allowed (y % b)
        else
          let l := len/2
          let p := b^l
          prev l (y%p) && prev (len-l) (y/p)) f

  let segment (i : ℕ) : Bool :=
    let lo := i*4001
    let len := min 4001 (N0+1-lo)
    chk bb 13 len ((xinv.toNat / bb^lo) % bb^len)
  /- Close each check over the local tables before kernel evaluation. This keeps
  the combined proof from reducing all segments at once. -/
  have checks : (List.range 25).all segment = true := by
    revert prim short more excluded noPower allowed sgn pP pN term leaf node newt N0 J0 bb Ev xinv chk segment
    refine all_segments _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  have chunks : ∀ i : Fin 25, segment i.val = true := fun i =>
    List.all_eq_true.mp checks _ (List.mem_range.mpr i.isLt)

  have mask_valid : (short ++ more).all (fun row =>
      row.2.all (fun m => decide (0 < m.1) &&
        (List.range m.1).all (fun v => m.2.testBit ((v ^ row.1) % m.1)))) = true := by
    decide +kernel

  have below89 : (List.range 89).all (fun p =>
      !decide p.Prime || (short ++ more).any (fun z => z.1 == p)) = true := by
    decide +kernel

  have below17 : (List.range 17).all (fun p =>
      !decide p.Prime || short.any (fun z => z.1 == p)) = true := by
    decide +kernel

  let primes : List ℕ := [
      2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
      59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
      137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
      227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
      313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
      419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
      509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
      617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
      727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
      829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
      947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
      1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
      1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
      1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
      1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
      1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
      1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
      1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
      1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
      2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
      2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
      2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
      2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
      2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
      2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
      2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
      2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
      3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
      3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
      3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
      3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
      3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
      3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
      3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
      3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
      4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
      4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
      4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
      4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
      4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
      4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909,
      4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
      5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
      5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
      5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
      5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
      5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711,
      5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
      5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
      6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133,
      6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271,
      6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379,
      6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563,
      6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
      6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
      6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
      6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
      7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
      7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
      7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
      7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
      7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853,
      7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
      8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161,
      8167, 8171, 8179, 8191]

  have prime_cert :
      primes.prod = prim ∧ primes.IsChain (· < ·) ∧
        primes.all (fun v => if v ≤ 90 then decide v.Prime else
          decide (v < 8192) && (v.gcd (Nat.factorial 90) == 1)) = true := by
    decide +kernel

  have cover_cert :
      (List.range 8192).all (fun n => decide (n ≤ 1) || n.gcd prim != 1) = true := by
    decide +kernel

  have prime_factor (n : ℕ) (hn : n ∈ primes) : n ≤ 8191 ∧ n.Prime := by
    have checked := List.all_eq_true.mp prime_cert.2.2 n hn
    by_cases h : n ≤ 90
    · exact ⟨by omega,by simpa [h] using checked⟩
    simp only [h,if_false,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
    refine ⟨by omega,?_⟩
    by_contra bad
    have small := Nat.minFac_sq_le_self (show 0 < n by omega) bad
    have prime := Nat.minFac_prime (show n ≠ 1 by omega)
    have le : n.minFac ≤ 90 := by
      by_contra! gt
      nlinarith only [checked.1,small,gt]
    apply prime.not_dvd_one
    rw [← checked.2]
    exact Nat.dvd_gcd (Nat.minFac_dvd _) (Nat.dvd_factorial prime.pos le)

  have prim_squarefree : Squarefree prim := by
    apply Squarefree.squarefree_of_dvd _ (squarefree_primorial 8191)
    have sub : primes.toFinset ⊆ (8191:ℕ).primesLE :=
      fun _ h => Nat.mem_primesLE.mpr (prime_factor _ (List.mem_toFinset.mp h))
    have nodup := prime_cert.2.1.pairwise.nodup
    have dvd := Finset.prod_dvd_prod_of_subset _ _ (id : ℕ → ℕ) sub
    rw [List.prod_toFinset _ nodup,List.map_id,prime_cert.1] at dvd
    rwa [primorial_eq_prod_primesLE]

  have base_bound {d x p : ℕ} (base : 1 < x) (pos : 0 < p)
      (h : d = x^p) (g : d.gcd prim = 1) : 8192 ≤ x := by
    by_contra! small
    have check := List.all_eq_true.mp cover_cert x (List.mem_range.mpr small)
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at check
    apply check.resolve_left base.not_ge
    apply Nat.eq_one_of_dvd_one
    rw [← g,h]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self x pos.ne'))
      (Nat.gcd_dvd_right _ _)

  have both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
    simpa only [Bool.and_eq_true] using h

  have either {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
    simpa only [Bool.or_eq_true] using h

  have filter_true (r : (ℕ × List (ℕ × ℕ))) (hr : r ∈ short ++ more) (b : ℕ) :
      excluded r (b^r.1) ≠ true := by
    intro h
    obtain ⟨m,hm,bad⟩ := List.any_eq_true.mp h
    have ha := List.all_eq_true.mp (List.all_eq_true.mp mask_valid r hr) m hm
    obtain ⟨p,tests⟩ := both ha
    have pos := of_decide_eq_true p
    have t := List.all_eq_true.mp tests (b%m.1) (List.mem_range.mpr (Nat.mod_lt b pos))
    rw [Nat.pow_mod b, t] at bad
    exact Bool.false_ne_true bad

  have find_power (lim : ℕ) (rs : List (ℕ × List (ℕ × ℕ)))
      (cover : (List.range lim).all (fun p =>
        !decide p.Prime || rs.any (fun z => z.1 == p)) = true)
      (p : ℕ) (hp : p.Prime) (le : p < lim) :
      ∃ r ∈ rs, r.1 = p := by
    have h := List.all_eq_true.mp cover p (List.mem_range.mpr le)
    simpa [hp,List.any_eq_true] using h

  have not_prime_power (d : ℕ) (ok : allowed d = true) (p b : ℕ)
      (hp : p.Prime) (hb : 1 < b) : b^p ≠ d := by
    intro eq
    have gt : 1 < d := eq ▸ Nat.one_lt_pow hp.ne_zero hb
    have cap : d < 2^1152 := of_decide_eq_true (both ok).1
    have proof := (either (both ok).2).resolve_left
      (show ¬ (d == 1) = true from fun he => gt.ne' (eq_of_beq he))
    simp only [noPower] at proof
    split at proof
    · rename_i cop
      have bd := base_bound hb hp.pos eq.symm cop
      have lp : p < 89 := by
        by_contra! large
        have num : 2^1152 ≤ (8192:ℕ)^89 := by decide +kernel
        exact cap.not_ge (num.trans ((Nat.pow_le_pow_right (by decide) large).trans
          ((Nat.pow_le_pow_left bd p).trans_eq eq)))
      obtain ⟨r,hr,e⟩ := find_power 89 _ below89 p hp lp
      have tst := List.all_eq_true.mp proof r hr
      have no : ¬d < 8192^r.1 := by
        rw [e]
        exact not_lt.mpr ((Nat.pow_le_pow_left bd p).trans_eq eq)
      have out := (either tst).resolve_left (fun v => no (of_decide_eq_true v))
      have goal := filter_true r hr b
      rw [e,eq] at goal
      exact goal out
    · let g := d.gcd prim
      have gs : Squarefree g := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right d prim)
        prim_squarefree
      have divides : g ∣ b^p := eq.symm ▸ (show g ∣ d from Nat.gcd_dvd_left d prim)
      have part := pow_dvd_pow_of_dvd ((gs.dvd_pow_iff_dvd hp.ne_zero).mp divides) p
      have possible (t : ℕ) (pt : t ≤ p) : d % (g^t) = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (((Nat.pow_dvd_pow g pt).trans part).trans
          (dvd_of_eq eq))
      have sq : d % (g*g) = 0 := by rw [← sq];exact possible 2 hp.two_le
      have rest := (either proof).resolve_left (fun he => (bne_iff_ne.mp he) sq)
      have lp : p < 17 := by
        by_contra! ge
        exact (bne_iff_ne.mp (both rest).1) (possible 17 ge)
      obtain ⟨r,hr,e⟩ := find_power 17 _ below17 p hp lp
      have tst := List.all_eq_true.mp (both rest).2 r hr
      have out := (either tst).resolve_left
        (fun he => (bne_iff_ne.mp he) (possible r.1 e.le))
      have goal := filter_true r (List.mem_append_left _ hr) b
      rw [e,eq] at goal
      exact goal out

  have no_proper_power (d : ℕ) (ok : allowed d = true) (b m : ℕ)
      (hb : 1 < b) (hm : 1 < m) : b^m ≠ d := by
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hm.ne'
    have pos : k ≠ 0 := by intro h;rw [h,mul_zero] at hk; omega
    rw [hk,mul_comm,pow_mul]
    exact not_prime_power d ok p _ hp (Nat.one_lt_pow pos hb)
  have bound (d) (ok : allowed d = true) : d < 2^1152 :=
    of_decide_eq_true (both ok).1
  have exactE : Ev = ∑ i ∈ Finset.range (100000+1),
      PowerSeries.coeff i (pentagonalSeries ℤ) * (((2^1184:ℕ):ℤ)^i) := by
    exact sparse_value N0 J0 bb (by decide) (by decide) node
      (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  refine no_proper_power _ ?_ b m hb hm
  refine read_certificate allowed bound Ev xinv exactE chk
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ chunks k hk
  decide +kernel

end Computed

theorem prime_filter {b p q : ℕ} (hp : 0 < p) (hq : q.Prime) (dvd : p ∣ q-1)
    (unit : ¬ q ∣ b^p) : (b^p)^((q-1)/p) % q = 1 := by
  let fq : Fact (q.Prime) := ⟨hq⟩
  let q1 : Fact (1 < q) := ⟨hq.one_lt⟩
  have ne : (b : ZMod q) ≠ 0 := by
    intro zero
    exact unit (((ZMod.natCast_eq_zero_iff _ _).mp zero).trans (dvd_pow_self b hp.ne'))
  rw [← pow_mul,Nat.mul_div_cancel' dvd,← ZMod.val_natCast,Nat.cast_pow,
    ZMod.pow_card_sub_one_eq_one ne,ZMod.val_one]

theorem rough_lower {d b p : ℕ} (hb : 1 < b) (hp : 0 < p)
    (eq : b^p = d) (rough : d.Coprime (primorial 8191)) : 8192 ≤ b := by
  have prime := Nat.minFac_prime hb.ne'
  by_contra! low
  have dvd : b.minFac ∣ primorial 8191 := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem (fun x => x)
      (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega : 0 < b)).trans (by omega),prime⟩)
  have inD : b.minFac ∣ d := by rw [← eq]; exact (Nat.minFac_dvd b).trans (dvd_pow_self b hp.ne')
  exact prime.not_dvd_one (rough.gcd_eq_one ▸ Nat.dvd_gcd inD dvd)

theorem complete (small : ∀ k b m : ℕ, k ≤ 100000 → 1 < b → 1 < m →
    b^m ≠ Nat.partitionNumber k) : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H3 := by
  intro h1 h2 k p hp hp5
  rintro ⟨b,hb,eq⟩
  by_cases le : k ≤ 100000
  · exact small k b p le hb hp.one_lt eq
  have big := lt_of_not_ge le
  let M := Nat.partitionNumber k
  let g := M.gcd (primorial 8191)
  have nz : 0 < M := (pow_pos (by omega : 0 < b) p).trans_eq eq
  have gg : 0 < g := Nat.gcd_pos_of_pos_left _ nz
  by_cases unit : g = 1
  · have cop : M.Coprime (primorial 8191) := unit
    have lb := rough_lower hb hp.pos eq cop
    have cut := PartitionGrowth.power_bound k b p 13 (by omega) lb eq
    have lo : 8192^p ≤ M := (Nat.pow_le_pow_left lb p).trans_eq eq
    apply h2 k p big hp hp5 cop cut lo _ ⟨b,lb,eq⟩
    intro q hq dv
    rw [← eq]
    exact prime_filter hp.pos hq dv
  have gsf : Squarefree g :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right _ _) (squarefree_primorial _)
  have dv : g ∣ b^p := by rw [eq]; exact Nat.gcd_dvd_left _ _
  have gb := (gsf.dvd_pow_iff_dvd hp.ne_zero).mp dv
  have leB : 2^(Nat.log 2 g) ≤ b :=
    (Nat.pow_log_le_self _ gg.ne').trans (Nat.le_of_dvd (by omega) gb)
  have cut := PartitionGrowth.power_bound k b p (Nat.log 2 g) (by omega) leB eq
  have block : g^p ∣ M := (pow_dvd_pow_of_dvd gb p).trans (dvd_of_eq eq)
  have mult (q : ℕ) (_ : q.Prime) (_ : q ∣ g) : p ∣ M.factorization q := by
    unfold M
    rw [← eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  apply h1 k p big hp hp5 (show 1 < g by omega) block cut mult
  obtain ⟨c,hc⟩ := gb
  refine ⟨c,?_⟩
  change c^p = M/g^p
  have mg : M = g^p*c^p := eq.symm.trans (by rw [hc,mul_pow])
  rw [mg,Nat.mul_div_cancel_left _ (pow_pos gg p)]

theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1.H3 :=
  complete Computed.finite_case

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H3_R2
