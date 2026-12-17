import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1
import Mathlib


/-! An elementary upper sieve for the near-square semiprime band. -/

section
/- A uniform fourth-power bound for the number of divisors of a square. -/

namespace Erdos287DivisorTail
open Finset

private lemma prime_power_cost (e p : ℕ) (hp : 2 ≤ p) :
    (2*e+1)^4 ≤ (if p < 81 then 4096 else 1)*p^e := by
  by_cases h : p < 81
  · rw [if_pos h]
    have step (k : ℕ) : k+1 ≤ 2^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have he : 2*e+1 ≤ 8*(2^(e/4)) := by
      have hb := step (e/4)
      omega
    calc
      _ ≤ (8*2^(e/4))^4 := Nat.pow_le_pow_left he _
      _ = 4096 * 2^(e/4*4) := by rw [mul_pow,← pow_mul]; norm_num
      _ ≤ 4096 * p^e := by
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e/4*4 ≤ e)).trans
          (Nat.pow_le_pow_left hp _)
  · rw [if_neg h,one_mul]
    have he : 2*e+1 ≤ 3^e := by
      induction e with
      | zero => decide
      | succ e ih => rw [pow_succ]; omega
    calc
      _ ≤ (3^e)^4 := Nat.pow_le_pow_left he _
      _ = 81^e := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _

theorem square_divisor_cost (r : ℕ) (hr : r ≠ 0) :
    (r^2).divisors.card^4 ≤ 4096^81*r := by
  classical
  let S := r.primeFactors
  have product : (∏ p ∈ S, p^(r.factorization p)) = r := by
    simpa only [S,← Nat.prod_factorization_eq_prod_primeFactors] using
      (Nat.prod_factorization_pow_eq_self hr)
  have hcard : (S.filter (fun p => p < 81)).card ≤ 81 := by
    have hs : S.filter (fun p => p < 81) ⊆ range 81 :=
      fun x hx => mem_range.mpr (mem_filter.mp hx).2
    simpa only [card_range] using card_le_card hs
  have hconst : (∏ p ∈ S, if p < 81 then 4096 else 1) ≤ 4096^81 := by
    rw [← Finset.prod_filter]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 4096) hcard
  rw [Nat.card_divisors (pow_ne_zero 2 hr),Nat.primeFactors_pow r (by decide : 2≠0),
    Nat.factorization_pow, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ S, (if p < 81 then 4096 else 1)*p^(r.factorization p) := by
      apply Finset.prod_le_prod'
      intro p hp
      simpa [two_mul] using prime_power_cost (r.factorization p) p
        (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (∏ p ∈ S, if p<81 then 4096 else 1)*r := by rw [Finset.prod_mul_distrib,product]
    _ ≤ _ := Nat.mul_le_mul_right _ hconst

noncomputable def cost : ℝ := ((4096 : ℝ)^81)^(1/4:ℝ)

lemma cost_pos : 0 < cost := by unfold cost; positivity

theorem square_divisor_real {r : ℕ} (hr : 0 < r) :
    ((r^2).divisors.card : ℝ) ≤ cost*(r:ℝ)^(1/4:ℝ) := by
  let t : ℝ := (r^2).divisors.card
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have h : t^4 ≤ (4096 : ℝ)^81*r := by
    dsimp [t]
    exact_mod_cast square_divisor_cost r hr.ne'
  have hh := Real.rpow_le_rpow (pow_nonneg ht _) h (by norm_num : (0:ℝ)≤1/4)
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg r)] at hh
  have he : (t^4)^(1/4:ℝ) = t := by
    rw [← Real.rpow_natCast t 4,← Real.rpow_mul ht]; norm_num
  rwa [he] at hh

/-- Extract one fifth of a power of R while leaving a summable series. -/
theorem tail_envelope {r R : ℕ} (hR : 0 < R) (hr : R ≤ r) :
    ((r^2).divisors.card : ℝ)/(r:ℝ)^(3/2:ℝ) ≤
      (cost/(R:ℝ)^(1/5:ℝ)) * (1/(r:ℝ)^(21/20:ℝ)) := by
  have hp := hR.trans_le hr
  have hrr : (0:ℝ) < r := by exact_mod_cast hp
  have hRR : (0:ℝ) < R := by exact_mod_cast hR
  have hle : (R:ℝ)^(1/5:ℝ) ≤ (r:ℝ)^(1/5:ℝ) :=
    Real.rpow_le_rpow hRR.le (by exact_mod_cast hr) (by norm_num)
  calc
    _ ≤ (cost*(r:ℝ)^(1/4:ℝ))/(r:ℝ)^(3/2:ℝ) :=
      div_le_div_of_nonneg_right (square_divisor_real hp) (by positivity)
    _ = (cost/(r:ℝ)^(1/5:ℝ))*(1/(r:ℝ)^(21/20:ℝ)) := by
      rw [div_mul_div_comm,mul_one,← Real.rpow_add hrr]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_assoc,← Real.rpow_add hrr]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_left cost_pos.le (by positivity) hle

theorem summable_envelope : Summable (fun r : ℕ => 1/(r:ℝ)^(21/20:ℝ)) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

end Erdos287DivisorTail
end

section
/- Local residue counts and the numerical margin for the near-square-root band. -/

open Filter
open scoped Classical

namespace Erdos287Selberg

/-- For an odd sieving prime away from r, the two affine forms exclude two classes. -/
theorem two_roots {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r c : K) (h2 : (2 : K) ≠ 0) (hr : r ≠ 0) (hdet : 2*c-r = 1) :
    (Finset.univ.filter (fun t : K => 2*t+1 = 0 ∨ r*t+c = 0)).card = 2 := by
  classical
  let a : K := -1/2
  let b : K := -c/r
  have ha (t : K) : 2*t+1=0 ↔ t=a := by
    unfold a
    rw [eq_div_iff h2]
    constructor <;> intro h <;> linear_combination h
  have hb (t : K) : r*t+c=0 ↔ t=b := by
    unfold b
    rw [eq_div_iff hr]
    constructor <;> intro h <;> linear_combination h
  have hab : a ≠ b := by
    intro h
    have h₁ := (ha a).mpr rfl
    have h₂ := (hb a).mpr h
    have bad : (1 : K) = 0 := by linear_combination 2*h₂ - r*h₁ - hdet
    exact one_ne_zero bad
  have he : Finset.univ.filter (fun t : K => 2*t+1=0 ∨ r*t+c=0) = {a,b} := by
    ext t
    simp [ha,hb]
  rw [he,Finset.card_pair hab]

/-- A finite Selberg majorant for the product of the two forms on an interval.
    The union of the bad residue classes is encoded by divisibility of F t. -/
theorem quadratic_upper (T B D : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ)
    (hBT : B ⊆ T) (hD : 1 ∈ D) (hw : w 1 = 1)
    (hclean : ∀ t ∈ B, ∀ d ∈ D, d ∣ F t → d = 1) :
    (B.card : ℝ) ≤ ∑ t ∈ T, (∑ d ∈ D, if d ∣ F t then w d else 0)^2 := by
  classical
  let f (t : ℕ) : ℝ := (∑ d ∈ D, if d ∣ F t then w d else 0)^2
  have h1 (t : ℕ) (ht : t ∈ B) : f t = 1 := by
    have he : (∑ d ∈ D, if d ∣ F t then w d else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [hw]
      · intro d hd hn
        exact if_neg (fun hh => hn (hclean t ht d hd hh))
      · exact fun h => (h hD).elim
    dsimp [f]
    rw [he,one_pow]
  calc
    (B.card : ℝ) = ∑ t ∈ B, f t := by
      rw [Finset.sum_congr rfl h1]
      simp
    _ ≤ ∑ t ∈ T, f t := Finset.sum_le_sum_of_subset_of_nonneg hBT
      (fun i _ _ => sq_nonneg _)

theorem old_level (C : ℝ) (h : 16/25 ≤ C) :
    (11 : ℝ)/500 < (2*C / (6/25)^2) * Real.log (1000/999) := by
  have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1000/999 by norm_num)
  norm_num at hlog
  have hp := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*C / (6/25)^2 by positivity)
  apply lt_of_lt_of_le _ hp
  norm_num
  linarith

theorem new_level (C : ℝ) (h₀ : 0 ≤ C) (h : C ≤ 175/256) :
    (2*C / (499/2000)^2) * Real.log (1000/999) < (11 : ℝ)/500 := by
  have hlog := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1000/999 by norm_num)
    (show (1000/999 : ℝ) ≠ 1 by norm_num)
  have hp := mul_le_mul_of_nonneg_left hlog.le (show 0 ≤ 2*C / (499/2000)^2 by positivity)
  apply lt_of_le_of_lt hp
  norm_num
  linarith

theorem error_exponent : (1 : ℚ)/2+2*(499/2000) = 999/1000 := by norm_num

noncomputable def nearCount (N : ℕ) : ℝ :=
  let S := (Finset.Icc ((N+2)/2) N).filter (fun q =>
    Nat.Prime q ∧ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
      2*N < r^3 ∧ r ≤ s ∧ 2*q-1 = r*s)
  ((S.filter (fun q => (N : ℝ)^(999/2000 : ℝ) ≤ ((2*q-1).minFac : ℝ))).card : ℝ)

/-- Transfer a uniform sieve estimate with an arbitrarily small error to the registry leaf. -/
theorem near_of_uniform (C : ℝ) (h₀ : 0 ≤ C) (hc : C ≤ 175/256)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, nearCount N ≤
      (2*C/(499/2000)^2*Real.log (1000/999)+ε)*N/(Real.log N)^2) :
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1.H1 := by
  let k : ℝ := 2*C/(499/2000)^2*Real.log (1000/999)
  have hk : k < 11/500 := new_level C h₀ hc
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h (11/500-k) (sub_pos.mpr hk))
  refine ⟨B,fun N hN => ?_⟩
  have e : k+(11/500-k) = 11/500 := by ring
  change nearCount N ≤ _
  have hh := hB N hN
  change nearCount N ≤ (k+(11/500-k))*N/(Real.log N)^2 at hh
  simpa only [e] using hh

end Erdos287Selberg
end

section
/- A finite form of Selberg's optimal quadratic upper weights. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

namespace Erdos287SelbergWeights
noncomputable section

private theorem interval_mobius {P l k : ℕ} (hP : Squarefree P) (hl : l ∣ P) (hk : k ∣ P) :
    (∑ d ∈ P.divisors.filter (fun d => l ∣ d ∧ d ∣ k), (μ d : ℝ)) =
      if l=k then (μ l : ℝ) else 0 := by
  classical
  have hlp : 0 < l := Nat.pos_of_dvd_of_pos hl (Nat.pos_of_ne_zero hP.ne_zero)
  by_cases h : l ∣ k
  · obtain ⟨m,rfl⟩ := h
    have hs := hP.squarefree_of_dvd hk
    have hm : m ≠ 0 := fun he => hs.ne_zero (by rw [he, Nat.mul_zero])
    have hcop := Nat.coprime_of_squarefree_mul hs
    have sets : P.divisors.filter (fun d => l ∣ d ∧ d ∣ l*m) =
        m.divisors.image (fun t => l*t) := by
      ext d
      constructor
      · intro hd
        obtain ⟨_,⟨t,rfl⟩,ht⟩ := mem_filter.mp hd
        exact mem_image.mpr ⟨t,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hlp).mp ht,hm⟩,rfl⟩
      · intro hd
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
        have ht' := Nat.mul_dvd_mul_left l (Nat.dvd_of_mem_divisors ht)
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht'.trans hk,hP.ne_zero⟩,dvd_mul_right ..,ht'⟩
    rw [sets, Finset.sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left hlp e)]
    have prod (t : ℕ) (ht : t ∈ m.divisors) : (μ (l*t) : ℝ) = (μ l : ℝ)*(μ t : ℝ) := by
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime
        (hcop.of_dvd_right (Nat.dvd_of_mem_divisors ht))
    rw [sum_congr rfl prod, ← mul_sum]
    have hsμ : (∑ t ∈ m.divisors, (μ t : ℝ)) = if m=1 then 1 else 0 := by
      have ev := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R := ℝ)) m
      simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] using ev
    rw [hsμ]
    by_cases he : m=1
    · simp [he]
    · have hne : l ≠ l*m := by
        intro e
        apply he
        exact (Nat.eq_of_mul_eq_mul_left hlp (by simpa using e.symm : l*m=l*1))
      simp [he,hne]
  · have empty : P.divisors.filter (fun d => l ∣ d ∧ d ∣ k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      have x := (mem_filter.mp hd).2
      exact h (x.1.trans x.2)
    simp [empty,show l ≠ k from fun e => h (e ▸ dvd_rfl)]

variable (s : BoundingSieve) (z : ℕ)

def small : Finset ℕ := s.prodPrimes.divisors.filter (· ≤ z)

def mass : ℝ := ∑ k ∈ small s z, s.selbergTerms k

def lambda (d : ℕ) : ℝ :=
  (μ d : ℝ) * (∑ k ∈ small s z, if d ∣ k then s.selbergTerms k else 0) /
    (s.nu d * mass s z)

theorem mass_pos (hz : 1 ≤ z) : 0 < mass s z := by
  apply sum_pos
  · intro i hi
    exact s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1)
  · exact ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩,hz⟩⟩

theorem lambda_one (hz : 1 ≤ z) : lambda s z 1 = 1 := by
  simp [lambda,s.nu_mult.map_one]
  exact div_self (mass_pos s z hz).ne'

theorem lambda_support {d : ℕ} (h : z < d) : lambda s z d = 0 := by
  have e (k : ℕ) (hk : k ∈ small s z) : ¬d ∣ k := by
    obtain ⟨hh,hle⟩ := mem_filter.mp hk
    exact fun hd => (h.not_ge (le_trans (Nat.le_of_dvd (Nat.pos_of_mem_divisors hh) hd) hle))
  simp [lambda, sum_eq_zero (fun k hk => if_neg (e k hk))]

theorem transformed {l : ℕ} (hl : l ∣ s.prodPrimes) (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * lambda s z d else 0) =
      if l ∈ small s z then (μ l : ℝ)*s.selbergTerms l/mass s z else 0 := by
  classical
  have hg := (mass_pos s z hz).ne'
  let F (d k : ℕ) : ℝ := (if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
    (s.selbergTerms k / mass s z)
  have row (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
      (if l ∣ d then s.nu d * lambda s z d else 0) = ∑ k ∈ small s z, F d k := by
    by_cases hld : l ∣ d
    · rw [if_pos hld]
      have hν := s.nu_ne_zero (Nat.dvd_of_mem_divisors hd)
      calc
        s.nu d * lambda s z d =
            (μ d : ℝ)/mass s z * ∑ k ∈ small s z, if d ∣ k then s.selbergTerms k else 0 := by
               unfold lambda
               field_simp
        _ = ∑ k ∈ small s z, F d k := by
          rw [mul_sum]
          apply sum_congr rfl
          intro k _
          by_cases hdk : d ∣ k <;> simp [F,hld,hdk] <;> ring
    · simp [F,hld]
  rw [sum_congr rfl row,sum_comm]
  have col (k : ℕ) (hk : k ∈ small s z) :
      (∑ d ∈ s.prodPrimes.divisors, F d k) =
        if k=l then (μ l : ℝ)*s.selbergTerms l/mass s z else 0 := by
    unfold F
    rw [← sum_mul, ← sum_filter, interval_mobius s.prodPrimes_squarefree hl
      (Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)]
    by_cases e : k=l
    · subst k
      simp [mul_div_assoc]
    · simp [e,Ne.symm e]
  rw [sum_congr rfl col]
  simp

theorem optimum (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (lambda s z)) = (mass s z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have term (l : ℕ) (hl : l ∈ s.prodPrimes.divisors) :
      (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then s.nu d * lambda s z d else 0)^2 =
      if l ∈ small s z then s.selbergTerms l / (mass s z)^2 else 0 := by
    have h := Nat.dvd_of_mem_divisors hl
    rw [transformed s z h hz]
    by_cases e : l ∈ small s z
    · rw [if_pos e,if_pos e, div_pow, mul_pow]
      have hμ : (μ l : ℝ)^2 = 1 := by exact_mod_cast
        moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes h)
      rw [hμ,one_mul]
      field_simp [s.selbergTerms_pos h |>.ne', (mass_pos s z hz).ne']
    · simp [e]
  rw [sum_congr rfl term, ← sum_filter]
  have setEq : s.prodPrimes.divisors.filter (· ∈ small s z) = small s z :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  rw [setEq,← sum_div]
  change mass s z / (mass s z)^2 = (mass s z)⁻¹
  field_simp [(mass_pos s z hz).ne']

theorem sifted (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / mass s z + s.errSum (BoundingSieve.lambdaSquared (lambda s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared _ (lambda_one s z hz))
  simpa only [optimum s z hz,div_eq_mul_inv] using h

/-- Removing an arbitrary part of d maps its multiples injectively into the sieve support.
    Summation along these disjoint fibers proves the usual bound on the optimal weights. -/
theorem abs_lambda_le_one {d : ℕ} (hd : d ∣ s.prodPrimes) (hz : 1 ≤ z) :
    |lambda s z d| ≤ 1 := by
  classical
  let K := (small s z).filter (d ∣ ·)
  let T := K ×ˢ d.divisors
  let f (x : ℕ × ℕ) := (x.1/d)*x.2
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
  have props {k : ℕ} (hk : k ∈ K) : d ∣ k ∧ k ∣ s.prodPrimes ∧ k ≤ z :=
    ⟨(mem_filter.mp hk).2,Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hk).1).1,
      (mem_filter.mp (mem_filter.mp hk).1).2⟩
  have cop {k : ℕ} (hk : k ∈ K) : (k/d).Coprime d := by
    apply Nat.coprime_of_squarefree_mul
    rw [Nat.div_mul_cancel (props hk).1]
    exact s.squarefree_of_dvd_prodPrimes (props hk).2.1
  have recover {x : ℕ × ℕ} (hx : x ∈ T) : (f x).gcd d = x.2 :=
    Nat.gcd_mul_of_coprime_of_dvd (cop (mem_product.mp hx).1)
      (Nat.dvd_of_mem_divisors (mem_product.mp hx).2)
  have inject : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    rintro ⟨k,e⟩ hx ⟨j,b⟩ hy eq
    have eb : e=b := (recover hx).symm.trans ((congrArg (fun t => t.gcd d) eq).trans (recover hy))
    subst b
    have ep := Nat.pos_of_mem_divisors (mem_product.mp hx).2
    have eq' : k/d = j/d := Nat.eq_of_mul_eq_mul_right ep eq
    have x := Nat.div_mul_cancel (props (mem_product.mp hx).1).1
    have y := Nat.div_mul_cancel (props (mem_product.mp hy).1).1
    exact Prod.ext (x.symm.trans ((congrArg (·*d) eq').trans y)) rfl
  have maps : T.image f ⊆ small s z := by
    intro w hw
    obtain ⟨⟨k,e⟩,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hk,he⟩ := mem_product.mp hx
    have p := props hk
    have dv : k/d*e ∣ k := by
      simpa only [Nat.div_mul_cancel p.1] using Nat.mul_dvd_mul_left (k/d) (Nat.dvd_of_mem_divisors he)
    have kp := Nat.pos_of_dvd_of_pos p.2.1 (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv.trans p.2.1,s.prodPrimes_ne_zero⟩,
      (Nat.le_of_dvd kp dv).trans p.2.2⟩
  have inner (k : ℕ) (hk : k ∈ K) :
      (∑ e ∈ d.divisors, s.selbergTerms (k/d*e)) = s.selbergTerms k / s.nu d := by
    have each (e : ℕ) (he : e ∈ d.divisors) :
        s.selbergTerms (k/d*e) = s.selbergTerms (k/d)*s.selbergTerms e :=
      s.selbergTerms_isMultiplicative.map_mul_of_coprime ((cop hk).of_dvd_right (Nat.dvd_of_mem_divisors he))
    have hdv := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
    rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at hdv
    rw [sum_congr rfl each, ← mul_sum, hdv, ← mul_assoc,
      ← s.selbergTerms_isMultiplicative.map_mul_of_coprime (cop hk), Nat.div_mul_cancel (props hk).1,
      div_eq_mul_inv]
  have col : (∑ k ∈ K, s.selbergTerms k)/s.nu d ≤ mass s z := calc
    _ = ∑ k ∈ K, s.selbergTerms k / s.nu d := Finset.sum_div _ _ _
    _ = ∑ x ∈ T, s.selbergTerms (f x) := by
      rw [Finset.sum_product]
      exact sum_congr rfl (fun k hk => (inner k hk).symm)
    _ = ∑ i ∈ T.image f, s.selbergTerms i := (sum_image inject).symm
    _ ≤ mass s z := sum_le_sum_of_subset_of_nonneg maps
      (fun i hi _ => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1)).le)
  have hnon : 0 ≤ ∑ k ∈ K, s.selbergTerms k := sum_nonneg
    (fun k hk => (s.selbergTerms_pos (props hk).2.1).le)
  have habs : |(μ d : ℝ)| = 1 := by exact_mod_cast
    abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
  rw [lambda,← sum_filter,abs_div,abs_mul,habs,one_mul,abs_of_nonneg hnon,
    abs_of_pos (mul_pos (s.nu_pos_of_dvd_prodPrimes hd) (mass_pos s z hz))]
  apply (div_le_iff₀ (mul_pos (s.nu_pos_of_dvd_prodPrimes hd) (mass_pos s z hz))).mpr
  simpa only [one_mul,mul_comm] using (div_le_iff₀ (s.nu_pos_of_dvd_prodPrimes hd)).mp col

/-- The optimized quadratic main term, expressed directly on the truncated divisor set. -/
theorem lcm_main (hz : 1 ≤ z) :
    (∑ a ∈ small s z, ∑ b ∈ small s z,
      lambda s z a * lambda s z b * s.nu (a.lcm b)) = (mass s z)⁻¹ := by
  let P := s.prodPrimes.divisors
  let K (a b : ℕ) := lambda s z a * lambda s z b * s.nu (a.lcm b)
  have extendSum (f : ℕ → ℝ) (h : ∀ i ∈ P, z < i → f i = 0) :
      (∑ i ∈ small s z, f i) = ∑ i ∈ P, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hno
    exact h i hi (lt_of_not_ge (fun e => hno (mem_filter.mpr ⟨hi,e⟩)))
  change (∑ a ∈ small s z, ∑ b ∈ small s z, K a b) = _
  calc
    _ = ∑ a ∈ P, ∑ b ∈ P, K a b := by
      rw [extendSum _ (fun i _ hi => by simp [K,lambda_support s z hi])]
      apply sum_congr rfl
      intro a _
      exact extendSum _ (fun b _ hb => by simp [K,lambda_support s z hb])
    _ = s.mainSum (BoundingSieve.lambdaSquared (lambda s z)) := by
      rw [s.mainSum_lambdaSquared_eq_sum_sum_mul]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b _
      have h := s.nu_ne_zero ((Nat.gcd_dvd_left a b).trans (Nat.dvd_of_mem_divisors ha))
      unfold K
      rw [s.nu_mult.map_lcm h]
      ring
    _ = _ := optimum s z hz

def multipleCount (T : Finset ℕ) (F : ℕ → ℕ) (b : ℕ) : ℝ :=
  ((T.filter (fun t => b ∣ F t)).card : ℝ)

private theorem quadratic_expand (D T : Finset ℕ) (F : ℕ → ℕ) (w : ℕ → ℝ) :
    (∑ t ∈ T, (∑ d ∈ D, if d ∣ F t then w d else 0)^2) =
      ∑ a ∈ D, ∑ b ∈ D, w a*w b*multipleCount T F (a.lcm b) := by
  let v (t a : ℕ) : ℝ := if a ∣ F t then w a else 0
  change (∑ t ∈ T, (∑ d ∈ D, v t d)^2) = _
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have e (t : ℕ) : v t a*v t b =
      if a.lcm b ∣ F t then w a*w b else 0 := by
    by_cases h : a ∣ F t <;> by_cases k : b ∣ F t <;> simp [v,h,k,Nat.lcm_dvd_iff]
  rw [sum_congr rfl (fun t _ => e t),← sum_filter]
  simp [multipleCount,mul_comm]

/-- A finite upper sieve on an interval or any finite parametrized sequence.
    Only residue errors for least common multiples of two supported divisors enter. -/
theorem interval_upper (hz : 1 ≤ z) (T B : Finset ℕ) (F : ℕ → ℕ) (X E : ℝ)
    (hE : 0 ≤ E) (hBT : B ⊆ T)
    (hclean : ∀ t ∈ B, ∀ d ∈ small s z, d ∣ F t → d = 1)
    (hcount : ∀ a ∈ small s z, ∀ b ∈ small s z,
      |multipleCount T F (a.lcm b) - X*s.nu (a.lcm b)| ≤ E) :
    (B.card : ℝ) ≤ X/mass s z + (z : ℝ)^2 * E := by
  classical
  let D := small s z
  let w := lambda s z
  let g (a b : ℕ) := w a*w b*s.nu (a.lcm b)
  have h1 : 1 ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩,hz⟩
  have one (t : ℕ) (ht : t ∈ B) : (∑ d ∈ D, if d ∣ F t then w d else 0) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [w,lambda_one s z hz]
    · exact fun d hd hne => if_neg (fun h => hne (hclean t ht d hd h))
    · exact fun h => (h h1).elim
  have point (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ D) :
      w a*w b*multipleCount T F (a.lcm b) ≤ X*g a b + E := by
    let u := multipleCount T F (a.lcm b) - X*s.nu (a.lcm b)
    have wa := abs_lambda_le_one s z (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1) hz
    have wb := abs_lambda_le_one s z (Nat.dvd_of_mem_divisors (mem_filter.mp hb).1) hz
    have ab : |w a*w b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul wa wb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have e : w a*w b*u ≤ E := calc
      _ ≤ |w a*w b*u| := le_abs_self _
      _ ≤ E := by
        rw [abs_mul]
        exact (mul_le_mul ab (hcount a ha b hb) (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
    dsimp [u,g] at e ⊢
    linarith only [e]
  have sub : D ⊆ Icc 1 z := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  have size : D.card ≤ z := by simpa using card_le_card sub
  have gsum : (∑ a ∈ D, ∑ b ∈ D, g a b) = (mass s z)⁻¹ := lcm_main s z hz
  calc
    (B.card : ℝ) = ∑ t ∈ B, (∑ d ∈ D, if d ∣ F t then w d else 0)^2 := by
      rw [sum_congr rfl (fun t ht => congrArg (·^2) (one t ht))]
      simp
    _ ≤ ∑ t ∈ T, (∑ d ∈ D, if d ∣ F t then w d else 0)^2 :=
      sum_le_sum_of_subset_of_nonneg hBT (fun t _ _ => sq_nonneg _)
    _ = _ := quadratic_expand D T F w
    _ ≤ ∑ a ∈ D, ∑ b ∈ D, (X*g a b+E) :=
      sum_le_sum (fun a ha => sum_le_sum (point a ha))
    _ = X/mass s z + (D.card : ℝ)^2*E := by
      simp_rw [sum_add_distrib, ← mul_sum]
      simp [gsum,div_eq_mul_inv,sq,mul_assoc]
    _ ≤ _ := by
      have h : (D.card : ℝ) ≤ z := by exact_mod_cast size
      gcongr

end
end Erdos287SelbergWeights
end

section
/- Complete blocks, incomplete blocks, and Chinese remaindering for two affine forms. -/

open Finset
open scoped Classical

namespace Erdos287SelbergResidues
noncomputable section

def countPrefix (a : Finset ℕ) (m n : ℕ) : ℝ :=
  ∑ t ∈ range n, if t%m ∈ a then 1 else 0

private theorem period (a : Finset ℕ) (m k n : ℕ) :
    countPrefix a m (k*m+n) = countPrefix a m (k*m) + countPrefix a m n := by
  simp only [countPrefix,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,Nat.mod_mod]

private theorem block (a : Finset ℕ) (m : ℕ) (ha : a ⊆ range m) :
    countPrefix a m m = a.card := by
  unfold countPrefix
  rw [sum_boole]
  have e : (range m).filter (fun t => t%m ∈ a) = a := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,h⟩ := mem_filter.mp h
      simpa only [Nat.mod_eq_of_lt (mem_range.mp ht)] using h
    · intro h
      have ht := ha h
      exact mem_filter.mpr ⟨ht,by simpa only [Nat.mod_eq_of_lt (mem_range.mp ht)] using h⟩
  rw [e]

private theorem blocks (a : Finset ℕ) (m k : ℕ) (ha : a ⊆ range m) :
    countPrefix a m (k*m) = (k:ℝ)*a.card := by
  induction k with
  | zero => simp [countPrefix]
  | succ k ih => rw [Nat.succ_mul,period,ih,block a m ha]; push_cast; ring

theorem prefix_error {a : Finset ℕ} {m : ℕ} (hm : 0 < m) (ha : a ⊆ range m) (n : ℕ) :
    |countPrefix a m n - (n:ℝ)/m*a.card| ≤ a.card := by
  let k := n/m
  let r := n%m
  have he : k*m+r=n := by simpa [k,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n m
  have hr : r < m := Nat.mod_lt _ hm
  have hcount : countPrefix a m n = (k:ℝ)*a.card+countPrefix a m r := by
    conv_lhs => rw [← he,period,blocks a m k ha]
  have hrem : countPrefix a m r ≤ a.card := calc
    _ ≤ countPrefix a m m := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hr.le)
      intro t _ _
      split <;> norm_num
    _ = _ := block a m ha
  have h0 : 0 ≤ countPrefix a m r := by
    apply sum_nonneg
    intro t _
    split <;> norm_num
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have hratio : (r:ℝ) / m ≤ 1 := (div_le_one mpos).mpr (by exact_mod_cast hr.le)
  have hsub : (r:ℝ)/m*a.card ≤ a.card := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg a.card : (0:ℝ)≤a.card)
  have nh : (k:ℝ)*m+r=n := by exact_mod_cast he
  have eq : (n:ℝ)/m*a.card = (k:ℝ)*a.card+(r:ℝ)/m*a.card := by
    rw [← nh,add_div,mul_div_cancel_right₀ _ mpos.ne']; ring
  rw [hcount,eq]
  apply abs_le.mpr
  have hpos : (0:ℝ) ≤ (r:ℝ)/m*a.card := by positivity
  constructor <;> linarith

theorem interval_error {a : Finset ℕ} {m : ℕ} (hm : 0 < m) (ha : a ⊆ range m)
    {L U : ℕ} (hLU : L ≤ U) :
    |(((Ico L U).filter (fun t => t%m ∈ a)).card : ℝ) -
      ((U:ℝ)-L)/m*a.card| ≤ 2*a.card := by
  have sumId : (((Ico L U).filter (fun t => t%m ∈ a)).card : ℝ) =
      countPrefix a m U - countPrefix a m L := by
    rw [natCast_card_filter,Finset.sum_Ico_eq_sub _ hLU]; rfl
  rw [sumId]
  have e := abs_sub (countPrefix a m U - (U:ℝ)/m*a.card)
    (countPrefix a m L - (L:ℝ)/m*a.card)
  calc
    _ = |(countPrefix a m U - (U:ℝ)/m*a.card) - (countPrefix a m L - (L:ℝ)/m*a.card)| := by
      congr 1; ring
    _ ≤ _ := e
    _ ≤ _ := by linarith [prefix_error hm ha U,prefix_error hm ha L]

def forms {R : Type*} [CommRing R] (r c : ℕ) (x : R) := (2*x+1)*((r:R)*x+c)

def roots (r c m : ℕ) := {x : ZMod m // forms r c x = 0}

def rootCount (r c m : ℕ) := Nat.card (roots r c m)

theorem rootCount_mul (r c : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    rootCount r c (m*n) = rootCount r c m * rootCount r c n := by
  let e := ZMod.chineseRemainder hmn
  have eq (x : ZMod (m*n)) : e (forms r c x) =
      (forms r c (e x).1, forms r c (e x).2) := by
    have two : e 2 = 2 := by simpa only [map_ofNat]
    simp [forms,map_mul,map_add,two,Prod.ext_iff]
  let iso : roots r c (m*n) ≃ roots r c m × roots r c n := {
    toFun := fun x =>
      (⟨(e x.1).1, by have h := congrArg Prod.fst (eq x.1).symm; simpa [x.2] using h⟩,
       ⟨(e x.1).2, by have h := congrArg Prod.snd (eq x.1).symm; simpa [x.2] using h⟩)
    invFun := fun y => ⟨e.symm (y.1.1,y.2.1), by
      apply e.injective
      rw [eq,e.apply_symm_apply,map_zero]
      exact Prod.ext y.1.2 y.2.2⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y => Prod.ext
      (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (y.1.1,y.2.1))))
      (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (y.1.1,y.2.1)))) }
  exact (Nat.card_congr iso).trans (Nat.card_prod _ _)

def integerForms (r c t : ℕ) := (2*t+1)*(r*t+c)

def residueSet (r c m : ℕ) := (range m).filter (fun t => m ∣ integerForms r c t)

private theorem cast_forms (r c m t : ℕ) :
    ((integerForms r c t : ℕ) : ZMod m) = forms r c (t : ZMod m) := by
  simp [integerForms,forms]

theorem residue_card (r c : ℕ) {m : ℕ} (hm : 0 < m) :
    (residueSet r c m).card = rootCount r c m := by
  letI : NeZero m := ⟨hm.ne'⟩
  let e : (residueSet r c m) ≃ roots r c m := {
    toFun := fun x => ⟨(x.1 : ZMod m), by
      rw [← cast_forms,ZMod.natCast_eq_zero_iff]
      exact (mem_filter.mp x.2).2⟩
    invFun := fun x => ⟨x.1.val, mem_filter.mpr ⟨mem_range.mpr x.1.val_lt, by
      rw [← ZMod.natCast_eq_zero_iff,cast_forms,ZMod.natCast_zmod_val]; exact x.2⟩⟩
    left_inv := fun x => Subtype.ext (ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp x.2).1))
    right_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1) }
  rw [← Fintype.card_coe (residueSet r c m),← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

theorem integer_interval (r c : ℕ) {m L U : ℕ} (hm : 0 < m) (hLU : L ≤ U) :
    |(((Ico L U).filter (fun t => m ∣ integerForms r c t)).card : ℝ) -
      ((U:ℝ)-L)/m*(rootCount r c m)| ≤ 2*rootCount r c m := by
  have one (t : ℕ) : t%m ∈ residueSet r c m ↔ m ∣ integerForms r c t := by
    have ee : ((t%m : ℕ) : ZMod m) = t := (ZMod.natCast_eq_natCast_iff ..).mpr (by
      unfold Nat.ModEq; rw [Nat.mod_mod])
    simp only [residueSet,mem_filter,mem_range,Nat.mod_lt _ hm,true_and]
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,cast_forms,cast_forms,ee]
  have h := interval_error (a := residueSet r c m) hm (Finset.filter_subset _ (range m) : residueSet r c m ⊆ range m) hLU
  simpa only [one,residue_card r c hm] using h

end
end Erdos287SelbergResidues
end

section
/- The local densities and a uniform residue estimate for the semiprime band. -/

open Finset ArithmeticFunction Erdos287SelbergResidues Erdos287SelbergWeights
open scoped Classical

namespace Erdos287SelbergLocal
noncomputable section

def multiplicity (p : ℕ) := if p=2 then 1 else 2

def nu : ArithmeticFunction ℝ := prodPrimeFactors (fun p => (multiplicity p : ℝ)/p)

theorem nu_prime {p : ℕ} (hp : p.Prime) : nu p = (multiplicity p : ℝ)/p := by
  simp [nu,prodPrimeFactors_apply hp.ne_zero,hp.primeFactors]

def sieve (z : ℕ) : BoundingSieve where
  support := ∅
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := nu
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ => by
    rw [nu_prime hp]
    have h : 0 < multiplicity p := by simp [multiplicity]; split <;> decide
    exact div_pos (by exact_mod_cast h) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [nu_prime hp,div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (show multiplicity p < p by
      unfold multiplicity
      split_ifs with he
      · omega
      · have := hp.two_le; omega)

private theorem card_roots (r c : ℕ) (p : ℕ) [NeZero p] :
    rootCount r c p =
      (univ.filter (fun x : ZMod p => forms r c x = 0)).card := by
  change Nat.card {x : ZMod p // forms r c x = 0} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem roots_prime {r c p : ℕ} (hr : r.Prime) (hp : p.Prime) (hpr : p < r)
    (hc : 2*c=r+1) : rootCount r c p = multiplicity p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hrd : ¬p ∣ r := by
    intro hd
    exact hpr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)
  have hru : (r : ZMod p) ≠ 0 := fun e => hrd ((ZMod.natCast_eq_zero_iff ..).mp e)
  rw [card_roots]
  by_cases e : p=2
  · subst p
    have h2 : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
    have e : univ.filter (fun x : ZMod 2 => forms r c x=0) =
        {-(c : ZMod 2)/(r : ZMod 2)} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton,forms,h2,zero_mul,zero_add,one_mul]
      rw [eq_div_iff hru]
      constructor <;> intro h <;> linear_combination h
    rw [e,card_singleton]; rfl
  · have h2 : (2 : ZMod p) ≠ 0 := by
      exact fun he => e ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp he))
    have hcz : (2 : ZMod p)*(c:ZMod p) = (r:ZMod p)+1 := by simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod p)) hc
    have hh := Erdos287Selberg.two_roots (r : ZMod p) (c : ZMod p) h2 hru (by linear_combination hcz)
    simpa only [forms,mul_eq_zero,multiplicity,if_neg e] using hh

theorem roots_one (r c : ℕ) : rootCount r c 1 = 1 := by
  rw [card_roots]
  rw [filter_eq_self.mpr (fun x _ => Subsingleton.elim _ _),card_univ,ZMod.card]

private theorem roots_prod (r c : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    rootCount r c (∏ p ∈ P, p) = ∏ p ∈ P, rootCount r c p := by
  induction P using Finset.induction_on with
  | empty => simp [roots_one]
  | insert p P hpn ih =>
    have hh := hp p (mem_insert_self ..)
    have hP : ∀ a ∈ P, a.Prime := fun a ha => hp a (mem_insert_of_mem ha)
    have hc : p.Coprime (∏ a ∈ P, a) := by
      apply Nat.Coprime.prod_right
      intro a ha
      exact (Nat.coprime_primes hh (hP a ha)).mpr (fun e => hpn (e ▸ ha))
    rw [prod_insert hpn,prod_insert hpn,rootCount_mul r c hc,ih hP]

theorem count_density {r c z d : ℕ} (hr : r.Prime) (h : z < r)
    (hc : 2*c=r+1) (hd : d ∣ primorial z) :
    (rootCount r c d : ℝ) / d = nu d := by
  have sf := (squarefree_primorial z).squarefree_of_dvd hd
  have id := Nat.prod_primeFactors_of_squarefree sf
  have prod := roots_prod r c d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [id] at prod
  rw [prod,nu,prodPrimeFactors_apply sf.ne_zero,Nat.cast_prod,Finset.prod_div_distrib]
  congr 1
  · exact prod_congr rfl (fun p hp => by
      have pri := Nat.prime_of_mem_primeFactors hp
      have ple := pri.dvd_primorial_iff.mp ((Nat.dvd_of_mem_primeFactors hp).trans hd)
      rw [roots_prime hr pri (ple.trans_lt h) hc])
  · simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) id.symm

def divisorConstant (k : ℕ) := (2^k)^(2^k+1)

theorem root_power_bound {r c z d : ℕ} (hr : r.Prime) (h : z < r)
    (hc : 2*c=r+1) (hd : d ∣ primorial z) (k : ℕ) :
    (rootCount r c d)^k ≤ divisorConstant k * d := by
  let M := 2^k
  let P := d.primeFactors
  have sf := (squarefree_primorial z).squarefree_of_dvd hd
  have pid : (∏ p ∈ P, p) = d := Nat.prod_primeFactors_of_squarefree sf
  have e := roots_prod r c P (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [pid] at e
  have term (p : ℕ) (hp : p ∈ P) : (rootCount r c p)^k ≤ (if p ≤ M then M else 1)*p := by
    have pri := Nat.prime_of_mem_primeFactors hp
    have ple := pri.dvd_primorial_iff.mp ((Nat.dvd_of_mem_primeFactors hp).trans hd)
    rw [roots_prime hr pri (ple.trans_lt h) hc]
    have m : (multiplicity p)^k ≤ M := by
      apply Nat.pow_le_pow_left
      unfold multiplicity
      split <;> decide
    split_ifs with hh
    · exact m.trans (by simpa only [mul_one] using Nat.mul_le_mul_left M (show 1 ≤ p from pri.pos))
    · simpa only [one_mul] using m.trans (le_of_not_ge hh)
  have cardBound : (P.filter (· ≤ M)).card ≤ M+1 := by
    have ss : P.filter (· ≤ M) ⊆ range (M+1) := fun p hp =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    simpa using card_le_card ss
  rw [e,← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ P, ((if p ≤ M then M else 1)*p) := Finset.prod_le_prod' term
    _ = M^(P.filter (· ≤ M)).card * d := by
      rw [prod_mul_distrib,pid,← prod_filter,Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by dsimp [M]; positivity) cardBound)

def good (r c z L U : ℕ) := (Ico L U).filter (fun t =>
  (2*t+1).Prime ∧ (r*t+c).Prime ∧ z < 2*t+1 ∧ z < r*t+c)

theorem fixed_prime_sieve {r c z L U : ℕ} (hr : r.Prime) (h : z < r)
    (hc : 2*c=r+1) (hz : 1 ≤ z) (hLU : L ≤ U) :
    ((good r c z L U).card : ℝ) ≤ ((U:ℝ)-L)/mass (sieve z) z +
      (z:ℝ)^2 * (2*((divisorConstant 1000:ℝ)*(z:ℝ)^2)^(1/1000:ℝ)) := by
  let S := sieve z
  let E : ℝ := 2*((divisorConstant 1000:ℝ)*(z:ℝ)^2)^(1/1000:ℝ)
  have znon : 0 ≤ ((divisorConstant 1000 : ℕ):ℝ)*(z:ℝ)^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have pos : 0 ≤ E := mul_nonneg (by norm_num) (Real.rpow_nonneg znon _)
  apply interval_upper S z hz (Ico L U) (good r c z L U) (integerForms r c)
    ((U:ℝ)-L) E pos (filter_subset _ _)
  · intro t ht d hd hdf
    have gd := (mem_filter.mp ht).2
    have dp := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    by_contra ne
    let p := d.minFac
    have pp : p.Prime := Nat.minFac_prime ne
    have pd : p ∣ d := Nat.minFac_dvd _
    have pz := pp.dvd_primorial_iff.mp (pd.trans dp)
    have hdiv := pp.dvd_mul.mp (pd.trans hdf)
    rcases hdiv with one | two
    · have e := (Nat.prime_dvd_prime_iff_eq pp gd.1).mp one
      omega
    · have e := (Nat.prime_dvd_prime_iff_eq pp gd.2.1).mp two
      omega
  · intro a ha b hb
    let l := a.lcm b
    have lp : l ∣ primorial z := Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp ha).1) (Nat.dvd_of_mem_divisors (mem_filter.mp hb).1)
    have lpos := Nat.pos_of_dvd_of_pos lp (primorial_pos z)
    have lsize : l ≤ z^2 := calc
      l ≤ a*b := Nat.lcm_le_mul (Nat.pos_of_mem_divisors (mem_filter.mp ha).1) (Nat.pos_of_mem_divisors (mem_filter.mp hb).1)
      _ ≤ z*z := Nat.mul_le_mul (mem_filter.mp ha).2 (mem_filter.mp hb).2
      _ = _ := (sq _).symm
    have hbnd := (root_power_bound hr h hc lp 1000).trans (Nat.mul_le_mul_left _ lsize)
    have ht : (rootCount r c l : ℝ)^1000 ≤ (divisorConstant 1000 : ℝ)*(z:ℝ)^2 := by exact_mod_cast hbnd
    have rt := Real.rpow_le_rpow (by positivity) ht (show (0:ℝ)≤1/1000 by norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)] at rt
    norm_num only [Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (1000:ℝ) ≠ 0),Real.rpow_one] at rt
    have rect := integer_interval r c lpos hLU
    have eq := count_density hr h hc lp
    change |(((Ico L U).filter (fun t => l ∣ integerForms r c t)).card : ℝ) -
      ((U:ℝ)-L)*nu l| ≤ E
    rw [← eq]
    calc
      _ = |(((Ico L U).filter (fun t => l ∣ integerForms r c t)).card : ℝ) -
          ((U:ℝ)-L)/l*rootCount r c l| := by congr 1; ring
      _ ≤ 2*rootCount r c l := rect
      _ ≤ E := mul_le_mul_of_nonneg_left rt (by norm_num)

end
end Erdos287SelbergLocal
end

section
/- An elementary upper bound for the sum of prime reciprocals in a power band.
The proof uses the von Mangoldt divisor identity and Chebyshev's upper estimate. -/

open Finset ArithmeticFunction
open scoped Classical

namespace Erdos287PrimeBand
noncomputable section

def weighted (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, vonMangoldt d/(d:ℝ)

private theorem multiples (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Icc 1 n).filter (fun a => d ∣ a)).card = n/d := by
  have ss : (Icc 1 n).filter (fun a => d ∣ a) =
      (Icc 1 (n/d)).image (fun j => j*d) := by
    ext a
    constructor
    · intro ha
      obtain ⟨hab,hda⟩ := mem_filter.mp ha
      obtain ⟨ha,han⟩ := mem_Icc.mp hab
      have e := Nat.div_mul_cancel hda
      have hpos : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha hda) hd
      exact mem_image.mpr ⟨a/d,mem_Icc.mpr ⟨hpos,Nat.div_le_div_right han⟩,e⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hle⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hd,(Nat.le_div_iff_mul_le hd).mp hle⟩,
        dvd_mul_left ..⟩
  rw [ss,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  simp

private theorem factorial_sum (n : ℕ) :
    (∑ a ∈ Icc 1 n, Real.log (a:ℝ)) = Real.log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_comm]

theorem floor_identity (n : ℕ) :
    (∑ d ∈ Icc 1 n, ((n/d:ℕ):ℝ)*vonMangoldt d) = Real.log (n.factorial:ℝ) := by
  have row (d : ℕ) (hd : d ∈ Icc 1 n) :
      ((n/d:ℕ):ℝ)*vonMangoldt d =
        ∑ a ∈ Icc 1 n, if d ∣ a then vonMangoldt d else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,multiples n (mem_Icc.mp hd).1]
  rw [sum_congr rfl row,sum_comm,← factorial_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hp,hle⟩ := mem_Icc.mp ha
  have ss : (Icc 1 n).filter (fun d => d ∣ a) = a.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun x => ⟨x.2,by omega⟩,fun x =>
      ⟨⟨Nat.pos_of_dvd_of_pos x.1 hp,(Nat.le_of_dvd hp x.1).trans hle⟩,x.1⟩⟩
  rw [← sum_filter,ss,vonMangoldt_sum]

private theorem factorial_lower (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*Real.log n - n ≤ Real.log (n.factorial:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have q := Real.log_le_sub_one_of_pos (x := (n+1)/n) (by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at q
    have h := mul_le_mul_of_nonneg_right q hp.le
    simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h
    rw [Nat.factorial_succ,Nat.cast_mul, Real.log_mul (by positivity) (by positivity),Nat.cast_succ]
    linarith

theorem weighted_bounds {n : ℕ} (hn : 0 < n) :
    Real.log n-1 ≤ weighted n ∧ weighted n ≤ Real.log n+(Real.log 4+4) := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have floorBounds (d : ℕ) (hd : d ∈ Icc 1 n) :
      ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
    have dp := (mem_Icc.mp hd).1
    have pos : (0:ℝ) < d := by exact_mod_cast dp
    refine ⟨(le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d), (div_le_iff₀ pos).mpr ?_⟩
    exact_mod_cast (show n ≤ (n/d+1)*d by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ n dp).le)
  have low : Real.log (n.factorial:ℝ) ≤ (n:ℝ)*weighted n := by
    rw [← floor_identity,weighted,mul_sum]
    apply sum_le_sum
    intro d hd
    convert mul_le_mul_of_nonneg_right (floorBounds d hd).1 (vonMangoldt_nonneg (n := d)) using 1 <;> ring
  have high : (n:ℝ)*weighted n ≤ Real.log (n.factorial:ℝ) + Chebyshev.psi n := by
    rw [← floor_identity,Chebyshev.psi,Nat.floor_natCast,show Ioc 0 n = Icc 1 n by ext i; simp only [mem_Ioc,mem_Icc]; omega,weighted,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    convert mul_le_mul_of_nonneg_right (floorBounds d hd).2 (vonMangoldt_nonneg (n := d)) using 1 <;> ring
  have up : Real.log (n.factorial:ℝ) ≤ n*Real.log n := by
    rw [← factorial_sum]
    apply le_trans (sum_le_sum (g := fun _ => Real.log (n:ℝ)) (fun i hi =>
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hi).1) (by exact_mod_cast (mem_Icc.mp hi).2)))
    simp
  have ψ := Chebyshev.psi_le_const_mul_self npos.le
  constructor
  · apply (mul_le_mul_iff_right₀ npos).mp
    linarith [factorial_lower n hn]
  · apply (mul_le_mul_iff_right₀ npos).mp
    linarith

/-- The first Mertens estimate on the difference of two power endpoints is enough
    for the narrow prime band. Each prime in the band contributes at least L/p. -/
theorem reciprocal_difference {A B : ℕ} (hA : 0 < A) (hAB : A ≤ B) (P : Finset ℕ)
    (hP : P ⊆ Ioc A B) (hprime : ∀ p ∈ P, p.Prime)
    {L : ℝ} (hlog : ∀ p ∈ P, L ≤ Real.log p) :
    L*(∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log B-Real.log A+(Real.log 4+5) := by
  have separate : Icc 1 A ∪ Ioc A B = Icc 1 B := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 A) (Ioc A B) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (mem_Ioc.mp hi').1.not_ge (mem_Icc.mp hi).2
  have sub : (∑ p ∈ Ioc A B, vonMangoldt p/(p:ℝ)) = weighted B-weighted A := by
    unfold weighted
    rw [← separate,sum_union dis,add_sub_cancel_left]
  have low := (weighted_bounds hA).1
  have high := (weighted_bounds (hA.trans_le hAB)).2
  calc
    _ ≤ ∑ p ∈ P, vonMangoldt p/(p:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [vonMangoldt_apply_prime (hprime p hp),mul_one_div]
      exact div_le_div_of_nonneg_right (hlog p hp) (Nat.cast_nonneg _)
    _ ≤ ∑ p ∈ Ioc A B, vonMangoldt p/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ _ := by rw [sub]; linarith

end
end Erdos287PrimeBand
end

section
/- A sharp elementary lower bound for the harmonic sum under a hyperbola. -/

open Finset
open scoped Classical

namespace Erdos287HarmonicTriangle
noncomputable section

def triangle (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n/a), 1 / ((a:ℝ)*b)

private theorem layer {a n : ℕ} (ha : 0 < a) (han : a ≤ n) :
    (Real.log n-Real.log a)/a ≤ ∑ b ∈ Icc 1 (n/a), 1/((a:ℝ)*b) := by
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have np : (0:ℝ) < n := by exact_mod_cast ha.trans_le han
  have quot : (n:ℝ)/a ≤ ((n/a+1 : ℕ):ℝ) := by
    apply (div_le_iff₀ ap).mpr
    exact_mod_cast (show n ≤ (n/a+1)*a by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ n ha).le)
  have l := (Real.log_le_log (div_pos np ap) quot).trans (log_add_one_le_harmonic (n/a))
  rw [Real.log_div np.ne' ap.ne'] at l
  calc
    _ ≤ (harmonic (n/a) : ℝ)/a := div_le_div_of_nonneg_right l ap.le
    _ = _ := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,sum_div]
      apply sum_congr rfl
      intro b _
      ring

private theorem step {n a : ℕ} (ha : 0 < a) (han : a+1 ≤ n) :
    ((Real.log n-Real.log a)^2 - (Real.log n-Real.log (a+1))^2)/2 ≤
      (Real.log n-Real.log a)/a := by
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have plus : (0:ℝ)<(a:ℝ)+1 := by positivity
  have inc : Real.log a ≤ Real.log ((a:ℝ)+1) := Real.log_le_log ap (by linarith)
  have high : Real.log ((a:ℝ)+1) ≤ Real.log n := Real.log_le_log plus (by exact_mod_cast han)
  have h := Real.log_le_sub_one_of_pos (x:=((a:ℝ)+1)/a) (by positivity)
  rw [Real.log_div plus.ne' ap.ne'] at h
  have v : Real.log ((a:ℝ)+1)-Real.log a ≤ 1/(a:ℝ) := by
    convert h using 1
    field_simp
    ring
  have t := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (inc.trans high))
  rw [mul_one_div] at t
  nlinarith [sq_nonneg (Real.log ((a:ℝ)+1)-Real.log a)]

theorem triangle_lower {n : ℕ} (hn : 0 < n) : (Real.log n)^2/2 ≤ triangle n := by
  have tel (b : ℕ) (hb : 1 ≤ b) (hb' : b ≤ n) :
      ((Real.log n)^2-(Real.log n-Real.log b)^2)/2 ≤
      ∑ a ∈ Ico 1 b, (Real.log n - Real.log a)/a := by
    induction b,hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have ih' := ih (by omega)
      have h := step hb hb'
      rw [sum_Ico_succ_top hb]
      push_cast
      linarith
  have hh := tel n hn le_rfl
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  calc
    _ ≤ ∑ a ∈ Ico 1 n, (Real.log n-Real.log a)/a := hh
    _ ≤ ∑ a ∈ Icc 1 n, (Real.log n-Real.log a)/a := by
      apply sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      intro a ha _
      have a0 : (0:ℝ)<a := by exact_mod_cast (mem_Icc.mp ha).1
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log a0 (by exact_mod_cast (mem_Icc.mp ha).2))) a0.le
    _ ≤ _ := sum_le_sum (fun a ha => layer (mem_Icc.mp ha).1 (mem_Icc.mp ha).2)

def reduced (W n : ℕ) := (Icc 1 n).filter (W.Coprime ·)

def reducedHarmonic (W n : ℕ) : ℝ := ∑ a ∈ reduced W n, 1/(a:ℝ)

def reducedTriangle (W n : ℕ) : ℝ :=
  ∑ a ∈ reduced W n, (1/(a:ℝ))*reducedHarmonic W (n/a)

private def wheel (W : ℕ) := (range W).filter (W.Coprime ·)
private def place (W i u : ℕ) := (i-1)*W+u

private theorem place_bounds {W i u : ℕ} (hW : 1 < W) (hi : 0 < i) (hu : u ∈ wheel W) :
    0 < place W i u ∧ place W i u ≤ i*W ∧ W.Coprime (place W i u) := by
  have lt := mem_range.mp (mem_filter.mp hu).1
  have cop := (mem_filter.mp hu).2
  have up : 0 < u := by
    by_contra! he
    have e : u=0 := by omega
    rw [e,Nat.coprime_zero_right] at cop
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simpa only [place,Nat.succ_sub_one,Nat.succ_mul,Nat.coprime_mul_right_add_right] using
    And.intro (show 0 < j*W+u by omega) (And.intro (Nat.add_le_add_left lt.le (j*W)) cop)

private theorem wheel_sum {W n T : ℕ} (hW : 1 < W) (hn : n*W ≤ T) (v g : ℕ → ℝ)
    (hpos : ∀ a ∈ reduced W T, 0 ≤ g a)
    (hcost : ∀ i ∈ Icc 1 n, ∀ u ∈ wheel W, v i ≤ g (place W i u)) :
    (W.totient:ℝ)*(∑ i ∈ Icc 1 n, v i) ≤ ∑ a ∈ reduced W T, g a := by
  let B := (Icc 1 n) ×ˢ wheel W
  let f (x : ℕ × ℕ) := place W x.1 x.2
  have wpos := Nat.zero_lt_of_lt hW
  have decode {x : ℕ × ℕ} (hx : x ∈ B) : f x/W+1=x.1 ∧ f x%W=x.2 := by
    have hp := (mem_Icc.mp (mem_product.mp hx).1).1
    have hu := mem_range.mp (mem_filter.mp (mem_product.mp hx).2).1
    dsimp [f,place]
    rw [Nat.mul_comm (x.1-1) W,Nat.mul_add_div wpos,Nat.div_eq_of_lt hu,Nat.add_zero,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hu]
    omega
  have hinj : Set.InjOn f (B : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    have l := decode hx
    rw [eq] at l
    exact Prod.ext (l.1.symm.trans (decode hy).1) (l.2.symm.trans (decode hy).2)
  have sub : B.image f ⊆ reduced W T := by
    intro a ha
    obtain ⟨⟨i,u⟩,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,hu⟩ := mem_product.mp hx
    have p := place_bounds hW (mem_Icc.mp hi).1 hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.1,p.2.1.trans ((Nat.mul_le_mul_right W (mem_Icc.mp hi).2).trans hn)⟩,p.2.2⟩
  calc
    _ = ∑ x ∈ B, v x.1 := by
      rw [sum_product,Nat.totient_eq_card_coprime]
      simp [wheel,mul_sum]
    _ ≤ ∑ x ∈ B, g (f x) :=
      sum_le_sum (fun x hx => hcost x.1 (mem_product.mp hx).1 x.2 (mem_product.mp hx).2)
    _ = ∑ a ∈ B.image f, g a := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => hpos a ha)

theorem reduced_harmonic_lower {W n T : ℕ} (hW : 1 < W) (hn : n*W ≤ T) :
    (W.totient:ℝ)/W*(∑ i ∈ Icc 1 n, 1/(i:ℝ)) ≤ reducedHarmonic W T := by
  have h := wheel_sum hW hn (fun i => 1/((i:ℝ)*W)) (fun a => 1/(a:ℝ))
    (fun a _ => by positivity) (fun i hi u hu => by
      have p := place_bounds hW (mem_Icc.mp hi).1 hu
      exact one_div_le_one_div_of_le (by exact_mod_cast p.1) (by exact_mod_cast p.2.1))
  calc
    _ = (W.totient:ℝ)*(∑ i ∈ Icc 1 n, 1/((i:ℝ)*W)) := by
      simp_rw [one_div,mul_inv_rev,← mul_sum]
      ring
    _ ≤ _ := h

theorem reduced_triangle_lower {W n T : ℕ} (hW : 1 < W) (hT : n*W^2 ≤ T) :
    ((W.totient:ℝ)/W)^2*triangle n ≤ reducedTriangle W T := by
  let δ := (W.totient:ℝ)/W
  let row (i : ℕ) := ∑ b ∈ Icc 1 (n/i), 1/((i:ℝ)*b)
  have hn : n*W ≤ T := (Nat.mul_le_mul_left n (show W ≤ W^2 by nlinarith)).trans hT
  have hh := wheel_sum hW hn (fun i => δ/W*row i)
    (fun a => (1/(a:ℝ))*reducedHarmonic W (T/a))
    (fun a _ => mul_nonneg (by positivity) (sum_nonneg (fun b _ => by positivity))) (by
      intro i hi u hu
      have ip := (mem_Icc.mp hi).1
      have wp := place_bounds hW ip hu
      have den : (n/i)*W ≤ T/(place W i u) := by
        apply (Nat.le_div_iff_mul_le wp.1).mpr
        calc
          _ ≤ ((n/i)*W)*(i*W) := Nat.mul_le_mul_left _ wp.2.1
          _ = ((n/i)*i)*W^2 := by ring
          _ ≤ T := (Nat.mul_le_mul_right _ (Nat.div_mul_le_self n i)).trans hT
      have inner := reduced_harmonic_lower hW den
      have outer := one_div_le_one_div_of_le (by exact_mod_cast wp.1 : (0:ℝ)<place W i u)
        (by exact_mod_cast wp.2.1 : (place W i u:ℝ) ≤ (i:ℝ)*W)
      calc
        _ = (1/((i:ℝ)*W))*((W.totient:ℝ)/W * ∑ b ∈ Icc 1 (n/i), 1/(b:ℝ)) := by
          dsimp [row,δ]
          simp_rw [one_div,mul_inv_rev]
          rw [← Finset.sum_mul]
          ring
        _ ≤ _ := mul_le_mul outer inner (mul_nonneg (by positivity) (sum_nonneg (fun b _ => by positivity))) (by positivity))
  calc
    _ = (W.totient:ℝ)*(∑ i ∈ Icc 1 n, δ/W*row i) := by
      rw [← mul_sum]
      change ((W.totient:ℝ)/W)^2*(∑ i ∈ Icc 1 n,row i) = _
      dsimp [δ]
      ring
    _ ≤ _ := hh

def divisorWeight (n : ℕ) : ℝ := (n.divisors.card : ℝ)/n

theorem triangle_to_divisors (W n : ℕ) :
    reducedTriangle W n ≤ ∑ k ∈ reduced W n, divisorWeight k := by
  classical
  let B := (reduced W n).sigma (fun a => reduced W (n/a))
  let D := (reduced W n).sigma (fun k => k.divisors)
  let f (x : (a : ℕ) × ℕ) : (k : ℕ) × ℕ := ⟨x.1*x.2,x.1⟩
  have prop {x : (a : ℕ) × ℕ} (hx : x ∈ B) :
      0 < x.1 ∧ 0 < x.2 ∧ x.1*x.2 ≤ n ∧ W.Coprime (x.1*x.2) := by
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    have a := mem_Icc.mp (mem_filter.mp ha).1
    have b := mem_Icc.mp (mem_filter.mp hb).1
    exact ⟨a.1,b.1,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le a.1).mp b.2,
      (mem_filter.mp ha).2.mul_right (mem_filter.mp hb).2⟩
  have sub : B.image f ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h := prop hx
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h.1 h.2.1,h.2.2.1⟩,h.2.2.2⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos h.1 h.2.1).ne'⟩⟩
  have inj : Set.InjOn f (B : Set ((a : ℕ) × ℕ)) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy eq
    have ac : a=c := congrArg Sigma.snd eq
    subst c
    have bd := Nat.eq_of_mul_eq_mul_left (prop hx).1 (congrArg Sigma.fst eq)
    cases bd
    rfl
  calc
    reducedTriangle W n = ∑ x ∈ B, 1/(((f x).1:ℕ):ℝ) := by
      dsimp only [B]
      rw [Finset.sum_sigma]
      unfold reducedTriangle reducedHarmonic
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      dsimp [f]
      push_cast
      ring
    _ = ∑ y ∈ B.image f, 1/(y.1:ℝ) := (sum_image (f := fun y : (k : ℕ) × ℕ => 1/(y.1:ℝ)) inj).symm
    _ ≤ ∑ y ∈ D, 1/(y.1:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = _ := by
      dsimp only [D]
      rw [Finset.sum_sigma]
      apply sum_congr rfl
      intro k _
      simp [divisorWeight,div_eq_mul_inv]

end
end Erdos287HarmonicTriangle
end

section
/- Lower bounds for the two-dimensional Selberg denominator. -/

open Finset ArithmeticFunction Erdos287SelbergLocal Erdos287SelbergWeights Erdos287HarmonicTriangle
open scoped Classical

namespace Erdos287SelbergDenominator
noncomputable section

def H (d : ℕ) := (sieve 1).selbergTerms d

theorem term_pos {d : ℕ} (sf : Squarefree d) : 0 < H d :=
  (sieve d).selbergTerms_pos sf.dvd_primorial

theorem term_mul {a b : ℕ} (h : a.Coprime b) : H (a*b) = H a*H b :=
  (sieve 1).selbergTerms_isMultiplicative.map_mul_of_coprime h

theorem term_prod {d : ℕ} (h : d ≠ 0) :
    H d = ∏ p ∈ d.primeFactors, (nu p)*(1-nu p)⁻¹ := by
  rw [H,BoundingSieve.selbergTerms_apply]
  change nu d * (∏ p ∈ d.primeFactors, (1-nu p)⁻¹) = _
  have he : nu d = ∏ p ∈ d.primeFactors, nu p := by
    rw [nu,prodPrimeFactors_apply h]
    apply prod_congr rfl
    intro p hp
    exact (nu_prime (Nat.prime_of_mem_primeFactors hp)).symm
  rw [he,Finset.prod_mul_distrib]

theorem term_lower {d : ℕ} (sf : Squarefree d) : divisorWeight d ≤ H d := by
  have val := Nat.prod_primeFactors_of_squarefree sf
  have den : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) val.symm
  have card : (d.divisors.card:ℝ) = ∏ p ∈ d.primeFactors, (2:ℝ) := by
    rw [Nat.card_divisors sf.ne_zero,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    norm_num
  rw [divisorWeight,card,den,← Finset.prod_div_distrib,term_prod sf.ne_zero]
  apply prod_le_prod (fun p _ => by positivity)
  intro p hp
  have pri := Nat.prime_of_mem_primeFactors hp
  rw [nu_prime pri]
  by_cases e : p=2
  · subst p; norm_num [Erdos287SelbergLocal.multiplicity]
  · have pp : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := pri.two_le; omega)
    simp only [Erdos287SelbergLocal.multiplicity,if_neg e,Nat.cast_ofNat]
    have hpos : 0 < 1-(2:ℝ)/p := sub_pos.mpr ((div_lt_one (by positivity)).mpr pp)
    have hbound : (1:ℝ) ≤ (1-2/(p:ℝ))⁻¹ := (one_le_inv₀ hpos).mpr (sub_le_self _ (by positivity))
    simpa using mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (2:ℝ)/p)

theorem divisor_submul {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (m*k).divisors.card ≤ m.divisors.card*k.divisors.card := by
  let S := m.divisors ×ˢ k.divisors
  let f (x : ℕ × ℕ) := x.1*x.2
  have h : (m*k).divisors ⊆ S.image f := by
    intro d hd
    obtain ⟨a,b,ha,hb,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    exact mem_image.mpr ⟨⟨a,b⟩,mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hb,hk.ne'⟩⟩,eq.symm⟩
  exact (card_le_card h).trans ((card_image_le).trans_eq (card_product ..))

theorem core_tail {u d t : ℕ} (hu : 0 < u) (h : t^2*d=u) (sf : Squarefree d) :
    divisorWeight u ≤ H d * divisorWeight (t^2) := by
  have tp : 0 < t := Nat.pos_of_ne_zero (fun e => hu.ne' (by rw [← h,e]; simp))
  have dp := Nat.pos_of_ne_zero sf.ne_zero
  have card := divisor_submul (pow_pos tp 2) dp
  rw [h] at card
  have den : (0:ℝ) < u := by exact_mod_cast hu
  have hah : (u:ℝ) = (t^2:ℕ)* (d:ℝ) := by exact_mod_cast h.symm
  calc
    divisorWeight u ≤ divisorWeight d * divisorWeight (t^2) := by
      unfold divisorWeight
      apply (div_le_iff₀ den).mpr
      rw [hah]
      have td : ((t^2:ℕ):ℝ) ≠ 0 := by positivity
      have dd : (d:ℝ) ≠ 0 := by positivity
      field_simp
      exact_mod_cast (by simpa [Nat.mul_comm] using card : u.divisors.card ≤ d.divisors.card*(t^2).divisors.card)
    _ ≤ _ := mul_le_mul_of_nonneg_right (term_lower sf) (by unfold divisorWeight; positivity)

def tailIndices (P T : ℕ) := (Icc 1 T).filter (fun t => t=1 ∨ P<t)

/-- The square factor of each integer is either one or exceeds the wheel. -/
theorem compare_mass {P T z : ℕ} (budget : primorial P*T ≤ z) :
    (∑ s ∈ (primorial P).divisors, H s) * (∑ u ∈ reduced (primorial P) T, divisorWeight u) ≤
        mass (sieve z) z * ∑ t ∈ tailIndices P T, divisorWeight (t^2) := by
  classical
  let W := primorial P
  choose d t dec free using Nat.sq_mul_squarefree
  let S := W.divisors ×ˢ reduced W T
  let D := small (sieve z) z ×ˢ tailIndices P T
  let f (x : ℕ × ℕ) := (x.1*d x.2,t x.2)
  let g (x : ℕ × ℕ) := H x.1 * divisorWeight (x.2^2)
  have w0 : 0 < W := primorial_pos _
  have parts {u : ℕ} (hu : u ∈ reduced W T) :
      d u ∣ u ∧ t u ∣ u ∧ 0 < t u ∧ W.Coprime (d u) ∧ W.Coprime (t u) := by
    obtain ⟨hi,co⟩ := mem_filter.mp hu
    have up := (mem_Icc.mp hi).1
    have a : d u ∣ u := ⟨t u^2,(dec u).symm.trans (Nat.mul_comm _ _)⟩ 
    have b : t u ∣ u := ⟨t u*d u,(dec u).symm.trans (by ring)⟩
    exact ⟨a,b,Nat.pos_of_dvd_of_pos b up,co.of_dvd_right a,co.of_dvd_right b⟩
  have recover {x : ℕ × ℕ} (hx : x ∈ S) : (f x).1.gcd W=x.1 := by
    obtain ⟨hs,hu⟩ := mem_product.mp hx
    dsimp [f]
    rw [Nat.mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd (parts hu).2.2.2.1.symm (Nat.dvd_of_mem_divisors hs)
  have inject : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    rintro ⟨s,u⟩ hx ⟨b,v⟩ hy eq
    have sb : s=b := (recover hx).symm.trans ((congrArg (fun x : ℕ × ℕ => x.1.gcd W) eq).trans (recover hy))
    subst b
    have sp := Nat.pos_of_mem_divisors (mem_product.mp hx).1
    have ds : d u = d v := Nat.eq_of_mul_eq_mul_left sp (congrArg Prod.fst eq)
    have ts : t u=t v := congrArg Prod.snd eq
    exact Prod.ext rfl ((dec u).symm.trans (by rw [ds,ts,dec]))
  have maps : S.image f ⊆ D := by
    intro y hy
    obtain ⟨⟨s,u⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hu⟩ := mem_product.mp hx
    have q := parts hu
    have sd := Nat.dvd_of_mem_divisors hs
    have up := (mem_Icc.mp (mem_filter.mp hu).1).1
    have umax := (mem_Icc.mp (mem_filter.mp hu).1).2
    have sf := (squarefree_primorial P).squarefree_of_dvd sd
    have cop := q.2.2.2.1.of_dvd_left sd
    have sqf : Squarefree (s*d u) :=
      squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp cop,sf,free u⟩
    have smallval : s*d u ≤ z := (Nat.mul_le_mul (Nat.le_of_dvd w0 sd)
      ((Nat.le_of_dvd up q.1).trans umax)).trans budget
    have rt : t u=1 ∨ P<t u := by
      by_contra! hg
      let p := (t u).minFac
      have hp : p.Prime := Nat.minFac_prime hg.1
      have pd : p ∣ t u := Nat.minFac_dvd _
      have pw : p ∣ W := hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd q.2.2.1 pd).trans hg.2)
      have bad := Nat.dvd_gcd pw pd
      rw [q.2.2.2.2.gcd_eq_one] at bad
      exact hp.not_dvd_one bad
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨sqf.dvd_primorial.trans (primorial_dvd_primorial smallval),primorial_ne_zero _⟩,smallval⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨q.2.2.1,(Nat.le_of_dvd up q.2.1).trans umax⟩,rt⟩⟩
  calc
    _ = ∑ x ∈ S, H x.1*divisorWeight x.2 := by
      rw [Finset.sum_product,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl
    _ ≤ ∑ x ∈ S, g (f x) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hs,hu⟩ := mem_product.mp hx
      have sf := (squarefree_primorial P).squarefree_of_dvd (Nat.dvd_of_mem_divisors hs)
      have one := core_tail (mem_Icc.mp (mem_filter.mp hu).1).1 (dec x.2) (free x.2)
      have cop := (parts hu).2.2.2.1.of_dvd_left (Nat.dvd_of_mem_divisors hs)
      dsimp [g,f]
      rw [term_mul cop,mul_assoc]
      exact mul_le_mul_of_nonneg_left one (term_pos sf).le
    _ = ∑ y ∈ S.image f, g y := (Finset.sum_image inject).symm
    _ ≤ ∑ y ∈ D, g y := by
      apply sum_le_sum_of_subset_of_nonneg maps
      intro y hy _
      have h := (mem_filter.mp (mem_product.mp hy).1).1
      exact mul_nonneg (term_pos ((squarefree_primorial z).squarefree_of_dvd (Nat.dvd_of_mem_divisors h))).le
        (by unfold divisorWeight; positivity)
    _ = _ := by
      rw [Finset.sum_product, mass,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rfl

def localFactor (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)^2*(1-nu p)⁻¹

private theorem local_ge_one {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : 1 ≤ localFactor p := by
  have pp : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
  rw [localFactor,nu_prime hp]
  simp only [Erdos287SelbergLocal.multiplicity,if_neg hne,Nat.cast_ofNat,← div_eq_mul_inv]
  apply (le_div_iff₀ (sub_pos.mpr ((div_lt_one (by positivity)).mpr pp))).mpr
  have inv : (p:ℝ)⁻¹*(p:ℝ)⁻¹ ≥ 0 := mul_self_nonneg _
  rw [div_eq_mul_inv]
  nlinarith

theorem wheel_factor {P : ℕ} (hP : 11 ≤ P) :
    (512:ℝ)/693 ≤ ((primorial P).totient/(primorial P:ℝ))^2 *
      ∑ d ∈ (primorial P).divisors, H d := by
  let W := primorial P
  let S := sieve P
  have wp : 0 < W := primorial_pos _
  have wn : (W:ℝ) ≠ 0 := by exact_mod_cast wp.ne'
  have tt := Nat.totient_eq_mul_prod_factors W
  have δ : (W.totient:ℝ)/W = ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) := by
    apply (div_eq_iff wn).mpr
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
      Rat.cast_inv,Rat.cast_one,mul_comm] using congrArg (fun q : ℚ => (q:ℝ)) tt
  have norm : (∑ d ∈ W.divisors, H d) = ∏ p ∈ W.primeFactors, (1-nu p)⁻¹ := by
    have h := S.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv (d:=W) dvd_rfl
    have he (d : ℕ) (hd : d ∈ W.divisors) : (if d ∣ W then S.selbergTerms d else 0) = H d :=
      if_pos (Nat.dvd_of_mem_divisors hd)
    change (∑ d ∈ W.divisors, if d ∣ W then S.selbergTerms d else 0) = _ at h
    rw [sum_congr rfl he] at h
    rw [h,S.selbergTerms_apply]
    change nu W * _ * (nu W)⁻¹ = _
    have hν : nu W ≠ 0 := S.nu_ne_zero (d := W) dvd_rfl
    field_simp
    rfl
  change _ ≤ ((W.totient:ℝ)/W)^2 * _
  rw [δ,norm,← Finset.prod_pow,← Finset.prod_mul_distrib]
  let V : Finset ℕ := {2,3,5,7,11}
  have sub : V ⊆ W.primeFactors := by
    intro p hp
    have me : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 := by simpa [V] using hp
    rcases me with rfl | rfl | rfl | rfl | rfl <;>
      apply Nat.mem_primeFactors.mpr <;> refine ⟨by decide, ?_,wp.ne'⟩ <;>
      apply (Nat.Prime.dvd_primorial_iff (by decide)).mpr <;> omega
  have base : (∏ p ∈ V, localFactor p) = (512:ℝ)/693 := by
    norm_num [V,localFactor,nu_prime,Erdos287SelbergLocal.multiplicity]
  rw [← base]
  change (∏ p ∈ V, localFactor p) ≤ ∏ p ∈ W.primeFactors, localFactor p
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p hp
    by_cases e : p=2
    · subst p; norm_num [localFactor,nu_prime,Erdos287SelbergLocal.multiplicity]
    · exact zero_le_one.trans (local_ge_one (Nat.prime_of_mem_primeFactors (sub hp)) e)
  intro p hp hnot
  exact local_ge_one (Nat.prime_of_mem_primeFactors hp) (fun h => hnot (h ▸ (by simp [V] : 2 ∈ V)))

open Filter Erdos287DivisorTail
open scoped Topology

theorem tail_control : ∃ P : ℕ, 11 ≤ P ∧ ∀ T : ℕ,
    (∑ t ∈ tailIndices P T, divisorWeight (t^2)) ≤ (1001:ℝ)/1000 := by
  let F (t : ℕ) : ℝ := 1/(t:ℝ)^(21/20:ℝ)
  let A : ℝ := ∑' t : ℕ, F t
  have inc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨P,hP,hbig⟩ := ((eventually_ge_atTop (11:ℕ)).and
    (inc.eventually_ge_atTop (1000*(cost*A)))).exists
  refine ⟨P,hP,fun T => ?_⟩
  let B := tailIndices P T
  have pp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have fac : 0 ≤ cost/(P:ℝ)^(1/5:ℝ) := div_nonneg cost_pos.le (by positivity)
  have bound (t : ℕ) (ht : t ∈ B) : divisorWeight (t^2) ≤
      (if t=1 then 1 else 0) + cost/(P:ℝ)^(1/5:ℝ)*F t := by
    by_cases e : t=1
    · subst t
      simpa [divisorWeight,F] using (le_add_of_nonneg_right fac : (1:ℝ) ≤ 1+cost/(P:ℝ)^(1/5:ℝ))
    · have gt := ((mem_filter.mp ht).2).resolve_left e
      have tp : (1:ℝ) ≤ t := by exact_mod_cast (mem_Icc.mp (mem_filter.mp ht).1).1
      rw [if_neg e,zero_add]
      apply le_trans _ (tail_envelope (by omega : 0 < P) gt.le)
      unfold divisorWeight
      rw [Nat.cast_pow]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← Real.rpow_natCast (t:ℝ) 2]
      apply Real.rpow_le_rpow_of_exponent_le tp
      norm_num
  have sm : (∑ t ∈ B, F t) ≤ A :=
    summable_envelope.sum_le_tsum B (fun t _ => by dsimp [F]; positivity)
  have wt : (cost/(P:ℝ)^(1/5:ℝ))*A ≤ (1:ℝ)/1000 := by
    rw [div_mul_eq_mul_div,(div_le_iff₀ (Real.rpow_pos_of_pos pp _))]
    change 1000*(cost*A) ≤ (P:ℝ)^(1/5:ℝ) at hbig
    linarith
  calc
    _ ≤ _ := sum_le_sum bound
    _ = (if 1 ∈ B then 1 else 0) + cost/(P:ℝ)^(1/5:ℝ)*(∑ t ∈ B,F t) := by
      rw [sum_add_distrib,← mul_sum]; simp
    _ ≤ 1+1/1000 := by
      have hh := (mul_le_mul_of_nonneg_left sm fac).trans wt
      split <;> linarith
    _ = _ := by norm_num

theorem finite_lower {P n z : ℕ} (hp : 11 ≤ P) (hn : 0 < n) (hz : 1 ≤ z)
    (budget : n*(primorial P)^3 ≤ z)
    (tail : ∀ T : ℕ, (∑ t ∈ tailIndices P T, divisorWeight (t^2)) ≤ (1001:ℝ)/1000) :
    (512:ℝ)/693 * ((Real.log n)^2/2) ≤ mass (sieve z) z * (1001/1000) := by
  let W := primorial P
  let T := n*W^2
  let J := ∑ s ∈ W.divisors, H s
  let δ := (W.totient:ℝ)/W
  have wpos := primorial_pos P
  have w2 : 1 < W := Nat.le_of_dvd wpos (Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ P))
  have j0 : 0 ≤ J := sum_nonneg (fun s hs =>
    (term_pos ((squarefree_primorial P).squarefree_of_dvd (Nat.dvd_of_mem_divisors hs))).le)
  have ht : W*T ≤ z := (show W*T=n*W^3 by dsimp [T]; ring).le.trans budget
  have first : (512:ℝ)/693 ≤ δ^2*J := wheel_factor hp
  have rt : δ^2*triangle n ≤ reducedTriangle W T := reduced_triangle_lower w2 le_rfl
  calc
    _ ≤ (δ^2*J)*((Real.log n)^2/2) := mul_le_mul_of_nonneg_right first (by positivity)
    _ ≤ J*(δ^2*triangle n) := by
      rw [mul_comm (δ^2) J,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ j0
      exact mul_le_mul_of_nonneg_left (triangle_lower hn) (sq_nonneg _)
    _ ≤ J*(∑ u ∈ reduced W T, divisorWeight u) :=
      mul_le_mul_of_nonneg_left (rt.trans (triangle_to_divisors W T)) j0
    _ ≤ _ := (compare_mass ht).trans (mul_le_mul_of_nonneg_left (tail T) (mass_pos _ _ hz).le)

theorem denominator_lower : ∀ᶠ z : ℕ in atTop,
    (367:ℝ)/1000 * (Real.log z)^2 ≤ mass (sieve z) z := by
  obtain ⟨P,hp,htail⟩ := tail_control
  let Q := (primorial P)^3
  have qpos : 0 < Q := pow_pos (primorial_pos _) _
  have endlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop Q,endlog.eventually_ge_atTop (1000*Real.log (2*(Q:ℝ)))] with z hz hlog
  let n := z/Q
  have npos : 0 < n := Nat.div_pos hz qpos
  have zpos := qpos.trans_le hz
  have h := finite_lower hp npos zpos (Nat.div_mul_le_self z Q) htail
  have zd : z ≤ (2*Q)*n := calc
    z ≤ Q*(z/Q+1) := (Nat.lt_mul_div_succ z qpos).le
    _ ≤ Q*(2*n) := Nat.mul_le_mul_left Q (by change n+1 ≤ 2*n; omega)
    _ = _ := by ring
  have nn : (0:ℝ) < n := by exact_mod_cast npos
  have zreal : (0:ℝ) < z := by exact_mod_cast zpos
  have zr : (z:ℝ) ≤ (2*(Q:ℝ))*(n:ℝ) := by exact_mod_cast zd
  have hdiff := Real.log_le_log zreal zr
  rw [Real.log_mul (by positivity) nn.ne'] at hdiff
  change 1000*Real.log (2*(Q:ℝ)) ≤ Real.log z at hlog
  have hh : (999:ℝ)/1000*Real.log z ≤ Real.log n := by linarith
  have sqh := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg z)) hh 2
  nlinarith only [h,sqh,sq_nonneg (Real.log z)]


end
end Erdos287SelbergDenominator
end

section
/- The reciprocal-prime budget and elementary endpoints in the near-square band. -/

open Filter Finset Erdos287PrimeBand Erdos287SelbergLocal
open scoped Topology Classical
namespace Erdos287SemiprimeBand
noncomputable section

def alpha : ℝ := 999/2000
def beta : ℝ := 499/2000
def level (N : ℕ) := ⌊(N:ℝ)^beta⌋₊
def top (N : ℕ) := ⌊Real.sqrt (2*(N:ℝ))⌋₊
def primes (N : ℕ) := (Icc 1 (top N)).filter (fun (p : ℕ) => p.Prime ∧ (N:ℝ)^alpha ≤ (p:ℝ))
def leftEnd (N r : ℕ) := N/(2*r)-1
def rightEnd (N r : ℕ) := N/r+1

theorem level_top : Tendsto level atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num [beta] : 0 < beta)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem log_level : ∀ᶠ N : ℕ in atTop, (1247:ℝ)/5000*Real.log N ≤ Real.log (level N) := by
  have ht := (tendsto_rpow_atTop (by norm_num [beta] : 0 < beta)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 2,hl.eventually_ge_atTop (10000*Real.log 2),
    eventually_ge_atTop (2:ℕ)] with N hN hL hpos
  change (2:ℝ) ≤ (N:ℝ)^beta at hN
  change 10000*Real.log 2 ≤ Real.log N at hL
  have np : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have floor := Nat.lt_floor_add_one ((N:ℝ)^beta)
  change (N:ℝ)^beta < (level N:ℝ)+1 at floor
  have low : (N:ℝ)^beta/2 ≤ level N := by linarith
  have e := Real.log_le_log (div_pos (Real.rpow_pos_of_pos np _) (by norm_num)) low
  rw [Real.log_div (Real.rpow_pos_of_pos np _).ne' (by norm_num),Real.log_rpow np] at e
  dsimp [beta] at e
  linarith

theorem reciprocal_upper : ∀ᶠ N : ℕ in atTop, (∑ p ∈ primes N, 1/(p:ℝ)) ≤ 1/998 := by
  let C := Real.log 2/2+2*Real.log 4+5
  have hx := (tendsto_rpow_atTop (by norm_num [alpha] : 0 < alpha)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hx.eventually_ge_atTop 4,hl.eventually_ge_atTop (4000000*(C+1)),
    eventually_ge_atTop (2:ℕ)] with N hX hL hpos
  let X := (N:ℝ)^alpha
  let A := ⌊X/2⌋₊
  let B := top N
  change (4:ℝ) ≤ X at hX
  change 4000000*(C+1) ≤ Real.log N at hL
  have np : (1:ℝ) < N := by exact_mod_cast (show 1<N by omega)
  have npos : (0:ℝ) < N := zero_lt_one.trans np
  have xp : 0 < X := by linarith
  have Af := Nat.lt_floor_add_one (X/2)
  change X/2 < (A:ℝ)+1 at Af
  have A1 : 0 < A := by exact_mod_cast (show (0:ℝ)<A by linarith)
  have Ahi : (A:ℝ) < X := (Nat.floor_le (by positivity : 0≤X/2)).trans_lt (by linarith)
  have Alo : X/4 ≤ A := by linarith
  have ALog := Real.log_le_log (div_pos xp (by norm_num)) Alo
  rw [Real.log_div xp.ne' (by norm_num),show Real.log X=alpha*Real.log N by exact Real.log_rpow npos alpha] at ALog
  rcases (primes N).eq_empty_or_nonempty with he | he
  · simp [he]
  obtain ⟨p,hp⟩ := he
  have subset : primes N ⊆ Ioc (A:ℕ) B := by
    intro q hq
    obtain ⟨hh,_,h⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨by exact_mod_cast (Ahi.trans_le h),(mem_Icc.mp hh).2⟩
  have ab := mem_Ioc.mp (subset hp)
  have bpos : (0:ℝ) < B := by exact_mod_cast (A1.trans_le (ab.1.le.trans ab.2))
  have bnd : (B:ℝ) ≤ Real.sqrt (2*(N:ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  have BLog := Real.log_le_log bpos bnd
  rw [Real.log_sqrt (by positivity),Real.log_mul (by norm_num) npos.ne'] at BLog
  have b := reciprocal_difference A1 (ab.1.le.trans ab.2) (primes N) subset
    (fun q hq => (mem_filter.mp hq).2.1) (L:=alpha*Real.log N) (fun q hq => by
      rw [← Real.log_rpow npos alpha]
      exact Real.log_le_log xp (mem_filter.mp hq).2.2)
  have al : 0 < alpha*Real.log N := mul_pos (by norm_num [alpha]) (Real.log_pos np)
  apply (mul_le_mul_iff_right₀ al).mp
  dsimp [C] at hL
  dsimp [alpha] at ALog b ⊢
  apply b.trans
  linarith only [BLog,ALog,hL,show 0 ≤ Real.log 2 by positivity,show 0 ≤ Real.log 4 by positivity]

end
end Erdos287SemiprimeBand
end

section
/- A finite cover by the smaller prime divisor. -/

open Finset Erdos287SelbergLocal Erdos287SemiprimeBand
open scoped Classical
namespace Erdos287SemiprimeCover
noncomputable section

def fibers (N r : ℕ) := good r ((r+1)/2) (level N) (leftEnd N r) (rightEnd N r)

lemma level_lt {N r : ℕ} (hN : 2 ≤ N) (hr : r ∈ primes N) : level N < r := by
  have h : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have e := Real.rpow_lt_rpow_of_exponent_lt h (show beta<alpha by norm_num [beta,alpha])
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) beta)).trans_lt
    (e.trans_le (mem_filter.mp hr).2.2)

lemma even_c {r : ℕ} (hr : r.Prime) (h : 2<r) : 2*((r+1)/2)=r+1 := by
  obtain ⟨u,hu⟩ := hr.odd_of_ne_two (by omega)
  omega

theorem cover {N : ℕ} (hN : 2 ≤ N) (hz : 2 ≤ level N) :
    Erdos287Selberg.nearCount N ≤ ∑ r ∈ primes N, ((fibers N r).card:ℝ) := by
  let B := (primes N).sigma (fibers N)
  let F : (Σ _ : ℕ, ℕ) → ℕ := fun v => v.1*v.2+(v.1+1)/2
  unfold Erdos287Selberg.nearCount
  dsimp only
  have sub : (((Icc ((N+2)/2) N).filter (fun q : ℕ => q.Prime ∧ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2*N<r^3 ∧ r ≤ s ∧ 2*q-1=r*s)).filter (fun q => (N:ℝ)^alpha ≤ ((2*q-1).minFac:ℝ))) ⊆ B.image F := by
    intro q hq
    obtain ⟨h0,hmin⟩ := mem_filter.mp hq
    obtain ⟨hqi,hp,r,s,hr,hs,_,hrs,he⟩ := mem_filter.mp h0
    obtain ⟨hql,hqu⟩ := mem_Icc.mp hqi
    have qpos := hp.pos
    have qr : 2*q=r*s+1 := by omega
    have rd : r ∣ 2*q-1 := he ▸ dvd_mul_right r s
    have mx := Nat.minFac_le_of_dvd hr.two_le rd
    have low : (N:ℝ)^alpha ≤ r := hmin.trans (by exact_mod_cast mx)
    have rsq : r^2 ≤ 2*N := by
      have e := Nat.mul_le_mul_left r hrs
      nlinarith only [e,qr,hqu]
    have ru : r ≤ top N := Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast rsq))
    have rp : r ∈ primes N := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.pos,ru⟩,hr,low⟩
    have rz := level_lt hN rp
    obtain ⟨t,ht⟩ := hs.odd_of_ne_two (by omega)
    have ht' : s=2*t+1 := by omega
    let c := (r+1)/2
    have hc : 2*c=r+1 := even_c hr (by omega)
    have eq : q=r*t+c := by rw [ht'] at qr; nlinarith only [qr,hc]
    have ct : c ≤ r := by omega
    have t1 : 1 ≤ t := by omega
    have rt : r ≤ r*t := by simpa using Nat.mul_le_mul_left r t1
    have nrt : N ≤ (2*r)*(t+1) := by nlinarith only [hql,Nat.mod_lt (N+2) (by decide : 0<2),Nat.mod_add_div (N+2) 2,eq,ct]
    have rr : 0<2*r := by have := hr.pos; omega
    have lb := Nat.div_le_div_right (c:=2*r) nrt
    rw [Nat.mul_div_cancel_left _ rr] at lb
    have rb := (Nat.le_div_iff_mul_le hr.pos).mpr (show t*r≤N by rw [mul_comm]; omega)
    have ti : t ∈ fibers N r := mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [leftEnd]; omega,
      by dsimp [rightEnd]; omega⟩,ht' ▸ hs,eq ▸ hp,by omega,by omega⟩
    exact mem_image.mpr ⟨⟨r,t⟩,mem_sigma.mpr ⟨rp,ti⟩,eq.symm⟩
  have cnt := (card_le_card sub).trans (card_image_le (f:=F))
  dsimp [B] at cnt
  rw [card_sigma] at cnt
  exact_mod_cast cnt

lemma ordered {N r : ℕ} (hr : 0<r) : leftEnd N r ≤ rightEnd N r := by
  have h := Nat.div_le_div_left (a:=N) (show r≤2*r by omega) hr
  exact (Nat.sub_le _ _).trans (h.trans (Nat.le_add_right _ _))

lemma width {N r : ℕ} (hr : 0<r) :
    (rightEnd N r:ℝ)-(leftEnd N r:ℝ) ≤ (N:ℝ)/(2*(r:ℝ))+3 := by
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have upper : ((N/r:ℕ):ℝ)*(r:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N r
  have lower : (N:ℝ) < (2*(r:ℝ))*(((N/(2*r):ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ N (show 0<2*r by omega)
  have le : ((N/(2*r):ℕ):ℝ) ≤ (leftEnd N r:ℝ)+1 := by
    exact_mod_cast (show N/(2*r)≤leftEnd N r+1 by dsimp [leftEnd]; omega)
  have re : (rightEnd N r:ℝ)=((N/r:ℕ):ℝ)+1 := by simp [rightEnd]
  rw [re]
  have u := (le_div_iff₀ rp).mpr upper
  have l := (div_lt_iff₀ (show 0<2*(r:ℝ) by positivity)).mpr (by linarith only [lower] : (N:ℝ) < (((N/(2*r):ℕ):ℝ)+1)*(2*r))
  have e : (N:ℝ)/r=2*((N:ℝ)/(2*r)) := by field_simp
  linarith

end
end Erdos287SemiprimeCover
end

section
/- Error estimates for the sum over the smaller prime. -/

open Finset Filter Erdos287SelbergLocal Erdos287SelbergWeights Erdos287SemiprimeBand
open scoped Classical
namespace Erdos287SemiprimeError
noncomputable section

def gamma : ℝ := (367/1000)*(1247/5000)^2

theorem mass_lower : ∀ᶠ N : ℕ in atTop,
    gamma*(Real.log N)^2 ≤ mass (sieve (level N)) (level N) := by
  filter_upwards [level_top.eventually Erdos287SelbergDenominator.denominator_lower,log_level] with N hm hl
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_natCast_nonneg N)) hl 2
  dsimp [gamma]
  nlinarith only [hs,hm]

theorem prime_card (N : ℕ) : ((primes N).card:ℝ) ≤ 2*(N:ℝ)^(1/2:ℝ) := by
  have cnt : (primes N).card ≤ top N := by
    have e := card_le_card (filter_subset (s:=Icc 1 (top N)) (fun (p : ℕ) => p.Prime ∧ (N:ℝ)^alpha ≤ p))
    simpa [primes,Nat.card_Icc] using e
  have h := Nat.floor_le (Real.sqrt_nonneg (2*(N:ℝ)))
  change (top N:ℝ) ≤ _ at h
  have rt : Real.sqrt 2 ≤ 2 := by norm_num
  have h' := mul_le_mul_of_nonneg_right rt (Real.sqrt_nonneg (N:ℝ))
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_eq_rpow (N:ℝ)] at h'
  exact (show ((primes N).card:ℝ) ≤ top N by exact_mod_cast cnt).trans (h.trans h')

def err (z : ℕ) := (z:ℝ)^2 * (2*((divisorConstant 1000:ℝ)*(z:ℝ)^2)^(1/1000:ℝ))

theorem box_error {x y K : ℝ} (hx : 1≤x) (hy : 0≤y) (hb : y ≤ x^beta) (hK : 0≤K) :
    2*x^(1/2:ℝ)*(3+y^2*(2*(K*y^2)^(1/1000:ℝ))) ≤
    (6+4*K^(1/1000:ℝ))*x^(1999/2000:ℝ) := by
  let a : ℝ := 1/1000
  have xn : 0≤x := by linarith
  have sq : y^2 ≤ x^(beta*2) := by
    rw [Real.rpow_mul xn,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact pow_le_pow_left₀ hy hb 2
  have se := Real.rpow_le_rpow (sq_nonneg y) sq (by norm_num [a] : 0≤a)
  rw [←Real.rpow_mul xn] at se
  have prod := mul_le_mul sq se (Real.rpow_nonneg (sq_nonneg y) _) (Real.rpow_nonneg xn _)
  rw [←Real.rpow_add_of_nonneg xn (by norm_num [beta,a]) (by norm_num [beta,a])] at prod
  have mul := mul_le_mul_of_nonneg_left prod (Real.rpow_nonneg xn (1/2:ℝ))
  rw [←Real.rpow_add_of_nonneg xn (by norm_num) (by norm_num [beta,a])] at mul
  have expo : (1/2:ℝ)+(beta*2+beta*2*a) ≤ 1999/2000 := by norm_num [beta,a]
  have big := mul.trans (Real.rpow_le_rpow_of_exponent_le hx expo)
  have easy := Real.rpow_le_rpow_of_exponent_le hx (show (1/2:ℝ)≤1999/2000 by norm_num)
  have big' := mul_le_mul_of_nonneg_left big (Real.rpow_nonneg hK a)
  rw [Real.mul_rpow hK (sq_nonneg y)]
  dsimp [a] at big'
  linarith only [easy,big']

theorem absorb (K : ℝ) (hK : 0≤K) : ∀ᶠ N : ℕ in atTop,
    (6+4*K^(1/1000:ℝ))*(N:ℝ)^(1999/2000:ℝ) ≤ (1/40000:ℝ)*N/(Real.log N)^2 := by
  let C := 6+4*K^(1/1000:ℝ)
  have cp : 0<C := by dsimp [C]; have := Real.rpow_nonneg hK (1/1000:ℝ); linarith
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.bound (by positivity : 0<1/(40000*C)),eventually_ge_atTop (2:ℕ)] with N hh hn
  have n : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have L := Real.log_pos n
  have nn : (0:ℝ)<N := zero_lt_one.trans n
  change ‖(Real.log (N:ℝ))^(2:ℝ)‖ ≤ 1/(40000*C)*‖(N:ℝ)^(1/2000:ℝ)‖ at hh
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg nn.le _)] at hh
  have h1 : (Real.log N)^2*(40000*C) ≤ (N:ℝ)^(1/2000:ℝ) := by
    apply (le_div_iff₀ (by positivity : 0<40000*C)).mp
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hh
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg nn.le (1999/2000:ℝ))
  rw [←Real.rpow_add nn,show (1999/2000:ℝ)+1/2000=1 by norm_num,Real.rpow_one] at h2
  apply (le_div_iff₀ (sq_pos_of_pos L)).mpr
  change C*_ * _ ≤ _
  linarith only [h2]

end
end Erdos287SemiprimeError
end

section
/- The registered near-square semiprime estimate. -/

open Filter Finset Erdos287SelbergLocal Erdos287SelbergWeights Erdos287SemiprimeBand
open Erdos287SemiprimeCover Erdos287SemiprimeError
open scoped Classical
namespace Erdos287SemiprimeClosing
noncomputable section

theorem sum_bound {N : ℕ} (hn : 2 ≤ N) (hz : 2 ≤ level N) :
    Erdos287Selberg.nearCount N ≤
    ((N:ℝ)/2)*(∑ p ∈ primes N, 1/(p:ℝ))/mass (sieve (level N)) (level N) +
    ((primes N).card:ℝ)*(3/mass (sieve (level N)) (level N)+err (level N)) := by
  let z := level N
  let G := mass (sieve z) z
  have g : 0<G := mass_pos _ _ (by change 1≤level N; omega)
  apply (cover hn hz).trans
  calc
    _ ≤ ∑ r ∈ primes N, (((N:ℝ)/2)*(1/(r:ℝ))/G + (3/G+err z)) := by
      apply sum_le_sum
      intro r hr
      have hp := (mem_filter.mp hr).2.1
      have hzr := level_lt hn hr
      have e := fixed_prime_sieve hp hzr (even_c hp (by omega)) (by omega : 1≤level N)
        (ordered (N:=N) hp.pos)
      have w := div_le_div_of_nonneg_right (width (N:=N) hp.pos) g.le
      apply e.trans
      change _/G+err z ≤ _
      apply (add_le_add w (le_refl (err z))).trans_eq
      rw [div_eq_mul_inv (N:ℝ) (2*r),mul_inv_rev]
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div,←mul_sum]

theorem eventual_bound : ∀ᶠ N : ℕ in atTop, Erdos287Selberg.nearCount N ≤
    (11/500:ℝ)*N/(Real.log N)^2 := by
  let K : ℝ := divisorConstant 1000
  have kn : 0≤K := Nat.cast_nonneg _
  have glog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ), level_top.eventually_ge_atTop 2,reciprocal_upper,
    mass_lower,glog.eventually_ge_atTop 10,absorb K kn] with N hn hz hr hg hl ha
  let G := mass (sieve (level N)) (level N)
  let L := Real.log (N:ℝ)
  have n : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have nn : (0:ℝ)≤N := Nat.cast_nonneg _
  have l : 0<L := by change 10≤L at hl; linarith
  have gp : 0<gamma := by norm_num [gamma]
  change gamma*L^2 ≤ G at hg
  have g1 : 1≤G := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) hl 2
    dsimp [gamma,L] at hg
    nlinarith only [hg,h]
  have g : 0<G := by linarith
  have main : ((N:ℝ)/2)*(∑ p ∈ primes N,1/(p:ℝ))/G ≤
      (1/(2*998*gamma))*(N:ℝ)/L^2 := by
    have ms := mul_le_mul_of_nonneg_left hr (by positivity : 0≤(N:ℝ)/2)
    apply (div_le_div_of_nonneg_right ms g.le).trans
    apply (div_le_div_of_nonneg_left (by positivity : 0≤(N:ℝ)/2*(1/998)) (mul_pos gp (sq_pos_of_pos l)) hg).trans_eq
    field_simp
    <;> ring
  have non : 0≤err (level N) := by
    change 0≤(level N:ℝ)^2*(2*(K*(level N:ℝ)^2)^(1/1000:ℝ))
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg kn (sq_nonneg _)) _))
  have thre : 3/G ≤ 3 := (div_le_iff₀ g).mpr (by linarith)
  have small := mul_le_mul (prime_card N) (add_le_add thre (le_refl (err (level N))))
    (add_nonneg (div_nonneg (by norm_num) g.le) non) (mul_nonneg (by norm_num) (Real.rpow_nonneg nn _))
  have lev : (level N:ℝ) ≤ (N:ℝ)^beta := Nat.floor_le (Real.rpow_nonneg nn _)
  have es := box_error n (Nat.cast_nonneg (level N)) lev kn
  have tot := (sum_bound hn hz).trans (add_le_add main (small.trans (es.trans ha)))
  apply tot.trans
  have m : 1/(2*998*gamma)+(1/40000:ℝ) ≤ 11/500 := by norm_num [gamma]
  have f := mul_le_mul_of_nonneg_right m nn
  have f' := div_le_div_of_nonneg_right f (sq_nonneg L)
  change _+_ ≤ (11/500:ℝ)*N/L^2
  simpa only [add_mul,add_div] using f'

theorem registered : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1.H1 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp eventual_bound
  exact ⟨B,fun N hN => hB N hN⟩

end
end Erdos287SemiprimeClosing
end

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R1.H1 := Erdos287SemiprimeClosing.registered
