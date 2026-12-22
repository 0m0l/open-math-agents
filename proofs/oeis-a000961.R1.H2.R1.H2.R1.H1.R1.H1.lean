import OMAReductions.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1

-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L140-L156 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L174-L218 (via LTS Wiki)

/-
# A bound on reciprocal mass in the nontrivial residue class modulo three

For s = 81/80, sieve the same *finite* set of primes out of the ordinary
and mod-3 character series. The latter starts at ≥ 1/2, and after sieving
its absolute terms still have the ordinary series as a majorant. Taking
logs bounds the sum of p^(-s). A factorial controls the error in passing
to p^(-1). Neither the largest prime nor the product of the set is bounded.

Shorter proof: @jmillertasirio. The credit and sources above are retained
from the previous proof on main.
-/

namespace Thirds
noncomputable section
open Finset Real Filter Topology

private def w (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (81/80 : ℝ)
private def c (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
private def a (n : ℕ) := c n * w n

private theorem weight (n : ℕ) : 0 ≤ w n := by unfold w; positivity
private theorem sw : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
private theorem small (n : ℕ) : ‖a n‖ ≤ w n := by
  rw [a,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (weight n)]
  apply mul_le_of_le_one_left (weight n)
  unfold c; split_ifs <;> norm_num
private theorem sa : Summable a := .of_norm_bounded sw small
private theorem dec {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : w n ≤ w m := by
  unfold w; gcongr

private theorem ordinary : (∑' n, w n) ≤ 81 := by
  have h := sw.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  apply le_of_tendsto h
  filter_upwards with n
  change ∑ i ∈ range (n+2), w i ≤ 81
  rw [show n+2 = 2+n by omega, sum_range_add]
  have anti : AntitoneOn (fun x : ℝ => x ^ (-(81/80) : ℝ)) (Set.Icc 1 (1+n:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have b := anti.sum_le_integral
  rw [integral_rpow (Or.inr ⟨by norm_num,by rw [Set.uIcc_of_le (by simp)]; simp⟩)] at b
  have e : (∑ i ∈ range n, w (2+i)) ≤ 80 := by
    rw [show -(81/80:ℝ)+1 = -(1/80:ℝ) by norm_num, Real.one_rpow] at b
    simp only [show ∀ i : ℕ, (1:ℝ) + ↑(i+1) = ((↑(2+i:ℕ)):ℝ) by intro i; push_cast; ring,
      Real.rpow_neg (Nat.cast_nonneg (α:=ℝ) _),← one_div] at b
    unfold w
    linarith [show (0:ℝ) ≤ (1+(n:ℝ)) ^ (-(1/80):ℝ) by positivity]
  norm_num [sum_range_succ, show w 0 = 0 by norm_num [w,Real.zero_rpow],show w 1 = 1 by simp [w]]
  linarith

private theorem character : (1:ℝ)/2 ≤ ∑' n, a n := by
  have h (n : ℕ) : (1:ℝ)/2 ≤ ∑ i ∈ range (3*(n+1)), a i := by
    induction n with
    | zero =>
      have u : w 2 ≤ (1:ℝ)/2 := by
        unfold w; push_cast
        exact one_div_le_one_div_of_le (by norm_num) (by
          simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
            (show (1:ℝ) ≤ 81/80 by norm_num))
      norm_num [sum_range_succ,a,c,show w 1 = 1 by simp [w]]
      linarith
    | succ n ih =>
      rw [mul_add 3 (n+1) 1,mul_one,sum_range_succ,sum_range_succ,sum_range_succ]
      simp only [a,c,show (3*(n+1))%3 = 0 by omega,show (3*(n+1)+1)%3 = 1 by omega,
        show (3*(n+1)+2)%3 = 2 by omega, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul,
        add_zero, neg_mul]
      unfold a c at ih
      linarith [dec (m:=3*(n+1)+1) (n:=3*(n+1)+2) (by omega) (by omega)]
  have t : Tendsto (fun n : ℕ => 3*(n+1)) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by omega) tendsto_id
  exact ge_of_tendsto (sa.hasSum.tendsto_sum_nat.comp t) (Eventually.of_forall h)

private def keep (t : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  if ∀ q ∈ t, ¬q ∣ n then f n else 0

/-- Deleting the multiples of p multiplies the sieved series by 1 − f(p). -/
private theorem sieve (t : Finset ℕ) (f : ℕ → ℝ) (hf : Summable f)
    (ht : ∀ p ∈ t, Nat.Prime p) (hm : ∀ p ∈ t, ∀ n, f (p*n) = f p * f n) :
    HasSum (keep t f) ((∏ p ∈ t, (1 - f p)) * ∑' n, f n) := by
  induction t using Finset.induction_on with
  | empty => simpa [show keep ∅ f = f from by funext n; simp [keep]] using hf.hasSum
  | @insert p t hp ih =>
    have u := ht p (mem_insert_self _ _)
    have v : ∀ q ∈ t, Nat.Prime q := fun q hq => ht q (mem_insert_of_mem hq)
    have h := ih v (fun q hq => hm q (mem_insert_of_mem hq))
    let g := fun n => if p ∣ n then keep t f n else 0
    have inj : Function.Injective (fun n => p*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left u.pos e
    have gm : g ∘ (fun n => p*n) = fun n => f p * keep t f n := by
      funext n
      have e : (∀ q ∈ t, ¬q ∣ p*n) ↔ (∀ q ∈ t, ¬q ∣ n) := by
        refine ⟨fun H q hq d => H q hq (dvd_mul_of_dvd_right d _), ?_⟩
        intro H q hq d
        rcases (v q hq).dvd_mul.mp d with d|d
        · rcases (Nat.dvd_prime u).mp d with r|r
          · exact (v q hq).ne_one r
          · exact hp (r ▸ hq)
        · exact H q hq d
      simp only [Function.comp_apply,g,if_pos (dvd_mul_right p n),keep,e,
        hm p (mem_insert_self _ _) n]
      split <;> simp
    have hg : HasSum g (f p * ((∏ q ∈ t, (1 - f q)) * ∑' n, f n)) := by
      apply (inj.hasSum_iff (by
        intro x hx
        exact if_neg (show ¬ p ∣ x from fun ⟨k,hk⟩ => hx ⟨k,hk.symm⟩))).mp
      rw [gm]; exact h.mul_left _
    have E : keep (insert p t) f = fun n => keep t f n - g n := by
      funext n
      by_cases d : p ∣ n <;> simp [keep,g,d]
    rw [E,prod_insert hp, mul_assoc,sub_mul,one_mul]
    exact h.sub hg

private theorem wmul (p n : ℕ) : w (p*n) = w p * w n := by
  simp [w,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),mul_comm]

private theorem cmul {p : ℕ} (hp : p % 3 = 2) (n : ℕ) : a (p*n) = a p * a n := by
  have e : c (p*n) = c p * c n := by
    unfold c
    rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with hn|hn|hn <;>
      norm_num [Nat.mul_mod p n 3, hp, hn]
  unfold a; rw [wmul,e]; ring

private theorem below {p : ℕ} (hp : Nat.Prime p) : w p < 1 := by
  unfold w
  apply (div_lt_iff₀ (by have := hp.pos; positivity)).mpr
  rw [one_mul]
  exact Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by norm_num)

private theorem ratio (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ p ∈ t, p % 3 = 2) : (∏ p ∈ t, (1 + w p) / (1 - w p)) ≤ 162 := by
  have L := sieve t a sa ht (fun p hp => cmul (hc p hp))
  have Z := sieve t w sw ht (fun p _ => wmul p)
  have b := L.summable.tsum_le_tsum (g:=keep t w) (by
    intro n; unfold keep; split
    · exact (le_abs_self _).trans (by simpa using small n)
    · exact le_rfl) Z.summable
  have e : (∏ p ∈ t, (1 - a p)) = ∏ p ∈ t, (1 + w p) := by
    apply prod_congr rfl; intro p hp; simp [a,c,hc p hp]
  rw [L.tsum_eq,Z.tsum_eq,e] at b
  have h : 0 < ∏ p ∈ t, (1 - w p) := prod_pos fun p hp => sub_pos.mpr (below (ht p hp))
  have k : 0 < ∏ p ∈ t, (1 + w p) := prod_pos fun p _ => by have := weight p; positivity
  rw [prod_div_distrib,div_le_iff₀ h]
  linarith [mul_le_mul_of_nonneg_left character k.le, mul_le_mul_of_nonneg_left ordinary h.le]

private theorem damped (t : Finset ℕ) (ht : ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ p ∈ t, p % 3 = 2) : ∑ p ∈ t, w p ≤ 2.544 := by
  have k (p) (hp : p ∈ t) : 0 < (1 + w p) / (1 - w p) :=
    div_pos (by have := weight p; positivity) (sub_pos.mpr (below (ht p hp)))
  have h := Real.log_le_log (prod_pos k) (ratio t ht hc)
  rw [Real.log_prod (fun p hp => (k p hp).ne'), show (162:ℝ) = 2 * 3^4 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
  have b : (∑ p ∈ t, w p) ≤ ∑ p ∈ t, 1/2 * log ((1+w p)/(1-w p)) := by
    apply sum_le_sum; intro p hp
    simpa using Real.sum_range_le_log_div (weight p) (below (ht p hp)) 1
  rw [← Finset.mul_sum] at b
  push_cast at h
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- Keeping the first term of Legendre's formula costs at most log(n!) in total. -/
private theorem budget (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) {n : ℕ} (_hn : 0 < n) :
    (∑ p ∈ s, (↑(n / p) : ℝ) * log p) ≤ n * log n := by
  let t := n.factorial.primeFactors
  have e : (∏ p ∈ t, (p:ℝ) ^ (n.factorial.factorization p)) = n.factorial := by
    exact_mod_cast (show (∏ p ∈ t, p ^ (n.factorial.factorization p)) = n.factorial from
      Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n))
  have h : ∀ p ∈ t, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have m : (∑ p ∈ s, (↑(n / p) : ℝ) * log p) =
      ∑ p ∈ s ∩ t, (↑(n / p) : ℝ) * log p := by
    symm; refine sum_subset inter_subset_left ?_
    intro p hp hn'
    have l : n < p := by
      by_contra! hle
      exact hn' (mem_inter.mpr ⟨hp,Nat.mem_primeFactors.mpr
        ⟨hs p hp,Nat.dvd_factorial (hs p hp).pos hle, Nat.factorial_ne_zero _⟩⟩)
    simp [Nat.div_eq_of_lt l]
  rw [m]
  calc
    _ ≤ ∑ p ∈ t, (↑(n / p) : ℝ) * log p :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ =>
        mul_nonneg (by positivity) (Real.log_natCast_nonneg i)
    _ ≤ ∑ p ∈ t, (↑(n.factorial.factorization p) : ℝ) * log p := by
      apply sum_le_sum; intro p hp
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      norm_cast
      rw [Nat.factorization_factorial (h p hp) (b:=Nat.log p n+2) (by omega)]
      simpa using single_le_sum (f:=fun i => n / p^i) (fun i _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n+2) by simp)
    _ = log n.factorial := by
      rw [← e, Real.log_prod (fun p hp => by have := (h p hp).pos; positivity)]
      simp only [Real.log_pow]
    _ ≤ log ((n:ℝ)^n) := Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = _ := Real.log_pow _ _

private theorem compare {p : ℕ} (hp : Nat.Prime p) :
    1 / (p:ℝ) ≤ w p + (log p / (p:ℝ))/80 := by
  have k : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have e : w p = Real.exp (-(log p/80)) / p := by
    rw [w, Real.rpow_def_of_pos k,show log p * (81/80) = log p + log p/80 by ring,
      Real.exp_add, Real.exp_log k, Real.exp_neg]
    field_simp
  rw [e]
  field_simp
  linarith [Real.add_one_le_exp (-(log p/80))]

private theorem term {n p : ℕ} (hn : 0 < n) (hl : log n ≤ 80) (hp : Nat.Prime p) :
    1 / (p:ℝ) ≤ w p + (↑(n / p) * log p) / (80 * n) + 1 / (n:ℝ) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have k : 0 < (n:ℝ) := by exact_mod_cast hn
  have l : 0 ≤ log p := Real.log_natCast_nonneg p
  by_cases b : p ≤ n
  · refine (compare hp).trans ?_
    have u : (n:ℝ) ≤ (↑(n / p) + 1 : ℝ) * p := by
      exact_mod_cast (show n ≤ (n / p + 1)*p by rw [add_mul,one_mul];exact (Nat.lt_div_mul_add hp.pos).le)
    have v := (Real.log_le_log h (show (p:ℝ) ≤ n by exact_mod_cast b)).trans hl
    have z := mul_le_mul_of_nonneg_right u l
    field_simp
    nlinarith only [z,mul_le_mul_of_nonneg_left v h.le]
  · have g : 1 / (p:ℝ) ≤ 1 / (n:ℝ) := one_div_le_one_div_of_le k (by exact_mod_cast le_of_not_ge b)
    exact g.trans (le_add_of_nonneg_left (add_nonneg (weight p) (by positivity)))

private theorem loss (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (hc : s.card ≤ 10^16) :
    (∑ p ∈ s, 1 / (p:ℝ)) ≤ (∑ p ∈ s, w p) + 0.53 := by
  let n : ℕ := 2^60
  have hn : 0 < n := by unfold n; positivity
  have hl : log n ≤ 41.6 := by
    unfold n; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hi := sum_le_sum (s:=s) (fun p hp => term hn (show log n ≤ 80 by exact hl.trans (by norm_num)) (hs p hp))
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_div,sum_const,nsmul_eq_mul] at hi
  apply hi.trans
  have k : 0 < (n:ℝ) := by exact_mod_cast hn
  have u : (s.card:ℝ) ≤ 10^16 := by exact_mod_cast hc
  have j := (budget s hs hn).trans (mul_le_mul_of_nonneg_left hl k.le)
  have v : (n:ℝ) = 1152921504606846976 := by norm_num [n]
  rw [v] at j ⊢
  linarith only [j,u]

/-- A stronger statement with 100 times the required cardinality. -/
theorem mass (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (h2 : 2 ∉ s)
    (hc : ∀ p ∈ s, p = 3 ∨ p%3 = 2) (hk : s.card ≤ 10^16) :
    (∑ p ∈ s, 1 / (p:ℚ)) < 2.92 := by
  let t := s.erase 3
  have ht : ∀ p ∈ t, Nat.Prime p := fun p hp => hs p (mem_of_mem_erase hp)
  have h : ∑ p ∈ insert 2 t, w p ≤ 2.544 := by
    apply damped
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact Nat.prime_two
      · exact ht p hp
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · decide
      · exact (hc p (mem_of_mem_erase hp)).resolve_left (mem_erase.mp hp).1
  rw [sum_insert (show 2 ∉ t from fun k => h2 (mem_of_mem_erase k))] at h
  have d := loss t ht ((card_le_card (erase_subset 3 s)).trans hk)
  have z := compare Nat.prime_two
  push_cast at z
  have j : (∑ p ∈ s, 1 / (p:ℝ)) ≤ 1/3 + ∑ p ∈ t, 1 / (p:ℝ) := by
    have e : s ⊆ insert 3 t := fun p hp =>
      mem_insert.mpr (or_iff_not_imp_left.mpr fun a => mem_erase.mpr ⟨a,hp⟩)
    have y := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1 / (p:ℝ)) e
      (fun _ _ _ => by positivity)
    rw [sum_insert (show 3 ∉ t by simp [t])] at y
    simpa only [Nat.cast_ofNat] using y
  have r : (∑ p ∈ s, 1 / (p:ℝ)) < 292/100 := by
    linarith only [j,h,d,z,Real.log_two_lt_d9]
  rw [show (2.92:ℚ) = 292/100 by norm_num]
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast; exact r

end
end Thirds

theorem OMA.solution : OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro s hs h2 hc hk
  exact (Thirds.mass s hs h2 hc (by omega)).trans (by norm_num)
