import OMAStatements.S_oeis_a337476

-- Reduction oeis-a337476.R1 of A337476: Position of the first occurrence of n in A337474.
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a337476_R1

open Finset Nat OMA.S_oeis_a337476
open scoped ArithmeticFunction

/-- The least squarefree abundant support is the consecutive-prime block, with a strict
    threshold below the minimum. This follows from maximizing each factor and divergence. -/
def H1 : Prop := by
  let rat := fun (k t : ℕ) => ∏ j ∈ Finset.range t, (1+1/(Nat.nth Nat.Prime (k+j) : ℚ))
  exact ∀ n : ℕ, 2 ≤ n →
      0 < A396829 n ∧ 2 ≤ rat (n-1) (A396829 n) ∧
      ∀ u < A396829 n, rat (n-1) u < 2

/-- Analytic prime-product bound excluding every composite below the candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∏ j ∈ Finset.range (Nat.primeCounting (Nat.nth Nat.Prime (A396829 n-1)/2)),
       (Nat.nth Nat.Prime (n-1+j) : ℚ)/((Nat.nth Nat.Prime (n-1+j) : ℚ)-1)) < 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337476.main := by
  intro h1 h2
  classical
  let p (i : ℕ) := Nat.nth Nat.Prime i
  let block (k t : ℕ) := ∏ j ∈ range t, p (k+j)
  let rat (k t : ℕ) : ℚ := ∏ j ∈ range t, (1+1/(p (k+j) : ℚ))
  have pp (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i
  have pmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pcount (i : ℕ) : Nat.primeCounting (p i) = i+1 := by
    change Nat.count Nat.Prime (p i + 1) = i+1
    rw [Nat.count_succ,if_pos (pp i)]
    exact congrArg (·+1) (Nat.primeCounting'_nth_eq i)
  have blockpos (k t : ℕ) : 0 < block k t := Finset.prod_pos fun i _ => (pp _).pos
  have shift_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      shift (x*y) = shift x * shift y := by
    unfold shift
    rw [Nat.factorization_mul hx hy,Finsupp.prod_add_index']
    · intro a; simp
    · intro a b c; exact pow_add _ _ _
  have shift_p (i : ℕ) : shift (p i) = p (i+1) := by
    unfold shift
    rw [(pp i).factorization,Finsupp.prod_single_index]
    · rw [pow_one,pcount]
    · simp
  have shift_block (k t : ℕ) : shift (block k t) = block (k+1) t := by
    induction t with
    | zero => simp [block,shift]
    | succ t ih =>
      simp only [block,Finset.prod_range_succ]
      rw [←show block k t = ∏ j ∈ range t,p (k+j) from rfl,
        ←show block (k+1) t = ∏ j ∈ range t,p (k+1+j) from rfl]
      rw [shift_mul (blockpos k t).ne' (pp _).ne_zero,ih,shift_p]
      congr 2 <;> omega
  have primorial_p (i : ℕ) : primorial (p i) = block 0 (i+1) := by
    classical
    unfold primorial block
    refine Finset.prod_bij (fun x hx => Nat.count Nat.Prime x) ?_ ?_ ?_ ?_
    · intro x hx
      have h := Finset.mem_filter.mp hx
      have hq := (Nat.nth_count h.2)
      have hle : p (Nat.count Nat.Prime x) ≤ p i := by
        change Nat.nth Nat.Prime _ ≤ _
        rw [hq]
        simpa using h.1
      exact Finset.mem_range.mpr (by have := pmono.le_iff_le.mp hle; omega)
    · intro x hx y hy he
      rw [←Nat.nth_count (Finset.mem_filter.mp hx).2,←Nat.nth_count (Finset.mem_filter.mp hy).2,he]
    · intro j hj
      have hj' : j ≤ i := by simpa using hj
      refine ⟨p j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := pmono.monotone hj'; omega),pp j⟩,?_⟩
      exact Nat.primeCounting'_nth_eq j
    · intro x hx
      simp only [zero_add,p]
      exact (Nat.nth_count (Finset.mem_filter.mp hx).2).symm
  have infl_prime (i : ℕ) : infl (p i) = block 0 (i+1) := by
    unfold infl
    rw [(pp i).factorization,Finsupp.prod_single_index]
    · simpa using primorial_p i
    · simp
  have iterate_block (k t : ℕ) : shift^[k] (block 0 t) = block k t := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,shift_block]
  have sigma_block (k t : ℕ) : ArithmeticFunction.sigma 1 (block k t) =
      ∏ j ∈ range t, (p (k+j)+1) := by
    induction t with
    | zero => simp [block]
    | succ t ih =>
      simp only [block,Finset.prod_range_succ]
      change ArithmeticFunction.sigma 1 (block k t * p (k+t)) = _
      have hcop : Nat.Coprime (p (k+t)) (block k t) := by
        unfold block
        rw [Nat.coprime_prod_right_iff]
        intro j hj
        apply (pp _).coprime_iff_not_dvd.mpr
        intro hd
        have he := (Nat.prime_dvd_prime_iff_eq (pp _) (pp _)).mp hd
        have := pmono.injective he
        simp only [Finset.mem_range] at hj
        omega
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop.symm,ih]
      have hp := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) (pp (k+t))
      simpa [Finset.sum_range_succ,add_comm] using congrArg
        (fun z : ℕ => (∏ j ∈ range t, (p (k+j)+1)) * z) hp
  have rat_eq (k t : ℕ) : rat k t = (ArithmeticFunction.sigma 1 (block k t) : ℚ) / (block k t : ℚ) := by
    rw [sigma_block]
    unfold rat block
    push_cast
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hp : (p (k+j) : ℚ) ≠ 0 := by exact_mod_cast (pp _).ne_zero
    field_simp
  have deficient_block_iff (k t : ℕ) : IsDeficient (block k t) ↔ rat k t < 2 := by
    rw [rat_eq,div_lt_iff₀ (by exact_mod_cast blockpos k t),ArithmeticFunction.sigma_one_apply]
    exact_mod_cast Iff.rfl
  have rat_antitone (t : ℕ) : Antitone fun k => rat k t := by
    intro i j hij
    unfold rat
    apply Finset.prod_le_prod
    · intro k hk; positivity
    · intro k hk
      have hle : p (i+k) ≤ p (j+k) := pmono.monotone (by omega)
      have hp : (0 : ℚ) < p (i+k) := by exact_mod_cast (pp _).pos
      have hp' : (0 : ℚ) < p (j+k) := by exact_mod_cast (pp _).pos
      have hle' : (p (i+k) : ℚ) ≤ p (j+k) := by exact_mod_cast hle
      have hh := one_div_le_one_div_of_le hp hle'
      linarith
  have prime_iter_def (i k : ℕ) :
      IsDeficient (shift^[k] (infl (p i))) ↔ rat k (i+1) < 2 := by
    rw [infl_prime,iterate_block,deficient_block_iff]
  have podd (k : ℕ) (hk : 1 ≤ k) : Odd (p k) := by
    have h : p 0 < p k := pmono (by omega)
    have h0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
    exact (pp k).eq_two_or_odd'.resolve_left (by omega)
  have pgap (k : ℕ) (hk : 1 ≤ k) (j : ℕ) : p k+2*j ≤ p (k+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : p (k+j) < p (k+(j+1)) := pmono (by omega)
      have h1 := podd (k+j) (by omega)
      have h2 := podd (k+(j+1)) (by omega)
      obtain ⟨a,ha⟩ := h1
      obtain ⟨b,hb⟩ := h2
      omega
  have ratpos (k t : ℕ) : 0 < rat k t := Finset.prod_pos fun _ _ => by positivity
  have rat_succ (k t : ℕ) : rat k (t+1) = rat k t * (1+1/(p (k+t) : ℚ)) :=
    Finset.prod_range_succ _ _
  have rat_sq_bound (k t : ℕ) (hk : 1 ≤ k) :
      rat k t ^ 2 ≤ ((p k : ℚ)+2*t-1)/((p k : ℚ)-1) := by
    have hp : (2 : ℚ) ≤ p k := by exact_mod_cast (pp k).two_le
    induction t with
    | zero => simp only [rat,Finset.range_zero,Finset.prod_empty,one_pow,Nat.cast_zero,mul_zero,add_zero]; rw [div_self (by linarith : (p k : ℚ)-1 ≠ 0)]
    | succ t ih =>
      rw [rat_succ,mul_pow]
      have hq : (p k : ℚ)+2*t ≤ p (k+t) := by exact_mod_cast pgap k hk t
      let x : ℚ := p k + 2*t
      have hx : 2 ≤ x := by dsimp [x]; linarith [show (0:ℚ) ≤ t by positivity]
      have hx' : 0 < x-1 := by linarith
      have hn : (1 + 1/(p (k+t) : ℚ)) ^ 2 ≤ (x+1)/(x-1) := by
        have hle : 1/(p (k+t) : ℚ) ≤ 1/x :=
          one_div_le_one_div_of_le (by linarith) hq
        calc
          _ ≤ (1+1/x)^2 := by gcongr
          _ ≤ _ := by
            have hxp : 0 < x := by linarith
            rw [le_div_iff₀ hx']
            field_simp
            nlinarith [sq_nonneg x]
      have hnon : 0 ≤ (x+1)/(x-1) := div_nonneg (by linarith) hx'.le
      calc
        _ ≤ (((p k : ℚ)+2*t-1)/((p k : ℚ)-1))*((x+1)/(x-1)) :=
          mul_le_mul ih hn (sq_nonneg _) (by exact div_nonneg (by linarith [show (0:ℚ) ≤ t by positivity]) (by linarith))
        _ = _ := by
          dsimp [x] at *
          push_cast
          field_simp
          ring

  have rat_cons (k t : ℕ) : rat k (t+1) = (1+1/(p k : ℚ))*rat (k+1) t := by
    unfold rat
    rw [Finset.prod_range_succ']
    simp only [add_zero]
    rw [mul_comm (1+1/(p k : ℚ))]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [show k+(j+1)=k+1+j by omega]
  have shifted_below_two (k t : ℕ) (hk : 1 ≤ k) (ht : 0 < t)
      (hbig : 2 ≤ rat k t) (hsmall : ∀ u < t, rat k u < 2) :
      rat (k+1) t < 2 := by
    have hp : (3 : ℚ) ≤ p k := by
      have h := pmono (show 0 < k by omega)
      have : p 0 = 2 := Nat.nth_prime_zero_eq_two
      exact_mod_cast (show 3 ≤ p k by omega)
    have ht2 : 2 ≤ t := by
      by_contra! hlt
      have ht1 : t=1 := by omega
      subst t
      rw [rat_succ] at hbig
      simp [rat] at hbig
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<3) hp
      simp only [one_div] at h
      linarith
    obtain ⟨u,hu⟩ : ∃ u, t=u+2 := ⟨t-2,by omega⟩
    subst t
    have hlast : 2*p k < p (k+u+1) := by
      by_contra! hle
      have hgap := pgap k hk (u+1)
      rw [show k+(u+1)=k+u+1 by omega] at hgap
      have hlen : 2*(u+1) ≤ p k := by omega
      have hlen' : (2:ℚ)*(u+1) ≤ p k := by exact_mod_cast hlen
      have hsq := rat_sq_bound k (u+2) hk
      rw [le_div_iff₀ (by linarith : (0:ℚ)<p k-1)] at hsq
      push_cast at hsq
      have hsq4 : (4:ℚ) ≤ rat k (u+2)^2 := by nlinarith
      have hb := mul_le_mul_of_nonneg_right hsq4 (show (0:ℚ) ≤ p k-1 by linarith)
      linarith
    have hq : (2:ℚ)*p k+1 ≤ p (k+1+u) := by
      exact_mod_cast (show 2*p k+1 ≤ p (k+1+u) by rwa [show k+1+u=k+u+1 by omega])
    have hq' : (2:ℚ)*p k+1 ≤ p (k+1+(u+1)) := by
      have hh := pmono.monotone (show k+1+u ≤ k+1+(u+1) by omega)
      exact hq.trans (by exact_mod_cast hh)
    let x : ℚ := p k
    let y := 2*x+1
    have hx : 3 ≤ x := hp
    have hy : 0 < y := by dsimp [y]; linarith
    have hq1 := one_div_le_one_div_of_le hy hq
    have hq2 := one_div_le_one_div_of_le hy hq'
    have hnew : (1+1/(p (k+1+u) : ℚ))*(1+1/(p (k+1+(u+1)) : ℚ)) < 1+1/x := by
      calc
        _ ≤ (1+1/y)*(1+1/y) := by gcongr
        _ < _ := by
          dsimp [y]
          field_simp
          nlinarith
    have hprev := hsmall (u+1) (by omega)
    rw [rat_cons] at hprev
    have heq : rat (k+1) (u+2) = rat (k+1) u *
        ((1+1/(p (k+1+u) : ℚ))*(1+1/(p (k+1+(u+1)) : ℚ))) := by
      rw [show u+2=u+1+1 by omega,rat_succ,rat_succ]; ring
    rw [heq]
    calc
      _ < rat (k+1) u * (1+1/x) := mul_lt_mul_of_pos_left hnew (ratpos _ _)
      _ < 2 := by simpa [x,mul_comm] using hprev

  let gprod (k t : ℕ) : ℚ := ∏ j ∈ range t, (p (k+j) : ℚ)/((p (k+j) : ℚ)-1)
  have infl_pos (m : ℕ) : 0 < infl m := by
    unfold infl Finsupp.prod
    exact Finset.prod_pos fun q _ => pow_pos (primorial_pos q) _
  have shift_pos (m : ℕ) : 0 < shift m := by
    unfold shift Finsupp.prod
    exact Finset.prod_pos fun q _ => pow_pos (Nat.prime_nth_prime _).pos _
  have infl_pf_bound {m B : ℕ} (hm : m≠0)
      (h : ∀ q ∈ m.primeFactors, q ≤ B) :
      ∀ q ∈ (infl m).primeFactors, q ≤ B := by
    intro q hq
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    unfold infl at hqd
    rw [Finsupp.prod, Nat.support_factorization,hqp.prime.dvd_finsetProd_iff] at hqd
    obtain ⟨r,hr,hrd⟩ := hqd
    exact (hqp.dvd_primorial_iff.mp (hqp.dvd_of_dvd_pow hrd)).trans (h r hr)
  have shift_pf {m q : ℕ} (hq : q ∈ (shift m).primeFactors) :
      ∃ r ∈ m.primeFactors, q = p (Nat.primeCounting r) := by
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    unfold shift at hqd
    rw [Finsupp.prod,Nat.support_factorization,hqp.prime.dvd_finsetProd_iff] at hqd
    obtain ⟨r,hr,hrd⟩ := hqd
    exact ⟨r,hr,(Nat.prime_dvd_prime_iff_eq hqp (pp _)).mp (hqp.dvd_of_dvd_pow hrd)⟩
  have shifted_support {m B k : ℕ} (hm : m≠0) (h : ∀ q ∈ m.primeFactors, q ≤ B) :
      (shift^[k] (infl m)).primeFactors ⊆ (range (Nat.primeCounting B)).image (fun j => p (k+j)) := by
    induction k with
    | zero =>
      intro q hq
      have hqn := infl_pf_bound hm h q hq
      have hqp := (Nat.mem_primeFactors.mp hq).1
      let j := Nat.count Nat.Prime q
      have hpq : p j = q := Nat.nth_count hqp
      have hj : j < Nat.primeCounting B := by
        have hh := Nat.monotone_primeCounting hqn
        rw [←hpq,pcount] at hh
        omega
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,by simpa using hpq⟩
    | succ k ih =>
      intro q hq
      rw [Function.iterate_succ_apply'] at hq
      obtain ⟨r,hr,hqr⟩ := shift_pf hq
      obtain ⟨j,hj,hjr⟩ := Finset.mem_image.mp (ih hr)
      rw [←hjr,pcount] at hqr
      exact Finset.mem_image.mpr ⟨j,hj,by rw [hqr]; congr 1; omega⟩
  have ratio_geometric (m : ℕ) (hm : m≠0) :
      (ArithmeticFunction.sigma 1 m : ℚ) / m ≤
        ∏ q ∈ m.primeFactors, (q : ℚ)/((q : ℚ)-1) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    rw [show (m : ℚ) = ((∏ q ∈ m.primeFactors, q^m.factorization q : ℕ) : ℚ) from congrArg (fun z : ℕ => (z:ℚ)) (Nat.prod_primeFactors_pow_factorization hm)]
    push_cast
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro q hq; positivity
    · intro q hq
      have hqp := (Nat.mem_primeFactors.mp hq).1
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast hqp.two_le
      simp only [mul_one]
      rw [geom_sum_eq (by linarith : (q:ℚ)≠1)]
      have hqpos : (0:ℚ)<q := by linarith
      rw [div_le_iff₀ (pow_pos hqpos _),div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by linarith : 0 < (q:ℚ)-1)]
      rw [pow_succ]
      linarith
  have deficient_of_bound {m B k : ℕ} (hm : m≠0) (h : ∀ q ∈ m.primeFactors, q ≤ B)
      (hg : gprod k (Nat.primeCounting B)<2) : IsDeficient (shift^[k] (infl m)) := by
    let x := shift^[k] (infl m)
    have hx : 0 < x := by
      dsimp [x]
      cases k with
      | zero => exact infl_pos m
      | succ k => rw [Function.iterate_succ_apply']; exact shift_pos _
    have hle := ratio_geometric x hx.ne'
    have hs := shifted_support (k:=k) hm h
    have hg' : ∏ q ∈ x.primeFactors, (q:ℚ)/((q:ℚ)-1) ≤ gprod k (Nat.primeCounting B) := by
      unfold gprod
      rw [←Finset.prod_image (g:=fun j : ℕ => p (k+j)) (f:=fun q : ℕ => (q:ℚ)/((q:ℚ)-1)) (by
        intro a ha b hb h; have := pmono.injective h; omega)]
      apply Finset.prod_le_prod_of_subset_of_one_le hs
      · intro q hq
        have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
        exact div_nonneg (by linarith) (by linarith)
      · intro q hq _
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
        have hp : (2:ℚ) ≤ p (k+j) := by exact_mod_cast (pp _).two_le
        rw [le_div_iff₀ (by linarith : 0 < (p (k+j):ℚ)-1)]
        linarith
    have hh := (hle.trans hg').trans_lt hg
    rw [div_lt_iff₀ (by exact_mod_cast hx),ArithmeticFunction.sigma_one_apply] at hh
    exact_mod_cast hh
  have composite_pf_bound {m P : ℕ} (hm : 1 ≤ m) (hmp : ¬m.Prime) (hlt : m < P) :
      ∀ q ∈ m.primeFactors, q ≤ P/2 := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨a,ha⟩ := hd
    have ha2 : 2 ≤ a := by
      by_contra! he
      interval_cases a <;> simp_all
    have hh := Nat.mul_le_mul_left q ha2
    omega

  have p_eq {i q : ℕ} (hp : q.Prime) (h : Nat.count Nat.Prime q = i) : p i = q := by
    rw [←h]; exact Nat.nth_count hp
  have p0 : p 0 = 2 := Nat.nth_prime_zero_eq_two
  have p1 : p 1 = 3 := p_eq (by decide) (by decide)
  have p2 : p 2 = 5 := p_eq (by decide) (by decide)
  have p3 : p 3 = 7 := p_eq (by decide) (by decide)
  have p4 : p 4 = 11 := p_eq (by decide) (by decide)
  have p5 : p 5 = 13 := p_eq (by decide) (by decide)
  have rat_strictMono (k : ℕ) : StrictMono (rat k) := by
    apply strictMono_nat_of_lt_succ
    intro t
    rw [rat_succ]
    have hp : (0:ℚ) < p (k+t) := by exact_mod_cast (pp _).pos
    have hq : (1:ℚ) < 1+1/(p (k+t):ℚ) := by linarith [one_div_pos.mpr hp]
    simpa using mul_lt_mul_of_pos_left hq (ratpos k t)
  have rat14 : rat 1 4 < 2 := by
    norm_num [rat,Finset.prod_range_succ,p1,p2,p3,p4]
  have rat15 : 2 ≤ rat 1 5 := by
    norm_num [rat,Finset.prod_range_succ,p1,p2,p3,p4,p5]
  have finite_t (h : 0 < A396829 2 ∧ 2 ≤ rat 1 (A396829 2) ∧
      ∀ u < A396829 2, rat 1 u < 2) : A396829 2 = 5 := by
    obtain ⟨ht,hbig,hsmall⟩ := h
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := (rat_strictMono 1).monotone (show A396829 2 ≤ 4 by omega)
      linarith [rat14]
    · linarith [hsmall 5 hgt,rat15]
  have finite_composite (m : ℕ) (hm : 1 ≤ m) (hmp : ¬m.Prime) (hml : m < 11) :
      IsDeficient (shift (infl m)) := by
    have h2 : shift 2 = 3 := by simpa only [p0,p1,show 0+1=1 by decide] using shift_p 0
    have h3 : shift 3 = 5 := by simpa only [p1,p2,show 1+1=2 by decide] using shift_p 1
    have h5 : shift 5 = 7 := by simpa only [p2,p3,show 2+1=3 by decide] using shift_p 2
    have h12 : shift 12 = 45 := by
      rw [show (12:ℕ)=2*(2*3) by decide,shift_mul (by decide) (by decide),shift_mul (by decide) (by decide),h2,h3]
    have h4 : shift 4 = 9 := by rw [show (4:ℕ)=2*2 by decide,shift_mul (by decide) (by decide),h2]
    have h8 : shift 8 = 27 := by rw [show (8:ℕ)=2*4 by decide,shift_mul (by decide) (by decide),h2,h4]
    have h36 : shift 36 = 225 := by rw [show (36:ℕ)=12*3 by decide,shift_mul (by decide) (by decide),h12,h3]
    have h60 : shift 60 = 315 := by rw [show (60:ℕ)=12*5 by decide,shift_mul (by decide) (by decide),h12,h5]
    have h1 : shift 1 = 1 := by simp [shift]
    have infl_mul' {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : infl (x*y) = infl x * infl y := by
      unfold infl
      rw [Nat.factorization_mul hx hy,Finsupp.prod_add_index']
      · intro a; simp
      · intro a b c; exact pow_add _ _ _
    have i1 : infl 1 = 1 := by simp [infl]
    have i2 : infl 2 = 2 := by
      simpa [p0,block,Finset.prod_range_succ] using infl_prime 0
    have i3 : infl 3 = 6 := by
      simpa [p0,p1,block,Finset.prod_range_succ,show 0+1=1 by decide] using infl_prime 1
    have i5 : infl 5 = 30 := by
      simpa [p0,p1,p2,block,Finset.prod_range_succ,show 0+1=1 by decide,show 0+2=2 by decide] using infl_prime 2
    have i4 : infl 4 = 4 := by rw [show (4:ℕ)=2*2 by decide,infl_mul' (by decide) (by decide),i2]
    have i6 : infl 6 = 12 := by rw [show (6:ℕ)=2*3 by decide,infl_mul' (by decide) (by decide),i2,i3]
    have i8 : infl 8 = 8 := by rw [show (8:ℕ)=2*4 by decide,infl_mul' (by decide) (by decide),i2,i4]
    have i9 : infl 9 = 36 := by rw [show (9:ℕ)=3*3 by decide,infl_mul' (by decide) (by decide),i3]
    have i10 : infl 10 = 60 := by rw [show (10:ℕ)=2*5 by decide,infl_mul' (by decide) (by decide),i2,i5]
    interval_cases m <;> norm_num at hmp
    · rw [i1,h1]; unfold IsDeficient; decide
    · rw [i4,h4]; unfold IsDeficient; decide
    · rw [i6,h12]; unfold IsDeficient; decide
    · rw [i8,h8]; unfold IsDeficient; decide
    · rw [i9,h36]; unfold IsDeficient; decide
    · rw [i10,h60]; unfold IsDeficient; decide

  have main_bridge
      (h1 : ∀ n : ℕ, 2 ≤ n →
        0 < A396829 n ∧ 2 ≤ rat (n-1) (A396829 n) ∧
        ∀ u < A396829 n, rat (n-1) u < 2)
      (h2 : ∀ n : ℕ, 2 ≤ n → rat n (A396829 n) < 2)
      (h3 : ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → ¬m.Prime → m < p (A396829 n-1) →
        IsDeficient (shift^[n-1] (infl m))) :
      ∀ n : ℕ, 2 ≤ n → a n = p (A396829 n-1) := by
    intro n hn
    let t := A396829 n
    obtain ⟨ht,hbig,hsmall⟩ := h1 n hn
    have ht' : (t-1)+1=t := by omega
    have hhit : IsDeficient (shift^[n] (infl (p (t-1)))) := by
      rw [prime_iter_def,ht']
      exact h2 n hn
    have hleast : A337474 (p (t-1)) = n := by
      unfold A337474
      have hmem : n ∈ {k | IsDeficient (shift^[k] (infl (p (t-1))))} := hhit
      have hs := Nat.sInf_mem ⟨n,hmem⟩
      have hle := Nat.sInf_le hmem
      refine le_antisymm hle ?_
      by_contra! hlt
      change IsDeficient (shift^[sInf {k | IsDeficient (shift^[k] (infl (p (t-1))))}] (infl (p (t-1)))) at hs
      rw [prime_iter_def,ht'] at hs
      have hh := rat_antitone t (show sInf {k | IsDeficient (shift^[k] (infl (p (t-1))))} ≤ n-1 by omega)
      change 2 ≤ rat (n-1) t at hbig
      linarith
    unfold a
    have hmem : p (t-1) ∈ {m | 1 ≤ m ∧ A337474 m = n} := ⟨(pp _).pos,hleast⟩
    have hs := Nat.sInf_mem ⟨_,hmem⟩
    have hle := Nat.sInf_le hmem
    refine le_antisymm hle ?_
    by_contra! hlt
    let m := sInf {m | 1 ≤ m ∧ A337474 m = n}
    change 1 ≤ m ∧ A337474 m = n at hs
    change m < p (t-1) at hlt
    have hd : IsDeficient (shift^[n-1] (infl m)) := by
      by_cases hp : m.Prime
      · let i := Nat.count Nat.Prime m
        have hpi : p i = m := Nat.nth_count hp
        have hlt' : i < t-1 := pmono.lt_iff_lt.mp (hpi ▸ hlt)
        rw [←hpi,prime_iter_def]
        exact hsmall (i+1) (by omega)
      · exact h3 n m hn hs.1 hp hlt
    have hle' : A337474 m ≤ n-1 := Nat.sInf_le hd
    omega
  refine main_bridge h1 ?_ ?_
  · intro n hn
    obtain ⟨ht,hbig,hsmall⟩ := h1 n hn
    have hh := shifted_below_two (n-1) (A396829 n) (by omega) ht hbig hsmall
    rwa [show n-1+1=n by omega] at hh
  · intro n m hn hm hmp hlt
    by_cases h : n=2
    · subst n
      have ht := finite_t (h1 2 (by decide))
      rw [ht] at hlt
      change m < p 4 at hlt
      rw [p4] at hlt
      simpa using finite_composite m hm hmp hlt
    · exact deficient_of_bound (k:=n-1) (by omega) (composite_pf_bound hm hmp hlt)
        (h2 n (by omega))

end OMA.R_oeis_a337476_R1
