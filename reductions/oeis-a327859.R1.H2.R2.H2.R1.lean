import OMAReductions.R_oeis_a327859_R1_H2_R2

-- Reduction oeis-a327859.R1.H2.R2.H2.R1 of step oeis-a327859.R1.H2.R2.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a327859_R1_H2_R2_H2_R1

open Finset
open OMA.S_oeis_a327859 Finset

lemma enlarge (a : ℕ) (S : Finset ℕ) (h : a.primeFactors ⊆ S) :
    arithDeriv a = ∑ p ∈ S, a/p * a.factorization p := by
  apply sum_subset h
  intro p _ hn
  have he : a.factorization p = 0 := by
    by_contra he
    exact hn (by simpa using (Finsupp.mem_support_iff.mpr he))
  rw [he,mul_zero]

lemma derivative_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    arithDeriv (a*b) = b*arithDeriv a + a*arithDeriv b := by
  let S := (a*b).primeFactors
  rw [enlarge a S (Nat.primeFactors_mono (dvd_mul_right a b) (by positivity)),
      enlarge b S (Nat.primeFactors_mono (dvd_mul_left b a) (by positivity)),mul_sum,mul_sum,
      ←sum_add_distrib]
  unfold arithDeriv
  apply sum_congr rfl
  intro p hp
  have aux (x y : ℕ) :
      (x*y)/p*x.factorization p = y*(x/p*x.factorization p) := by
    by_cases h : p ∣ x
    · rw [mul_comm x y,Nat.mul_div_assoc _ h,mul_assoc]
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,mul_add,aux a b,mul_comm a b,aux b a]

-- The following two support facts are from @ilpoli in the parent reduction.
theorem arithDeriv_pos {n : ℕ} (hn : 1 < n) : 0 < arithDeriv n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  have hpq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
  have he : 0 < n.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp (by simpa using hpd)
  unfold arithDeriv
  exact (Nat.mul_pos hpq he).trans_le
    (Finset.single_le_sum (f := fun q ↦ n / q * n.factorization q)
      (fun q _ ↦ Nat.zero_le _) hmem)

theorem pow_dvd_derivative {n p e : ℕ} (hp : p.Prime) (hd : p ^ (e + 1) ∣ n) :
    p ^ e ∣ arithDeriv n := by
  unfold arithDeriv
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hprod : q * p ^ e ∣ n := by
    by_cases h : q = p
    · subst q
      simpa only [pow_succ'] using hd
    · have hcop := ((Nat.coprime_primes hqp hp).mpr h).pow_right e
      exact hcop.mul_dvd_of_dvd_of_dvd hqd ((pow_dvd_pow p (by omega : e ≤ e + 1)).trans hd)
  exact dvd_mul_of_dvd_left ((Nat.dvd_div_iff_mul_dvd hqd).mpr hprod) _

open OMA.S_oeis_a327859

lemma shared {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n)
    (he : p ∣ arithDeriv n) : p^2 ∣ n := by
  obtain ⟨m,rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have h : arithDeriv p = 1 := by
    simp [arithDeriv,hp.primeFactors,hp.factorization_self,Nat.div_self hp.pos]
  rw [derivative_mul hp.pos hm,h,mul_one] at he
  rw [sq]
  exact mul_dvd_mul (dvd_refl _) ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr he)

lemma full_power {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p^2 ∣ n) :
    p^n.factorization p ∣ n.gcd (arithDeriv n ^ 2) := by
  have h := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
  have hu : p^(n.factorization p - 1) ∣ arithDeriv n :=
    pow_dvd_derivative hp ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega))
  refine Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl) ?_
  exact (pow_dvd_pow p (show n.factorization p ≤ (n.factorization p-1)*2 by omega)).trans
    (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hu _)

lemma core {n : ℕ} (hn : 0 < n) (hs : ¬Squarefree n) :
    let R := n.gcd (arithDeriv n ^ 2)
    1 < R ∧ (∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R) ∧ ¬Squarefree R := by
  let R := n.gcd (arithDeriv n ^ 2)
  have hpow (p : ℕ) (hp : p.Prime) (hd : p ∣ R) : p^2 ∣ R := by
    have h := shared hn hp (hd.trans (Nat.gcd_dvd_left _ _))
      (hp.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_right _ _)))
    exact Nat.dvd_gcd h (pow_dvd_pow_of_dvd (pow_dvd_derivative hp (e := 1) h
      |> fun d => by simpa using d) _)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hp2⟩ := hs
  rw [←sq] at hp2
  have hd : p ∣ R := Nat.dvd_gcd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2)
    (dvd_pow (show p ∣ arithDeriv n by simpa using pow_dvd_derivative hp (e := 1) hp2) (by decide))
  have hr := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left n (arithDeriv n ^ 2)) hn
  refine ⟨hp.one_lt.trans_le (Nat.le_of_dvd hr hd),hpow,?_⟩
  exact fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (by rw [←sq];exact hpow p hp hd)

lemma tail {n K b : ℕ} (hn : 0 < n) (h : n=K*b)
    (hd : n.gcd (arithDeriv n ^ 2) ∣ K) :
    Squarefree b ∧ b.Coprime K ∧ b.Coprime (arithDeriv n) := by
  have hk : 0 < K := Nat.pos_of_mul_pos_right (h ▸ hn : 0 < K*b)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (h ▸ hn : 0 < K*b)
  have simple (p : ℕ) (hp : p.Prime) (hpb : p ∣ b) (he : p^2 ∣ n) : False := by
    have h1 := (hp.pow_dvd_iff_le_factorization hk.ne').mp ((full_power hn hp he).trans hd)
    have h2 := hp.factorization_pos_of_dvd hb.ne' hpb
    rw [h,Nat.factorization_mul hk.ne' hb.ne',Finsupp.add_apply] at h1
    omega
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩
  · intro p hp h2
    exact simple p hp ((dvd_mul_right _ _).trans h2) (by rw [h,sq];exact dvd_mul_of_dvd_right h2 _)
  · intro p hp hpb hpk
    exact simple p hp hpb (by rw [h,sq];exact mul_dvd_mul hpk hpb)
  · intro p hp hpb he
    exact simple p hp hpb (shared hn hp (by rw [h];exact dvd_mul_of_dvd_right hpb _) he)

open OMA.S_oeis_a327859

lemma recover {K b : ℕ} (hk : 1 < K) (hb : 1 < b) (hs : Squarefree b)
    (hc : b.Coprime K) (he : b.Coprime (arithDeriv (K*b))) :
    let D := arithDeriv (K*b)
    ∃ c ∈ Finset.Icc 1 (D/K),
      let q := (D - K*c) / arithDeriv (K*c)
      q.Prime ∧ b = c*q ∧ Squarefree (c*q) ∧ (c*q).Coprime K ∧
        (c*q).Coprime D ∧ c*q ≤ D / arithDeriv K ∧
        D % K = (c*q*arithDeriv K) % K ∧ D=K*c+q*arithDeriv (K*c) := by
  obtain ⟨q,hq,c,eq⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  rw [mul_comm] at eq
  have hcp : 0 < c := by by_contra! h;rw [show c=0 by omega,zero_mul] at eq;omega
  have h1 : 1 < K*c := hk.trans_le (Nat.le_mul_of_pos_right _ hcp)
  have h2 : arithDeriv q = 1 := by
    simp [arithDeriv,hq.primeFactors,hq.factorization_self,Nat.div_self hq.pos]
  have hf : arithDeriv (K*b)=K*c+q*arithDeriv (K*c) := by
    rw [eq,←mul_assoc,derivative_mul (by omega) hq.pos,h2,mul_one,add_comm]
  have hr : (arithDeriv (K*b)-K*c)/arithDeriv (K*c)=q := by
    rw [hf,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (arithDeriv_pos h1)]
  refine ⟨c,Finset.mem_Icc.mpr ⟨hcp,(Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [mul_comm,hf];omega)⟩,?_⟩
  dsimp only
  rw [hr,←eq]
  refine ⟨hq,rfl,hs,hc,he,?_,?_,hf⟩
  · rw [Nat.le_div_iff_mul_le (arithDeriv_pos hk),derivative_mul (by omega) (by omega)]
    omega
  · rw [derivative_mul (by omega) (by omega),Nat.add_mul_mod_self_left]

open OMA.S_oeis_a327859
open OMA.R_oeis_a327859_R1_H2_R2

-- Express the parent's recursive primorial places as ordinary finite products.
lemma transfer (h : OMA.R_oeis_a327859_R1_H2_R2.H2) {n : ℕ}
    (hn : 447 < n) (hs : ¬Squarefree n) (he : 2 ∣ arithDeriv n)
    (ha : a n ∣ n) (F : ℕ → ℕ → ℕ)
    (first : ∃ j : ℕ, let p := Nat.nth Nat.Prime j
      n.factorization p = 1 ∧
      arithDeriv n % (F 0 j * p) = F 0 j ∧
      (n / p) % p = F 0 j % p ∧
      (∀ i < j, (Nat.nth Nat.Prime i) ∣ arithDeriv n) ∧
      ∃ k : ℕ, j < k ∧ (Nat.nth Nat.Prime k) ∣ n)
    (high : ∀ k, F 0 k ≤ arithDeriv n → ∃ i, k ≤ i ∧ (Nat.nth Nat.Prime i) ∣ n)
    (hz : ∀ k, F k 0 = 1) (hu : ∀ k i, F k (i+1) = Nat.nth Nat.Prime k * F (k+1) i) :
    False := by
  have succ (k i : ℕ) : F k (i+1) = F k i * Nat.nth Nat.Prime (k+i) := by
    induction i generalizing k with
    | zero => simp [hu,hz]
    | succ i ih =>
      rw [hu,ih (k+1),hu,mul_assoc,show k+(i+1)=k+1+i by omega]
  have eq (j : ℕ) : F 0 j = ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i := by
    induction j with
    | zero => simp [hz]
    | succ j ih => rw [succ,zero_add,Finset.prod_range_succ,ih]
  obtain ⟨j,hf,hm,hq,hl,hh⟩ := first
  have hj : 0 < j := by
    by_contra! hj
    rw [show j=0 by omega,hz,one_mul,Nat.nth_prime_zero_eq_two,Nat.mod_eq_zero_of_dvd he] at hm
    contradiction
  rw [eq] at hm hq
  refine h n j hn hs hj hf hm hq hl hh (fun k hk => high k ?_) ha
  rwa [eq]

lemma even_case (h : OMA.R_oeis_a327859_R1_H2_R2.H2) {n : ℕ}
    (hn : 447 < n) (hs : ¬Squarefree n) (he : 2 ∣ arithDeriv n)
    (ha : a n ∣ n) : False :=
  transfer h hn hs he ha _ (first_digit_conditions (by omega) ha)
    (fun k => large_input_prime (k := k) ha) (fun _ => rfl) (fun _ _ => rfl)

open OMA.S_oeis_a327859

/-- No extra prime beyond the required primes and repeated prime powers. -/
def H1 : Prop := ∀ D : ℕ, 0 < D → 2 ∣ D → ∀ R ∈ (D^2).divisors, 1 < R →
    (∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R) →
    let K := Nat.lcm (primExp D) R
    447 < K → arithDeriv K ≠ D

/-- With extra primes, strip one simple prime and recover it by division. -/
def H2 : Prop := ∀ D : ℕ, 0 < D → 2 ∣ D → ∀ R ∈ (D^2).divisors, 1 < R →
    (∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R) →
    let K := Nat.lcm (primExp D) R
    ∀ c ∈ Finset.Icc 1 (D/K),
      let q := (D-K*c)/arithDeriv (K*c)
      q.Prime → Squarefree (c*q) → (c*q).Coprime K → (c*q).Coprime D →
      c*q ≤ D / arithDeriv K → D % K = (c*q*arithDeriv K) % K →
      447 < K*(c*q) → D ≠ K*c+q*arithDeriv (K*c)

lemma backwards (h : OMA.R_oeis_a327859_R1_H2_R2.H2) {n D R : ℕ}
    (he : 2 ∣ D) (hr : 1 < R)
    (hs : ∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R)
    (hk : Nat.lcm (primExp D) R ∣ n) (hn : 447 < n) (hd : arithDeriv n = D) : False := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd (show R ≠ 1 by omega)
  refine even_case h hn ?_ (by rwa [hd]) ?_
  · intro sf
    apply Nat.squarefree_iff_prime_squarefree.mp sf p hp
    rw [←sq]
    exact (hs p hp hpr).trans ((Nat.dvd_lcm_right _ _).trans hk)
  · unfold a
    rw [hd]
    exact (Nat.dvd_lcm_left _ _).trans hk

theorem necessary (h : OMA.R_oeis_a327859_R1_H2_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro D _ he R _ hr hs K hn hd
    exact backwards h he hr hs (dvd_refl K) hn hd
  · intro D hD he R _ hr hs K c _ q hq _ _ _ _ _ hn hd
    apply backwards h he hr hs (dvd_mul_right K (c*q)) hn
    have hu : 0 < K*c := Nat.pos_of_mul_pos_right (by rw [mul_assoc];omega : 0 < K*c*q)
    have h1 : arithDeriv q = 1 := by
      simp [arithDeriv,hq.primeFactors,hq.factorization_self,Nat.div_self hq.pos]
    rw [←mul_assoc,derivative_mul hu hq.pos,h1,mul_one,add_comm]
    exact hd.symm

theorem main : H1 → H2 → OMA.R_oeis_a327859_R1_H2_R2.H2 := by
  intro h₁ h₂ n j hn hs hj p P _ _ _ small _ _ ha
  let D := arithDeriv n
  let R := n.gcd (D^2)
  let K := Nat.lcm (primExp D) R
  have hd : 0 < D := arithDeriv_pos (by omega)
  have he : 2 ∣ D := by simpa [Nat.nth_prime_zero_eq_two] using small 0 hj
  obtain ⟨hr,hpow,_⟩ := core (by omega : 0 < n) hs
  have hR : R ∈ (D^2).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by positivity⟩
  have hk : K ∣ n := Nat.lcm_dvd ha (Nat.gcd_dvd_left _ _)
  have hk0 : 0 < K := Nat.pos_of_dvd_of_pos hk (by omega)
  have hk1 : 1 < K := hr.trans_le (Nat.le_of_dvd hk0 (Nat.dvd_lcm_right _ _))
  obtain ⟨b,eq⟩ := hk
  have hb : 0 < b := Nat.pos_of_mul_pos_left (by rw [←eq];omega : 0 < K*b)
  have eD : arithDeriv (K*b) = D := congrArg arithDeriv eq.symm
  by_cases hb1 : b=1
  · rw [hb1,mul_one] at eq eD
    exact h₁ D hd he R hR hr hpow (show 447 < K by rwa [←eq]) eD
  obtain ⟨sf,hc,hbD⟩ := tail (by omega : 0 < n) eq (Nat.dvd_lcm_right _ _)
  rw [eq] at hbD
  have hrec := recover hk1 (by omega : 1 < b) sf hc hbD
  rw [eD] at hrec
  obtain ⟨c,hcm,hq,heq,hf,hc',hco,hle,hmod,hit⟩ := hrec
  let q := (D-K*c)/arithDeriv (K*c)
  exact h₂ D hd he R hR hr hpow c hcm hq hf hc' hco hle hmod
    (show 447 < K*(c*q) by rw [←heq,←eq];exact hn) hit

end OMA.R_oeis_a327859_R1_H2_R2_H2_R1
