import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1
-- Credit: @para1lel

/- Least prime factors in the fourfold case and four forced factors of the twelfth Fermat number. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1

private def weight (p : ℕ) : ℚ := 1+5/(p:ℚ)

private lemma lower {p b : ℕ} (hp : 0 < p) (hb : p ≤ b) : weight b ≤ weight p := by
  have h : (0 : ℚ) < p := by exact_mod_cast hp
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) h (by exact_mod_cast hb)) _

private lemma binary {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2^padicValNat 2 n+1) :
    p ∣ n := by
  have h2 : 2 ∣ n := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn.2.ne').mpr
      (by rw [Nat.factorization_def n Nat.prime_two]; exact ha)
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have h : p ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    refine dvd_trans ?_ (dvd_prod_of_mem _ hmem)
    simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm] using hd
  exact (hp.dvd_mul.mp h).resolve_left (fun h' => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'))

/-- The factor from 5 already accounts for the only available factor of 3. -/
private lemma repeated {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (ns : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 25000 → ¬r^2 ∣ n)
    (pr : p.Prime) (hp : p ∣ n) (ne : p ≠ 5) (hm : p%3 = 2) : p^2 ∣ n := by
  by_contra h
  have once (r : ℕ) (hr : r.Prime) (hd : r ∣ n) (hs : ¬r^2 ∣ n) : n.factorization r = 1 := by
    have := hr.factorization_pos_of_dvd hn.2.ne' hd
    have := mt (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
    omega
  let f := fun r => 1+r^n.factorization r
  have m5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩
  have mp := Nat.mem_primeFactors.mpr ⟨pr,hp,hn.2.ne'⟩
  have h6 : f 5 = 6 := by
    rw [show f 5 = 1+5^n.factorization 5 from rfl,once 5 Nat.prime_five h5 (ns 5 (by decide) (by decide) (by decide))]
    decide
  have h3 : 3 ∣ f p := by simp only [f,once p pr hp h,pow_one]; omega
  obtain ⟨k,hk⟩ := h3.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨ne,mp⟩ : p ∈ n.primeFactors.erase 5))
  have he := prod_erase_mul n.primeFactors f m5
  have ht : n.primeFactors.prod f = 2*n := prod_eq_two_mul hn
  rw [h6,hk,ht] at he
  exact ns 3 (by decide) (by decide) (by decide) ⟨k,by nlinarith only [he]⟩

/-- Only 52 candidates have the required residue and size. In each case either
z or 4z-1 has a small prime divisor. -/
private lemma distinct {z q : ℕ} (hz : z.Prime) (hq : q.Prime) (lo : 25000 ≤ z)
    (hi : q < 126943) (hm : z%3 = 2) (he : q+1 = 4*z) : z%128 ≠ 1 := by
  intro h
  let test := fun k : ℕ => decide ((128*k+1)%3 = 2 ∧
    (128*k+1).Coprime (Nat.factorial 180) ∧ (512*k+3).Coprime (Nat.factorial 360))
  have cert : (List.range' 196 52).filter test = [] := by decide +kernel
  have hmem : z/128 ∈ (List.range' 196 52).filter test := by
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ?_,decide_eq_true ?_⟩
    · clear hm; omega
    · rw [show 128*(z/128)+1 = z by omega,show 512*(z/128)+3 = q by omega]
      exact ⟨hm,hz.coprime_factorial_of_lt (by omega),hq.coprime_factorial_of_lt (by omega)⟩
  rw [cert] at hmem
  exact List.not_mem_nil hmem

private def four : Finset ℕ := {114689,26017793,63766529,190274191361}

/-- All prime divisors of the twelfth Fermat number are 1 modulo 8192.
Only 53 potential divisors must therefore be tested even for the largest number. -/
private lemma four_factors (p : ℕ) (hp : p ∈ four) :
    p.Prime ∧ 5 < p ∧ p%3 = 2 ∧ p ∣ 2^4096+1 := by
  have cert : ∀ r ∈ four, 5 < r ∧ r ≤ 190274191361 ∧ r%3 = 2 ∧ r ∣ 2^4096+1 ∧
      ∀ k ∈ List.range' 1 53, (k*8192+1)^2 ≤ r → ¬ k*8192+1 ∣ r := by decide +kernel
  obtain ⟨hl,hu,hm,hd,hn⟩ := cert p hp
  refine ⟨?_,hl,hm,hd⟩
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega) bad
  have hf := Nat.minFac_prime (by omega : p ≠ 1)
  have df : p.minFac ∣ 2^4096+1 := (Nat.minFac_dvd p).trans hd
  have ne : p.minFac ≠ 2 := by
    intro e
    rw [e] at df
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 2 (by decide : 4096 ≠ 0))).mpr df)
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (a := 2) (n := 12) hf ne df
  change p.minFac = k*8192+1 at hk
  have ub : p.minFac < 54*8192+1 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 2
    omega
  apply hn k (List.mem_range'_1.mpr (by have := hf.two_le; omega))
  · rwa [← hk]
  · rw [← hk]; exact Nat.minFac_dvd p

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro n S q z hn hs hl thin h5 a ha small window hq hq' mz hi shape
  have lo := hl z mz
  have hz := ((hs z).mp mz).1
  have budget (T : Finset ℕ) (sub : T ⊆ S) : T.prod weight ≤ 5001/5000 := by
    apply (prod_le_prod_of_subset_of_one_le (f := weight) sub (fun p _ => by unfold weight; positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans
    exact thin
  have ns (r : ℕ) (pr : r.Prime) (ne : r ≠ 2) (lt : r < 25000) : ¬r^2 ∣ n :=
    fun h => lt.not_ge (hl r ((hs r).mpr ⟨pr,ne,h⟩))
  constructor
  · intro link h64
    let p := (2^a+1).minFac
    change 117818 ≤ p
    by_contra! hlt
    have hp : p.Prime := Nat.minFac_prime (by have := Nat.two_pow_pos a; omega)
    have hd : p ∣ 2^a+1 := Nat.minFac_dvd _
    have ne : p ≠ 2 := by
      intro e
      rw [e] at hd
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 2 ha.ne')).mpr hd)
    have hm : p%128 = 1 := by
      obtain ⟨k,hk⟩ := h64
      have hf : p ∣ (2^k)^(2^6)+1 := by rw [← pow_mul,show k*2^6 = a by omega]; exact hd
      obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp ne hf
      change p = j*128+1 at hj
      omega
    have mp : p ∈ S := by
      apply (hs p).mpr
      refine ⟨hp,ne,?_⟩
      have hpn := binary hn ha hp ne hd
      by_contra h
      by_cases le : p ≤ 19423
      · have := small p hp hpn h (by omega)
        simp only [mem_insert,mem_singleton] at this
        omega
      · have := window p ⟨⟨by omega,hp,hpn,h⟩,by omega⟩
        omega
    have diff : z ≠ p := fun e => distinct hz hq lo hq' (by omega) link (e.symm ▸ hm)
    have hb := budget {z,p} (insert_subset mz (singleton_subset_iff.mpr mp))
    rw [prod_pair diff] at hb
    have h₁ := lower hz.pos (by omega : z ≤ 31735)
    have h₂ := lower hp.pos (by omega : p ≤ 117817)
    have bad := (mul_le_mul h₁ h₂ (by unfold weight; positivity) (by unfold weight; positivity)).trans hb
    norm_num [weight] at bad
  · intro b odd hab
    have hd : 2^4096+1 ∣ 2^a+1 := by
      rw [hab,pow_mul]
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^4096) 1
    have sub : four ⊆ S := by
      intro p h
      obtain ⟨pr,lt,hm,dp⟩ := four_factors p h
      have hpn := binary hn ha pr (by omega) (dp.trans hd)
      exact (hs p).mpr ⟨pr,by omega,repeated hn h5 ns pr hpn (by omega) hm⟩
    have nz : z ∉ four := by simp only [four,mem_insert,mem_singleton]; omega
    have hb := budget (insert z four) (insert_subset mz sub)
    rw [prod_insert nz] at hb
    have bound : 32026 ≤ z := by
      by_contra! h
      have bad := (mul_le_mul_of_nonneg_right (lower hz.pos (by omega : z ≤ 32025))
        (prod_nonneg (s := four) (f := weight) (fun _ _ => by unfold weight; positivity))).trans hb
      norm_num [four,weight] at bad
    exact ⟨bound,by omega,sub⟩
