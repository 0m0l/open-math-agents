import FormalConjectures.Wikipedia.AgohGiuga
open Finset ZMod

   
                                        

                                     
                                                                                           
                                       
                                                                           
                                                         
                                                                         
                                                                                                
                                                                                              
                                         
                                                                        
                                                                                            
                             
  

                                                     
                                                                                                                        
                                                    

namespace AgohGiugaStrongProof

open AgohGiuga
open scoped Nat

private lemma zz1 {n m : ℕ} (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hm]
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hm⟩

private lemma zz2 {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∣ n / p - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hdvd1 : p ∣ n / p - 1 := h p hmem
  rcases hpp with ⟨k, hk⟩
  have hdiv : n / p = p * k := by
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hdvd2 : p ∣ n / p := ⟨k, hdiv⟩
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos
  have h1 : p ∣ 1 := by
    have hadd : n / p - 1 + 1 = n / p := Nat.sub_add_cancel hge1
    exact (Nat.dvd_add_right hdvd1).mp (hadd.symm ▸ hdvd2)
  exact hp.not_dvd_one h1

private lemma zz3 (q d k : ℕ) :
    ((∑ i ∈ range (q * d), i ^ k : ℕ) : ZMod d) =
      (q : ZMod d) * ∑ r ∈ range d, (r : ZMod d) ^ k := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [add_mul, one_mul, sum_range_add, Nat.cast_add, ih]
    have hblock : ((∑ r ∈ range d, (q * d + r) ^ k : ℕ) : ZMod d) =
        ∑ r ∈ range d, (r : ZMod d) ^ k := by
      push_cast
      refine sum_congr rfl λ r _ ↦ ?_
      simp
    rw [hblock]
    push_cast
    ring

private lemma zz4 {n k : ℕ} (hk : 0 < k) :
    ∑ i ∈ Ioo 0 n, i ^ k = ∑ i ∈ range n, i ^ k := by
  by_cases hn : n = 0
  · subst hn; simp
  have qb : range n = insert 0 (Ioo 0 n) := by
    ext x
    simp only [mem_range, mem_insert, mem_Ioo]
    omega
  rw [qb, sum_insert (by simp), zero_pow hk.ne', zero_add]

private lemma zz5 {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ r ∈ range p, (r : ZMod p) ^ k = if p - 1 ∣ k then -1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have qb : ∑ r ∈ range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
    refine sum_nbij (λ r : ℕ ↦ (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro r _
      exact mem_univ _
    · intro r1 hr1 r2 hr2 heq
      have hval := congr_arg ZMod.val heq
      rwa [val_natCast_of_lt (mem_range.mp hr1),
        val_natCast_of_lt (mem_range.mp hr2)] at hval
    · intro x _
      exact ⟨x.val, mem_range.mpr (val_lt x), natCast_zmod_val x⟩
    · intro _ _
      rfl
  rw [qb]
  let qa : (ZMod p)ˣ ↪ ZMod p := ⟨λ x ↦ x, Units.val_injective⟩
  have himage : univ.map qa = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk,
      true_and, mem_sdiff, mem_singleton, qa] using! isUnit_iff_ne_zero
  calc
    _ = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
      rw [← sum_sdiff (subset_univ {(0 : ZMod p)}),
        sum_singleton, zero_pow hk.ne', add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ k : ZMod p) := by
      simp [qa, ← himage, sum_map]
    _ = _ := by simpa using FiniteField.sum_pow_units (ZMod p) k

private lemma zz6 {n : ℕ} (hn : n.Composite) :
    (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  have hn1 : 1 < n := hn.1
  have hn0 : n ≠ 0 := by omega
  have qc : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have hS_ge1 : 1 ≤ S := by
    rcases Nat.nonempty_primeFactors.mpr hn1 with ⟨p0, hp0⟩
    have h1 : 1 ≤ n / p0 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp0))
      (Nat.prime_of_mem_primeFactors hp0).pos
    exact le_trans h1 (single_le_sum (f := λ p ↦ n / p) (λ _ _ ↦ Nat.zero_le _) hp0)
  have qd : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n) = ((S - 1 : ℕ) : ℚ) := by
    rw [mul_sub, mul_sum, mul_one_div_cancel qc, Nat.cast_sub hS_ge1, Nat.cast_one]
    congr 1
    push_cast [S]
    refine sum_congr rfl λ p hp ↦ ?_
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hmul : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hpn
    rw [mul_one_div, div_eq_iff hp_ne]
    exact hmul.symm
  have qe : (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔ n ∣ S - 1 := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hq : ((S - 1 : ℕ) : ℚ) = ((n * m : ℕ) : ℚ) := by
        rw [← qd, hm, Nat.cast_mul]
      exact Nat.cast_injective hq
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      apply mul_left_cancel₀ qc
      rw [qd, hm, Nat.cast_mul]
  have qf : ∀ p ∈ n.primeFactors, p ∣ S - 1 ↔ p ∣ n / p - 1 := by
    intro p hp
    have qg : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) qg.pos
    have hsplit : S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (add_sum_erase n.primeFactors (λ q ↦ n / q) hp).symm
    have hsub_eq : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      omega
    have qh : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
      refine dvd_sum λ q hq ↦ ?_
      rcases mem_erase.mp hq with ⟨hqp, hq_mem⟩
      have qi : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
      have hcop : Nat.Coprime p q := (Nat.coprime_primes qg qi).mpr (Ne.symm hqp)
      have hmul : p ∣ (n / q) * q := by rwa [Nat.div_mul_cancel hqn]
      exact hcop.dvd_of_dvd_mul_right hmul
    rw [hsub_eq, Nat.dvd_add_left qh]
  rw [qe]
  constructor
  · intro hdvd
    have hall : ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := λ p hp ↦
      (qf p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd)
    exact ⟨zz2 hn0 hall, hall⟩
  · rintro ⟨hsq, hall⟩
    exact zz1 hsq λ p hp ↦
      (qf p hp).mpr (hall p hp)

private lemma zz7 {a : ℕ} (ha : a.Composite) :
    IsStrongGiuga a ↔ Squarefree a ∧ ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
  have ha1 : 1 < a := ha.1
  have ha0 : a ≠ 0 := by omega
  have qj : 0 < a - 1 := by omega
  have qk : ∀ p ∈ a.primeFactors,
      p ∣ 1 + ∑ i ∈ Ioo 0 a, i ^ (a - 1) ↔ (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    rw [zz4 qj, ← natCast_eq_zero_iff]
    have ql : ((∑ i ∈ range a, i ^ (a - 1) : ℕ) : ZMod p) =
        ((a / p : ℕ) : ZMod p) * ∑ r ∈ range p, (r : ZMod p) ^ (a - 1) := by
      have h := zz3 (a / p) p (a - 1)
      rwa [Nat.div_mul_cancel hpa] at h
    rw [Nat.cast_add, Nat.cast_one, ql]
    by_cases hdvd : p - 1 ∣ a - 1
    · rw [zz5 hp qj, if_pos hdvd, mul_neg_one,
        ← natCast_eq_zero_iff (a / p - 1) p, Nat.cast_sub hge1, Nat.cast_one]
      constructor
      · intro h
        exact ⟨hdvd, by linear_combination -h⟩
      · rintro ⟨_, h⟩
        linear_combination -h
    · rw [zz5 hp qj, if_neg hdvd, mul_zero, add_zero]
      exact ⟨λ h ↦ absurd h one_ne_zero, λ h ↦ absurd h.1 hdvd⟩
  constructor
  · rintro ⟨_, hdvd⟩
    have hall : ∀ p ∈ a.primeFactors, (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := λ p hp ↦
      (qk p hp).mp (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd)
    exact ⟨zz2 ha0 λ p hp ↦ (hall p hp).2, hall⟩
  · rintro ⟨hsq, hall⟩
    refine ⟨ha, zz1 hsq λ p hp ↦ ?_⟩
    exact (qk p hp).mpr (hall p hp)

end AgohGiugaStrongProof

open AgohGiuga AgohGiugaStrongProof

theorem OMA.solution : type_of% @AgohGiuga.isStrongGiuga_iff := by
  intro a ha
  have ha0 : a ≠ 0 := by have := ha.1; omega
  rw [zz7 ha, korselts_criterion a ha, zz6 ha]
  constructor
  · rintro ⟨hsq, hall⟩
    refine ⟨⟨hsq, λ p hp hpa ↦ (hall p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)).1⟩,
      ⟨hsq, λ p hp ↦ (hall p hp).2⟩⟩
  · rintro ⟨⟨hsq, hcarm⟩, ⟨_, hweak⟩⟩
    exact ⟨hsq, λ p hp ↦
      ⟨hcarm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hweak p hp⟩⟩
