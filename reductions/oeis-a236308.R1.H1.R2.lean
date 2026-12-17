import OMAReductions.R_oeis_a236308_R1
import Mathlib

-- Credit: @chenran818
-- Inclusion-exclusion: separate one-sided errors of odd/even intersection counts.
namespace OMA.R_oeis_a236308_R1_H1_R2
open Finset

theorem indicator_product {ι : Type*} (S : Finset ι) (b : ι → Prop) [DecidablePred b] :
    (∏ r ∈ S, if b r then (1:ℚ) else 0) = if ∀ r∈S, b r then 1 else 0 := by
  by_cases h : ∀ r∈S, b r
  · rw [if_pos h]
    exact Finset.prod_eq_one fun r hr => if_pos (h r hr)
  · rw [if_neg h]
    push Not at h
    obtain ⟨r,hr,hbad⟩ := h
    exact Finset.prod_eq_zero hr (if_neg hbad)

theorem sieve_expansion {ι κ : Type*} [DecidableEq κ] (Q : Finset ι) (R : Finset κ)
    (bad : ι → κ → Prop) [DecidableRel bad] :
    ((Q.filter (fun q => ∀ r∈R, ¬bad q r)).card:ℚ) =
      ∑ S ∈ R.powerset, (-1:ℚ)^S.card * ((Q.filter (fun q => ∀ r∈S, bad q r)).card:ℚ) := by
  have h (q : ι) :
      (if ∀ r∈R, ¬bad q r then (1:ℚ) else 0) =
      ∑ S ∈ R.powerset, (-1:ℚ)^S.card * (if ∀ r∈S, bad q r then 1 else 0) := by
    rw [← indicator_product R (fun r => ¬bad q r)]
    have he : ∏ r ∈ R, (if ¬bad q r then (1:ℚ) else 0) =
        ∏ r ∈ R, ((1:ℚ)-(if bad q r then 1 else 0)) := by
      apply prod_congr rfl
      intro r hr
      by_cases h : bad q r <;> simp [h]
    rw [he,Finset.prod_sub]
    apply sum_congr rfl
    intro S hs
    simp only [prod_const_one,mul_one]
    rw [indicator_product S (bad q)]
  calc
    _ = ∑ q ∈ Q, if ∀ r∈R, ¬bad q r then (1:ℚ) else 0 := by rw [sum_boole]
    _ = ∑ q ∈ Q, ∑ S ∈ R.powerset, (-1:ℚ)^S.card * (if ∀ r∈S,bad q r then 1 else 0) :=
      sum_congr rfl (fun q hq => h q)
    _ = ∑ S ∈ R.powerset, (-1:ℚ)^S.card * ((Q.filter (fun q => ∀ r∈S, bad q r)).card:ℚ) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro S hS
      rw [← Finset.mul_sum,sum_boole]

theorem expected_expansion (Q R : Finset ℕ) :
    (Q.card:ℚ)*(∏ r∈R, (1-(r:ℚ)⁻¹)) =
      ∑ S∈R.powerset, (-1:ℚ)^S.card *
        ((Q.card:ℚ)*(∏ r∈S, (r:ℚ)⁻¹)) := by
  rw [Finset.prod_sub,Finset.mul_sum]
  apply sum_congr rfl
  intro S hS
  simp only [prod_const_one,mul_one]
  ring

theorem even_odd_discrepancy (R : Finset ℕ) (D : Finset ℕ → ℚ) :
    (∑ S∈R.powerset, (-1:ℚ)^S.card * D S) =
       (∑ S∈R.powerset.filter (fun S => Even S.card), D S) -
       (∑ S∈R.powerset.filter (fun S => Odd S.card), D S) := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  rcases Nat.even_or_odd S.card with h|h
  · have hn : ¬Odd S.card := Nat.not_odd_iff_even.mpr h
    simp [h,hn,h.neg_one_pow]
  · have hn : ¬Even S.card := Nat.not_even_iff_odd.mpr h
    simp [h,hn,h.neg_one_pow]

theorem odd_factor_prod (N : ℕ) (hn : 0<N) (he : 2∣N) :
    (∏ r ∈ N.primeFactors.erase 2, (1-(r:ℚ)⁻¹)) = 2*(N.totient:ℚ)/N := by
  have h2 : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hn.ne'⟩
  have h := Nat.totient_eq_mul_prod_factors N
  rw [← Finset.insert_erase h2,Finset.prod_insert (Finset.notMem_erase _ _)] at h
  norm_num at h
  have hpos : (0:ℚ)<N := by exact_mod_cast hn
  apply (eq_div_iff hpos.ne').mpr
  linarith [h]

theorem oddFactors_range (N : ℕ) (hN : 0<N) :
    N.primeFactors.erase 2 =
      (Finset.range (N+1)).filter (fun r => r.Prime ∧ r∣N ∧ r≠2) := by
  ext r
  simp only [Finset.mem_erase,Nat.mem_primeFactors,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hne,hp,hd,_⟩
    exact ⟨by have := Nat.le_of_dvd hN hd; omega,hp,hd,hne⟩
  · rintro ⟨_,hp,hd,hne⟩
    exact ⟨hne,hp,hd,hN.ne'⟩


theorem discrepancy_suffices (N : ℕ) (hN : 0<N) (he : 2∣N)
    (Q : Finset ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (ho : let R := N.primeFactors.erase 2
      (∑ S∈R.powerset.filter (fun S => Odd S.card),
        (((Q.filter (fun q => ∀ r∈S,bad q r)).card:ℚ) -
          (Q.card:ℚ)*(∏ r∈S,(r:ℚ)⁻¹))) ≤ (Q.card:ℚ)*N.totient/(2*(N:ℚ)))
    (hev : let R := N.primeFactors.erase 2
      (∑ S∈R.powerset.filter (fun S => Even S.card),
        ((Q.card:ℚ)*(∏ r∈S,(r:ℚ)⁻¹) -
          ((Q.filter (fun q => ∀ r∈S,bad q r)).card:ℚ))) ≤ (Q.card:ℚ)*N.totient/(2*(N:ℚ))) :
    Q.card*N.totient ≤ N*(Q.filter (fun q => ∀ r∈N.primeFactors.erase 2, ¬bad q r)).card := by
  let R := N.primeFactors.erase 2
  let D (S : Finset ℕ) : ℚ :=
    ((Q.filter (fun q => ∀ r∈S,bad q r)).card:ℚ) -
       (Q.card:ℚ)*(∏ r∈S,(r:ℚ)⁻¹)
  have hdiff : (∑ S∈R.powerset, (-1:ℚ)^S.card * D S) =
      ((Q.filter (fun q => ∀ r∈R, ¬bad q r)).card:ℚ) -
         (Q.card:ℚ)*(∏ r∈R, (1-(r:ℚ)⁻¹)) := by
    dsimp [D]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← sieve_expansion Q R bad, ← expected_expansion Q R]
  have hv' : -(∑ S∈R.powerset.filter (fun S => Even S.card), D S) ≤
      (Q.card:ℚ)*N.totient/(2*(N:ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    simpa only [D,neg_sub] using hev
  have ho' : (∑ S∈R.powerset.filter (fun S => Odd S.card), D S) ≤
      (Q.card:ℚ)*N.totient/(2*(N:ℚ)) := ho
  rw [even_odd_discrepancy,odd_factor_prod N hN he] at hdiff
  have hNq : (0:ℚ)<N := by exact_mod_cast hN
  have he1 : (Q.card:ℚ)*(2*(N.totient:ℚ)/N) = 2*((Q.card:ℚ)*N.totient/N) := by ring
  have he2 : (Q.card:ℚ)*N.totient/(2*(N:ℚ)) = ((Q.card:ℚ)*N.totient/N)/2 := by
    field_simp
  rw [he1] at hdiff
  rw [he2] at ho' hv'
  have hA : (Q.card:ℚ)*N.totient/N ≤
      ((Q.filter (fun q => ∀ r∈R, ¬bad q r)).card:ℚ) := by
    linarith [hdiff,ho',hv']
  have hh := (div_le_iff₀ hNq).mp hA
  exact_mod_cast (show (Q.card:ℚ)*N.totient ≤ (N:ℚ)*((Q.filter (fun q => ∀ r∈R, ¬bad q r)).card:ℚ)
    from by simpa [mul_comm] using hh)

theorem cat_rec_nat (n : ℕ) : (n+2)*catalan (n+1)=2*(2*n+1)*catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.mul_left_cancel (show 0<n+1 by omega)
  linear_combination h

theorem table_correct {p : ℕ} (hp : p.Prime) (hp5 : 5≤p) (T : ℕ→ZMod p)
    (h0 : T 0=1)
    (hrec : ∀ n : Fin (p/2), ((n.val:ZMod p)+2)*T (n.val+1) =
      2*(2*(n.val:ZMod p)+1)*T n.val) :
    ∀ n ≤ p/2, (catalan n:ZMod p)=T n := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  induction n with
  | zero => simpa using h0.symm
  | succ n ih =>
    have hn' : n<p/2 := by omega
    have hne : (n:ZMod p)+2 ≠ 0 := by
      have hnd : ¬p∣n+2 := by
        intro h
        have := Nat.le_of_dvd (by omega : 0<n+2) h
        omega
      simpa only [Nat.cast_add,Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff (n+2) p).mp hnd)
    apply mul_left_cancel₀ hne
    have hcat := congrArg (fun x : ℕ => (x:ZMod p)) (cat_rec_nat n)
    push_cast at hcat
    rw [hcat,ih (by omega)]
    exact (hrec ⟨n,hn'⟩).symm


/-- Small exceptional range for the separate discrepancy estimates. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p ≠ 41 →
    (∀ r : ℕ, r.Prime → p ≠ 2*r+1) → (∀ r : ℕ, r.Prime → p ≠ 4*r+1) →
    (∀ a : ℕ, p-1 ≠ 2^a) → p≤400 →
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let A := Q.filter (fun q => ∀ r ∈ N.primeFactors.erase 2,
      (catalan q : ZMod p) ^ (N/r) ≠ 1)
    Q.card * N.totient ≤ N * A.card

/-- Odd-cardinality intersection counts: total signed excess over uniform subgroup
density is at most half of the primitive-root density budget. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p ≠ 41 →
    (∀ r : ℕ, r.Prime → p ≠ 2*r+1) → (∀ r : ℕ, r.Prime → p ≠ 4*r+1) →
    (∀ a : ℕ, p-1 ≠ 2^a) → 400<p →
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let R := N.primeFactors.erase 2
    let B (S : Finset ℕ) := Q.filter (fun q => ∀ r∈S,
      (catalan q : ZMod p)^(N/r)=1)
    (∑ S∈R.powerset.filter (fun S => Odd S.card),
      (((B S).card:ℚ) - (Q.card:ℚ)*(∏ r∈S,(r:ℚ)⁻¹))) ≤
      (Q.card:ℚ)*N.totient/(2*(N:ℚ))

/-- Even-cardinality intersection counts: total signed deficit over uniform subgroup
density is at most the other half of the budget. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 3 < p → p ≠ 41 →
    (∀ r : ℕ, r.Prime → p ≠ 2*r+1) → (∀ r : ℕ, r.Prime → p ≠ 4*r+1) →
    (∀ a : ℕ, p-1 ≠ 2^a) → 400<p →
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let R := N.primeFactors.erase 2
    let B (S : Finset ℕ) := Q.filter (fun q => ∀ r∈S,
      (catalan q : ZMod p)^(N/r)=1)
    (∑ S∈R.powerset.filter (fun S => Even S.card),
      ((Q.card:ℚ)*(∏ r∈S,(r:ℚ)⁻¹) - ((B S).card:ℚ))) ≤
      (Q.card:ℚ)*N.totient/(2*(N:ℚ))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a236308_R1.H1 := by
  intro h1 h2 h3 p hp hp3 hp41 h2r h4r hp2
  by_cases hl : p≤400
  · exact h1 p hp hp3 hp41 h2r h4r hp2 hl
  have hN : 0<p-1 := by omega
  have he : 2∣p-1 := by
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  exact discrepancy_suffices (p-1) hN he
    ((Finset.range p).filter (fun q => q.Prime ∧ 2*q<p))
    (fun q r => (catalan q : ZMod p)^((p-1)/r)=1)
    (h2 p hp hp3 hp41 h2r h4r hp2 (by omega))
    (h3 p hp hp3 hp41 h2r h4r hp2 (by omega))

end OMA.R_oeis_a236308_R1_H1_R2
