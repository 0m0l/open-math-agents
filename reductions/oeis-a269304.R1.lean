import OMAStatements.S_oeis_a269304
import Mathlib.Tactic

-- Credit: @nixhound
namespace OMA.R_oeis_a269304_R1
open OMA.S_oeis_a269304 Function

/-- Escape from the residue class 5 modulo 6 into the late odd core. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 6 = 5 → ∃ i : ℕ, let x := (step^[i]) n
    7 ≤ x ∧ (x % 6 = 1 ∨ x % 6 = 3)

/-- Only core sources need a descent. A prime p and p-smooth k give a parent
p*k of (p+1)*k+1, so a source can be tested using divisors of n-1. -/
def H2 : Prop :=
  let core := fun x : ℕ => 7 ≤ x ∧ (x % 6 = 1 ∨ x % 6 = 3)
  ∀ n : ℕ, core n → 7 < n →
    (∀ p k : ℕ, p.Prime → 0 < k → (∀ q ∈ k.primeFactors, q ≤ p) →
      core (p*k) → (p+1)*k+1 ≠ n) →
    ∃ m < n, core m ∧ ∃ i j : ℕ, (step^[i]) n = (step^[j]) m

theorem factor_data {n : ℕ} (hn : 1 < n) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p*k ∧
      (∀ q ∈ k.primeFactors, q ≤ p) ∧ step n = n+k+1 := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have pp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k,hk⟩ := Nat.dvd_of_mem_primeFactors hp
  have hkpos : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hk
    omega
  have hg : max 1 (n.primeFactors.sup id) = p := by rw [he,max_eq_right pp.one_le]
  refine ⟨p,k,pp,hkpos,hk,?_,?_⟩
  · intro q hq
    have hqn : q ∈ n.primeFactors := by
      rw [hk,Nat.primeFactors_mul pp.ne_zero hkpos.ne']
      exact Finset.mem_union_right _ hq
    simpa [he] using (Finset.le_sup (f:=id) hqn)
  · unfold step
    rw [hg]
    conv_lhs => arg 1; arg 2; rw [hk,Nat.mul_div_cancel_left _ pp.pos]

theorem step_product {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hs : ∀ q ∈ k.primeFactors, q ≤ p) : step (p*k) = (p+1)*k+1 := by
  have he : (p*k).primeFactors.sup id = p := by
    rw [Nat.primeFactors_mul hp.ne_zero hk.ne',hp.primeFactors]
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · simpa using (Finset.mem_singleton.mp h).le
      · exact hs q h
    · exact Finset.le_sup (f:=id) (Finset.mem_union_left _ (Finset.mem_singleton_self p))
  simp [step,he,max_eq_right hp.one_le,Nat.mul_div_cancel_left _ hp.pos,add_mul]

theorem odd_next {n : ℕ} (hn : 2 < n) : step n % 2 = 1 := by
  obtain ⟨p,k,hp,hk,hnk,hs,hstep⟩ := factor_data (by omega : 1 < n)
  by_cases h : p = 2
  · subst p
    have hk2 : 1 < k := by omega
    let q := k.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hmem : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq,Nat.minFac_dvd k,hk.ne'⟩
    have hq2 := hs q hmem
    have h2 := hq.two_le
    obtain ⟨j,hj⟩ := Nat.minFac_dvd k
    change k = q*j at hj
    rw [show q=2 by omega] at hj
    omega
  · obtain ⟨d,hd⟩ := hp.odd_of_ne_two h
    rw [hstep,hnk,hd]
    have e : (2*d+1)*k+k+1 = 2*((d+1)*k)+1 := by ring
    omega

theorem enter (escape : H1) (n : ℕ) (hn : 1 ≤ n) :
    ∃ i : ℕ, let x := (step^[i]) n
      7 ≤ x ∧ (x%6 = 1 ∨ x%6 = 3) := by
  by_cases h : n ≤ 6
  · interval_cases n
    all_goals first | exact ⟨0, by decide +kernel⟩ | exact ⟨1, by decide +kernel⟩ |
      exact ⟨2, by decide +kernel⟩ | exact ⟨3, by decide +kernel⟩
  · have ho := odd_next (n:=n) (by omega)
    have hg : n < step n := by unfold step; exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    by_cases h5 : step n % 6 = 5
    · obtain ⟨i,hi⟩ := escape _ h5
      exact ⟨i+1, by simpa [Function.iterate_succ_apply] using hi⟩
    · exact ⟨1, by simp only [Function.iterate_one]; exact ⟨by omega,by omega⟩⟩

theorem core_meets (descent : H2) (n : ℕ)
    (hn : 7 ≤ n ∧ (n%6=1 ∨ n%6=3)) :
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 7 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn7 : n = 7
    · exact ⟨0,0,by simp [hn7]⟩
    have drop : ∃ m < n, (7 ≤ m ∧ (m%6=1 ∨ m%6=3)) ∧
        ∃ i j : ℕ, (step^[i]) n = (step^[j]) m := by
      by_cases source : ∀ p k : ℕ, p.Prime → 0 < k → (∀ q ∈ k.primeFactors, q ≤ p) →
        (7 ≤ p*k ∧ (p*k%6=1 ∨ p*k%6=3)) → (p+1)*k+1 ≠ n
      · exact descent n hn (by omega) source
      · push Not at source
        obtain ⟨p,k,hp,hk,hs,hcore,he⟩ := source
        refine ⟨p*k,by rw [← he,add_mul]; simp,hcore,0,1,?_⟩
        simpa using (step_product hp hk hs).trans he |>.symm
    obtain ⟨m,hm,hcore,i,j,he⟩ := drop
    obtain ⟨u,v,hu⟩ := ih m hm hcore
    refine ⟨u+i,j+v,?_⟩
    calc
      _ = (step^[u]) ((step^[j]) m) := by rw [Function.iterate_add_apply,he]
      _ = (step^[j]) ((step^[u]) m) := Function.Commute.iterate_iterate_self step _ _ _
      _ = _ := by rw [hu,Function.iterate_add_apply]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269304.main := by
  intro escape descent a b ha hb
  have meets (n : ℕ) (hn : 1 ≤ n) : ∃ i j : ℕ, (step^[i]) n = (step^[j]) 7 := by
    obtain ⟨u,hu⟩ := enter escape n hn
    obtain ⟨i,j,h⟩ := core_meets descent _ hu
    exact ⟨i+u,j,by rw [Function.iterate_add_apply,h]⟩
  obtain ⟨i,j,h⟩ := meets a ha
  obtain ⟨s,t,g⟩ := meets b hb
  refine ⟨t+i,j+s,fun k => ?_⟩
  have eq : (step^[t+i]) a = (step^[j+s]) b := by
    rw [Function.iterate_add_apply,Function.iterate_add_apply,h,g]
    exact Function.Commute.iterate_iterate_self step _ _ _
  simpa only [Nat.add_comm (t+i) k,Nat.add_comm (j+s) k,Function.iterate_add_apply] using
    congrArg (step^[k]) eq
end OMA.R_oeis_a269304_R1
