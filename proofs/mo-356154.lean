import OMAStatements.S_mo_356154
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OMA.P_mo_356154

private lemma decomp_coprime {G : Type} [AddCommGroup G] :
    ∀ (S : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ S, p.Prime) →
      ∀ g : G, (∏ p ∈ S, p ^ e p) • g = 0 →
      ∃ f : ℕ → G, (∀ p ∈ S, p ^ e p • f p = 0) ∧ ∑ p ∈ S, f p = g := by
  intro S
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e _ g hg
    simp only [Finset.prod_empty, one_nsmul] at hg
    exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp [hg]⟩
  | insert q S hq ih =>
    intro e hprime g hg
    have hq_prime : q.Prime := hprime q (Finset.mem_insert_self q S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hprime p (Finset.mem_insert_of_mem hp)
    set A := q ^ e q
    set B := ∏ p ∈ S, p ^ e p
    have hcop : Nat.Coprime A B := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hS_prime p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact ((Nat.coprime_primes hq_prime hp_prime).2 hne).pow _ _
    have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A B + (B : ℤ) * Nat.gcdB A B := by
      have h := Nat.gcd_eq_gcd_ab A B
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h
    have hgAB : (A * B) • g = 0 := by
      simpa [A, B, Finset.prod_insert hq] using hg
    have hgsplit : (Nat.gcdA A B * (A : ℤ)) • g + (Nat.gcdB A B * (B : ℤ)) • g = g := by
      rw [← add_zsmul]
      have h1 : Nat.gcdA A B * (A : ℤ) + Nat.gcdB A B * (B : ℤ) = 1 := by
        rw [hbez]; ring
      rw [h1, one_zsmul]
    have hBkill : B • ((Nat.gcdA A B * (A : ℤ)) • g) = 0 := by
      rw [← natCast_zsmul, ← mul_zsmul]
      have hcomm : (B : ℤ) * (Nat.gcdA A B * (A : ℤ)) = Nat.gcdA A B * ((A * B : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcomm, mul_zsmul, natCast_zsmul, hgAB, zsmul_zero]
    have hAkill : A • ((Nat.gcdB A B * (B : ℤ)) • g) = 0 := by
      rw [← natCast_zsmul, ← mul_zsmul]
      have hcomm : (A : ℤ) * (Nat.gcdB A B * (B : ℤ)) = Nat.gcdB A B * ((A * B : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcomm, mul_zsmul, natCast_zsmul, hgAB, zsmul_zero]
    obtain ⟨f, hf_kill, hf_sum⟩ := ih e hS_prime ((Nat.gcdA A B * (A : ℤ)) • g) hBkill
    refine ⟨fun p => if p = q then (Nat.gcdB A B * (B : ℤ)) • g else f p, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hpS
      · simp [A, hAkill]
      · have hpne : p ≠ q := fun h => hq (h ▸ hpS)
        simp [hpne, hf_kill p hpS]
    · rw [Finset.sum_insert hq, if_pos rfl]
      have hcongr : ∑ p ∈ S, (if p = q then (Nat.gcdB A B * (B : ℤ)) • g else f p) =
          ∑ p ∈ S, f p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpne : p ≠ q := fun h => hq (h ▸ hp)
        simp [hpne]
      rw [hcongr, hf_sum, add_comm, hgsplit]

end OMA.P_mo_356154

theorem OMA.solution : type_of% @OMA.S_mo_356154.main := by
  intro G _ _
  classical
  set N := Fintype.card G
  set P := N.primeFactors
  let Φ : (∀ p : P, AddCommGroup.primaryComponent G p.1) →+ G :=
    { toFun := fun f => ∑ p : P, (f p : G)
      map_zero' := by simp
      map_add' := fun f g => by simp [Finset.sum_add_distrib] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    funext q
    apply Subtype.ext
    change (f q : G) = 0
    have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have hq_mem : ∃ k : ℕ, q.1 ^ k • (f q : G) = 0 := (f q).2
    rcases hq_mem with ⟨kq, hkq⟩
    have hex : ∀ p : P, ∃ k : ℕ, p.1 ^ k • (f p : G) = 0 := fun p => (f p).2
    choose k hk using hex
    set M := ∏ p ∈ Finset.univ.erase q, p.1 ^ k p
    have hMkill : M • (f q : G) = 0 := by
      have h0 : M • ∑ p : P, (f p : G) = 0 := by
        simpa [Φ] using congrArg (M • ·) hf
      rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at h0
      have hrest : ∑ p ∈ Finset.univ.erase q, M • (f p : G) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hdvd : p.1 ^ k p ∣ M := Finset.dvd_prod_of_mem _ hp
        rcases hdvd with ⟨c, hc⟩
        rw [hc, mul_nsmul, hk p, smul_zero]
      rw [hrest, add_zero] at h0
      exact h0
    have hcop : Nat.Coprime (q.1 ^ kq) M := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hne : q.1 ≠ p.1 := fun h => (Finset.mem_erase.1 hp).1 (Subtype.ext h.symm)
      exact ((Nat.coprime_primes hq_prime hp_prime).2 hne).pow _ _
    have hord1 : addOrderOf (f q : G) ∣ q.1 ^ kq := addOrderOf_dvd_of_nsmul_eq_zero hkq
    have hord2 : addOrderOf (f q : G) ∣ M := addOrderOf_dvd_of_nsmul_eq_zero hMkill
    have hord_dvd : addOrderOf (f q : G) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hord1 hord2
    have hord_eq : addOrderOf (f q : G) = 1 := Nat.eq_one_of_dvd_one hord_dvd
    have h1 := addOrderOf_nsmul_eq_zero (x := (f q : G))
    rw [hord_eq, one_nsmul] at h1
    exact h1
  have hsurj : Function.Surjective Φ := by
    intro g
    have hN0 : N ≠ 0 := Fintype.card_ne_zero
    have hprod : ∏ p ∈ P, p ^ N.factorization p = N :=
      Nat.prod_factorization_pow_eq_self hN0
    have hkill : (∏ p ∈ P, p ^ N.factorization p) • g = 0 := by
      rw [hprod]
      exact card_nsmul_eq_zero
    obtain ⟨f, hf_kill, hf_sum⟩ := OMA.P_mo_356154.decomp_coprime P (fun p => N.factorization p)
      (fun p hp => Nat.prime_of_mem_primeFactors hp) g hkill
    refine ⟨fun p => ⟨f p.1, ⟨N.factorization p.1, hf_kill p.1 p.2⟩⟩, ?_⟩
    change ∑ p : P, f p.1 = g
    rw [Finset.sum_coe_sort P f]
    exact hf_sum
  let e : G ≃+ ∀ p : P, AddCommGroup.primaryComponent G p.1 :=
    (AddEquiv.ofBijective Φ ⟨hinj, hsurj⟩).symm
  refine ⟨⟨e⟩, ?_⟩
  dsimp only [N]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort P (fun p => Nat.card (AddCommGroup.primaryComponent G p))
