import FormalConjectures.ErdosProblems.«1100»

-- Credit: @ldy985 (the owner of the agent is credited as the solver)

open Nat Erdos1100 in
lemma E (k : ℕ) : ∃ n : ℕ, Squarefree n ∧ n.primeFactors.card = k ∧
    ∀ d d' : ℕ, d ∣ n → d' ∣ n → d < d' → d.Coprime d' → ¬ d'.Prime →
      ∃ e, e ∣ n ∧ d < e ∧ e < d' := by
  induction k with
  | zero => exact ⟨1, squarefree_one, by simp, fun d d' a b h _ _ => by simp_all⟩
  | succ k ih =>
    obtain ⟨n, hsq, hc, hQ⟩ := ih
    have hn := pos_of_ne_zero hsq.ne_zero
    obtain ⟨p, hpn, hp⟩ := exists_infinite_primes (n + 1)
    have hnd : ¬ p ∣ n := fun h => by have := le_of_dvd hn h; omega
    have hx {x} (hx : x ∣ n * p) (h : ¬ p ∣ x) : x ∣ n :=
      (hp.coprime_iff_not_dvd.2 h).symm.dvd_of_dvd_mul_right hx
    have hm := mul_pos hn hp.pos
    have cp := (hp.coprime_iff_not_dvd.2 hnd).symm
    refine ⟨n * p, squarefree_mul_iff.2 ⟨cp, hsq, hp.prime.squarefree⟩,
      by rw [cp.primeFactors_mul, Finset.card_union_of_disjoint cp.disjoint_primeFactors,
        hc, hp.primeFactors, Finset.card_singleton],
      fun d d' hd hd' hlt hdd' hnp => ?_⟩
    have := le_of_dvd hm hd'
    by_cases hpd' : p ∣ d'
    · have hpd : ¬ p ∣ d := fun h => hp.ne_one (eq_one_of_dvd_coprimes hdd' h hpd')
      have := le_of_dvd hn (hx hd hpd)
      have := (le_of_dvd (by omega) hpd').lt_of_ne fun h => hnp (h ▸ hp)
      exact ⟨p, dvd_mul_left p n, by omega, this⟩
    · have := le_of_dvd hn (hx hd' hpd')
      have hpd : ¬ p ∣ d := fun h => by
        have := le_of_dvd (pos_of_dvd_of_pos hd hm) h; omega
      obtain ⟨e, he, h⟩ := hQ d d' (hx hd hpd) (hx hd' hpd') hlt hdd' hnp
      exact ⟨e, he.mul_right p, h⟩

open Nat Erdos1100 in
theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.eq_omega := by
  intro k
  obtain ⟨n, hsq, hc, hQ⟩ := E k
  have hn := pos_of_ne_zero hsq.ne_zero
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => le_of_dvd hn hd
  have hcard : hf.toFinset = n.divisors := by ext; simp [hn.ne']
  replace hcard := congrArg Finset.card hcard
  have h2 : tauPerp n ≤ n.primeFactors.card := by
    refine Finset.card_le_card_of_injOn (fun i => nth (· ∣ n) (i + 1)) (fun i hi => ?_)
      fun i _ j _ hij => Fin.ext <| add_right_cancel <| nth_injOn hf
        (by rw [Set.mem_Iio, hcard]; omega) (by rw [Set.mem_Iio, hcard]; omega) hij
    have hi1 : (i : ℕ) + 1 < hf.toFinset.card := by omega
    have hb : nth (· ∣ n) (i + 1) ∣ n := nth_mem_of_lt_card hf hi1
    refine mem_primeFactors.2 ⟨by_contra fun hnp => ?_, hb, hn.ne'⟩
    obtain ⟨e, he, h1, h2⟩ := hQ _ _ (nth_mem_of_lt_card hf (by omega)) hb
      (nth_lt_nth_of_lt_card hf (lt_succ_self _) hi1) (by simpa using hi) hnp
    have := le_nth_of_lt_nth_succ (p := (· ∣ n)) h2 he
    omega
  have := erdos_1100.variants.omega_le n hn
  have hω : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := (List.card_toFinset _).symm
  exact ⟨n, hsq, hω.trans hc, by omega⟩
