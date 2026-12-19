import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3

/-!
For a squarefree exponent, equality in the root count descends on deleting
the least prime factor. Each cyclic subgroup lost in the deletion contributes
a multiple of that prime minus one. The two root counts are also multiples
of the smaller exponent, which is coprime to this modulus. A single element
of prime order makes the difference positive, forcing the smaller count.
-/

namespace SquarefreeRootDescent

open Subgroup

variable {G : Type} [Group G] [Fintype G]

private theorem loss_dvd (p m : ℕ) (hp : p.Prime) :
    p - 1 ∣ {x : G | x ^ (p*m) = 1}.ncard - {x : G | x ^ m = 1}.ncard := by
  classical
  let S (r : ℕ) := {H : Subgroup G | IsCyclic H ∧ Nat.card H ∣ r}.toFinite.toFinset
  have mem (r : ℕ) (H : Subgroup G) : H ∈ S r ↔ IsCyclic H ∧ Nat.card H ∣ r := by
    simp [S]
  have count (r : ℕ) : {x : G | x ^ r = 1}.ncard = ∑ H ∈ S r, (Nat.card H).totient := by
    rw [SemiprimeRoots.totient_count, finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype (S r) (mem r) (fun H => (Nat.card H).totient)).symm
  have sub : S m ⊆ S (p*m) := by
    intro H hH
    obtain ⟨hc, hd⟩ := (mem m H).mp hH
    exact (mem _ H).mpr ⟨hc, hd.trans (dvd_mul_left _ _)⟩
  rw [count, count, ← Finset.sum_sdiff sub, Nat.add_sub_cancel]
  apply Finset.dvd_sum
  intro H hH
  obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hH
  obtain ⟨hc, hd⟩ := (mem _ H).mp h
  have dp : p ∣ Nat.card H := by
    by_contra hn
    exact h' ((mem _ H).mpr ⟨hc, (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd⟩)
  rw [← Nat.totient_prime hp]
  exact Nat.totient_dvd_of_dvd dp

private theorem delete_prime {p m : ℕ} (hp : p.Prime) (miss : ¬ p ∣ m)
    (co : (p-1).Coprime m) (dv : p*m ∣ Nat.card G)
    (eq : {x : G | x ^ (p*m) = 1}.ncard = p*m) :
    {x : G | x ^ m = 1}.ncard = m := by
  let : Fact p.Prime := ⟨hp⟩
  have dm := (dvd_mul_left m p).trans dv
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p ((dvd_mul_right p m).trans dv)
  have strict : {x : G | x ^ m = 1} ⊂ {x : G | x ^ (p*m) = 1} := by
    constructor
    · intro y hy
      change y ^ m = 1 at hy
      change y ^ (p*m) = 1
      rw [mul_comm, pow_mul, hy, one_pow]
    · intro h
      have hx' : x ^ (p*m) = 1 := orderOf_dvd_iff_pow_eq_one.mp (hx ▸ dvd_mul_right p m)
      exact miss (hx ▸ orderOf_dvd_iff_pow_eq_one.mpr (show x ^ m = 1 from h hx'))
  have lt := Set.ncard_lt_ncard strict
  have d := loss_dvd (G := G) p m hp
  rw [eq] at lt d
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    (co.mul_dvd_of_dvd_of_dvd d (Nat.dvd_sub (dvd_mul_left m p) (FrobeniusCount.frobenius G m dm)))
  rw [Nat.sub_mul, one_mul] at bound
  have := FrobeniusCount.lower_bound G m dm
  omega

/-- Some prime divisor already has precisely the minimal number of roots. -/
private theorem prime_count (n : ℕ) (hn : 1 < n) (sf : Squarefree n) (dv : n ∣ Nat.card G)
    (eq : {x : G | x ^ n = 1}.ncard = n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ {x : G | x ^ q = 1}.ncard = q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hp2 := hp.two_le
    obtain ⟨m, e⟩ := Nat.minFac_dvd n
    change n = p*m at e
    have dm : m ∣ n := e ▸ dvd_mul_left _ _
    by_cases hm : m = 1
    · rw [hm, mul_one] at e
      exact ⟨n, e.symm ▸ hp, dvd_refl _, eq⟩
    have mpos : 0 < m := Nat.pos_of_dvd_of_pos dm (by omega)
    have smaller : m < n := by
      calc
        m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mpos
        _ = n := e.symm
    have miss : ¬ p ∣ m := fun h => hp.not_isUnit (sf p (by rw [e]; exact mul_dvd_mul_left p h))
    have co : (p-1).Coprime m :=
      (Nat.coprime_of_lt_minFac (n := n) (m := p-1) (by omega)
        (show p-1 < p by omega)).symm.of_dvd_right dm
    have eqm := delete_prime (G := G) hp miss co (by rwa [← e]) (by rwa [← e])
    obtain ⟨q, hq, dq, cq⟩ := ih m smaller (by omega)
      (fun a ha => sf a (ha.trans dm)) (dm.trans dv) eqm
    exact ⟨q, hq, dq.trans dm, cq⟩

private theorem normal_roots {q : ℕ} (hq : q.Prime) (dq : q ∣ Nat.card G)
    (cq : {x : G | x ^ q = 1}.ncard = q) :
    ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ Nat.card K = q := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q dq
  let K := zpowers x
  have card : Nat.card K = q := (Nat.card_zpowers x).trans hx
  have sub : (K : Set G) ⊆ {y : G | y ^ q = 1} := by
    intro y hy
    change y ^ q = 1
    rw [← card]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨y,hy⟩ : K)))
  have all := Set.eq_of_subset_of_ncard_le sub (by rw [cq, ← Nat.card_coe_set_eq]; exact card.ge)
  refine ⟨K, ⟨?_⟩, ?_, card⟩
  · intro y hy g
    have hy' : y ^ q = 1 := sub hy
    change g * y * g⁻¹ ∈ (K : Set G)
    rw [all]
    change (MulAut.conj g y) ^ q = 1
    rw [← map_pow, hy', map_one]
  · intro h
    have he := (eq_bot_iff_forall K).mp h x (mem_zpowers x)
    exact hq.ne_one (hx.symm.trans (by rw [he, orderOf_one]))

end SquarefreeRootDescent

open SquarefreeRootDescent in
theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R3.H1 := by
  intro G _ _ n sf many dv _ _ _ _ _ _ _ _ normal _ _
  rw [← SemiprimeRoots.totient_count (G := G)]
  by_contra! small
  have eq := le_antisymm small (FrobeniusCount.lower_bound G n dv)
  have hn : 1 < n := by
    by_contra! h
    interval_cases n <;> simp at many
  obtain ⟨q, hq, dq, cq⟩ := prime_count n hn sf dv eq
  obtain ⟨K, hK, ne, card⟩ := normal_roots hq (dq.trans dv) cq
  obtain ⟨x, hx⟩ := (normal K hK ne).2.2
  exact hx (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans (card.symm ▸ dq)))
