import OMAReductions.R_oeis_a215486_R1

-- Reduction oeis-a215486.R1.H2.R2 of step oeis-a215486.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a215486_R1_H2_R2


/- Elementary certificate for the branch 3 ∣ n of Lehmer's problem.
The numerical bound is weaker than published bounds. The finite products
below are checked by the kernel, with no external prime tables. -/
open Finset

lemma one_step {p m : ℕ} (hm : 5 ≤ m) (hp : m ≤ p) :
    ((m : ℚ)-4) * ((p:ℚ)/(p-1:ℕ))^6 ≤ (m:ℚ)+2 := by
  have h : (5 : ℚ) ≤ m := by exact_mod_cast hm
  have h' : (m:ℚ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have cmp : (p:ℚ)/(p-1) ≤ (m:ℚ)/(m-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) cmp 6)
    (by linarith : (0:ℚ) ≤ m-4)).trans ?_
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by exact pow_pos (by linarith) _)]
  let x : ℚ := m-5
  have hx : 0 ≤ x := by unfold x; linarith
  have e : ((m:ℚ)+2)*(m-1:ℚ)^6 - (m-4:ℚ)*m^6 =
      13047 + 12729*x + 4899*x^2 + 925*x^3 + 85*x^4 + 3*x^5 := by unfold x; ring
  apply sub_nonneg.mp
  rw [e]
  positivity

lemma tail (S : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (h : ∀ p ∈ S, m ≤ p ∧ p%6 = 5) :
    ((m:ℚ)-4) * (∏ p ∈ S, (p:ℚ)/(p-1:ℕ))^6 ≤ (m:ℚ)-4+6*S.card := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    by_cases empty : S = ∅
    · simp [empty]
    let p := S.min' (Finset.nonempty_iff_ne_empty.mpr empty)
    have mem : p ∈ S := S.min'_mem _
    have hp := h p mem
    have step := one_step hm hp.1
    have next : ∀ q ∈ S.erase p, m+6 ≤ q ∧ q%6 = 5 := by
      intro q hq
      obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hq
      have := h q hq
      have le : p ≤ q := S.min'_le _ hq
      omega
    have bound := ih (S.erase p) (Finset.erase_ssubset mem) (m+6) (by omega) next
    rw [← Finset.mul_prod_erase _ _ mem, mul_pow, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right step (by positivity)).trans ?_
    have card : S.card = (S.erase p).card+1 := (Finset.card_erase_add_one mem).symm
    rw [card]
    push_cast at bound ⊢
    rw [show (m:ℚ)+2 = (m:ℚ)+6-4 by ring,
        show (m:ℚ)-4+6*((S.erase p).card+1:ℚ) = (m:ℚ)+6-4+6*(S.erase p).card by ring]
    exact bound

/- The sieve deliberately keeps some composites. This can only enlarge
the Euler product. The two branches correspond to 5 dividing n or not. -/
set_option maxHeartbeats 3000000 in
lemma table (b : Bool) :
    let ps := ((List.range 4000).map (fun i => 6*i+5)).filter
      (fun p => (if b then p%5 != 1 else p != 5) &&
        [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73].all (fun d => decide (p ≤ d) || p % d != 0))
    10000 * ps.prod ≤ 21370 * (ps.map (fun p => p-1)).prod := by
  cases b <;> decide +kernel

lemma from_table (S : Finset ℕ) (l : List ℕ) (hl : l.Nodup) (sub : S ⊆ l.toFinset)
    (lo : ∀ p ∈ l, 2 ≤ p)
    (cert : 10000 * l.prod ≤ 21370 * (l.map (fun p => p-1)).prod) :
    (∏ p ∈ S, (p:ℚ)/(p-1:ℕ)) ≤ 21370/10000 := by
  have pos : ∀ p ∈ l.toFinset, 0 < p-1 := fun p hp => by
    have := lo p (List.mem_toFinset.mp hp)
    omega
  refine (Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => by positivity) ?_).trans ?_
  · intro p hp _
    rw [le_div_iff₀ (by exact_mod_cast pos p hp : (0:ℚ) < ↑(p-1:ℕ)), one_mul]
    exact_mod_cast Nat.sub_le p 1
  rw [Finset.prod_div_distrib, div_le_div_iff₀
    (Finset.prod_pos (fun p hp => by exact_mod_cast pos p hp)) (by norm_num)]
  have bound : 10000 * (∏ p ∈ l.toFinset, p) ≤ 21370 * ∏ p ∈ l.toFinset, (p-1) := by
    rw [List.prod_toFinset (fun p => p) hl, List.prod_toFinset (fun p => p-1) hl]
    simpa using cert
  rw [mul_comm _ (10000:ℚ)]
  have cb := Nat.cast_le (α := ℚ) |>.mpr bound
  push_cast at cb
  exact cb

lemma small (S : Finset ℕ) (b : Bool)
    (h : ∀ p ∈ S, Nat.Prime p ∧ p%6 = 5 ∧ p < 24005 ∧ (if b then p%5 ≠ 1 else p ≠ 5)) :
    (∏ p ∈ S, (p:ℚ)/(p-1:ℕ)) ≤ 21370/10000 := by
  apply from_table S _ _ _ _ (table b)
  · apply List.Nodup.filter
    exact List.Nodup.map (show Function.Injective (fun i : ℕ => 6*i+5) from
      fun i j eq => by dsimp at eq; omega) List.nodup_range
  · intro p hp
    obtain ⟨prime,res,ub,extra⟩ := h p hp
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩)
    · exact List.mem_map.mpr ⟨p/6, List.mem_range.mpr (by omega), by omega⟩
    · cases b <;> simpa using extra
    · apply List.all_eq_true.mpr
      intro d hd
      have hd' : 2 ≤ d := by simp at hd; omega
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
      by_cases le : p ≤ d
      · exact Or.inl le
      · exact Or.inr (fun e => by
          rcases prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero e) with e|e <;> omega)
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    omega

lemma div_three {n : ℕ} (hn : 3 ≤ n) (odd : Odd n) (comp : ¬ n.Prime)
    (sq : Squarefree n) (h3 : 3 ∣ n) (hd : n.totient ∣ n-1) :
    11000 < n.primeFactors.card := by
  have eq : n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (by omega), one_mul]
  have avoid (p : ℕ) (hp : p ∈ n.primeFactors) (d : ℕ) (h : d ∣ n) (lo : 2 ≤ d) :
      p % d ≠ 1 := by
    intro e
    have dp : d ∣ p-1 := by
      have e' := Nat.mod_add_div p d
      exact ⟨p/d, by omega⟩
    have dn : d ∣ n-1 := dp.trans ((Finset.dvd_prod_of_mem (fun p => p-1) hp).trans
      (by rw [← eq]; exact hd))
    have : d ∣ 1 := by
      have sub := Nat.dvd_sub h dn
      rwa [show n-(n-1) = 1 by omega] at sub
    exact (by omega : d ≠ 1) (Nat.eq_one_of_dvd_one this)
  let S := n.primeFactors.erase 3
  have mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,by omega⟩
  have res (p : ℕ) (hp : p ∈ S) : p%6 = 5 := by
    obtain ⟨ne,hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have ha := avoid p hp 3 h3 (by omega)
    have nz : p%3 ≠ 0 := fun e => by
      rcases pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e) with e|e <;> omega
    rcases pr.eq_two_or_odd with e|e
    · rw [e] at dv
      exact (odd.not_two_dvd_nat dv).elim
    · omega
  have phi : n.totient = 2 * ∏ p ∈ S, (p-1) := by
    rw [eq, ← Finset.mul_prod_erase _ _ mem]
    <;> rfl
  have mod3 : n.totient % 3 = 2 := by
    have h : (∏ p ∈ S, (p-1)) ≡ (∏ _p ∈ S, 1) [MOD 3] :=
      Nat.ModEq.prod fun p hp => by have := res p hp; unfold Nat.ModEq; omega
    rw [Finset.prod_const_one] at h
    rw [phi, Nat.mul_mod, show (∏ p ∈ S, (p-1)) % 3 = 1 from h]
    <;> rfl
  obtain ⟨k,hk⟩ := hd
  have big : 4 ≤ k := by
    have not1 : k ≠ 1 := fun e => comp ((Nat.totient_eq_iff_prime (by omega : 0<n)).mp
      (by simpa [e] using hk.symm))
    have mod : (n-1)%3 = 2 := by omega
    rw [hk, Nat.mul_mod, mod3] at mod
    omega
  have lower : (8:ℚ)/3 < ∏ p ∈ S, (p:ℚ)/(p-1:ℕ) := by
    have hnum : 3 * (∏ p ∈ S, p) = n := by
      exact (Finset.mul_prod_erase _ (fun p => p) mem).trans
        (Nat.prod_primeFactors_of_squarefree sq)
    have lt : 8 * (∏ p ∈ S, (p-1)) < 3 * ∏ p ∈ S, p := by
      have hmul := Nat.mul_le_mul_left n.totient big
      omega
    have pos : 0 < ∏ p ∈ S, (p-1) :=
      Finset.prod_pos fun p hp => by have := res p hp; omega
    rw [Finset.prod_div_distrib, div_lt_div_iff₀ (by norm_num)
      (by exact_mod_cast pos : (0:ℚ) < ∏ p ∈ S, ((p-1:ℕ):ℚ)), mul_comm _ (3:ℚ)]
    have cl := Nat.cast_lt (α := ℚ) |>.mpr lt
    push_cast at cl
    exact cl
  by_contra! hc
  let A := S.filter (fun p => p < 24005)
  let T := S.filter (fun p => ¬ p < 24005)
  have ha : (∏ p ∈ A, (p:ℚ)/(p-1:ℕ)) ≤ 21370/10000 := by
    apply small A (decide (5 ∣ n))
    intro p hp
    obtain ⟨hp,lt⟩ := Finset.mem_filter.mp hp
    have hp' := (Finset.mem_erase.mp hp).2
    refine ⟨Nat.prime_of_mem_primeFactors hp', res p hp, lt, ?_⟩
    simp only [decide_eq_true_eq]
    split
    · exact avoid p hp' 5 (by assumption) (by omega)
    · exact fun e => by subst p; exact ‹¬ 5 ∣ n› (Nat.mem_primeFactors.mp hp').2.1
  have ht := tail T 24005 (by norm_num) (fun p hp => by
    obtain ⟨hp,lt⟩ := Finset.mem_filter.mp hp
    exact ⟨by omega,res p hp⟩)
  have tc : T.card ≤ 11000 := (Finset.card_filter_le _ _).trans
    (Finset.card_erase_le.trans hc)
  have tc' : (T.card : ℚ) ≤ 11000 := by exact_mod_cast tc
  have ht' : (∏ p ∈ T, (p:ℚ)/(p-1:ℕ))^6 ≤ 90001/24001 := by
    norm_num at ht
    rw [Finset.prod_div_distrib]
    linarith only [ht, tc']
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p < 24005)] at lower
  have pow := pow_lt_pow_left₀ lower (by norm_num) (by norm_num : (6:ℕ) ≠ 0)
  rw [mul_pow] at pow
  have ha' := pow_le_pow_left₀ (by positivity) ha 6
  have both := mul_le_mul ha' ht' (by positivity) (by positivity)
  exact (not_lt_of_ge (by norm_num : (21370/10000:ℚ)^6 * (90001/24001) ≤ (8/3:ℚ)^6))
    (pow.trans_le both)

/-- The branch with 3 absent. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    ¬ 3 ∣ n → (n-1) % n.totient ≠ 0

/-- The branch with 3 present beyond the certified range. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    3 ∣ n → 11000 < n.primeFactors.card → (n-1) % n.totient ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a215486_R1.H2 := by
  intro h₁ h₂ n hn ho hc hs
  by_cases h : 3 ∣ n
  · intro e
    exact h₂ n hn ho hc hs h (div_three hn ho hc hs h (Nat.dvd_of_mod_eq_zero e)) e
  · exact h₁ n hn ho hc hs h

end OMA.R_oeis_a215486_R1_H2_R2
