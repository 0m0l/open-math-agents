import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1

/-!
# The first possible shared prime in the class 1 modulo 3

For @joshuadc11's reduction #108255, apply @bennybuoy's shared factor and
pointwise budget bounds. As in @justusklocke-cloud's parallel reduction
#88824, only six small primes in the class 1 modulo 768 require testing.
Here one test covers both obstructions. If x = 2^64 and x^t = -1 for odd t,
then x^e cannot be the opposite of (-1)^e, as raising both sides to t shows.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3

private lemma opposite {p t e : ℕ} (hp : p.Prime) (large : 2 < p) (ht : Odd t)
    (seed : p ∣ 2^(64*t)+1)
    (bad : (e % 2 = 0 ∧ p ∣ 2^(64*e)+1) ∨ (e % 2 = 1 ∧ 2^(64*e) % p = 1)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  let x := (2 : ZMod p)^64
  have neg (i : ℕ) (h : p ∣ 2^(64*i)+1) : x^i = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
    push_cast at hz
    rw [pow_mul] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have ne : (-1 : ZMod p) ≠ 1 := by
    intro he
    have hz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ p).mp hz))
  have swap : (x^e)^t = (-1)^e := by rw [← pow_mul,mul_comm,pow_mul,neg _ seed]
  rcases bad with ⟨h,d⟩|⟨h,d⟩
  · rw [neg _ d,ht.neg_one_pow,(Nat.even_iff.mpr h).neg_one_pow] at swap
    exact ne swap
  · have pos : x^e = 1 := by
      have eq : 2^(64*e) ≡ 1 [MOD p] := d.trans (Nat.mod_eq_of_lt (by omega : 1 < p)).symm
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
      push_cast at hcast
      rwa [pow_mul] at hcast
    rw [pos,one_pow,(Nat.odd_iff.mpr h).neg_one_pow] at swap
    exact ne swap.symm

private lemma table : ∀ j : Fin 29, 3 ≤ j.val →
    (∃ d ∈ [5,7,11,13,19,23,31,41,61,89,127], 1 < d ∧ d < 768*j.val+1 ∧ d ∣ 768*j.val+1) ∨
    ∃ e ∈ [14,18,19,30,48], (e % 2 = 0 ∧ 768*j.val+1 ∣ 2^(64*e)+1) ∨
      (e % 2 = 1 ∧ 2^(64*e) % (768*j.val+1) = 1) := by
  decide +kernel

private lemma seed_bound {a p : ℕ} (hp : p.Prime) (lo : 2100 ≤ p) (ha : a % 128 = 64)
    (seed : p ∣ 2^a+1) (res : p % 3 = 1) : p % 768 = 1 ∧ 22273 ≤ p := by
  have h64 : a = 64 * (a/64) := by omega
  rw [h64] at seed
  have dyadic : 256 ∣ p-1 := seed_prime_dvd_sub_one (t := 6) hp (by omega) (by decide) seed
  have shape : p = 768*(p/768)+1 := by omega
  refine ⟨by omega,?_⟩
  by_contra! lt
  let j : Fin 29 := ⟨p/768,by omega⟩
  have eq : 768*j.val+1 = p := shape.symm
  have test := table j (by dsimp [j]; omega)
  rw [eq] at test
  rcases test with ⟨d,_,hd,lt,dv⟩ | ⟨e,_,he⟩
  · exact (hp.eq_one_or_self_of_dvd d dv).elim (ne_of_gt hd) (ne_of_lt lt)
  · exact opposite hp (by omega) (show Odd (a/64) from ⟨a/128,by omega⟩) seed he

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1.H1 := by
  intro p n h _ S hS hz cap _ _ h5 _ _ _ _ _ _ _ _ ha hb mem seed res
  have ps := ((shared_factors h hS hz cap h5 ha hb).2 p mem seed).1
  have bound := kernel_pointwise_budget ps (fun z h => (hz z h).2) cap
  have pos := Finset.card_pos.mpr ⟨p,ps⟩
  exact ⟨ps,seed_bound ((hS p).mp ps).1 (by omega) ha seed res⟩
