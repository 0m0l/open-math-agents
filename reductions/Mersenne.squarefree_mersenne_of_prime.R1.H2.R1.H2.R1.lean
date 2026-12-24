import OMAReductions.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1

-- Credit: @ledester
/- A square divisor leaves a cofactor congruent to 7 modulo 8.
If composite, its factors can be oriented so the first is 1 modulo 8q
and the second is 7 modulo 8 and 1 modulo 2q. -/
namespace OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H2_R1

/-- Prime cofactor, distinct from the repeated prime. -/
def H1 : Prop := ∀ q p r : ℕ, q.Prime → 3 ≤ q → p.Prime → p%8 = 7 →
  2*q ∣ p-1 → r.Prime → r ≠ p → r%8 = 7 → 2*q ∣ r-1 →
  mersenne q ≠ p^2*r

/-- Composite cofactor with a forced large factor. -/
def H2 : Prop := ∀ q p a b : ℕ, q.Prime → 3 ≤ q → p.Prime → p%8 = 7 →
  2*q ∣ p-1 → 8*q+1 ≤ a → 8*q ∣ a-1 → 2*q+1 ≤ b → 2*q ∣ b-1 →
  b%8 = 7 → mersenne q ≠ p^2*(a*b)

section Proof

private theorem prime_residue {q p : ℕ} (hq : q.Prime) (ho : Odd q)
    (hp : p.Prime) (hd : p ∣ mersenne q) :
    p ≡ 1 [MOD q] ∧ (p%8 = 1 ∨ p%8 = 7) := by
  let : Fact p.Prime := ⟨hp⟩
  have ord := OMA.R_Mersenne_squarefree_mersenne_of_prime_R1.orderOf_two_eq hq hp hd
  have ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hpow : (2 : ZMod p)^q = 1 := ord ▸ pow_orderOf_eq_one (2 : ZMod p)
    rw [h,zero_pow hq.ne_zero] at hpow
    exact zero_ne_one hpow
  have hp2 : p ≠ 2 := by
    intro he
    apply ne
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mpr (by rw [he])
  have dvd := ZMod.orderOf_dvd_card_sub_one ne
  rw [ord] at dvd
  refine ⟨((Nat.modEq_iff_dvd' hp.one_le).mpr dvd).symm,?_⟩
  have hpow : (2 : ZMod p)^q = 1 := by rw [← ord,pow_orderOf_eq_one]
  obtain ⟨k,hk⟩ := ho
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  refine ⟨(2 : ZMod p)^(k+1),?_⟩
  rw [← pow_add,show (k+1)+(k+1) = q+1 by omega,pow_succ,hpow,one_mul]

private theorem residue {q : ℕ} (hq : q.Prime) (ho : Odd q) (d : ℕ)
    (hd : d ∣ mersenne q) : d ≡ 1 [MOD q] ∧ (d%8 = 1 ∨ d%8 = 7) := by
  induction d using induction_on_primes with
  | zero => exact False.elim ((mersenne_pos.mpr hq.pos).ne' (zero_dvd_iff.mp hd))
  | one => exact ⟨Nat.ModEq.refl _,Or.inl rfl⟩
  | prime_mul p a hp ih =>
    obtain ⟨h1,h2⟩ := prime_residue hq ho hp (dvd_trans (dvd_mul_right p a) hd)
    obtain ⟨h3,h4⟩ := ih (dvd_trans (dvd_mul_left a p) hd)
    refine ⟨by simpa using h1.mul h3,?_⟩
    rw [Nat.mul_mod]
    rcases h2 with h|h <;> rcases h4 with g|g <;> rw [h,g] <;> decide

private theorem lift {q d : ℕ} (ho : Odd q) (hd : 1 < d) (e : d ≡ 1 [MOD q])
    (h : d%8 = 7) : 2*q ∣ d-1 :=
  ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega)
    ((Nat.modEq_iff_dvd' hd.le).mp e.symm)

private theorem not_cube {p q : ℕ} (hp : p%8 = 7) (eq : mersenne q = p^2*p) : False := by
  have h : 2^q = (p+1)*(p*(p-1)+1) := by
    have h1 : p = p-1+1 := by omega
    have h2 : 2^q = p^2*p+1 := by
      unfold mersenne at eq
      have := Nat.one_le_two_pow (n := q)
      omega
    rw [h2]
    nlinarith [congrArg (fun x => p*p*x) h1,congrArg (fun x => p*x) h1]
  have odd : Odd (p*(p-1)+1) := by
    obtain ⟨k,hk⟩ : 2 ∣ p-1 := by omega
    exact ⟨p*k,by rw [hk]; ring⟩
  have co := odd.coprime_two_right.pow_right q
  have he := co.dvd_of_dvd_mul_left (show p*(p-1)+1 ∣ 2^q*1 by rw [h,mul_one]; exact dvd_mul_left _ _)
  have := Nat.eq_one_of_dvd_one he
  have hpos : 0 < p*(p-1) := Nat.mul_pos (by omega) (by omega)
  omega

theorem main : H1 → H2 → OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1.H2 := by
  intro A B q p hq hp h7 hs
  have hm := mersenne_pos.mpr hq.pos
  have h3 : 3 ≤ q := by
    by_contra! h
    have hq2 : q = 2 := by have := hq.two_le; omega
    have hl := Nat.le_of_dvd hm hs
    rw [hq2,show mersenne 2 = 3 by decide] at hl
    nlinarith [show 7 ≤ p by omega]
  have ho := hq.odd_of_ne_two (by omega)
  have pp := prime_residue hq ho hp (dvd_trans (dvd_pow (dvd_refl p) (by decide : 2 ≠ 0)) hs)
  have pd := lift ho hp.one_lt pp.1 h7
  obtain ⟨r,eq⟩ := hs
  have hr : r%8 = 7 := by
    have hd : 8 ∣ 2^q := pow_dvd_pow 2 h3
    have e : mersenne q % 8 = 7 := by unfold mersenne; have := Nat.one_le_two_pow (n := q); omega
    rw [eq,pow_two,Nat.mul_mod,Nat.mul_mod p p,h7] at e
    simpa using e
  have rd : r ∣ mersenne q := eq ▸ dvd_mul_left _ _
  by_cases prime : r.Prime
  · exact A q p r hq h3 hp h7 pd prime (by rintro rfl; exact not_cube h7 eq) hr
      (lift ho prime.one_lt (residue hq ho r rd).1 hr) eq
  obtain ⟨a,ha,ha2,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ r)).mp prime
  obtain ⟨b,hb⟩ := ha
  have hb2 : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    nlinarith
  have finish : ∀ x y : ℕ, 1 < x → 1 < y → r = x*y → x%8 = 1 → y%8 = 7 → False := by
    intro x y hx hy er ex ey
    have dx : x ∣ mersenne q := dvd_trans ⟨y,er⟩ rd
    have dy : y ∣ mersenne q := dvd_trans (by rw [er]; exact dvd_mul_left _ _) rd
    have cx : Nat.Coprime 8 q := ho.coprime_two_left.pow_left 3
    have ux : 8*q ∣ x-1 := cx.mul_dvd_of_dvd_of_dvd (by omega)
      ((Nat.modEq_iff_dvd' hx.le).mp (residue hq ho x dx).1.symm)
    have uy := lift ho hy (residue hq ho y dy).1 ey
    have := Nat.le_of_dvd (by omega : 0 < x-1) ux
    have := Nat.le_of_dvd (by omega : 0 < y-1) uy
    exact B q p x y hq h3 hp h7 pd (by omega) ux (by omega) uy ey (by rw [← er,eq])
  have ra := (residue hq ho a (dvd_trans ⟨b,hb⟩ rd)).2
  have rb := (residue hq ho b (dvd_trans (by rw [hb]; exact dvd_mul_left _ _) rd)).2
  rw [hb,Nat.mul_mod] at hr
  rcases ra with u|u <;> rcases rb with v|v
  · rw [u,v] at hr; contradiction
  · exact finish a b ha2 hb2 hb u v
  · exact finish b a hb2 ha2 (by rw [hb,mul_comm]) v u
  · rw [u,v] at hr; contradiction

end Proof
end OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1_H2_R1

