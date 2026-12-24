import OMAStatements.S_mo_408153
private lemma S(x:ℤ)(s:ℕ)(h:(8:ℤ)∣x-1):(2:ℤ)^(s+3)∣x^2^s-1:=by
  induction s with
  |zero=>simpa
  |succ s ih=>
    obtain ⟨k,hk⟩:=(dvd_pow_self (2:ℤ) (by omega)).trans ih
    rw[pow_succ 2 s,pow_mul,show s+1+3=s+3+1 by omega,pow_succ,show (x^2^s)^2-1=(x^2^s-1)*(x^2^s+1) by ring]
    exact mul_dvd_mul ih ⟨k+1,by linarith⟩
theorem OMA.solution:type_of% @OMA.S_mo_408153.main:=by
  intro p r hp e he
  have hN:=Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos r)
  have P(a:ℤ)(ha:¬(p:ℤ)∣a):(p:ℤ)^e∣a^((p-1)*p^r)-1:=by
    subst he;by_cases h:p=2∧0<r
    · rw[if_pos h];rcases h with ⟨rfl,hr⟩;obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr.ne'
      have:=S (a^2) s (Int.eight_dvd_sq_sub_one_of_odd (by rw[←Int.not_even_iff_odd,even_iff_two_dvd];exact_mod_cast ha))
      rwa[show s+1+2=s+3 by omega,show (2-1)*2^(s+1)=2*2^s by rw[pow_succ];omega,pow_mul]
    · rw[if_neg h];have:=Fact.mk hp
      have hz:(a:ZMod p)≠0:=fun h0=>ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h0)
      have hd:(p:ℤ)∣a^(p-1)-1:=(ZMod.intCast_eq_intCast_iff_dvd_sub 1 (a^(p-1)) p).1 (by simp[ZMod.pow_card_sub_one_eq_one hz])
      simpa[one_pow,←pow_mul] using dvd_sub_pow_of_dvd_sub (p:=p) hd r
  refine ⟨P,fun d hd=>?_⟩
  have F(a:ℤ)(ha:¬(p:ℤ)∣a)(h2:¬(p:ℤ)^(e+1)∣a^((p-1)*p^r)-1):d∣(p:ℤ)^e:=by
    obtain ⟨u,hu⟩:=P a ha
    obtain ⟨k,hk⟩:=hd u fun ⟨v,hv⟩=>h2 ⟨v,by rw[hu,hv];ring⟩
    obtain ⟨M,hM⟩:=Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact IsCoprime.dvd_of_dvd_mul_right ⟨-k,u^M,by rw[hM,pow_succ'] at hk;linear_combination hk⟩ (hu▸hd a ha)
  have O(a:ℤ)(h:(p:ℤ)^(e+1)∣a^((p-1)*p^r)-1):orderOf (a:ZMod (p^(e+1)))∣(p-1)*p^r:=
    orderOf_dvd_of_pow_eq_one (by simpa[sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd (a^((p-1)*p^r)-1) (p^(e+1))).2 (by exact_mod_cast h))
  by_cases h2:p=2
  · subst h2;cases r with
    |zero=>subst he;exact F 3 (by norm_num) (by norm_num)
    |succ s=>
      rw[if_pos ⟨rfl,by omega⟩] at he;subst he
      refine F 5 (by norm_num) fun h=>?_
      have h3:=O 5 h;push_cast at h3;rw[ZMod.orderOf_five (s+2)] at h3
      exact absurd ((Nat.pow_dvd_pow_iff_le_right (by decide:1<2)).1 (by simpa using h3)) (by omega)
  · rw[if_neg (fun c=>h2 c.1)] at he;subst he;have:=Fact.mk hp
    refine F (1+p) (fun h=>hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast (dvd_add_left (dvd_refl (p:ℤ))).1 h))) fun h=>?_
    have h3:=O (1+p) h;push_cast at h3;rw[ZMod.orderOf_one_add_prime hp h2 (r+1),pow_succ'] at h3
    have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos r) h3)
    have:=hp.pos;omega
