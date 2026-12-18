import OMAReductions.R_oeis_a076481_R1_H2_R1

/-
Half-support reconstruction for alecdibble's squarefree cofactor branch
(merged PR #172104). Both tests take only one set of primes of half the
original rank; neither the exponent nor the other half is an input.

Partition the primes equally, orienting the halves u,v by T/u ≥ S/v,
where T,S are their divisor sums. Writing A = 3^(a+1), a failure gives
                (Au)v - ((A−1)T)S = 1.
When v is small we read A from T/(T−u), then v by a modular inverse.
Otherwise we read Au by a modular inverse, then A by its 3-adic valuation.
The remaining check in either case is a prescribed divisor-sum quotient.
-/

namespace OMA.R_oeis_a076481_R1_H2_R1_H1_R1

open Finset

private theorem partition {F : Finset ℕ} (h4 : 4 ≤ F.card) (he : F.card % 2 = 0) :
    ∃ U V : Finset ℕ, U ∪ V = F ∧ Disjoint U V ∧ 2 ≤ U.card ∧ U.card = V.card ∧
    (∏ q ∈ U, q) * (∏ q ∈ V, (q + 1)) ≤ (∏ q ∈ U, (q + 1)) * (∏ q ∈ V, q) := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (show F.card/2 ≤ F.card by omega)
  let V := F \ U
  have hv : V.card = U.card := by rw [show V = F \ U from rfl,card_sdiff_of_subset hU]; omega
  have hd : Disjoint U V := disjoint_sdiff_self_right
  have hun : U ∪ V = F := union_sdiff_of_subset hU
  rcases le_total ((∏ q ∈ U, q) * (∏ q ∈ V, (q + 1)))
      ((∏ q ∈ U, (q + 1)) * (∏ q ∈ V, q)) with h|h
  · exact ⟨U,V,hun,hd,by omega,hv.symm,h⟩
  · exact ⟨V,U,by rw [union_comm,hun],hd.symm,by omega,hv,by rwa [mul_comm,mul_comm _ (∏ q ∈ U, q)]⟩

private theorem scale {u v T S k : ℕ} (hA : 9 ≤ 3^k) (hv : 0<v)
    (ht : u<T) (hs : v<S) (hor : u*S ≤ T*v)
    (he : 3^k*u*v = (3^k-1)*T*S+1) :
    Nat.log 3 (T/(T-u)) = k := by
  let A := 3^k
  let E := T-u
  let D := A*u-(A-1)*T
  change 9 ≤ A at hA
  change A*u*v = (A-1)*T*S+1 at he
  have hAE : (A-1)+1=A := by omega
  have hl : (A-1)*T < A*u := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hs.le) (by omega)
  have hd : D+(A-1)*T=A*u := by unfold D; omega
  have hE : E+u=T := by unfold E; omega
  have hD : D+A*E=T := by
    have hx := congrArg (fun z => z*T) hAE
    have hy := congrArg (fun z => A*z) hE
    linarith only [hx,hy,hd]
  have hd0 : 0 < D := by unfold D; omega
  have he0 : 0 < E := by unfold E; omega
  have hB : D*v = (A-1)*T*(S-v)+1 := by
    have hz := congrArg (fun z => z*v) hd
    have hg := congrArg (fun z => (A-1)*T*z) (Nat.sub_add_cancel hs.le)
    linarith only [hz,hg,he]
  have hC : (S-v)*u ≤ E*v := by
    have hz := congrArg (fun z => u*z) (Nat.sub_add_cancel hs.le)
    have hg := congrArg (fun z => z*v) hE
    linarith only [hz,hg,hor]
  have hu' : u<T*E*v := lt_of_lt_of_le ht <|
    le_trans (Nat.le_mul_of_pos_right _ he0) (Nat.le_mul_of_pos_right _ hv)
  have hDu : D*u < A*T*E := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    calc
      _ = D*v*u := by ring
      _ = (A-1)*T*((S-v)*u)+u := by rw [hB]; ring
      _ < (A-1)*T*(E*v)+T*E*v := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hC) hu'
      _ = A*T*E*v := by
        calc
          _ = ((A-1)+1)*T*E*v := by ring
          _ = _ := by rw [hAE]
  have hT : T < 2*u := by
    have h2 := Nat.mul_le_mul_right E (show 2 ≤ A by omega)
    omega
  have hDa : D < 2*A*E := by
    apply Nat.lt_of_mul_lt_mul_right (a := u)
    calc
      _ < A*T*E := hDu
      _ ≤ A*(2*u)*E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT.le)
      _ = _ := by ring
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact (Nat.le_div_iff_mul_le he0).mpr (show A*E ≤ T by omega)
  · rw [pow_succ]
    apply (Nat.div_lt_iff_lt_mul he0).mpr
    change T < A * 3 * E
    linarith only [hD,hDa]

private theorem invert {P V G S : ℕ} (he : P*V=G*S+1) (hl : P<S) :
    V.Coprime S ∧ ((V:ZMod S)⁻¹).val=P := by
  have hc : V.Coprime S := by
    have hd := Nat.gcd_dvd_left V S
    have hx : V.gcd S ∣ G*S+1 := he ▸ dvd_mul_of_dvd_right hd P
    have hh : V.gcd S ∣ 1 :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right V S) G)).mpr hx
    exact Nat.eq_one_of_dvd_one hh
  have hh : (P:ZMod S)*(V:ZMod S) = 1 := by
    rw [←Nat.cast_mul,he]
    simp
  have hz : (V:ZMod S)⁻¹=P := by
    calc
      _ = 1 * (V:ZMod S)⁻¹ := (one_mul _).symm
      _ = _ := by rw [←hh,mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,mul_one]
  exact ⟨hc,by rw [hz,ZMod.val_natCast,Nat.mod_eq_of_lt hl]⟩


def H1 : Prop := ∀ U : Finset ℕ, 2 ≤ U.card →
    let u := ∏ q ∈ U, q
    let T := ∏ q ∈ U, (q + 1)
    let A := 3 ^ Nat.log 3 (T / (T - u))
    let L := (A - 1) * T
    let v := ((↑(A * u) : ZMod L)⁻¹).val
    let V := v.primeFactors
    let S := ∏ q ∈ V, (q + 1)
    9 ≤ A → U.card = V.card → Disjoint U V → v = ∏ q ∈ V, q →
    (∀ q ∈ U ∪ V, q.Prime ∧ A < q ∧ q % 3 = 1) →
    u * S ≤ T * v → (A - 1) ∣ u * v - 1 →
    ((A / 3 * (u * v) - 1) / 2).Prime →
    S ≠ (A * u * v - 1) / L

def H2 : Prop := ∀ V : Finset ℕ, 2 ≤ V.card →
    let v := ∏ q ∈ V, q
    let S := ∏ q ∈ V, (q + 1)
    let P := ((↑v : ZMod S)⁻¹).val
    let A := 3 ^ (P.factorization 3)
    let u := P / A
    let U := u.primeFactors
    let T := ∏ q ∈ U, (q + 1)
    9 ≤ A → P = A * u → U.card = V.card → Disjoint U V → u = ∏ q ∈ U, q →
    (∀ q ∈ U ∪ V, q.Prime ∧ A < q ∧ q % 3 = 1) →
    u * S ≤ T * v → (A - 1) * T < v → (A - 1) ∣ u * v - 1 →
    ((A / 3 * (u * v) - 1) / 2).Prime →
    (A - 1) * T ≠ (P * v - 1) / S

theorem main : H1 → H2 → OMA.R_oeis_a076481_R1_H2_R1.H1 := by
  intro h1 h2 a m ha h4 hev
  let A := 3^(a+1)
  change (A - 1) ∣ m - 1 → _
  intro hdiv hq hp heq
  have hA : 9 ≤ A := Nat.pow_le_pow_right (by decide : 0<3) (show 2 ≤ a+1 by omega)
  have hm : m ≠ 0 := by
    intro h
    simp [h] at h4
  have hprod : m = ∏ q ∈ m.primeFactors, q := by
    refine (Nat.prod_primeFactors_pow_factorization hm).trans (prod_congr rfl ?_)
    intro q h
    rw [(hq q h).2.2,pow_one]
  obtain ⟨U,V,hun,hd,hU,hcard,hor⟩ := partition h4 hev
  have hV : 2 ≤ V.card := hcard ▸ hU
  have hr : ∀ q ∈ U ∪ V, q.Prime ∧ A<q ∧ q%3=1 := by
    rw [hun]
    exact fun q h => ⟨(Nat.mem_primeFactors.mp h).1,(hq q h).1,(hq q h).2.1⟩
  have hpu : ∀ q ∈ U, q.Prime := fun q h => (hr q (mem_union_left _ h)).1
  have hpv : ∀ q ∈ V, q.Prime := fun q h => (hr q (mem_union_right _ h)).1
  let u := ∏ q ∈ U, q
  let v := ∏ q ∈ V, q
  let T := ∏ q ∈ U, (q+1)
  let S := ∏ q ∈ V, (q+1)
  let L := (A-1)*T
  have hu : 0<u := prod_pos fun q h => (hpu q h).pos
  have hv : 0<v := prod_pos fun q h => (hpv q h).pos
  have ht : u<T := prod_lt_prod_of_nonempty (fun q h => (hpu q h).pos)
    (fun q _ => Nat.lt_succ_self q) (card_pos.mp (by omega))
  have hs : v<S := prod_lt_prod_of_nonempty (fun q h => (hpv q h).pos)
    (fun q _ => Nat.lt_succ_self q) (card_pos.mp (by omega))
  have hmu : m = u*v := by rw [←hun,prod_union hd] at hprod; exact hprod
  have hf : u.primeFactors = U := Nat.primeFactors_prod hpu
  have hg : v.primeFactors = V := Nat.primeFactors_prod hpv
  have he : A*u*v=L*S+1 := by
    rw [←hun,prod_union hd,hmu] at heq
    change _ = A*(u*v) at heq
    rw [mul_assoc,←heq]
    unfold L T S
    ring
  have hP : ((A/3*(u*v)-1)/2).Prime := by
    rw [←hmu,show A/3 = 3^a by
      unfold A
      rw [pow_succ,Nat.mul_div_cancel _ (by decide)]]
    exact hp
  rw [hmu] at hdiv
  have hl : 1<L := by
    have h := Nat.le_mul_of_pos_right (A-1) (show 0<T by omega)
    unfold L
    omega
  rcases lt_trichotomy v L with h|h|h
  · have hk := scale hA hv ht hs hor he
    have hz := (invert (show v*(A*u) = S*L+1 by rw [mul_comm,S.mul_comm,he]) h).2
    specialize h1 U hU
    dsimp only at h1
    rw [hk] at h1
    change ((↑(3^(a+1)*(∏ q ∈ U,q)):ZMod ((3^(a+1)-1)*(∏ q ∈ U,(q+1))))⁻¹).val=v at hz
    rw [hz,hg] at h1
    apply h1 hA hcard hd rfl hr hor hdiv hP
    change S = (A*u*v-1)/L
    rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  · have hh : L ∣ 1 := by
      rw [h] at he
      apply (Nat.dvd_add_iff_right (dvd_mul_right L S)).mpr
      rw [←he]
      exact dvd_mul_left _ _
    exact (show L≠1 by omega) (Nat.eq_one_of_dvd_one hh)
  · have hx : A*u < S := by
      apply Nat.lt_of_mul_lt_mul_right (a := L)
      have hx := Nat.mul_le_mul_left (A*u) (show L+1≤v by omega)
      have ha' := Nat.le_mul_of_pos_right A hu
      rw [Nat.mul_add,mul_one,he,L.mul_comm S] at hx
      omega
    have hz := (invert he hx).2
    have hn : ¬3∣u := by
      intro h3
      have hq3 : 3 ∈ U := by
        rw [←hf]
        exact Nat.mem_primeFactors.mpr ⟨by decide,h3,hu.ne'⟩
      have hh := (hr 3 (mem_union_left _ hq3)).2.1
      omega
    have hk : (A*u).factorization 3 = a+1 := by
      rw [Nat.factorization_mul (by omega : A≠0) hu.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
      unfold A
      rw [Nat.factorization_pow,Finsupp.smul_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
      simp
    specialize h2 V hV
    dsimp only at h2
    change ((↑(∏ q ∈ V,q) : ZMod (∏ q ∈ V,(q+1)))⁻¹).val=A*u at hz
    rw [hz,hk] at h2
    have hdv : A*u/3^(a+1)=u := Nat.mul_div_cancel_left _ (by omega : 0<A)
    rw [hdv,hf] at h2
    apply h2 hA rfl hcard hd rfl hr hor h hdiv hP
    change L = (A*u*v-1)/S
    rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
end OMA.R_oeis_a076481_R1_H2_R1_H1_R1
