import OMAReductions.R_oeis_a381464_R1

-- Credit: @kimihiro64

namespace DotA381464

theorem nat_squares_of_product {a b r : ℕ} (hc : a.Coprime b)
    (h : a*b=r^2) : ∃ s z : ℕ, a=s^2 ∧ b=z^2 ∧ r=s*z := by
  have hZ : (a:ℤ)*b=(r:ℤ)^2 := by exact_mod_cast h
  have square (x y : ℕ) (hxy : x.Coprime y) (e : (x:ℤ)*y=(r:ℤ)^2) :
      ∃ u : ℕ, x=u^2 := by
    obtain ⟨v,hv | hv⟩ := Int.sq_of_isCoprime hxy.isCoprime e
    · exact ⟨v.natAbs,by simpa using congrArg Int.natAbs hv⟩
    · exact ⟨v.natAbs,by simpa using congrArg Int.natAbs hv⟩
  obtain ⟨s,hsN⟩ := square a b hc hZ
  obtain ⟨z,hzN⟩ := square b a hc.symm (by simpa [mul_comm] using hZ)
  refine ⟨s,z,hsN,hzN,?_⟩
  apply Nat.pow_left_injective (n:=2) (by decide)
  change r^2=(s*z)^2
  rw [mul_pow,←hsN,←hzN,h]

theorem squares_gap {w n : ℤ} (hn : 1 ≤ n)
    (hl : (n-1)^2 < w^2) (hu : w^2 < n^2) : False := by
  let b := |w|
  have hb : 0 ≤ b := abs_nonneg _
  have hs : b^2=w^2 := sq_abs _
  by_cases h : b < n
  · have hb' : b ≤ n-1 := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hb') (show 0≤n-1+b by omega)
    rw [←hs] at hl
    nlinarith only [hp,hl]
  · have hp := mul_nonneg (sub_nonneg.mpr (show n≤b by omega)) (show 0≤b+n by omega)
    rw [←hs] at hu
    nlinarith only [hp,hu]

private theorem bounded_factor {s z u v q : ℕ} (hu : 1 ≤ u ∧ u ≤ 2)
    (hv : 1 ≤ v ∧ v ≤ 2) (hr : q+u=s*z)
    (he : s^2+v=q*z^2 ∨ q*z^2+v=s^2) : z ≤ 4 := by
  by_contra! hz
  have hri : (q:ℤ)+u=(s:ℤ)*z := by exact_mod_cast hr
  have hzI : (5:ℤ) ≤ z := by exact_mod_cast hz
  have hu1 : (1:ℤ) ≤ u := by exact_mod_cast hu.1
  have hu2 : (u:ℤ) ≤ 2 := by exact_mod_cast hu.2
  have hv2 : (v:ℤ) ≤ 2 := by exact_mod_cast hv.2
  let w : ℤ := 2*(s:ℤ)-(z:ℤ)^3
  let n : ℤ := (z:ℤ)^3
  have hn : 1 ≤ n := by dsimp [n]; nlinarith [mul_nonneg (sq_nonneg (z:ℤ)) (show 0≤(z:ℤ)-5 by omega)]
  have h25 : 25 ≤ (z:ℤ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(z:ℤ)-5 by omega) (show 0≤(z:ℤ)+5 by omega)]
  have ha := mul_nonneg (show 0≤(z:ℤ)-5 by omega) (sq_nonneg (z:ℤ))
  have hU := mul_nonneg (show 0≤(u:ℤ)-1 by omega) (sq_nonneg (z:ℤ))
  have hL := mul_nonneg (show 0≤2-(u:ℤ) by omega) (sq_nonneg (z:ℤ))
  have hv0 : (0:ℤ) ≤ v := by positivity
  refine squares_gap (w:=w) hn ?_ ?_
  all_goals
    rcases he with h | h
    · have H : (s:ℤ)^2+v=(q:ℤ)*z^2 := by exact_mod_cast h
      have E : w^2=n^2-4*(u:ℤ)*z^2-4*v := by
        dsimp [w,n]
        linear_combination 4*H + 4*(z:ℤ)^2*hri
      dsimp [n] at E ⊢
      nlinarith only [E,ha,hU,hL,h25,hv2,hv0]
    · have H : (q:ℤ)*z^2+v=(s:ℤ)^2 := by exact_mod_cast h
      have E : w^2=n^2-4*(u:ℤ)*z^2+4*v := by
        dsimp [w,n]
        linear_combination -4*H + 4*(z:ℤ)^2*hri
      dsimp [n] at E ⊢
      nlinarith only [E,ha,hU,hL,h25,hv2,hv0]

private theorem small_table :
    ∀ (s : Fin 67) (z : Fin 5) (u v : Fin 3),
      ((s.val)^2+v.val=(s.val*z.val-u.val)*z.val^2 ∨
        (s.val*z.val-u.val)*z.val^2+v.val=(s.val)^2) →
      0 < u.val → 0 < v.val → ¬ (s.val*z.val-u.val).Prime := by
  decide +kernel

theorem no_prime_small_shift_squares {q s z u v : ℕ} (hq : q.Prime)
    (hu : 1 ≤ u ∧ u ≤ 2) (hv : 1 ≤ v ∧ v ≤ 2) (hr : q+u=s*z)
    (he : s^2+v=q*z^2 ∨ q*z^2+v=s^2) : False := by
  have hz := bounded_factor hu hv hr he
  have hz3 : z^3 ≤ 64 := by exact Nat.pow_le_pow_left hz 3
  have hri : (q:ℤ)+u=(s:ℤ)*z := by exact_mod_cast hr
  have hv2 : (v:ℤ) ≤ 2 := by exact_mod_cast hv.2
  have hz3I : (z:ℤ)^3 ≤ 64 := by exact_mod_cast hz3
  have hs0 : (0:ℤ) ≤ s := by positivity
  have hu0 : (0:ℤ) ≤ u := by positivity
  have hv0 : (0:ℤ) ≤ v := by positivity
  have hbound : (s:ℤ)^2 ≤ 64*s+2 := by
    have H := mul_nonneg hs0 (sub_nonneg.mpr hz3I)
    have H' := mul_nonneg hu0 (sq_nonneg (z:ℤ))
    have E : (q:ℤ)*z^2=(s:ℤ)*z^3-u*z^2 := by linear_combination (z:ℤ)^2*hri
    rcases he with h|h
    · have hi : (s:ℤ)^2+v=(q:ℤ)*z^2 := by exact_mod_cast h
      nlinarith only [H,H',E,hi,hv0]
    · have hi : (q:ℤ)*z^2+v=(s:ℤ)^2 := by exact_mod_cast h
      nlinarith only [H,H',E,hi,hv2]
  have hs : s < 67 := by
    by_contra! h
    have hi : (67:ℤ) ≤ s := by exact_mod_cast h
    have H := mul_nonneg hs0 (show 0≤(s:ℤ)-67 by omega)
    nlinarith only [H,hbound,hi]
  have hq' : q=s*z-u := by omega
  subst q
  exact small_table ⟨s,hs⟩ ⟨z,by omega⟩ ⟨u,by omega⟩ ⟨v,by omega⟩ he hu.1 hv.1 hq

theorem no_prime_coprime_pronic {q r u v t : ℕ} (hq : q.Prime)
    (hu : 1 ≤ u ∧ u ≤ 2) (hv : 1 ≤ v ∧ v ≤ 2)
    (hr : r=q+u) (hco : t.Coprime (t+v))
    (he : t*(t+v)=q*r^2) : False := by
  have hdiv : q∣t*(t+v) := he.symm ▸ dvd_mul_right q _
  rcases hq.dvd_mul.mp hdiv with h|h
  · obtain ⟨b,hb⟩ := h
    have cp : b.Coprime (t+v) := hco.of_dvd_left ⟨q,by rw [hb,mul_comm]⟩
    have prod : b*(t+v)=r^2 := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rwa [←mul_assoc,←hb]
    obtain ⟨z,s,hz,hs,hr'⟩ := nat_squares_of_product cp prod
    apply no_prime_small_shift_squares (s:=s) (z:=z) hq hu hv
    · rw [←hr,hr',mul_comm]
    · exact Or.inr (by rw [←hz,←hb,←hs])
  · obtain ⟨b,hb⟩ := h
    have cp : t.Coprime b := hco.of_dvd_right ⟨q,by rw [hb,mul_comm]⟩
    have prod : t*b=r^2 := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rwa [show q*(t*b)=t*(q*b) by ring,←hb]
    obtain ⟨s,z,hs,hz,hr'⟩ := nat_squares_of_product cp prod
    apply no_prime_small_shift_squares (s:=s) (z:=z) hq hu hv
    · rw [←hr,hr']
    · exact Or.inl (by rw [←hs,←hz,←hb])


theorem prime_seed_first_pell {q r t : ℕ} (hq : q.Prime)
    (hr : r=q+1 ∨ r=q+2)
    (he : (2*t+1)^2=q*(2*r)^2+1) : False := by
  have hprod : t*(t+1)=q*r^2 := by nlinarith only [he]
  have hc : t.Coprime (t+1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right t)
  rcases hr with h | h
  · exact no_prime_coprime_pronic hq (u:=1) ⟨by decide,by decide⟩ (v:=1) ⟨by decide,by decide⟩ h hc hprod
  · exact no_prime_coprime_pronic hq (u:=2) ⟨by decide,by decide⟩ (v:=1) ⟨by decide,by decide⟩ h hc hprod

theorem prime_seed_second_pell_of_odd {q r t : ℕ} (hq : q.Prime)
    (hr : r=q+1 ∨ r=q+2) (ht : Odd t)
    (he : (t+1)^2=q*r^2+1) : False := by
  have hprod : t*(t+2)=q*r^2 := by nlinarith only [he]
  have hc : t.Coprime (t+2) := by
    apply Nat.coprime_self_add_right.mpr
    change t.gcd 2 = 1
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right t 2) with h | h
    · exact h
    · have hd := Nat.gcd_dvd_left t 2
      rw [h] at hd
      obtain ⟨k,hk⟩ := ht
      omega
  rcases hr with h | h
  · exact no_prime_coprime_pronic hq (u:=1) ⟨by decide,by decide⟩ (v:=2) ⟨by decide,by decide⟩ h hc hprod
  · exact no_prime_coprime_pronic hq (u:=2) ⟨by decide,by decide⟩ (v:=2) ⟨by decide,by decide⟩ h hc hprod

end DotA381464

namespace DotA381464

private theorem double_shift_square_exception {q s z : ℕ} (hq : q.Prime)
    (hr : q+1=2*(s*z))
    (he : s^2+1=q*z^2 ∨ q*z^2+1=s^2) : q=3 ∧ s=2 ∧ z=1 := by
  have hz0 : z≠0 := by intro h; simp [h] at hr
  have hri : (q:ℤ)+1=2*((s:ℤ)*z) := by exact_mod_cast hr
  let w : ℤ := (s:ℤ)-(z:ℤ)^3
  let n : ℤ := (z:ℤ)^3
  have eqn : w^2 = n^2-(z:ℤ)^2-1 ∨ w^2 = n^2-(z:ℤ)^2+1 := by
    rcases he with h|h
    · left
      have H : (s:ℤ)^2+1=(q:ℤ)*z^2 := by exact_mod_cast h
      dsimp [w,n]
      linear_combination H+(z:ℤ)^2*hri
    · right
      have H : (q:ℤ)*z^2+1=(s:ℤ)^2 := by exact_mod_cast h
      dsimp [w,n]
      linear_combination -H+(z:ℤ)^2*hri
  have hz1 : z=1 := by
    by_contra h
    have hz2 : (2:ℤ)  ≤  z := by exact_mod_cast (show 2 ≤ z by omega)
    have h4 : (4:ℤ)  ≤  (z:ℤ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (z:ℤ)-2 by omega) (show 0 ≤ (z:ℤ)+2 by omega)]
    have hm := mul_nonneg (show 0 ≤ (z:ℤ)-2 by omega) (sq_nonneg (z:ℤ))
    have hn : 1 ≤ n := by dsimp [n]; nlinarith only [hm,h4]
    refine squares_gap (w:=w) hn ?_ ?_
    all_goals
      dsimp [n] at eqn ⊢
      rcases eqn with d | d <;> nlinarith only [d,hm,h4]
  subst z
  simp only [one_pow,mul_one] at he hr
  have hri2 : (q:ℤ)+1=2*(s:ℤ) := by exact_mod_cast hr
  have h2 : s=2 := by
    have hs2 : 2 ≤ s := by have := hq.two_le; omega
    have hsi : (2:ℤ) ≤ s := by exact_mod_cast hs2
    have hs2le : s ≤ 2 := by
      by_contra! h
      have hi : (3:ℤ)  ≤  s := by exact_mod_cast h
      have H := mul_nonneg (show 0 ≤ (s:ℤ)-3 by omega) (show 0 ≤ (s:ℤ) by omega)
      rcases he with h|h
      · have E : (s:ℤ)^2+1=q := by exact_mod_cast h
        nlinarith only [E,hri2,H,hi]
      · have E : (q:ℤ)+1=(s:ℤ)^2 := by exact_mod_cast h
        nlinarith only [E,hri2,H,hi]
    omega
  exact ⟨by omega,h2,rfl⟩

private theorem prime_double_seed_pronic {q r T : ℕ} (hq : q.Prime)
    (hr : q+1=2*r) (he : T*(T+1)=q*r^2) : q=3 ∧ T=3 := by
  have hc : T.Coprime (T+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right T)
  have hdiv : q∣T*(T+1) := he.symm ▸ dvd_mul_right q _
  rcases hq.dvd_mul.mp hdiv with h|h
  · obtain ⟨b,hb⟩ := h
    have cp : b.Coprime (T+1) := hc.of_dvd_left ⟨q,by rw [hb,mul_comm]⟩
    have prod : b*(T+1)=r^2 := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rwa [←mul_assoc,←hb]
    obtain ⟨z,s,hz,hs,hr'⟩ := nat_squares_of_product cp prod
    have hqr : q+1=2*(s*z) := by rw [hr,hr',mul_comm z s]
    have eq : s^2+1=q*z^2 ∨ q*z^2+1=s^2 := Or.inr (by rw [←hz,←hb,←hs])
    obtain ⟨h1,h2,h3⟩ := double_shift_square_exception hq hqr eq
    exact ⟨h1,by simpa [h1,h3] using hb.trans (congrArg (q*·) hz)⟩
  · obtain ⟨b,hb⟩ := h
    have cp : T.Coprime b := hc.of_dvd_right ⟨q,by rw [hb,mul_comm]⟩
    have prod : T*b=r^2 := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rwa [show q*(T*b)=T*(q*b) by ring,←hb]
    obtain ⟨s,z,hs,hz,hr'⟩ := nat_squares_of_product cp prod
    have hqr : q+1=2*(s*z) := by rw [hr,hr']
    have eq : s^2+1=q*z^2 ∨ q*z^2+1=s^2 := Or.inl (by rw [←hs,←hz,←hb])
    obtain ⟨h1,h2,h3⟩ := double_shift_square_exception hq hqr eq
    norm_num [hs,hz,h1,h2,h3] at hb

theorem prime_seed_second_pell_exception {q r t : ℕ} (hq : q.Prime)
    (hr : r=q+1 ∨ r=q+2) (he : (t+1)^2=q*r^2+1) :
    q=3 ∧ r=4 ∧ t=6 := by
  by_cases ho : Odd t
  · exact (prime_seed_second_pell_of_odd hq hr ho he).elim
  have ht : t%2=0 := by
    by_contra! h
    exact ho (Nat.odd_iff.mpr (by omega))
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    rcases hr with hh|hh
    · norm_num at hh
      subst r
      have ub : t  ≤  3 := by
        by_contra! h
        have H := Nat.pow_le_pow_left (show 5  ≤  t+1 by omega) 2
        norm_num at H
        omega
      interval_cases t <;> norm_num at he
    · norm_num at hh
      subst r
      have ub : t  ≤  4 := by
        by_contra! h
        have H := Nat.pow_le_pow_left (show 6  ≤  t+1 by omega) 2
        norm_num at H
        omega
      interval_cases t <;> norm_num at he
  have hqodd := hq.eq_two_or_odd.resolve_left hq2
  have hprod : t*(t+2)=q*r^2 := by nlinarith only [he]
  have hre : r%2=0 := by
    by_contra! h
    have h1 : r%2=1 := by omega
    have le : (t*(t+2))%2=0 := by rw [Nat.mul_mod,ht]; simp
    have ri : (q*r^2)%2=1 := by
      rw [Nat.mul_mod,hqodd,one_mul,pow_two,Nat.mul_mod,h1]
    rw [hprod,ri] at le
    omega
  have hr1 : r=q+1 := by rcases hr with h|h <;> omega
  obtain ⟨T,hT⟩ := (Nat.dvd_iff_mod_eq_zero.mpr ht : 2∣t)
  obtain ⟨R,hR⟩ := (Nat.dvd_iff_mod_eq_zero.mpr hre : 2∣r)
  have heq : T*(T+1)=q*R^2 := by
    rw [hT,hR] at hprod
    nlinarith only [hprod]
  obtain ⟨h1,h2⟩ := prime_double_seed_pronic hq (by omega : q+1=2*R) heq
  exact ⟨h1,by omega,by omega⟩

end DotA381464

namespace DotA381464
open OMA.S_oeis_a381464

theorem exact_seed_three : a 3=6 := by
  let C : Set ℕ := {t | 1 ≤ t ∧ st 0 (2+t)=0}
  have h1 : (1:ℕ)∈C := by simp [C,st]
  have hm : sInf C=1 :=
    le_antisymm (Nat.sInf_le h1) (Nat.sInf_mem ⟨1,h1⟩).1
  have hf : fill (st 0) 2 2=3 := by
    have hz : st 0 2=0 := by simp [st]
    unfold fill
    rw [if_pos hz]
    change Function.update (st 0) 2 (2+sInf C) 2=3
    simp [hm]
  have hst : st 1 3=6 := by
    change Function.update (fill (st 0) 2) (fill (st 0) 2 2) (2*fill (st 0) 2 2) 3=6
    simp [hf]
  change st 2 3=6
  have hfill : fill (st 1) 3=st 1 := by simp [fill,hst]
  change Function.update (fill (st 1) 3) (fill (st 1) 3 3) (3*fill (st 1) 3 3) 3=6
  rw [hfill,hst]
  simp [hst]

theorem prime_seed_h1_case {q r t : ℕ} (hq : q.Prime)
    (hr : r=q+1 ∨ r=q+2) (ha : a q=r) :
    ¬ ((a t=t+1 ∧ t+1 < q*r ∧ (2*t+1)^2=q*(2*r)^2+1) ∨
        (a t=t+2 ∧ t+2 < q*r ∧ (t+1)^2=q*r^2+1)) := by
  rintro (⟨_,_,h⟩ | ⟨_,_,h⟩)
  · exact prime_seed_first_pell hq hr h
  · obtain ⟨rfl,rfl,_⟩ := prime_seed_second_pell_exception hq hr h
    rw [exact_seed_three] at ha
    omega

end DotA381464

namespace OMA.R_oeis_a381464_R1_H1_R1

open OMA.S_oeis_a381464

/-- Pell alternatives whose earlier index is composite. -/
def H1 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q*r →
    st (t-2) t = 0 → ¬ q.Prime →
    ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨
       (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1))

/-- Pell alternatives whose earlier prime index has a shift of at least three. -/
def H2 : Prop :=
  ∀ q r t : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q*r →
    st (t-2) t = 0 → q.Prime → q+3 ≤ r →
    ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨
       (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1))

theorem main : H1 → H2 → OMA.R_oeis_a381464_R1.H1 := by
  intro h1 h2 q r t hq hqr hrt haq har ht
  by_cases hp : q.Prime
  · by_cases hlarge : q+3 ≤ r
    · exact h2 q r t hq hqr hrt haq har ht hp hlarge
    · exact DotA381464.prime_seed_h1_case hp (by omega) haq
  · exact h1 q r t hq hqr hrt haq har ht hp

end OMA.R_oeis_a381464_R1_H1_R1

