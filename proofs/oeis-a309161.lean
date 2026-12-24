import OMAStatements.S_oeis_a309161
import Mathlib

namespace OMA.Aux309161
open OMA.S_oeis_a309161

lemma descend {p q m : ℕ} (h : IsOrderedMarkoffTriple p q m) (hq : 1 < q) :
    ∃ s : ℕ, 0 < s ∧ s < q ∧ q < m ∧ m+s = 3*p*q ∧ p^2+q^2+s^2 = 3*p*q*s := by
  obtain ⟨hp,hpq,hqm,he⟩ := h
  have hbig : m ≤ 3*p*q := by
    by_contra! hh
    nlinarith [Nat.mul_lt_mul_of_pos_right hh (by omega : 0 < m)]
  let s := 3*p*q-m
  have hs : m+s = 3*p*q := by dsimp [s]; omega
  have hm : m*s = p^2+q^2 := by nlinarith [congrArg (· * m) hs]
  have he' : p^2+q^2+s^2 = 3*p*q*s := by nlinarith [congrArg (· * s) hs]
  refine ⟨s,by
    by_contra! hz
    have hs0 : s = 0 := by omega
    rw [hs0,mul_zero] at hm
    nlinarith,?_,?_,hs,he'⟩ <;>
    zify at hp hpq hqm hq hs hm he' he ⊢
  all_goals
    have hn : (p:ℤ)^2+2*(q:ℤ)^2 < 3*p*q^2 := by
      by_cases h₁ : (p:ℤ) = 1
      · rw [h₁]; nlinarith [mul_pos (by omega : (0:ℤ) < q-1) (by omega : (0:ℤ) < q+1)]
      · have h₂ : (p:ℤ)^2 ≤ (q:ℤ)^2 := by gcongr
        nlinarith [mul_pos (by omega : (0:ℤ) < p-1) (sq_pos_of_pos (by omega : (0:ℤ) < q))]
    have hf : ((m:ℤ)-q)*(s-q) < 0 := by nlinarith [congrArg (· * (q:ℤ)) hs]
  · by_contra! hh; nlinarith [mul_nonneg (sub_nonneg.mpr hqm) (sub_nonneg.mpr hh)]
  · by_contra! hh
    have hh' : (m:ℤ) = q := by omega
    simp [hh'] at hf

lemma no_common (m : ℕ) : ∀ p q, IsOrderedMarkoffTriple p q m →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → ℓ ∣ q → ℓ ∣ m → False := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p q h ℓ hℓ hp hq hm
    have hqp : 1 < q := lt_of_lt_of_le hℓ.one_lt (Nat.le_of_dvd (by obtain ⟨_,_,_,_⟩ := h; omega) hq)
    obtain ⟨s,hsp,hsq,hqm,hs,he⟩ := descend h hqp
    have hd : ℓ ∣ s := by
      have : ℓ ∣ m+s := hs ▸ dvd_mul_of_dvd_right hq _
      exact (Nat.dvd_add_right hm).mp this
    obtain ⟨hpp,hpq,_,_⟩ := h
    by_cases hps : p ≤ s
    · exact ih q hqm p s ⟨hpp,hps,hsq.le,by nlinarith⟩ ℓ hℓ hp hd hq
    · exact ih q hqm s p ⟨hsp,by omega,hpq,by nlinarith⟩ ℓ hℓ hd hp hq

lemma coprimes {p q m : ℕ} (h : IsOrderedMarkoffTriple p q m) :
    p.Coprime m ∧ q.Coprime m := by
  have he := h.2.2.2
  constructor <;> by_contra! hn <;>
    obtain ⟨ℓ,hℓ,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn <;>
    have : Fact ℓ.Prime := ⟨hℓ⟩
  · have hp := (ZMod.natCast_eq_zero_iff p ℓ).mpr h₁
    have hm := (ZMod.natCast_eq_zero_iff m ℓ).mpr h₂
    have H := congrArg (fun v : ℕ => (v : ZMod ℓ)) he
    push_cast at H
    simp [hp,hm] at H
    exact no_common m p q h ℓ hℓ h₁ ((ZMod.natCast_eq_zero_iff q ℓ).mp H) h₂
  · have hq := (ZMod.natCast_eq_zero_iff q ℓ).mpr h₁
    have hm := (ZMod.natCast_eq_zero_iff m ℓ).mpr h₂
    have H := congrArg (fun v : ℕ => (v : ZMod ℓ)) he
    push_cast at H
    simp [hq,hm] at H
    exact no_common m p q h ℓ hℓ ((ZMod.natCast_eq_zero_iff p ℓ).mp H) h₁ h₂

lemma half_bound {p q m : ℕ} (h : IsOrderedMarkoffTriple p q m) (hm : 1 < m) : 2*q ≤ m := by
  by_cases hq : 1 < q
  · obtain ⟨s,hsp,hsq,hqm,hs,he⟩ := descend h hq
    obtain ⟨hp,hpq,_,ho⟩ := h
    zify at hp hpq hq hs hsq hqm he ho ⊢
    by_contra! hh
    have hf := mul_pos (by omega : (0:ℤ) < 2*q-m) (by omega : (0:ℤ) < 2*q-s)
    have h₁ : (p:ℤ)^2 ≤ (q:ℤ)^2 := by gcongr
    nlinarith [congrArg (· * (m:ℤ)) hs,congrArg (· * (q:ℤ)) hs,
      mul_nonneg (by omega : (0:ℤ) ≤ p-1) (sq_nonneg (q:ℤ))]
  · omega

lemma solve_ratio (m : ℕ) (hm : 1 < m) (p q a b : ℤ)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hp' : 2*p ≤ m) (hq' : 2*q ≤ m) (ha' : 2*a ≤ m) (hb' : 2*b ≤ m)
    (h₁ : p^2+q^2+(m:ℤ)^2 = 3*p*q*m) (h₂ : a^2+b^2+(m:ℤ)^2 = 3*a*b*m)
    (hu : IsUnit ((p*b : ℤ) : ZMod m)) (hr : (p:ZMod m)*b = (a:ZMod m)*q) :
    p = a ∧ q = b := by
  let D := p*b-a*q
  let B := p*b+a*q-3*(m:ℤ)*q*b
  have hid : D*B = (m:ℤ)^2*(q^2-b^2) := by
    dsimp [D,B]
    linear_combination b^2*h₁-q^2*h₂
  have hd : (m:ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [D,hr])
  obtain ⟨d,hd⟩ := hd
  have hmpos : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hm' : (m:ℤ) * (d*B) = m*(m*(q^2-b^2)) := by rw [hd] at hid; linear_combination hid
  have hmul := mul_left_cancel₀ hmpos.ne' hm'
  have H := congrArg (fun x : ℤ => (x : ZMod m)) hmul
  simp [B,← hr] at H
  have hd₂ : (m:ℤ) ∣ 2*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    apply hu.mul_right_cancel
    push_cast
    linear_combination H
  have hd₃ : (m:ℤ)^2 ∣ 2*D := by
    obtain ⟨e,he⟩ := hd₂
    refine ⟨e,?_⟩
    rw [hd]
    linear_combination (m:ℤ)*he
  have hpb : 2*(p*b) < (m:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') hb.le,
      mul_pos hmpos (show (0:ℤ) < m-b by omega)]
  have haq : 2*(a*q) < (m:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') hq.le,
      mul_pos hmpos (show (0:ℤ) < m-q by omega)]
  have hsmall : -(m:ℤ)^2 < 2*D ∧ 2*D < (m:ℤ)^2 := by
    dsimp [D]
    constructor <;> nlinarith [mul_nonneg hp.le hb.le,mul_nonneg ha.le hq.le]
  have hD : D = 0 := by
    rcases le_total 0 (2*D) with h|h
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt h hsmall.2 hd₃; omega
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (neg_nonneg.mpr h) (by linarith only [hsmall.1])
        (dvd_neg.mpr hd₃); omega
  rw [hD,zero_mul] at hid
  have hs : q^2 = b^2 := by
    have hh := (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hmpos.ne')
    linarith
  have hqb : q = b := by simpa [abs_of_pos hq,abs_of_pos hb] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hs
  change p*b-a*q = 0 at hD
  rw [hqb] at hD
  exact ⟨mul_right_cancel₀ hb.ne' (by linarith),hqb⟩

lemma modroot {p q m : ℕ} (h : IsOrderedMarkoffTriple p q m) :
    ∃ x : ZMod m, x*(q:ZMod m) = p ∧ x^2+1 = 0 := by
  have hq := (ZMod.isUnit_iff_coprime q m).mpr (coprimes h).2
  let x : ZMod m := p*(q:ZMod m)⁻¹
  have hv : x*(q:ZMod m) = p := by simp [x,mul_assoc,ZMod.inv_mul_of_unit _ hq]
  refine ⟨x,hv,?_⟩
  have he := congrArg (fun t : ℕ => (t : ZMod m)) h.2.2.2
  push_cast at he
  simp at he
  apply (hq.pow 2).mul_right_cancel
  rw [zero_mul,add_mul,← mul_pow,hv,one_mul]
  exact he

lemma canonical {m : ℕ} (hm : 1 < m) (x : ZMod m) (hx : x^2+1 = 0) :
    1 ≤ x.valMinAbs.natAbs ∧ x.valMinAbs.natAbs ≤ m/2 ∧ m ∣ x.valMinAbs.natAbs^2+1 := by
  have : Fact (1 < m) := ⟨hm⟩
  have : NeZero m := ⟨by omega⟩
  refine ⟨?_,ZMod.natAbs_valMinAbs_le _,?_⟩
  · by_contra! hn
    have hh : x.valMinAbs.natAbs = 0 := by omega
    have hz : x = 0 := by simpa using hh
    simp [hz] at hx
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_natAbs_valMinAbs]
    split_ifs <;> simpa using hx

lemma nat_ratio {p q a b m : ℕ} (hm : 1 < m)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hp' : 2*p ≤ m) (hq' : 2*q ≤ m) (ha' : 2*a ≤ m) (hb' : 2*b ≤ m)
    (h₁ : p^2+q^2+m^2 = 3*p*q*m) (h₂ : a^2+b^2+m^2 = 3*a*b*m)
    (hu : p.Coprime m ∧ b.Coprime m)
    (hr : (p:ZMod m)*b = (a:ZMod m)*q) : p = a ∧ q = b := by
  have hU := ((ZMod.isUnit_iff_coprime _ _).mpr hu.1).mul ((ZMod.isUnit_iff_coprime _ _).mpr hu.2)
  have h := solve_ratio m hm (p:ℤ) (q:ℤ) (a:ℤ) (b:ℤ)
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hp') (by exact_mod_cast hq') (by exact_mod_cast ha') (by exact_mod_cast hb')
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by simpa using hU) (by simpa using hr)
  exact_mod_cast h

end OMA.Aux309161

open OMA.Aux309161 OMA.S_oeis_a309161 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309161.main := by
  intro n _ hroot p q a b h₁ h₂
  let M := m n
  change IsOrderedMarkoffTriple p q M at h₁
  change IsOrderedMarkoffTriple a b M at h₂
  obtain ⟨hp,hpq,hqM,he₁⟩ := h₁
  obtain ⟨ha,hab,hbM,he₂⟩ := h₂
  by_cases hm : 1 < M
  swap
  · constructor <;> omega
  have H₁ : IsOrderedMarkoffTriple p q M := ⟨hp,hpq,hqM,he₁⟩
  have H₂ : IsOrderedMarkoffTriple a b M := ⟨ha,hab,hbM,he₂⟩
  have hq' := half_bound H₁ hm
  have hb' := half_bound H₂ hm
  have hp' : 2*p ≤ M := by omega
  have ha' : 2*a ≤ M := by omega
  obtain ⟨x,hx,hrx⟩ := modroot H₁
  obtain ⟨y,hy,hry⟩ := modroot H₂
  obtain ⟨t,ht,uniq⟩ := hroot
  have he := (uniq _ (canonical hm x hrx)).trans (uniq _ (canonical hm y hry)).symm
  rcases ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs.mp he with h|h
  · have hr : (p:ZMod M)*b = (a:ZMod M)*q := by rw [← hx,← hy,h]; ring
    exact nat_ratio hm hp (by omega) ha (by omega) hp' hq' ha' hb' he₁ he₂
      ⟨(coprimes H₁).1,(coprimes H₂).2⟩ hr
  · have hr : (p:ZMod M)*a = (b:ZMod M)*q := by
      rw [← hx,← hy,h]
      linear_combination -(b:ZMod M)*q*hry
    obtain ⟨hpb,hqa⟩ := nat_ratio hm hp (by omega) (by omega) ha hp' hq' hb' ha' he₁
      (by nlinarith) ⟨(coprimes H₁).1,(coprimes H₂).1⟩ hr
    omega
