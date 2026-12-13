import OMAReductions.R_oeis_a066023_R1
import Mathlib

namespace OMA.R_oeis_a066023_R1_H2_R1

private def phi (x : ℤ) : ℤ := x^6-x^5+x^4-x^3+x^2-x+1

private theorem split_seventh (x : ℤ) : x^7+1=(x+1)*phi x := by unfold phi; ring

private theorem phi_mod_shift (x : ℤ) :
    phi x=7+(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) := by unfold phi; ring

private theorem seven_shift_of_factor {m : ℤ} (h : (7:ℤ) ∣ phi m) : (7:ℤ) ∣ m+1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi m) 7).2 h
  dsimp [phi] at hz
  push_cast at hz
  have hRoot : ∀ x : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 → x+1=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m+1) 7).1
  push_cast
  exact hRoot (m:ZMod 7) hz

private theorem ramified_factor {m : ℤ} (h : (7:ℤ) ∣ m+1) :
    ∃ q : ℤ, IsCoprime (7:ℤ) q ∧ phi m=7*q := by
  obtain ⟨s,hs⟩ := h
  have hm : m=7*s-1 := by omega
  let c := 2401*s^6-2401*s^5+1029*s^4-245*s^3+35*s^2-3*s
  refine ⟨1+7*c, ⟨-c,1,by ring⟩,?_⟩
  rw [hm]
  dsimp [phi,c]
  ring

private theorem denominator_data {n m g u v : ℤ} (hg : g≠0)
    (hn : n+1=g*u) (hm : m+1=g*v) (hcop : IsCoprime u v)
    (hroot : n^7+1 ∣ m^7+1) :
    ¬(7:ℤ) ∣ u ∧ IsCoprime u (g*phi n) ∧ u ∣ phi m ∧ phi n ∣ v*phi m := by
  rw [split_seventh n,split_seventh m,hn,hm,mul_assoc,mul_assoc,
    mul_dvd_mul_iff_left hg] at hroot
  have huF : u∣phi m := hcop.dvd_of_dvd_mul_left ((dvd_mul_right u (phi n)).trans hroot)
  have h7 : ¬(7:ℤ) ∣ u := by
    intro hU
    have hN : (7:ℤ)∣n+1 := hn.symm ▸ dvd_mul_of_dvd_right hU g
    have hM : (7:ℤ)∣m+1 := seven_shift_of_factor (hU.trans huF)
    obtain ⟨a,_,haF⟩ := ramified_factor hN
    obtain ⟨b,hb,hbF⟩ := ramified_factor hM
    have hd' : (7:ℤ)*(u*a)∣7*(v*b) := by
      simpa [haF,hbF,mul_assoc,mul_left_comm,mul_comm] using hroot
    have hdb := (mul_dvd_mul_iff_left (by norm_num : (7:ℤ)≠0)).mp hd'
    have hub : u∣b := hcop.dvd_of_dvd_mul_left ((dvd_mul_right u a).trans hdb)
    obtain ⟨s,t,hEq⟩ := hb
    have hOne : (7:ℤ)∣1 := by
      rw [←hEq]
      exact dvd_add (dvd_mul_left (7:ℤ) s) (dvd_mul_of_dvd_right (hU.trans hub) t)
    norm_num at hOne
  have hp : Prime (7:ℤ) := by norm_num
  have hU : IsCoprime u (7:ℤ) := (hp.coprime_iff_not_dvd.mpr h7).symm
  have hUF : IsCoprime u (phi n) := by
    obtain ⟨c,d,hOne⟩ := hU
    let e := n^5-2*n^4+3*n^3-4*n^2+5*n-6
    have hF : phi n=7+(g*u)*e := by rw [←hn]; exact phi_mod_shift n
    exact ⟨c-d*g*e,d,by linear_combination hOne+d*hF⟩
  have hUG : IsCoprime u g := by
    obtain ⟨w,hw⟩ := huF
    obtain ⟨c,d,hOne⟩ := hU
    let e := m^5-2*m^4+3*m^3-4*m^2+5*m-6
    have hF : phi m=7+(g*v)*e := by rw [←hm]; exact phi_mod_shift m
    have hUGV : IsCoprime u (g*v) := by
      refine ⟨c+d*w,-d*e,?_⟩
      linear_combination hOne+d*hF-d*hw
    exact hUGV.of_mul_right_left
  exact ⟨h7,hUG.mul_right hUF,huF,(dvd_mul_left (phi n) u).trans hroot⟩

private theorem prime_factor_class {p : ℕ} {m : ℤ} (hp : p.Prime) (h7 : p≠7)
    (hF : (p:ℤ) ∣ phi m) : p % 14=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := -(m:ZMod p)
  have hD : (p:ℤ)∣(-m)^7-1 := by
    rw [show (-m)^7-1= -(m^7+1) by ring, split_seventh]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hF (m+1))
  have hX := (ZMod.intCast_zmod_eq_zero_iff_dvd ((-m)^7-1) p).2 hD
  push_cast at hX
  have hx : x^7=1 := sub_eq_zero.mp hX
  have hx1 : x≠1 := by
    intro he
    have hShift : (p:ℤ) ∣ m+1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m+1) p).1
      push_cast
      change -(m:ZMod p)=1 at he
      linear_combination -he
    obtain ⟨a,ha⟩ := hShift
    obtain ⟨b,hb⟩ := hF
    have h7D : (p:ℤ)∣(7:ℤ) := by
      refine ⟨b-a*(m^5-2*m^4+3*m^3-4*m^2+5*m-6),?_⟩
      linear_combination -phi_mod_shift m+hb-(m^5-2*m^4+3*m^3-4*m^2+5*m-6)*ha
    have h7Nat : p∣(7:ℕ) := by exact_mod_cast h7D
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7Nat).elim hp.ne_one h7
  have hPrim : IsPrimitiveRoot x 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hx) hx1
  have hx0 : x≠0 := by intro h; rw [h] at hx; norm_num at hx
  obtain ⟨j,hj⟩ := hPrim.dvd_of_pow_eq_one (p-1) (ZMod.pow_card_sub_one_eq_one hx0)
  have hp2 : p≠2 := by omega
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  have htwo := hp.two_le
  omega

private theorem denominator_bound {u : ℤ} (hu : 1 < u)
    (hclass : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p % 14=1) : 29 ≤ u := by
  have hAbs : (u.natAbs:ℤ)=u := Int.natAbs_of_nonneg (by omega)
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (show u.natAbs≠1 by omega)
  have hpu' : (p:ℤ)∣u := by rw [←hAbs]; exact_mod_cast hpu
  have hmod := hclass p hp hpu'
  have hp29 : 29 ≤ p := by
    by_contra! hlt
    have hP : p=15 := by have := hp.two_le; omega
    subst p
    norm_num at hp
  have hle := Int.le_of_dvd (by omega : 0 < u) hpu'
  omega

/-- The normalized fractional branch when the base shift is prime to seven. -/
def H1 : Prop :=
  ∀ n m g u v : ℤ, 2 ≤ n → 0 < g → n+1=g*u → m+1=g*v →
    29 ≤ u → u<v → v<(n^2-n+1)*u →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4) →
    IsCoprime u v → IsCoprime u (g*phi n) → IsCoprime (7:ℤ) (g*phi n) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p % 14=1) →
    u ∣ phi m → phi n ∣ v*phi m → False

/-- The normalized fractional branch after removing seven from both cyclotomic factors. -/
def H2 : Prop :=
  ∀ n m g u v a b : ℤ, 202 ≤ n → 0 < g → (7:ℤ) ∣ g →
    n+1=g*u → m+1=g*v → 29 ≤ u → u<v → v<(n^2-n+1)*u →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4) →
    IsCoprime u v → IsCoprime u (g*phi n) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p % 14=1) →
    phi n=7*a → phi m=7*b → IsCoprime (7:ℤ) a → IsCoprime (7:ℤ) b →
    u ∣ b → a ∣ v*b → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1.H2
  dsimp only
  intro n m hn hcap hlo hhi _ hnon hroot
  let g := (n+1).gcd (m+1)
  let u := (n+1)/g
  let v := (m+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hnu : n+1=g*u := by
    simpa only [u,g,mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left (n+1) (m+1))).symm
  have hmv : m+1=g*v := by
    simpa only [v,g,mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right (n+1) (m+1))).symm
  have huv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hu : 1 < u := by
    have hpos : 0 < u := Nat.div_gcd_pos_of_pos_left (m+1) (by omega)
    by_contra! h
    have he : u=1 := by omega
    apply hnon
    refine ⟨v,?_⟩
    simpa [he,hnu] using hmv
  have hgz : (0:ℤ)<g := by exact_mod_cast hg
  have hnz : (2:ℤ)≤n := by exact_mod_cast hn
  have hnuz : (n:ℤ)+1=g*u := by exact_mod_cast hnu
  have hmvz : (m:ℤ)+1=g*v := by exact_mod_cast hmv
  have hrootz : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hroot
  have huvz : IsCoprime (u:ℤ) (v:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact huv
  have hulow : (u:ℤ)<v := by
    have he : (n:ℤ) < m := by exact_mod_cast hlo
    apply lt_of_mul_lt_mul_left _ hgz.le
    rw [←hnuz,←hmvz]
    omega
  have huhigh : (v:ℤ)<((n:ℤ)^2-n+1)*u := by
    have he : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast hhi
    apply lt_of_mul_lt_mul_left _ hgz.le
    rw [←hmvz, mul_left_comm (g:ℤ) ((n:ℤ)^2-n+1) (u:ℤ), ←hnuz]
    linarith only [he, show ((n:ℤ)^2-n+1)*((n:ℤ)+1)=(n:ℤ)^3+1 by ring]
  obtain ⟨hseven,hcop,hum,hrest⟩ := denominator_data hgz.ne' hnuz hmvz huvz hrootz
  have hclass : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (u:ℤ) → p%14=1 := by
    intro p hp hpu
    exact prime_factor_class hp (by rintro rfl; exact hseven hpu) (hpu.trans hum)
  have hmin := denominator_bound (by exact_mod_cast hu) hclass
  by_cases hr : (7:ℤ)∣(g:ℤ)
  · have hN : (7:ℤ)∣(n:ℤ)+1 := hnuz.symm ▸ dvd_mul_of_dvd_left hr _
    have hM : (7:ℤ)∣(m:ℤ)+1 := hmvz.symm ▸ dvd_mul_of_dvd_left hr _
    obtain ⟨a,ha,hA⟩ := ramified_factor hN
    obtain ⟨b,hb,hB⟩ := ramified_factor hM
    have hG := Int.le_of_dvd hgz hr
    have hBig : (202:ℤ)≤n := by
      have hm := mul_le_mul hG hmin (by norm_num) hgz.le
      linarith only [hm,hnuz]
    have hUB : (u:ℤ)∣b := by
      rw [hB] at hum
      have hp : Prime (7:ℤ) := by norm_num
      exact (hp.coprime_iff_not_dvd.mpr hseven).symm.dvd_of_dvd_mul_left hum
    have hAB : a∣(v:ℤ)*b := by
      rw [hA,hB,mul_left_comm (v:ℤ)] at hrest
      exact (mul_dvd_mul_iff_left (by norm_num : (7:ℤ)≠0)).mp hrest
    exact h2 n m g u v a b hBig hgz hr hnuz hmvz hmin hulow huhigh hcap huvz hcop
      hclass hA hB ha hb hUB hAB
  · have hp : Prime (7:ℤ) := by norm_num
    have hNotF : ¬(7:ℤ)∣phi (n:ℤ) := by
      intro hf
      have hd := seven_shift_of_factor hf
      rw [hnuz] at hd
      exact (hp.dvd_mul.mp hd).elim hr hseven
    have hSevenCop := (hp.coprime_iff_not_dvd.mpr hr).mul_right
      (hp.coprime_iff_not_dvd.mpr hNotF)
    exact h1 n m g u v hnz hgz hnuz hmvz hmin hulow huhigh hcap huvz hcop hSevenCop
      hclass hum hrest

end OMA.R_oeis_a066023_R1_H2_R1
