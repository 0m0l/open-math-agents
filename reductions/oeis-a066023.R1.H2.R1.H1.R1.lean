import OMAReductions.R_oeis_a066023_R1_H2_R1
import Mathlib


namespace LittleMimir.A066023.LocalSeventhRoots

/-- An interval shorter than the CRT prefix modulus has at most one lift. -/
theorem interval_residue_unique {lo hi q x y : ℤ} (hwidth : hi-lo<q)
    (hx0 : lo≤x) (hx1 : x≤hi) (hy0 : lo≤y) (hy1 : y≤hi)
    (h : q∣x-y) : x=y := by
  rcases le_total y x with hxy | hyx
  · have hh := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤x-y) (by omega : x-y<q) h
    omega
  · have h' : q∣y-x := by simpa only [neg_sub] using dvd_neg.mpr h
    have hh := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0≤y-x) (by omega : y-x<q) h'
    omega

/-- The candidate tested by the prefix algorithm is the only integer in the
interval with its residue. -/
theorem interval_residue_lift {lo hi q x residue : ℤ} (hq : 0<q) (hwidth : hi-lo<q)
    (hx0 : lo≤x) (hx1 : x≤hi) (h : q∣x-residue) : x=lo+(residue-lo)%q := by
  let y := lo+(residue-lo)%q
  have hy0 : lo≤y := by dsimp [y]; linarith only [Int.emod_nonneg (residue-lo) hq.ne']
  have hy1 : y≤lo+q-1 := by dsimp [y]; have := Int.emod_lt_of_pos (residue-lo) hq; omega
  have hyD : q∣residue-y := by
    have hEq := Int.emod_add_mul_ediv (residue-lo) q
    exact ⟨(residue-lo)/q,by dsimp [y]; linear_combination -hEq⟩
  have hD : q∣x-y := by
    have hh := dvd_add h hyD
    simpa only [sub_add_sub_cancel] using hh
  exact interval_residue_unique (lo := lo) (hi := lo+q-1) (by omega) hx0 (by omega) hy0 hy1 hD

private def F (m : ℤ) : ℤ := m^6-m^5+m^4-m^3+m^2-m+1

theorem seventh_split (m : ℤ) : m^7+1=(m+1)*F m := by unfold F; ring

/-- Modulo the ramified prime, the sole seventh root of minus one is minus one. -/
theorem seven_first_power (m : ℤ) : (7:ℤ)∣m^7+1 ↔ (7:ℤ)∣m+1 := by
  have h : ∀ x : ZMod 7, x^7+1=0 ↔ x+1=0 := by decide
  constructor
  · intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m^7+1) 7).2 hd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m+1) 7).1
    push_cast at hz ⊢
    exact (h _).mp hz
  · intro hd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m+1) 7).2 hd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m^7+1) 7).1
    push_cast at hz ⊢
    exact (h _).mpr hz

theorem seven_shift_unit {m : ℤ} (h : (7:ℤ)∣m+1) :
    ∃ u : ℤ, IsCoprime (7:ℤ) u ∧ F m=7*u := by
  obtain ⟨z,hz⟩ := h
  have hm : m=7*z-1 := by omega
  let C := 2401*z^6-2401*z^5+1029*z^4-245*z^3+35*z^2-3*z
  refine ⟨1+7*C, ⟨-C,1,by ring⟩,?_⟩
  rw [hm]
  dsimp [F,C]
  ring

/-- For every exponent at least two, the full 7-adic root condition is
exactly a single residue modulo one lower power of seven. -/
theorem seven_higher_power (m : ℤ) (k : ℕ) :
    (7:ℤ)^(k+2)∣m^7+1 ↔ (7:ℤ)^(k+1)∣m+1 := by
  have h1 {e : ℕ} (he : 1≤e) : (7:ℤ)∣(7:ℤ)^e := by
    simpa only [pow_one] using pow_dvd_pow (7:ℤ) he
  constructor
  · intro hh
    have hm := (seven_first_power m).1 ((h1 (by omega : 1≤k+2)).trans hh)
    obtain ⟨u,hu,hU⟩ := seven_shift_unit hm
    rw [seventh_split,hU] at hh
    have hh' : (7:ℤ)*7^(k+1)∣7*((m+1)*u) := by
      simpa [pow_succ',mul_comm,mul_left_comm,mul_assoc] using hh
    have hD := (mul_dvd_mul_iff_left (by norm_num : (7:ℤ)≠0)).mp hh'
    exact (hu.pow_left).dvd_of_dvd_mul_right hD
  · intro hh
    obtain ⟨u,_,hU⟩ := seven_shift_unit ((h1 (by omega : 1≤k+1)).trans hh)
    rw [seventh_split,hU]
    have hh' := dvd_mul_of_dvd_right hh u
    simpa [pow_succ',mul_comm,mul_left_comm,mul_assoc] using mul_dvd_mul_left (7:ℤ) hh'

private theorem seven_ne_zero {p : ℕ} (hp : p.Prime) (h7 : p≠7) : (7:ZMod p)≠0 := by
  intro hz
  have hd : (p:ℤ)∣7 := (ZMod.intCast_zmod_eq_zero_iff_dvd (7:ℤ) p).1 (by exact_mod_cast hz)
  have hN : p∣(7:ℕ) := by exact_mod_cast hd
  exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hN).elim hp.ne_one h7

private theorem first_dvd_of_pow_dvd {p e : ℕ} (he : 1≤e) {x : ℤ} (h : (p:ℤ)^e∣x) : (p:ℤ)∣x := by
  have hPow : (p:ℤ)∣(p:ℤ)^e := by simpa only [pow_one] using pow_dvd_pow (p:ℤ) he
  exact hPow.trans h

private theorem root_cast {p : ℕ} {x : ℤ} (h : (p:ℤ)∣x^7-1) : (x:ZMod p)^7=1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^7-1) p).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

private theorem nonramified_lift {p e : ℕ} (hp : p.Prime) (h7 : p≠7) {x y : ℤ}
    (hEq : (x:ZMod p) = (y:ZMod p)) (hy : (y:ZMod p)≠0)
    (h : (p:ℤ)^e∣x^7-y^7) : (p:ℤ)^e∣x-y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa)
  let G : ℤ := ∑ a ∈ Finset.range 7, x^a*y^(7-1-a)
  have hG : G*(x-y)=x^7-y^7 := geom_sum₂_mul x y 7
  have hGz : (G:ZMod p)≠0 := by
    have hC : (G:ZMod p)=7*(y:ZMod p)^6 := by
      simp only [G,Int.cast_sum,Int.cast_mul,Int.cast_pow,hEq,geom_sum₂_self]
      norm_num
    rw [hC]
    exact mul_ne_zero (seven_ne_zero hp h7) (pow_ne_zero _ hy)
  have hD : ¬ (p:ℤ)∣G := fun hh => hGz ((ZMod.intCast_zmod_eq_zero_iff_dvd G p).2 hh)
  apply hpZ.pow_dvd_of_dvd_mul_left e hD
  rwa [hG]

/-- A nonramified seventh root generator supplies the complete list of local
seventh roots at a prime power. -/
theorem prime_power_roots_from_generator {p e : ℕ} (hp : p.Prime) (h7 : p≠7) (he : 1≤e)
    {s x : ℤ} (hs : (p:ℤ)^e∣s^7-1) (hs1 : ¬ (p:ℤ)∣s-1) :
    (p:ℤ)^e∣x^7-1 ↔ ∃ i : Fin 7, (p:ℤ)^e∣x-s^i.val := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsPow := root_cast (first_dvd_of_pow_dvd he hs)
  have hsNe : (s:ZMod p)≠1 := by
    intro h
    apply hs1
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (s-1) p).1
    push_cast
    simp [h]
  have hsPrim : IsPrimitiveRoot (s:ZMod p) 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hsPow) hsNe
  have hsP (i : ℕ) : (p:ℤ)^e∣(s^i)^7-1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact hs.trans (sub_one_dvd_pow_sub_one (s^7) i)
  constructor
  · intro hx
    have hxPow := root_cast (first_dvd_of_pow_dvd he hx)
    obtain ⟨i,hi,hiEq⟩ := hsPrim.eq_pow_of_pow_eq_one hxPow
    let ix : Fin 7 := ⟨i,hi⟩
    have hiCast : (x:ZMod p) = ((s^ix.val:ℤ):ZMod p) := by simpa [ix] using hiEq.symm
    have hyNe : ((s^ix.val:ℤ):ZMod p)≠0 := by
      intro hz
      rw [hiCast,hz] at hxPow
      norm_num at hxPow
    have hpow : (p:ℤ)^e∣x^7-(s^ix.val)^7 := by
      rw [show x^7-(s^ix.val)^7=(x^7-1)-((s^ix.val)^7-1) by ring]
      exact dvd_sub hx (hsP ix.val)
    exact ⟨ix,nonramified_lift hp h7 hiCast hyNe hpow⟩
  · rintro ⟨i,hi⟩
    let y := s^i.val
    let G : ℤ := ∑ a ∈ Finset.range 7, x^a*y^(7-1-a)
    have hG : G*(x-y)=x^7-y^7 := geom_sum₂_mul x y 7
    have hpow : (p:ℤ)^e∣x^7-y^7 := hG ▸ dvd_mul_of_dvd_right hi G
    have h := dvd_add hpow (hsP i.val)
    simpa only [y,sub_add_sub_cancel] using h

/-- If seven does not divide `p-1`, the nonramified seventh-root list is a singleton. -/
theorem prime_power_seventh_root_unique {p e : ℕ} (hp : p.Prime) (h7 : p≠7) (he : 1≤e)
    (hNo : ¬ (7:ℕ)∣p-1) {x : ℤ} : (p:ℤ)^e∣x^7-1 ↔ (p:ℤ)^e∣x-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hx
    have hxPow := root_cast (first_dvd_of_pow_dvd he hx)
    have hxOne : (x:ZMod p)=1 := by
      by_contra h
      have hPrim : IsPrimitiveRoot (x:ZMod p) 7 :=
        isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
          ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hxPow) h
      have hnz : (x:ZMod p)≠0 := by intro hz; rw [hz] at hxPow; norm_num at hxPow
      exact hNo (hPrim.dvd_of_pow_eq_one (p-1) (ZMod.pow_card_sub_one_eq_one hnz))
    have hEq : (x:ZMod p)=((1:ℤ):ZMod p) := by simpa using hxOne
    have hP : (p:ℤ)^e∣x^7-(1:ℤ)^7 := by simpa using hx
    exact nonramified_lift hp h7 hEq (by simp) hP
  · intro hx
    exact hx.trans (sub_one_dvd_pow_sub_one x 7)

/-- The CRT projector sum has the same residue as an integer satisfying all
selected local congruences. -/
theorem crt_prefix_dvd {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {q r inv : ι → ℤ} {x : ℤ} (hcop : (s : Set ι).Pairwise (fun i j => IsCoprime (q i) (q j)))
    (hlocal : ∀ i ∈ s, q i ∣ x-r i)
    (hinv : ∀ i ∈ s, q i ∣ (∏ j ∈ s.erase i,q j)*inv i-1) :
    (∏ i ∈ s,q i) ∣ x-(∑ i ∈ s,r i*(∏ j ∈ s.erase i,q j)*inv i) := by
  let P (i : ι) := ∏ j ∈ s.erase i,q j
  let T (i : ι) := r i*P i*inv i
  change (∏ i ∈ s,q i) ∣ x-(∑ i ∈ s,T i)
  apply Finset.prod_dvd_of_coprime hcop
  intro i hi
  have hSum : q i ∣ ∑ j ∈ s.erase i,T j := by
    apply Finset.dvd_sum
    intro j hj
    have hij : i≠j := (Finset.mem_erase.mp hj).1.symm
    have hD : q i∣P j := Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hij,hi⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD (r j)) (inv j)
  have hOwn : q i∣T i-r i := by
    obtain ⟨v,hv⟩ := hinv i hi
    refine ⟨r i*v,?_⟩
    dsimp [T,P]
    linear_combination (r i)*hv
  have hR : q i∣(∑ j ∈ s,T j)-r i := by
    rw [←Finset.sum_erase_add s T hi]
    rw [add_sub_assoc]
    exact dvd_add hSum hOwn
  have hD := dvd_sub (hlocal i hi) hR
  rw [sub_sub_sub_cancel_right] at hD
  exact hD

/-- Even after reducing the seven-adic modulus, the full modulus exceeds the
candidate interval width. -/
theorem reduced_modulus_covers_window {n : ℤ} (hn : 2≤n) :
    7*(n^3-n-1)<n^7+1 := by
  have h4 : 16≤n^4 := by
    have h := pow_le_pow_left₀ (show (0:ℤ)≤2 by decide) hn 4
    norm_num at h
    exact h
  have hP := mul_nonneg (show 0≤n^3 by positivity) (show 0≤n^4-7 by omega)
  nlinarith only [hP,hn]

end LittleMimir.A066023.LocalSeventhRoots





namespace LittleMimir.A066023.RationalDenominator

open LocalSeventhRoots

theorem seven_shift_of_factor {m : ℤ} (h : (7:ℤ)∣F m) : (7:ℤ)∣m+1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (F m) 7).2 h
  dsimp [F] at hz
  push_cast at hz
  have hRoot : ∀ x : ZMod 7, x^6-x^5+x^4-x^3+x^2-x+1=0 → x+1=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m+1) 7).1
  push_cast
  exact hRoot (m:ZMod 7) hz

theorem factor_minus_seven (x : ℤ) :
    F x=7+(x+1)*(x^5-2*x^4+3*x^3-4*x^2+5*x-6) := by unfold F; ring

private theorem normalized_dvd {n m g u v : ℤ} (hg : g≠0)
    (hn : n+1=g*u) (hm : m+1=g*v) :
    n^7+1∣m^7+1 ↔ u*F n∣v*F m := by
  rw [seventh_split n,seventh_split m,hn,hm,mul_assoc,mul_assoc,mul_dvd_mul_iff_left hg]

/-- The reduced denominator contributes a separate condition, coprime to
 the cyclotomic factor of the base. Seven stays in the common shift. -/
theorem normalized_root_iff {n m g u v : ℤ} (hg : g≠0)
    (hn : n+1=g*u) (hm : m+1=g*v) (hcop : IsCoprime u v) :
    n^7+1∣m^7+1 ↔ ¬(7:ℤ)∣u ∧ IsCoprime u (F n) ∧ u∣F m ∧ F n∣v*F m := by
  rw [normalized_dvd hg hn hm]
  constructor
  · intro hd
    have huF : u∣F m := hcop.dvd_of_dvd_mul_left ((dvd_mul_right u (F n)).trans hd)
    have h7 : ¬(7:ℤ)∣u := by
      intro hU
      have hN : (7:ℤ)∣n+1 := hn.symm ▸ dvd_mul_of_dvd_right hU g
      have hM : (7:ℤ)∣m+1 := seven_shift_of_factor (hU.trans huF)
      obtain ⟨a,ha,haF⟩ := seven_shift_unit hN
      obtain ⟨b,hb,hbF⟩ := seven_shift_unit hM
      have hd' : (7:ℤ)*(u*a)∣7*(v*b) := by simpa [haF,hbF,mul_assoc,mul_left_comm,mul_comm] using hd
      have hdb := (mul_dvd_mul_iff_left (by norm_num : (7:ℤ)≠0)).mp hd'
      have hub : u∣b := hcop.dvd_of_dvd_mul_left ((dvd_mul_right u a).trans hdb)
      obtain ⟨s,t,hEq⟩ := hb
      have hOne : (7:ℤ)∣1 := by
        rw [← hEq]
        exact dvd_add (dvd_mul_left (7:ℤ) s) (dvd_mul_of_dvd_right (hU.trans hub) t)
      norm_num at hOne
    have hp : Prime (7:ℤ) := by norm_num
    have hU : IsCoprime u (7:ℤ) := (hp.coprime_iff_not_dvd.mpr h7).symm
    have hUF : IsCoprime u (F n) := by
      obtain ⟨c,d,hOne⟩ := hU
      let E := n^5-2*n^4+3*n^3-4*n^2+5*n-6
      have hF : F n=7+(g*u)*E := by rw [←hn]; exact factor_minus_seven n
      exact ⟨c-d*g*E,d,by linear_combination hOne+d*hF⟩
    exact ⟨h7,hUF,huF,(dvd_mul_left (F n) u).trans hd⟩
  · rintro ⟨_,hc,hu,hF⟩
    exact hc.mul_dvd (dvd_mul_of_dvd_right hu v) hF

theorem prime_residue_one_of_factor {p : ℕ} {m : ℤ} (hp : p.Prime) (h7 : p≠7)
    (hF : (p:ℤ)∣F m) : (7:ℕ)∣p-1 := by
  by_contra h
  have hM : (p:ℤ)∣(-m)^7-1 := by
    rw [show (-m)^7-1= -(m^7+1) by ring,seventh_split]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hF (m+1))
  have hP := (prime_power_seventh_root_unique hp h7 (e := 1) (by decide) h).1 (by simpa using hM)
  have hShift : (p:ℤ)∣m+1 := by
    have h' := dvd_neg.mpr hP
    simpa only [pow_one,neg_sub,sub_neg_eq_add,add_comm] using h'
  have h7Int : (p:ℤ)∣(7:ℤ) := by
    obtain ⟨u,hu⟩ := hShift
    obtain ⟨w,hw⟩ := hF
    refine ⟨w-u*(m^5-2*m^4+3*m^3-4*m^2+5*m-6),?_⟩
    linear_combination -factor_minus_seven m+hw-(m^5-2*m^4+3*m^3-4*m^2+5*m-6)*hu
  have h7Nat : p∣(7:ℕ) := by exact_mod_cast h7Int
  exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7Nat).elim hp.ne_one h7

/-- A nontrivial reduced shifted denominator is at least 29. -/
theorem denominator_ge_29 {n m g u v : ℤ} (hg : g≠0)
    (hn : n+1=g*u) (hm : m+1=g*v) (hcop : IsCoprime u v)
    (hu : 1<u) (h : n^7+1∣m^7+1) : 29≤u := by
  obtain ⟨h7,_,huF,_⟩ := (normalized_root_iff hg hn hm hcop).1 h
  have hAbs : (u.natAbs:ℤ)=u := Int.natAbs_of_nonneg (by omega)
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (show u.natAbs≠1 by omega)
  have hpu' : (p:ℤ)∣u := by rw [←hAbs]; exact_mod_cast hpu
  have hp7 : p≠7 := by rintro rfl; exact h7 hpu'
  have hpMod := prime_residue_one_of_factor hp hp7 (hpu'.trans huF)
  have hp29 : 29≤p := by
    by_contra! hlt
    have hP : p=8 ∨ p=15 ∨ p=22 := by have := hp.two_le; omega
    rcases hP with rfl|rfl|rfl <;> norm_num at hp
  have hle := Int.le_of_dvd (by omega : 0<u) hpu'
  omega

/-- Every prime power allocated to the reduced denominator is a full prime
 power of the base shift. -/
theorem denominator_coprime_common_shift {n m g u v : ℤ} (hg : g≠0)
    (hn : n+1=g*u) (hm : m+1=g*v) (hcop : IsCoprime u v) (h : n^7+1∣m^7+1) :
    IsCoprime u g := by
  obtain ⟨h7,_,huF,_⟩ := (normalized_root_iff hg hn hm hcop).1 h
  obtain ⟨w,hw⟩ := huF
  have hp : Prime (7:ℤ) := by norm_num
  obtain ⟨c,d,hcd⟩ := (hp.coprime_iff_not_dvd.mpr h7).symm
  let B := m^5-2*m^4+3*m^3-4*m^2+5*m-6
  have hE : F m=7+(g*v)*B := by rw [←hm]; exact factor_minus_seven m
  have hUV : IsCoprime u (g*v) := by
    refine ⟨c+d*w,-d*B,?_⟩
    linear_combination hcd+d*hE-d*hw
  exact hUV.of_mul_right_left

end LittleMimir.A066023.RationalDenominator





open scoped BigOperators

namespace LittleMimir.PrimeCover

private def phi (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private def scale (n : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 5 => n^2
  | 6 => n
  | _ => 1

private def sign (i : Fin 7) : ℤ := if i.val = 3 then 1 else -1

private def correction (n : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 5 => n+1
  | 6 => -(n+1)
  | _ => 0

private theorem label_identity (n t : ℤ) (i : Fin 7) :
    scale n i * ((1-(n+1)*t) - (-n)^i.val) =
      (n+1) * (sign i * witness n t i) + correction n i * phi n := by
  fin_cases i <;> norm_num [scale, sign, correction, witness, phi] <;> ring

private theorem sign_square (i : Fin 7) : sign i * sign i = 1 := by
  fin_cases i <;> norm_num [sign]

private theorem cast_pow_eq_one_of_dvd {p : ℕ} {z : ℤ}
    (hd : (p : ℤ) ∣ z^7-1) : (z : ZMod p)^7 = 1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (z^7-1) p).2 hd
  push_cast at hz
  exact sub_eq_zero.mp hz

private theorem prime_not_dvd_seven {p : ℕ} (hp : p.Prime) (hp7 : p ≠ 7) :
    ¬(p : ℤ) ∣ 7 := by
  intro h
  have hd : p ∣ (7 : ℕ) := by exact_mod_cast h
  exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd).elim hp.ne_one hp7

/-- Every unramified prime power in the cyclotomic factor belongs to exactly one label. -/
theorem prime_power_witness_ne_seven {n t : ℤ} {p e : ℕ} (hp : p.Prime) (hp7 : p ≠ 7)
    (he : 1 ≤ e) (hphi : (p : ℤ)^e ∣ phi n)
    (hroot : n^7+1 ∣ ((n+1)*t-1)^7+1) :
    ∃ i : Fin 7, (p : ℤ)^e ∣ witness n t i ∧
      ∀ j : Fin 7, (p : ℤ) ∣ witness n t j → j = i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa)
  have hpdvd : (p : ℤ) ∣ (p : ℤ)^e := by
    simpa only [pow_one] using pow_dvd_pow (p : ℤ) he
  have hpPhi := hpdvd.trans hphi
  have hzPhi := (ZMod.intCast_zmod_eq_zero_iff_dvd (phi n) p).2 hpPhi
  have h7z : (7 : ZMod p) ≠ 0 := by
    intro hz
    exact prime_not_dvd_seven hp hp7
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (7 : ℤ) p).1 (by exact_mod_cast hz))
  have hn1z : ((n+1 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hn1 : (n : ZMod p) = -1 := by
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    unfold phi at hzPhi
    push_cast at hzPhi
    rw [hn1] at hzPhi
    norm_num at hzPhi
    exact h7z hzPhi
  have hn1dvd : ¬(p : ℤ) ∣ n+1 := fun hd =>
    hn1z ((ZMod.intCast_zmod_eq_zero_iff_dvd (n+1) p).2 hd)
  let x : ℤ := -n
  let s : ℤ := 1-(n+1)*t
  have hSplit : n^7+1 = (n+1)*phi n := by unfold phi; ring
  have hN := hSplit ▸ (dvd_mul_of_dvd_right hphi (n+1))
  have hxQ : (p : ℤ)^e ∣ x^7-1 := by
    have hxx : x^7-1 = -(n^7+1) := by dsimp [x]; ring
    exact hxx.symm ▸ dvd_neg.mpr hN
  have hsQ : (p : ℤ)^e ∣ s^7-1 := by
    have hss : s^7-1 = -(((n+1)*t-1)^7+1) := by dsimp [s]; ring
    exact hss.symm ▸ dvd_neg.mpr (hN.trans hroot)
  have hxPow := cast_pow_eq_one_of_dvd (hpdvd.trans hxQ)
  have hsPow := cast_pow_eq_one_of_dvd (hpdvd.trans hsQ)
  have hxne : (x : ZMod p) ≠ 1 := by
    intro hx1
    apply hn1z
    simp only [x, Int.cast_neg, neg_eq_iff_eq_neg] at hx1
    push_cast
    simp [hx1]
  have hxPrim : IsPrimitiveRoot (x : ZMod p) 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hxPow) hxne
  obtain ⟨k, hk, hks⟩ := hxPrim.eq_pow_of_pow_eq_one hsPow
  let i : Fin 7 := ⟨k,hk⟩
  let y : ℤ := x^k
  have hyCast : (y : ZMod p) = (s : ZMod p) := by simpa [y] using hks
  have hyQ : (p : ℤ)^e ∣ y^7-1 := by
    have hyPow : y^7 = (x^7)^k := by dsimp [y]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hyPow]
    exact hxQ.trans (sub_one_dvd_pow_sub_one (x^7) k)
  let G : ℤ := ∑ a ∈ Finset.range 7, s^a * y^(7-1-a)
  have hG : G*(s-y) = s^7-y^7 := geom_sum₂_mul s y 7
  have hGz : (G : ZMod p) ≠ 0 := by
    have hCast : (G : ZMod p) = 7 * (s : ZMod p)^6 := by
      simp only [G, Int.cast_sum, Int.cast_mul, Int.cast_pow, hyCast, geom_sum₂_self]
      norm_num
    have hsne : (s : ZMod p) ≠ 0 := by intro hz; simp [hz] at hsPow
    exact hCast.symm ▸ mul_ne_zero h7z (pow_ne_zero _ hsne)
  have hGndvd : ¬(p : ℤ) ∣ G := fun hd =>
    hGz ((ZMod.intCast_zmod_eq_zero_iff_dvd G p).2 hd)
  have hdiff : (p : ℤ)^e ∣ s-y := by
    apply hpZ.pow_dvd_of_dvd_mul_left e hGndvd
    rw [hG, show s^7-y^7 = (s^7-1)-(y^7-1) by ring]
    exact dvd_sub hsQ hyQ
  have wiDiv : (p : ℤ)^e ∣ witness n t i := by
    have hI : scale n i * (s-y) =
        (n+1) * (sign i * witness n t i) + correction n i * phi n :=
      label_identity n t i
    have hL := dvd_mul_of_dvd_right hdiff (scale n i)
    rw [hI] at hL
    have hP := (dvd_add_left (dvd_mul_of_dvd_right hphi (correction n i))).1 hL
    have hw := hpZ.pow_dvd_of_dvd_mul_left e hn1dvd hP
    have hw' := dvd_mul_of_dvd_right hw (sign i)
    simpa only [← mul_assoc, sign_square, one_mul] using hw'
  refine ⟨i, wiDiv, ?_⟩
  intro j hj
  have hWz := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness n t j) p).2 hj
  have hJ := congrArg (Int.castRingHom (ZMod p)) (label_identity n t j)
  change ((scale n j * (s-x^j.val) : ℤ) : ZMod p) =
    (((n+1)*(sign j*witness n t j)+correction n j*phi n : ℤ) : ZMod p) at hJ
  push_cast at hJ
  rw [hWz, hzPhi, mul_zero, mul_zero, mul_zero, add_zero] at hJ
  have hnz : (n : ZMod p) ≠ 0 := by
    intro hz
    simp [x, hz] at hxPow
  have hScale : (scale n j : ZMod p) ≠ 0 := by
    fin_cases j <;> norm_num [scale, hnz]
  have hJ' := sub_eq_zero.mp ((mul_eq_zero.mp hJ).resolve_left hScale)
  apply Fin.ext
  exact hxPrim.pow_inj j.isLt hk (hJ'.symm.trans hks.symm)


end LittleMimir.PrimeCover



namespace LittleMimir.A066023.Cover

private def cyclo {R : Type*} [Ring R] (n : R) : R := n^6-n^5+n^4-n^3+n^2-n+1

private def witness {R : Type*} [Ring R] (n t : R) (i : Fin 7) : R :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private theorem castCyclo (p : ℕ) (n : ℤ) :
    (Int.cast (cyclo (R := ℤ) n) : ZMod p) = cyclo (n : ZMod p) := by
  simp [cyclo]

private theorem castWitness (p : ℕ) (n t : ℤ) (i : Fin 7) :
    (Int.cast (witness (R := ℤ) n t i) : ZMod p) = witness (n : ZMod p) (t : ZMod p) i := by
  fin_cases i <;> simp [witness]

/-- The prime 7 appears at most once and, when present, belongs to a unique witness. -/
theorem seven_assignment {n t : ℤ} {e : ℕ} (he : 0 < e)
    (hd : (7 : ℤ)^e ∣ cyclo n) :
    ∃ i : Fin 7, (7 : ℤ)^e ∣ witness n t i ∧ ∀ j, (7 : ℤ) ∣ witness n t j → j = i := by
  have h49 : ¬ (49 : ℤ) ∣ cyclo n := by
    intro h
    have hnone : ∀ x : ZMod 49, cyclo x ≠ 0 := by decide
    apply hnone (n : ZMod 49)
    rw [← castCyclo]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  have h1 : e = 1 := by
    by_contra! h
    apply h49
    have hh := (pow_dvd_pow (7 : ℤ) (show 2 ≤ e by omega)).trans hd
    norm_num at hh
    exact hh
  subst e
  simp only [pow_one] at hd ⊢
  have hroot : ∀ x : ZMod 7, cyclo x = 0 → x = -1 := by decide
  have hn : (n : ZMod 7) = -1 := by
    apply hroot
    rw [← castCyclo]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  have hex : ∀ u : ZMod 7, ∃ i : Fin 7, witness (-1 : ZMod 7) u i = 0 ∧
      ∀ j : Fin 7, witness (-1 : ZMod 7) u j = 0 → j = i := by decide
  obtain ⟨i, hi, hu⟩ := hex (t : ZMod 7)
  refine ⟨i, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_, ?_⟩
  · simpa only [castWitness, hn] using hi
  · intro j hj
    apply hu
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hj
    simpa only [castWitness, hn] using hz

/-- Group complete prime powers by their unique witness. The extra coprimality
conclusion keeps a factor from sharing a prime with any other witness. -/
theorem coverFromPrimePowers {N : ℕ} {W : Fin 7 → ℤ} (hN : N ≠ 0)
    (assign : ∀ p ∈ N.primeFactors, ∃ i : Fin 7, (p : ℤ)^(N.factorization p) ∣ W i ∧
      ∀ j, (p : ℤ) ∣ W j → j = i) :
    ∃ q : Fin 7 → ℤ, (∀ i, 0 < q i) ∧ (∀ i, q i ∣ W i) ∧
      (∏ i, q i) = (N : ℤ) ∧ ∀ i j, i ≠ j → IsCoprime (q i) (W j) := by
  classical
  let label (p : ℕ) : Fin 7 := if hp : p ∈ N.primeFactors then (assign p hp).choose else 0
  have hlabel (p : ℕ) (hp : p ∈ N.primeFactors) :
      (p : ℤ)^(N.factorization p) ∣ W (label p) ∧
        ∀ j, (p : ℤ) ∣ W j → j = label p := by
    simpa only [label, dif_pos hp] using (assign p hp).choose_spec
  let q (i : Fin 7) : ℤ := ∏ p ∈ N.primeFactors with label p = i, (p : ℤ)^(N.factorization p)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos) _
  · intro i
    apply Finset.prod_dvd_of_coprime
    · intro p hp r hr hpr
      simpa only [Function.onFun, Nat.cast_pow] using (Nat.coprime_pow_primes (N.factorization p) (N.factorization r)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hr).1) hpr).isCoprime
    · intro p hp
      obtain ⟨hp, hpi⟩ := Finset.mem_filter.1 hp
      simpa only [hpi] using (hlabel p hp).1
  · change (∏ i, ∏ p ∈ N.primeFactors with label p = i, (p : ℤ)^(N.factorization p)) = _
    rw [Finset.prod_fiberwise]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hN).symm
  · intro i j hij
    apply IsCoprime.prod_left
    intro p hp
    obtain ⟨hp, hpi⟩ := Finset.mem_filter.1 hp
    apply IsCoprime.pow_left
    apply (Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hp)).coprime_iff_not_dvd.mpr
    intro hj
    exact hij (((hlabel p hp).2 j hj).trans hpi).symm

theorem cycloPositive {n : ℤ} (hn : 2 ≤ n) : 0 < cyclo n := by
  unfold cyclo
  nlinarith [mul_nonneg (show 0 ≤ n - 1 by omega) (show 0 ≤ n^5 by positivity),
    mul_nonneg (show 0 ≤ n - 1 by omega) (show 0 ≤ n^3 by positivity),
    mul_nonneg (show 0 ≤ n - 1 by omega) (show 0 ≤ n by omega)]

/-- A qualifying integral shifted ratio has a full prime-power cover, with a factor
coprime to each witness outside its own label. -/
theorem coverOfCandidate {n t : ℤ} (hn : 2 ≤ n)
    (hroot : n^7+1 ∣ ((n+1)*t-1)^7+1) :
    ∃ q : Fin 7 → ℤ, (∀ i, 0 < q i) ∧ (∀ i, q i ∣ witness n t i) ∧
      (∏ i, q i) = cyclo n ∧ ∀ i j, i ≠ j → IsCoprime (q i) (witness n t j) := by
  let N := (cyclo n).natAbs
  have hN : (N : ℤ) = cyclo n := Int.natAbs_of_nonneg (cycloPositive hn).le
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hN
    exact (cycloPositive hn).ne' hN.symm
  rw [← hN]
  apply coverFromPrimePowers hN0
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have he : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hN0 hd
  have hpow : (p : ℤ)^(N.factorization p) ∣ cyclo n := by
    rw [← hN]
    exact_mod_cast Nat.ordProj_dvd N p
  by_cases hp7 : p = 7
  · subst p
    exact seven_assignment he hpow
  · have hw (i : Fin 7) : PrimeCover.witness n t i = witness n t i := by
      fin_cases i <;> rfl
    simpa only [hw] using PrimeCover.prime_power_witness_ne_seven hp hp7 he hpow hroot

end LittleMimir.A066023.Cover



open scoped BigOperators

namespace LittleMimir.A066023.Cover

private def shiftedRoot {R : Type*} [Ring R] (n : R) (i : Fin 7) : R :=
  ∑ j ∈ Finset.range i.val, (-n)^j

private theorem eval_shiftedRoot {R : Type*} [CommRing R] (n : R) (i : Fin 7) :
    (n+1)*shiftedRoot n i-1 = -(-n)^i.val := by
  have h := geom_sum_mul_neg (-n) i.val
  change shiftedRoot n i * (1 - -n) = 1 - (-n)^i.val at h
  linear_combination h

private theorem cyclo_geom {R : Type*} [CommRing R] (r : R) :
    cyclo (-r) = ∑ j : Fin 7, r^j.val := by
  norm_num [cyclo, Fin.sum_univ_succ]
  ring

private def multiplyMod (i j : Fin 7) : Fin 7 :=
  ⟨(i.val*j.val)%7, Nat.mod_lt _ (by decide)⟩

private theorem multiplyMod_bijective (i : Fin 7) (hi : i ≠ 0) :
    Function.Bijective (multiplyMod i) := by
  have hI : ∀ i : Fin 7, i ≠ 0 → ∀ j k : Fin 7,
      multiplyMod i j = multiplyMod i k → j = k := by decide
  have hS : ∀ i : Fin 7, i ≠ 0 → ∀ j : Fin 7, ∃ k : Fin 7, multiplyMod i k = j := by decide
  exact ⟨hI i hi,hS i hi⟩

private theorem cyclo_at_seventh_power {R : Type*} [CommRing R] {r : R}
    (h7 : r^7 = 1) {i : Fin 7} (hi : i ≠ 0) : cyclo (-(r^i.val)) = cyclo (-r) := by
  rw [cyclo_geom, cyclo_geom]
  apply Fintype.sum_bijective (multiplyMod i) (multiplyMod_bijective i hi)
  intro j
  change (r^i.val)^j.val = r^((i.val*j.val)%7)
  rw [← pow_mul]
  calc
    _ = r^((i.val*j.val)%7 + 7*((i.val*j.val)/7)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h7,one_pow,mul_one]

private theorem shift_eq_of_witness {R : Type*} [CommRing R] {n t : R} {i : Fin 7}
    (hF : cyclo n = 0) (hw : witness n t i = 0) : t = shiftedRoot n i := by
  have hSplit : n^7+1 = (n+1)*cyclo n := by dsimp [cyclo]; ring
  have hneg : n^7 = -1 := by rw [hF,mul_zero] at hSplit; linear_combination hSplit
  fin_cases i
  · change t = ∑ j ∈ Finset.range 0, (-n)^j
    simpa [witness] using hw
  · change t = ∑ j ∈ Finset.range 1, (-n)^j
    norm_num [Finset.sum_range_succ]
    change t-1=0 at hw
    exact sub_eq_zero.mp hw
  · change t = ∑ j ∈ Finset.range 2, (-n)^j
    change t+n-1=0 at hw
    norm_num [Finset.sum_range_succ]
    linear_combination hw
  · change t = ∑ j ∈ Finset.range 3, (-n)^j
    change n^2-n+1-t=0 at hw
    norm_num [Finset.sum_range_succ]
    linear_combination -hw
  · change t = ∑ j ∈ Finset.range 4, (-n)^j
    change n^3-n^2+n-1+t=0 at hw
    norm_num [Finset.sum_range_succ]
    linear_combination hw
  · change t = ∑ j ∈ Finset.range 5, (-n)^j
    change n^2*t-n+1=0 at hw
    let S : R := ∑ j ∈ Finset.range 5, (-n)^j
    have hz : n^2*(t-S)=0 := by
      dsimp [S,cyclo] at hF ⊢
      norm_num [Finset.sum_range_succ]
      linear_combination hw-hF
    calc
      t = (t-S)+S := by ring
      _ = S := by
        suffices t-S=0 by rw [this,zero_add]
        calc
          t-S = -(n^7)*(t-S) := by rw [hneg]; ring
          _ = -(n^5)*(n^2*(t-S)) := by ring
          _ = 0 := by rw [hz,mul_zero]
  · change t = ∑ j ∈ Finset.range 6, (-n)^j
    change n*t-1=0 at hw
    let S : R := ∑ j ∈ Finset.range 6, (-n)^j
    have hz : n*(t-S)=0 := by
      dsimp [S,cyclo] at hF ⊢
      norm_num [Finset.sum_range_succ]
      linear_combination hw+hF
    calc
      t = (t-S)+S := by ring
      _ = S := by
        suffices t-S=0 by rw [this,zero_add]
        calc
          t-S = -(n^7)*(t-S) := by rw [hneg]; ring
          _ = -(n^6)*(n*(t-S)) := by ring
          _ = 0 := by rw [hz,mul_zero]

private theorem shiftedProductZero {R : Type*} [CommRing R] {n t : R} {i : Fin 7}
    (hF : cyclo n = 0) (hw : witness n t i = 0) :
    t*cyclo ((n+1)*t-1)=0 := by
  have ht := shift_eq_of_witness hF hw
  by_cases hi : i = 0
  · subst i
    have ht0 : t=0 := by simpa [shiftedRoot] using ht
    simp [ht0]
  · have hsplit : (-n)^7 = 1-(n+1)*cyclo n := by dsimp [cyclo]; ring
    have h7 : (-n)^7=1 := by simpa [hF] using hsplit
    have h0 : cyclo (-(-n)) = 0 := by simpa using hF
    have hk := (cyclo_at_seventh_power h7 hi).trans h0
    rw [ht,eval_shiftedRoot,hk,mul_zero]

/-- Any factor of the cyclotomic modulus assigned to one normalized witness divides
    the shifted product. This remains valid at the ramified prime seven. -/
theorem factor_dvd_shifted_product {n t q : ℤ} {i : Fin 7} (hq : 0 < q)
    (hF : q ∣ cyclo n) (hw : q ∣ witness n t i) : q ∣ t*cyclo ((n+1)*t-1) := by
  let Q := q.natAbs
  have hQ : (Q : ℤ) = q := Int.natAbs_of_nonneg hq.le
  rw [← hQ] at hF hw ⊢
  have hFcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclo n) Q).2 hF
  have hWcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness n t i) Q).2 hw
  have hFz : cyclo (n : ZMod Q)=0 := by simpa [cyclo] using hFcast
  have hWz : witness (n : ZMod Q) (t : ZMod Q) i=0 := by
    fin_cases i <;> simpa [witness] using hWcast
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (t*cyclo ((n+1)*t-1)) Q).1
  have hzero := shiftedProductZero hFz hWz
  simpa [cyclo] using hzero

/-- A positive, pairwise-coprime cover of the modulus yields the candidate's shifted
    divisibility, giving the converse to `coverOfCandidate`. -/
theorem shiftedDvdOfCover {n t : ℤ} {q : Fin 7 → ℤ} (hq : ∀ i, 0 < q i)
    (hw : ∀ i, q i ∣ witness n t i) (hprod : (∏ i, q i) = cyclo n)
    (hc : ∀ i j, i ≠ j → IsCoprime (q i) (q j)) : cyclo n ∣ t*cyclo ((n+1)*t-1) := by
  rw [←hprod]
  apply Fintype.prod_dvd_of_coprime (fun _ _ h => hc _ _ h)
  intro i
  have hqi : q i ∣ cyclo n := by
    rw [←hprod]
    exact Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  exact factor_dvd_shifted_product (hq i) hqi (hw i)

/-- The forward cover's stronger coprimality against other witnesses is sufficient. -/
theorem shiftedDvdOfFullCover {n t : ℤ} {q : Fin 7 → ℤ} (hq : ∀ i, 0 < q i)
    (hw : ∀ i, q i ∣ witness n t i) (hprod : (∏ i, q i) = cyclo n)
    (hc : ∀ i j, i ≠ j → IsCoprime (q i) (witness n t j)) :
    cyclo n ∣ t*cyclo ((n+1)*t-1) :=
  shiftedDvdOfCover hq hw hprod (fun i j hij => (hc i j hij).of_isCoprime_of_dvd_right (hw j))

/-- Cover existence is equivalent to the original divisibility. -/
theorem candidate_iff_fullCover {n t : ℤ} (hn : 2 ≤ n) :
    (n^7+1 ∣ ((n+1)*t-1)^7+1) ↔
    ∃ q : Fin 7 → ℤ, (∀ i, 0 < q i) ∧ (∀ i, q i ∣ witness n t i) ∧
      (∏ i, q i) = cyclo n ∧ ∀ i j, i ≠ j → IsCoprime (q i) (witness n t j) := by
  refine ⟨coverOfCandidate hn, ?_⟩
  intro ⟨q,hq,hw,hprod,hc⟩
  have hD := shiftedDvdOfFullCover hq hw hprod hc
  have hS (x : ℤ) : x^7+1 = (x+1)*cyclo x := by dsimp [cyclo]; ring
  rw [hS n,hS ((n+1)*t-1),show (n+1)*t-1+1 = (n+1)*t by ring,mul_assoc]
  exact mul_dvd_mul_left (n+1) hD


/-- A prime of the cyclotomic modulus can divide at most one normalized witness. -/
theorem prime_unique_witness {n t : ℤ} {p : ℕ} (hp : Nat.Prime p)
    (hF : (p : ℤ) ∣ cyclo n) {i j : Fin 7}
    (hi : (p : ℤ) ∣ witness n t i) (hj : (p : ℤ) ∣ witness n t j) : i=j := by
  by_cases hp7 : p=7
  · subst p
    obtain ⟨k,_,hk⟩ := seven_assignment (n := n) (t := t) (e := 1) (by decide) (by simpa using hF)
    exact (hk i hi).trans (hk j hj).symm
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hFcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (cyclo n) p).2 hF
  have hF0 : cyclo (n : ZMod p)=0 := by simpa [cyclo] using hFcast
  have hiZ : witness (n : ZMod p) (t : ZMod p) i = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness n t i) p).2 hi
    fin_cases i <;> simpa [witness] using h
  have hjZ : witness (n : ZMod p) (t : ZMod p) j = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (witness n t j) p).2 hj
    fin_cases j <;> simpa [witness] using h
  have hn1 : -(n : ZMod p) ≠ 1 := by
    intro h
    have he : (n : ZMod p) = -1 := by linear_combination -h
    rw [he] at hF0
    have h7z : (7 : ZMod p)=0 := by norm_num [cyclo] at hF0; exact hF0
    have h7d : p ∣ (7 : ℕ) := (ZMod.natCast_eq_zero_iff 7 p).1 h7z
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 h7d).elim hp.ne_one hp7
  have h7 : (-(n : ZMod p))^7 = 1 := by
    have hsplit : (-(n : ZMod p))^7 = 1-((n : ZMod p)+1)*cyclo (n : ZMod p) := by
      dsimp [cyclo]
      ring
    simpa [hF0] using hsplit
  have hprim : IsPrimitiveRoot (-(n : ZMod p)) 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 h7) hn1
  have he := (shift_eq_of_witness hF0 hiZ).symm.trans (shift_eq_of_witness hF0 hjZ)
  have hh := congrArg (fun x : ZMod p => ((n : ZMod p)+1)*x-1) he
  change ((n : ZMod p)+1)*shiftedRoot (n : ZMod p) i-1 =
    ((n : ZMod p)+1)*shiftedRoot (n : ZMod p) j-1 at hh
  rw [eval_shiftedRoot,eval_shiftedRoot,neg_inj] at hh
  exact Fin.ext (hprim.pow_inj i.isLt j.isLt hh)

/-- In an exact cover the factors already are coprime to witnesses outside their labels. -/
theorem cover_coprime_other_witnesses {n t : ℤ} {q : Fin 7 → ℤ}
    (hw : ∀ i, q i ∣ witness n t i) (hprod : (∏ i, q i) = cyclo n) :
    ∀ i j, i ≠ j → IsCoprime (q i) (witness n t j) := by
  intro i j hij
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have hpdZ : (p : ℤ) ∣ ((Int.gcd (q i) (witness n t j) : ℕ) : ℤ) := by exact_mod_cast hpd
  have hpi : (p : ℤ) ∣ q i := hpdZ.trans (Int.gcd_dvd_left _ _)
  have hpj : (p : ℤ) ∣ witness n t j := hpdZ.trans (Int.gcd_dvd_right _ _)
  have hqi : q i ∣ cyclo n := by
    rw [←hprod]
    exact Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  exact hij (prime_unique_witness hp (hpi.trans hqi) (hpi.trans (hw i)) hpj)

/-- The integral shifted-root condition is equivalent to a positive cover with
    exactly the seven witness divisibilities and the product constraint. -/
theorem candidate_iff_cover {n t : ℤ} (hn : 2 ≤ n) :
    (n^7+1 ∣ ((n+1)*t-1)^7+1) ↔
    ∃ q : Fin 7 → ℤ, (∀ i, 0 < q i) ∧ (∀ i, q i ∣ witness n t i) ∧ (∏ i, q i) = cyclo n := by
  constructor
  · intro h
    obtain ⟨q,hq,hw,hprod,_⟩ := coverOfCandidate hn h
    exact ⟨q,hq,hw,hprod⟩
  · intro ⟨q,hq,hw,hprod⟩
    apply (candidate_iff_fullCover hn).2
    exact ⟨q,hq,hw,hprod,cover_coprime_other_witnesses hw hprod⟩


/-- The canonical amount of the cyclotomic modulus assigned to each witness. -/
private def canonicalCover (n t : ℤ) (i : Fin 7) : ℤ := Int.gcd (cyclo n) (witness n t i)

/-- No positive exact cover can allocate a different factor to a label. -/
theorem cover_eq_canonical {n t : ℤ} {q : Fin 7 → ℤ} (hq : ∀ i, 0 < q i)
    (hw : ∀ i, q i ∣ witness n t i) (hprod : (∏ i, q i) = cyclo n) :
    q = canonicalCover n t := by
  funext i
  let g := canonicalCover n t i
  change q i = g
  have hqi : q i ∣ cyclo n := by
    rw [←hprod]
    exact Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have hqg : q i ∣ g := Int.dvd_coe_gcd hqi (hw i)
  have hgF : g ∣ cyclo n := Int.gcd_dvd_left _ _
  have hgWi : g ∣ witness n t i := Int.gcd_dvd_right _ _
  have hgood := cover_coprime_other_witnesses hw hprod
  have hgC : IsCoprime g (∏ j ∈ Finset.univ.erase i, q j) := by
    apply IsCoprime.prod_right
    intro j hj
    exact ((hgood j i (Finset.ne_of_mem_erase hj)).of_isCoprime_of_dvd_right hgWi).symm
  rw [←hprod, ← Finset.prod_erase_mul Finset.univ q (Finset.mem_univ i)] at hgF
  exact Int.dvd_antisymm (hq i).le (Int.natCast_nonneg _) hqg (hgC.dvd_of_dvd_mul_left hgF)

/-- The candidate divisibility may be tested exactly by multiplying the seven gcds. -/
theorem candidate_iff_canonical_product {n t : ℤ} (hn : 2 ≤ n) :
    (n^7+1 ∣ ((n+1)*t-1)^7+1) ↔ (∏ i, canonicalCover n t i) = cyclo n := by
  rw [candidate_iff_cover hn]
  constructor
  · intro ⟨q,hq,hw,hprod⟩
    rwa [cover_eq_canonical hq hw hprod] at hprod
  · intro hprod
    refine ⟨canonicalCover n t, ?_, fun _ => Int.gcd_dvd_right _ _, hprod⟩
    intro i
    change 0 < (Int.gcd (cyclo n) (witness n t i) : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (witness n t i) (cycloPositive hn).ne'

end LittleMimir.A066023.Cover






open scoped BigOperators

namespace LittleMimir.A066023.Cover

/-- Equivalent single-divisibility formulation of the seven-label cover. -/
theorem candidate_iff_witness_product {n t : ℤ} (hn : 2 ≤ n) :
    (n^7+1 ∣ ((n+1)*t-1)^7+1) ↔ (cyclo n ∣ ∏ i, witness n t i) := by
  constructor
  · intro h
    obtain ⟨q,_,hw,hprod⟩ := (candidate_iff_cover hn).1 h
    rw [←hprod]
    exact Finset.prod_dvd_prod_of_dvd q _ (fun i _ => hw i)
  · intro h
    apply (candidate_iff_fullCover hn).2
    let N := (cyclo n).natAbs
    have hN : (N : ℤ) = cyclo n := Int.natAbs_of_nonneg (cycloPositive hn).le
    have hN0 : N ≠ 0 := by
      intro h0
      rw [h0,Nat.cast_zero] at hN
      exact (cycloPositive hn).ne' hN.symm
    rw [←hN]
    apply coverFromPrimePowers hN0
    intro p hp
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hpZ := Nat.prime_iff_prime_int.mp hp
    have hpF : (p : ℤ) ∣ cyclo n := by rw [←hN]; exact_mod_cast hpd
    have hpPowerF : (p : ℤ)^(N.factorization p) ∣ cyclo n := by
      rw [←hN]
      exact_mod_cast Nat.ordProj_dvd N p
    obtain ⟨i,_,hWi⟩ := (hpZ.dvd_finsetProd_iff (witness n t)).mp (hpF.trans h)
    have hUnique (j : Fin 7) (hWj : (p : ℤ) ∣ witness n t j) : j=i :=
      prime_unique_witness hp hpF hWj hWi
    have hOther : ¬ (p : ℤ) ∣ ∏ j ∈ Finset.univ.erase i, witness n t j := by
      intro hc
      obtain ⟨j,hj,hWj⟩ := (hpZ.dvd_finsetProd_iff (witness n t)).mp hc
      exact Finset.ne_of_mem_erase hj (hUnique j hWj)
    have hpower := hpPowerF.trans h
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)] at hpower
    exact ⟨i,hpZ.pow_dvd_of_dvd_mul_left _ hOther hpower,hUnique⟩

end LittleMimir.A066023.Cover




open scoped BigOperators

namespace LittleMimir.A066023.ProjectiveCover

open LocalSeventhRoots

/-- The seven integer witnesses of the reduced shifted ratio `v/u`. -/
private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => v
  | 1 => v-u
  | 2 => v+u*(n-1)
  | 3 => u*(n^2-n+1)-v
  | 4 => u*(n^3-n^2+n-1)+v
  | 5 => n^2*v-u*(n-1)
  | _ => n*v-u

/-- The projective numerator lies in the same strict window as the root. -/
theorem interior_iff_shifted_interval {n m g u v : ℤ} (hg : 0<g)
    (hN : n+1=g*u) (hM : m+1=g*v) :
    (n < m ∧ m < n^3) ↔ u < v ∧ v < u*(n^2-n+1) := by
  have hU : n^3+1=g*(u*(n^2-n+1)) := by
    linear_combination (n^2-n+1)*hN
  constructor
  · rintro ⟨hL,hR⟩
    constructor
    · apply lt_of_mul_lt_mul_left _ hg.le
      linarith only [hL,hN,hM]
    · apply lt_of_mul_lt_mul_left _ hg.le
      linarith only [hR,hU,hM]
  · rintro ⟨hL,hR⟩
    have hl := mul_lt_mul_of_pos_left hL hg
    have hr := mul_lt_mul_of_pos_left hR hg
    exact ⟨by linarith only [hl,hN,hM],by linarith only [hr,hU,hM]⟩

/-- All seven projective witnesses are positive in the strict interior window. -/
theorem witness_positive {n u v : ℤ} (hn : 2≤n) (hu : 0<u) (ht : u<v)
    (htMax : v<u*(n^2-n+1)) (i : Fin 7) : 0<witness n u v i := by
  have hv0 : 0<v := hu.trans ht
  have hn1 : 0<n-1 := by omega
  have h2 := mul_pos hu hn1
  have h4 := mul_nonneg hu.le (mul_nonneg (sq_nonneg n) hn1.le)
  have h5 := mul_nonneg (sq_nonneg n) (sub_nonneg.mpr ht.le)
  have hH : 0<n^2-n+1 := by nlinarith only [sq_nonneg (n-1),hn]
  have hHU := mul_pos hu hH
  have h6 := mul_nonneg (show 0≤n by omega) (sub_nonneg.mpr ht.le)
  fin_cases i <;> norm_num [witness] <;>
    nlinarith only [hv0,ht,htMax,h2,h4,h5,hHU,h6]

private def scale (n : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 5 => n^2
  | 6 => n
  | _ => 1

private def sign (i : Fin 7) : ℤ := if i.val=3 then 1 else -1

private def correction (n : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 5 => n+1
  | 6 => -(n+1)
  | _ => 0

/-- The direct projective label certificate for the local generator `-n`. -/
theorem scaled_label_identity {n g u v : ℤ} (hn : n+1=g*u) (i : Fin 7) :
    u*scale n i*((1-g*v)-(-n)^i.val) =
      (n+1)*(sign i*witness n u v i)+u*correction n i*F n := by
  fin_cases i <;> norm_num [scale,sign,correction,witness,F] <;>
    first | linear_combination v*hn | linear_combination -v*hn |
      linear_combination (n^2*v)*hn | linear_combination -(n^2*v)*hn |
      linear_combination (n*v)*hn

/-- Invert the reduced denominator modulo the base cyclotomic value. -/
theorem integer_shift_exists {n u v : ℤ} (hUF : IsCoprime u (F n)) :
    ∃ t : ℤ, F n ∣ u*t-v := by
  obtain ⟨a,b,hOne⟩ := hUF
  refine ⟨a*v,-b*v,?_⟩
  linear_combination v*hOne

private theorem witness_difference (n u v t : ℤ) (i : Fin 7) :
    u*Cover.witness n t i-witness n u v i = (-sign i*scale n i)*(u*t-v) := by
  fin_cases i <;> norm_num [witness,Cover.witness,sign,scale] <;> ring

theorem witness_congr {n u v t D : ℤ} (hT : D ∣ u*t-v) (i : Fin 7) :
    witness n u v i ≡ u*Cover.witness n t i [ZMOD D] := by
  apply Int.modEq_iff_dvd.mpr
  rw [witness_difference]
  exact dvd_mul_of_dvd_right hT _

/-- Any divisor of the cyclotomic value sees the same labels in a projective
witness and its integral representative. -/
theorem divisor_dvd_witness_iff {n u v t q : ℤ} (hUF : IsCoprime u (F n))
    (hT : F n ∣ u*t-v) (hq : q ∣ F n) (i : Fin 7) :
    q ∣ witness n u v i ↔ q ∣ Cover.witness n t i := by
  have hqu := (hUF.of_isCoprime_of_dvd_right hq).symm
  exact ((witness_congr (hq.trans hT) i).dvd_iff).trans
    ⟨hqu.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h u⟩

private theorem modEq_cyclo {a b D : ℤ} (h : a ≡ b [ZMOD D]) : F a ≡ F b [ZMOD D] := by
  unfold F
  exact (((((h.pow 6).sub (h.pow 5)).add (h.pow 4)).sub (h.pow 3)).add (h.pow 2)).sub h |>.add_right 1

private theorem integral_root_iff {n t : ℤ} (hn : 2 ≤ n) :
    n^7+1 ∣ ((n+1)*t-1)^7+1 ↔ F n ∣ t*F ((n+1)*t-1) := by
  rw [seventh_split n,seventh_split ((n+1)*t-1),
    show (n+1)*t-1+1=(n+1)*t by ring,mul_assoc,
    mul_dvd_mul_iff_left (by omega : n+1≠0)]

/-- The cyclotomic part of the rational condition is exactly the integral
root condition on any representative of `v/u` modulo `F n`. -/
theorem representative_root_iff {n m g u v t : ℤ} (hn : 2 ≤ n)
    (hN : n+1=g*u) (hM : m+1=g*v) (hUF : IsCoprime u (F n)) (hT : F n ∣ u*t-v) :
    F n ∣ v*F m ↔ n^7+1 ∣ ((n+1)*t-1)^7+1 := by
  let M := (n+1)*t-1
  have hMD : F n ∣ M-m := by
    have hEq : M-m=g*(u*t-v) := by unfold M; linear_combination t*hN-hM
    rw [hEq]
    exact dvd_mul_of_dvd_right hT g
  have hV : v ≡ u*t [ZMOD F n] := Int.modEq_iff_dvd.mpr hT
  have hm : F m ≡ F M [ZMOD F n] := modEq_cyclo (Int.modEq_iff_dvd.mpr hMD)
  have hP : v*F m ≡ u*(t*F M) [ZMOD F n] := by
    simpa only [mul_assoc] using hV.mul hm
  rw [integral_root_iff hn]
  exact hP.dvd_iff.trans ⟨hUF.symm.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h u⟩

private theorem witness_product_iff_of_representative {n u v t : ℤ}
    (hUF : IsCoprime u (F n)) (hT : F n ∣ u*t-v) :
    F n ∣ ∏ i, witness n u v i ↔ F n ∣ ∏ i, Cover.witness n t i := by
  have hProd (S : Finset (Fin 7)) :
      (∏ i ∈ S, witness n u v i) ≡ (∏ i ∈ S, u*Cover.witness n t i) [ZMOD F n] := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi]
      exact (witness_congr hT i).mul ih
  have hP := (hProd Finset.univ).dvd_iff
  rw [Finset.prod_mul_distrib] at hP
  simp only [Finset.prod_const] at hP
  have hPow : IsCoprime (F n) (u^7) := hUF.symm.pow_right
  exact hP.trans ⟨hPow.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

/-- The projective witness product replaces precisely the cyclotomic part
of the split rational-root condition. -/
theorem normalized_cyclo_iff_projective_product {n m g u v : ℤ} (hn : 2 ≤ n)
    (hN : n+1=g*u) (hM : m+1=g*v) (hUF : IsCoprime u (F n)) :
    F n ∣ v*F m ↔ F n ∣ ∏ i, witness n u v i := by
  obtain ⟨t,hT⟩ : ∃ t : ℤ, F n ∣ u*t-v := integer_shift_exists hUF
  exact (representative_root_iff hn hN hM hUF hT).trans
    ((Cover.candidate_iff_witness_product hn).trans (witness_product_iff_of_representative hUF hT).symm)

/-- Exact rational shifted root criterion with the seven projective witnesses. -/
theorem root_iff_projective_product {n m g u v : ℤ} (hn : 2 ≤ n) (hg : g≠0)
    (hN : n+1=g*u) (hM : m+1=g*v) (hcop : IsCoprime u v) :
    n^7+1 ∣ m^7+1 ↔
      ¬(7:ℤ)∣u ∧ IsCoprime u (F n) ∧ u∣F m ∧ F n ∣ ∏ i, witness n u v i := by
  rw [RationalDenominator.normalized_root_iff hg hN hM hcop]
  constructor
  · rintro ⟨h7,hUF,hu,hF⟩
    exact ⟨h7,hUF,hu,(normalized_cyclo_iff_projective_product hn hN hM hUF).1 hF⟩
  · rintro ⟨h7,hUF,hu,hF⟩
    exact ⟨h7,hUF,hu,(normalized_cyclo_iff_projective_product hn hN hM hUF).2 hF⟩

/-- Each full prime power has one projective label, including the factor at 7. -/
theorem projective_prime_power_assignment {n m g u v : ℤ} (hn : 2≤n) (hg : g≠0)
    (hN : n+1=g*u) (hM : m+1=g*v) (hcop : IsCoprime u v)
    (hroot : n^7+1 ∣ m^7+1) {p e : ℕ} (hp : p.Prime) (he : 1≤e)
    (hpF : (p:ℤ)^e ∣ F n) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ witness n u v i ∧ ∀ j, (p:ℤ)∣witness n u v j → j=i := by
  obtain ⟨_,hUF,_,hF⟩ := (RationalDenominator.normalized_root_iff hg hN hM hcop).1 hroot
  obtain ⟨t,hT⟩ : ∃ t : ℤ, F n ∣ u*t-v := integer_shift_exists hUF
  have hI := (representative_root_iff hn hN hM hUF hT).1 hF
  have hpD : (p:ℤ) ∣ F n := by
    have hh : (p:ℤ) ∣ (p:ℤ)^e := by simpa only [pow_one] using pow_dvd_pow (p:ℤ) he
    exact hh.trans hpF
  have hA : ∃ i : Fin 7, (p:ℤ)^e ∣ Cover.witness n t i ∧
      ∀ j, (p:ℤ) ∣ Cover.witness n t j → j=i := by
    by_cases h7 : p=7
    · subst p
      exact Cover.seven_assignment he hpF
    · have hW (i : Fin 7) : PrimeCover.witness n t i=Cover.witness n t i := by
        fin_cases i <;> rfl
      simpa only [hW] using PrimeCover.prime_power_witness_ne_seven hp h7 he hpF hI
  obtain ⟨i,hi,huniq⟩ := hA
  exact ⟨i,(divisor_dvd_witness_iff hUF hT hpF i).2 hi,
    fun j hj => huniq j ((divisor_dvd_witness_iff hUF hT hpD j).1 hj)⟩

/-- Group full prime powers to obtain a positive seven-label projective cover. -/
theorem cover_of_candidate {n m g u v : ℤ} (hn : 2≤n) (hg : g≠0)
    (hN : n+1=g*u) (hM : m+1=g*v) (hcop : IsCoprime u v) (hroot : n^7+1∣m^7+1) :
    ∃ q : Fin 7 → ℤ, (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧
      (∏ i, q i)=F n ∧ ∀ i j, i≠j → IsCoprime (q i) (witness n u v j) := by
  let N := (F n).natAbs
  have hFPos : 0 < F n := Cover.cycloPositive hn
  have hAbs : (N:ℤ)=F n := Int.natAbs_of_nonneg hFPos.le
  have hN0 : N≠0 := by
    intro h
    rw [h,Nat.cast_zero] at hAbs
    exact hFPos.ne' hAbs.symm
  rw [←hAbs]
  apply Cover.coverFromPrimePowers hN0
  intro p hp
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have he : 1≤N.factorization p := hp.factorization_pos_of_dvd hN0 hpd
  have hP : (p:ℤ)^(N.factorization p)∣F n := by
    rw [←hAbs]
    exact_mod_cast Nat.ordProj_dvd N p
  exact projective_prime_power_assignment hn hg hN hM hcop hroot hp he hP

/-- The canonical projective amount on each label is a gcd with the cyclotomic value. -/
private def canonicalCover (n u v : ℤ) (i : Fin 7) : ℤ := Int.gcd (F n) (witness n u v i)

theorem canonical_eq_of_representative {n u v t : ℤ} (hUF : IsCoprime u (F n))
    (hT : F n ∣ u*t-v) (i : Fin 7) : canonicalCover n u v i = Cover.canonicalCover n t i := by
  unfold canonicalCover Cover.canonicalCover
  change (Int.gcd (F n) (witness n u v i):ℤ) = (Int.gcd (F n) (Cover.witness n t i):ℤ)
  apply Int.dvd_antisymm (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · have hdF : (Int.gcd (F n) (witness n u v i):ℤ) ∣ F n := Int.gcd_dvd_left _ _
    exact Int.dvd_coe_gcd hdF ((divisor_dvd_witness_iff hUF hT hdF i).1 (Int.gcd_dvd_right _ _))
  · have hdF : (Int.gcd (F n) (Cover.witness n t i):ℤ) ∣ F n := Int.gcd_dvd_left _ _
    exact Int.dvd_coe_gcd hdF ((divisor_dvd_witness_iff hUF hT hdF i).2 (Int.gcd_dvd_right _ _))

/-- The split rational shifted criterion can be checked using seven gcds. -/
theorem root_iff_projective_canonical_product {n m g u v : ℤ} (hn : 2 ≤ n) (hg : g≠0)
    (hN : n+1=g*u) (hM : m+1=g*v) (hcop : IsCoprime u v) :
    n^7+1 ∣ m^7+1 ↔ ¬(7:ℤ)∣u ∧ IsCoprime u (F n) ∧ u∣F m ∧
      (∏ i, canonicalCover n u v i)=F n := by
  have hh (hUF : IsCoprime u (F n)) :
      F n ∣ v*F m ↔ (∏ i, canonicalCover n u v i)=F n := by
    obtain ⟨t,hT⟩ : ∃ t : ℤ, F n ∣ u*t-v := integer_shift_exists hUF
    simp only [canonical_eq_of_representative hUF hT]
    exact (representative_root_iff hn hN hM hUF hT).trans (Cover.candidate_iff_canonical_product hn)
  rw [RationalDenominator.normalized_root_iff hg hN hM hcop]
  constructor
  · rintro ⟨h7,hUF,hu,hF⟩
    exact ⟨h7,hUF,hu,(hh hUF).1 hF⟩
  · rintro ⟨h7,hUF,hu,hF⟩
    exact ⟨h7,hUF,hu,(hh hUF).2 hF⟩


end LittleMimir.A066023.ProjectiveCover



namespace LittleMimir.A066023.RamifiedFullSupport

private def shiftedCyclo (z : ℤ) : ℤ := z^6-7*z^5+21*z^4-35*z^3+35*z^2-21*z+7

private def cycloMultiplier (z j : ℤ) : ℤ :=
  (28*j^4 + 4900*j^3 - 86436*j^2 + 1450204*j - 134456)*z^6 + (84*j^4 + 7448*j^3 - 32928*j^2 + 288120*j - 470596)*z^5 + (210*j^4 + 9996*j^3 + 170128*j^2 - 873964*j - 235298)*z^4 + (462*j^4 + 9996*j^3 + 576240*j^2 - 873964*j + 235298)*z^3 + (924*j^4 + 1152480*j^2 + 470596)*z^2 + (j^5 + 1715*j^4 - 26754*j^3 + 1714314*j^2 + 655473*j + 352947)*z + (7*j^5 + 2989*j^4 - 65170*j^3 + 1925602*j^2 + 487403*j + 117649)

private def powerMultiplier (z j : ℤ) : ℤ :=
  (-28*j^4 - 4900*j^3 + 86436*j^2 - 1450204*j + 134456)*z^5 + (112*j^4 + 26852*j^3 - 572124*j^2 + 9863308*j - 470596)*z^4 + (-210*j^4 - 60760*j^3 + 1414532*j^2 - 27563480*j - 235298)*z^3 + (224*j^4 + 75068*j^3 - 1719116*j^2 + 39462836*j + 3294172)*z^2 + (-140*j^4 - 50764*j^3 + 1181292*j^2 - 28437444*j - 5647152)*z + (-j^5 + 49*j^4 + 8918*j^3 - 456190*j^2 + 7479115*j + 3411821)

/-- The seventh-power resultant is even and has a unit constant term
after stripping the full seven-part. -/
private def normSeven (j : ℤ) : ℤ := j^6+5*7^4*j^4+51*7^6*j^2+7^7

theorem norm_seven_identity (z j : ℤ) :
    cycloMultiplier z j * shiftedCyclo z + powerMultiplier z j * (z^7-j) =
      normSeven j := by
  unfold cycloMultiplier powerMultiplier shiftedCyclo normSeven
  ring

end LittleMimir.A066023.RamifiedFullSupport



namespace LittleMimir.A066023.RamifiedFractional

private def shiftedCyclo (z : ℤ) : ℤ := z^6-7*z^5+21*z^4-35*z^3+35*z^2-21*z+7

private def ramifiedNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => j^6 - 7*j^5 + 21*j^4 - 35*j^3 + 35*j^2 - 21*j + 7
  | 2 => j^6 - 7*j^5 + 21*j^4 - 35*j^3 + 49*j^2 + 49*j + 49
  | 3 => j^6 - 7*j^5 + 21*j^4 + 49*j^3 + 833*j^2 + 1029*j + 343
  | 4 => j^6 - 7*j^5 + 49*j^4 + 1617*j^3 + 7889*j^2 + 2401*j + 2401
  | 5 => j^6 - 7*j^5 + 441*j^4 + 12005*j^3 + 60025*j^2 - 50421*j + 16807
  | 6 => j^6 - 7*j^5 + 2793*j^4 + 47677*j^3 + 607453*j^2 - 487403*j + 117649
  | _ => 1

private def cycloMultiplier (k : ℕ) (z j : ℤ) : ℤ :=
  match k with
  | 1 => 1
  | 2 => (7*j^2 + 35*j + 21)*z + (j^3 + 21*j^2 + 35*j + 7)
  | 3 => (7*j^3 + 161*j^2 + 392*j + 196)*z^2 + (28*j^3 + 266*j^2 + 343*j + 147)*z + (j^4 + 77*j^3 + 357*j^2 + 245*j + 49)
  | 4 => (84*j^3 + 1127*j^2 + 2107*j + 686)*z^3 + (j^4 + 203*j^3 + 1568*j^2 + 980*j + 1372)*z^2 + (7*j^4 + 413*j^3 + 2009*j^2 - 343*j + 1029)*z + (28*j^4 + 728*j^3 + 2352*j^2 - 343*j + 343)
  | 5 => (j^4 + 455*j^3 + 4655*j^2 + 14406*j - 4802)*z^4 + (7*j^4 + 875*j^3 + 6615*j^2 - 1029*j + 4802)*z^3 + (28*j^4 + 1519*j^3 + 10339*j^2 - 18865*j + 9604)*z^2 + (84*j^4 + 2401*j^3 + 16121*j^2 - 24353*j + 7203)*z + (210*j^4 + 3430*j^3 + 19551*j^2 - 16807*j + 2401)
  | 6 => (7*j^4 + 1666*j^3 + 7546*j^2 + 153664*j - 67228)*z^5 + (28*j^4 + 2793*j^3 + 18522*j^2 + 14406*j - 33614)*z^4 + (84*j^4 + 4312*j^3 + 51107*j^2 - 139258*j + 33614)*z^3 + (210*j^4 + 5978*j^3 + 111818*j^2 - 184877*j + 67228)*z^2 + (462*j^4 + 6762*j^3 + 179046*j^2 - 139258*j + 50421)*z + (j^5 + 917*j^4 + 6321*j^3 + 207515*j^2 - 88837*j + 16807)
  | _ => 0

private def powerMultiplier (k : ℕ) (z j : ℤ) : ℤ :=
  match k with
  | 1 => -z^5 + (-j + 7)*z^4 + (-j^2 + 7*j - 21)*z^3 + (-j^3 + 7*j^2 - 21*j + 35)*z^2 + (-j^4 + 7*j^3 - 21*j^2 + 35*j - 35)*z + (-j^5 + 7*j^4 - 21*j^3 + 35*j^2 - 35*j + 21)
  | 2 => (-7*j^2 - 35*j - 21)*z^5 + (-j^3 + 28*j^2 + 210*j + 140)*z^4 + (-35*j^2 - 511*j - 392)*z^3 + (-j^4 + 7*j^3 + 14*j^2 + 630*j + 588)*z^2 + (-21*j^2 - 392*j - 490)*z + (-j^5 + 7*j^4 - 21*j^3 + 42*j^2 + 98*j + 196)
  | 3 => (-7*j^3 - 161*j^2 - 392*j - 196)*z^5 + (21*j^3 + 861*j^2 + 2401*j + 1225)*z^4 + (-j^4 - 28*j^3 - 1876*j^2 - 6076*j - 3136)*z^3 + (35*j^3 + 2156*j^2 + 8036*j + 4116)*z^2 + (-21*j^3 - 1421*j^2 - 5635*j - 2744)*z + (-j^5 + 7*j^4 - 14*j^3 + 490*j^2 + 1666*j + 686)
  | 4 => (-84*j^3 - 1127*j^2 - 2107*j - 686)*z^5 + (-j^4 + 385*j^3 + 6321*j^2 + 13769*j + 3430)*z^4 + (-756*j^3 - 14700*j^2 - 37044*j - 5831)*z^3 + (840*j^3 + 18228*j^2 + 51107*j + 2058)*z^2 + (-539*j^3 - 12397*j^2 - 35329*j + 4802)*z + (-j^5 + 7*j^4 + 147*j^3 + 3479*j^2 + 8575*j - 4802)
  | 5 => (-j^4 - 455*j^3 - 4655*j^2 - 14406*j + 4802)*z^5 + (2310*j^3 + 25970*j^2 + 101871*j - 38416)*z^4 + (-4949*j^3 - 61789*j^2 - 290864*j + 124852)*z^3 + (5782*j^3 + 80262*j^2 + 418117*j - 208887)*z^2 + (-3822*j^3 - 55223*j^2 - 297724*j + 182476)*z + (-j^5 + 7*j^4 + 1029*j^3 + 12005*j^2 + 76832*j - 67228)
  | 6 => (-7*j^4 - 1666*j^3 - 7546*j^2 - 153664*j + 67228)*z^5 + (21*j^4 + 8869*j^3 + 34300*j^2 + 1061242*j - 436982)*z^4 + (-35*j^4 - 19747*j^3 - 79919*j^2 - 2986844*j + 1142876)*z^3 + (35*j^4 + 23863*j^3 + 121079*j^2 + 4285785*j - 1479016)*z^2 + (-21*j^4 - 16023*j^3 - 85407*j^2 - 3104493*j + 890771)*z + (-j^5 + 14*j^4 + 3626*j^3 - 3430*j^2 + 845152*j - 134456)
  | _ => 0


private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

theorem shiftedCyclo_eq (z : ℤ) : shiftedCyclo z = cyclo (z-1) := by
  unfold shiftedCyclo cyclo
  ring

theorem polynomial_bezout {k : ℕ} (hk : 1≤k) (hkMax : k≤6) (z j : ℤ) :
    cycloMultiplier k z j * shiftedCyclo z + powerMultiplier k z j * (z^k-j) =
      ramifiedNorm k j := by
  interval_cases k <;> norm_num [cycloMultiplier,powerMultiplier,shiftedCyclo,ramifiedNorm] <;> ring

theorem norm_dvd {k : ℕ} (hk : 1≤k) (hkMax : k≤6) {u z j : ℤ}
    (hF : u ∣ cyclo (z-1)) (hPower : u ∣ z^k-j) : u ∣ ramifiedNorm k j := by
  rw [← shiftedCyclo_eq] at hF
  rw [← polynomial_bezout hk hkMax z j]
  exact dvd_add (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right hPower _)

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] i

private def orientation (i : Fin 7) : ℤ := if i.val=3 ∨ i.val=6 then -1 else 1

private theorem orientation_sq (i : Fin 7) : (orientation i)^2=1 := by
  unfold orientation
  split <;> norm_num

private theorem witness_mod_denominator {n g u v : ℤ} (hN : n+1=g*u) (i : Fin 7) :
    witness n u v i ≡ orientation i*v [ZMOD u] := by
  apply Int.modEq_iff_dvd.mpr
  fin_cases i <;> norm_num [witness,orientation]
  · exact ⟨-(n^2-n+1),by ring⟩
  · exact ⟨(n-1)*(1-g*v),by linear_combination -(n-1)*v*hN⟩
  · exact ⟨1-g*v,by linear_combination -v*hN⟩

private theorem product_mod_denominator {n g u v : ℤ} (hN : n+1=g*u) (S : Finset (Fin 7)) :
    (∏ i ∈ S, witness n u v i) ≡ (∏ i ∈ S, orientation i)*v^S.card [ZMOD u] := by
  have hProd : (∏ i ∈ S, witness n u v i) ≡ (∏ i ∈ S, orientation i*v) [ZMOD u] := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi]
      exact (witness_mod_denominator hN i).mul ih
  simpa only [Finset.prod_mul_distrib,Finset.prod_const] using hProd

private theorem orientation_product_sq (S : Finset (Fin 7)) :
    (∏ i ∈ S, orientation i)^2=1 := by
  rw [← Finset.prod_pow]
  simp only [orientation_sq, Finset.prod_const_one]

private theorem witness_eq_projective (n u v : ℤ) (i : Fin 7) :
    witness n u v i = ProjectiveCover.witness n u v i := by
  fin_cases i <;> simp [witness, ProjectiveCover.witness] <;> ring

private theorem low_witness_bound {n u v : ℤ} (hn : 2≤n) (hu : 0<u)
    (hv : u<v) (hvUp : v<(n^2-n+1)*u) (i : Fin 7) (hi : i.val<4) :
    witness n u v i<n^2*u := by
  fin_cases i <;> norm_num [witness] at *
  · nlinarith only [hvUp, mul_pos hu (show 0<n-1 by omega)]
  · nlinarith only [hvUp, hu, mul_pos hu (show 0<n-1 by omega)]
  · linarith only [hvUp]
  · nlinarith only [hv, hu, mul_pos hu (show 0<n-1 by omega)]

private theorem witness_lt_global {n u v : ℤ} (hn : 2≤n) (hu : 0<u)
    (hv : u<v) (hvUp : v<(n^2-n+1)*u) (i : Fin 7) :
    witness n u v i<n^4*u := by
  have hn0 : 0<n := by omega
  have hDelta := mul_pos hu (show 0<n-1 by omega)
  have hU2 : 0<n^2*u := by positivity
  have hU1 : 0<n*u := by positivity
  have h23 : n^2*u < n^3*u := by
    nlinarith only [mul_pos hU2 (show 0<n-1 by omega)]
  have h34 : n^3*u < n^4*u := by
    nlinarith only [mul_pos (show 0<n^3*u by positivity) (show 0<n-1 by omega)]
  have hVin : v<n^2*u := by nlinarith only [hvUp,hDelta]
  by_cases hLow : i.val<4
  · exact (low_witness_bound hn hu hv hvUp i hLow).trans (h23.trans h34)
  fin_cases i <;> norm_num [witness] at *
  · exact (show (n^3-n^2+n-1)*u+v<n^3*u by linarith only [hvUp]).trans h34
  · nlinarith only [mul_lt_mul_of_pos_left hVin (show 0<n^2 by positivity), hDelta]
  · exact (show n*v-u<n^3*u by
      nlinarith only [mul_lt_mul_of_pos_left hVin hn0,hu]).trans h34

private theorem unramified_reconstruct_root {n m g u v : ℤ}
    (hN : n+1=g*u) (hM : m+1=g*v) (hUF : IsCoprime u (g*cyclo n))
    (huF : u∣cyclo m) (hFF : cyclo n∣v*cyclo m) : n^7+1∣m^7+1 := by
  have h : u*cyclo n∣v*cyclo m := hUF.of_mul_right_right.mul_dvd
    (dvd_mul_of_dvd_right huF _) hFF
  rw [LocalSeventhRoots.seventh_split n, LocalSeventhRoots.seventh_split m, hN, hM,
    show LocalSeventhRoots.F n=cyclo n from rfl,
    show LocalSeventhRoots.F m=cyclo m from rfl]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_dvd_mul_left g h

private theorem unramified_cover {n m g u v : ℤ} (hn : 2≤n) (hg : g≠0)
    (hN : n+1=g*u) (hM : m+1=g*v) (hUV : IsCoprime u v)
    (hroot : n^7+1∣m^7+1) :
    ∃ q : Fin 7 → ℤ, (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧
      (∏ i, q i)=cyclo n ∧ ∀ i j, i≠j → IsCoprime (q i) (witness n u v j) := by
  have hAPos : 0 < cyclo n := Cover.cycloPositive hn
  have hCast : ((cyclo n).natAbs : ℤ)=cyclo n := Int.natAbs_of_nonneg hAPos.le
  have hNat : (cyclo n).natAbs ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hCast
    omega
  rw [←hCast]
  apply Cover.coverFromPrimePowers hNat
  intro p hp
  obtain ⟨hpPrime,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hpow : 1≤(cyclo n).natAbs.factorization p := hpPrime.factorization_pos_of_dvd hNat hpd
  have hF : (p:ℤ)^((cyclo n).natAbs.factorization p) ∣ LocalSeventhRoots.F n := by
    change _ ∣ cyclo n
    rw [←hCast]
    exact_mod_cast Nat.ordProj_dvd (cyclo n).natAbs p
  obtain ⟨i,hi,huni⟩ :=
    ProjectiveCover.projective_prime_power_assignment hn hg hN hM hUV hroot hpPrime hpow hF
  exact ⟨i, (witness_eq_projective n u v i).symm ▸ hi,
    fun j hj => huni j ((witness_eq_projective n u v j) ▸ hj)⟩

private theorem cyclo_scale_bounds {n : ℤ} (hn : 3≤n) :
    n^4*(n+1)<cyclo n ∧ n^4*(n+1)^2<4*cyclo n := by
  have hshift : n=3+(n-3) := by ring
  constructor
  · conv_lhs => rw [hshift]
    conv_rhs => rw [hshift]
    unfold cyclo
    rw [←sub_pos]
    generalize hz : n-3 = z
    have hZ : 0≤z := by omega
    ring_nf
    positivity
  · conv_lhs => rw [hshift]
    conv_rhs => rw [hshift]
    unfold cyclo
    rw [←sub_pos]
    generalize hz : n-3 = z
    have hZ : 0≤z := by omega
    ring_nf
    positivity

private theorem low_pair_with_three {n u v : ℤ} {i : Fin 7}
    (hi : i.val<3) (hu : 0<u) (hn : 3≤n) :
    witness n u v i + witness n u v 3 ≤ n^2*u := by
  have hnu : 0≤(n-1)*u := mul_nonneg (by omega) hu.le
  have hun : 0≤n*u := mul_nonneg (by omega) hu.le
  change witness n u v i + ((n^2-n+1)*u-v) ≤ n^2*u
  fin_cases i <;> norm_num [witness] at * <;> nlinarith only [hnu,hun]

private theorem low_initial_witness {n u v : ℤ} {i : Fin 7}
    (hi : i.val<3) (hu : 0<u) (hn : 3≤n) :
    witness n u v i ≤ v+(n-1)*u := by
  have hnu : 0≤(n-1)*u := mul_nonneg (by omega) hu.le
  have hun : 0≤n*u := mul_nonneg (by omega) hu.le
  fin_cases i <;> norm_num [witness] at * <;> nlinarith only [hnu,hun]

private theorem square_between {a x b : ℤ} (ha : 0≤a) (hx : 0≤x) (hb : 0≤b)
    (hlo : a^2<x^2) (hhi : x^2<b^2) : a<x ∧ x<b := by
  constructor <;> by_contra! h
  · nlinarith only [hlo, mul_nonneg (show 0≤a-x by omega) (show 0≤a+x by omega)]
  · nlinarith only [hhi, mul_nonneg (show 0≤x-b by omega) (show 0≤x+b by omega)]

private theorem no_square_of_low_pair {n x : ℤ} (hn : 28≤n) (hx : 0<x) :
    x*(x+(n+1))≠cyclo n ∧
    x*(x+(n^2-1))≠cyclo n ∧
    x*(x+(n^2+n))≠cyclo n := by
  let z := n-28
  have hz : 0≤z := by dsimp [z]; omega
  have hn' : n=28+z := by dsimp [z]; ring
  have hN2 : 0≤n^2 := sq_nonneg n
  have hCubic : 2*n^2≤n^3 := by
    nlinarith only [mul_nonneg hN2 (show 0≤n-2 by omega)]
  constructor
  · intro h
    let t := 16*n^3-8*n^2+6*n-5
    let y := 8*(2*x+n+1)
    have ht : 1≤t := by dsimp [t]; linarith only [hn,hN2,hCubic]
    have hy : 0≤y := by dsimp [y]; omega
    have hY : y^2=64*(4*cyclo n+(n+1)^2) := by dsimp [y]; linear_combination 256*h
    have hlo : (t-1)^2<64*(4*cyclo n+(n+1)^2) := by
      unfold t cyclo
      conv_lhs => rw [hn']
      conv_rhs => rw [hn']
      rw [←sub_pos]
      ring_nf
      positivity
    have hhi : 64*(4*cyclo n+(n+1)^2)<(t+1)^2 := by
      unfold t cyclo
      conv_lhs => rw [hn']
      conv_rhs => rw [hn']
      rw [←sub_pos]
      ring_nf
      positivity
    rw [←hY] at hlo hhi
    obtain ⟨hL,hR⟩ := square_between (by omega) hy (by omega) hlo hhi
    have hEq : t=y := by omega
    dsimp [t,y] at hEq
    omega
  · constructor
    · intro h
      let t := 4*n^3-2*n^2+2*n-1
      let y := 2*(2*x+n^2-1)
      have ht : 1≤t := by dsimp [t]; linarith only [hn,hN2,hCubic]
      have hy : 0≤y := by dsimp [y]; nlinarith only [hx, mul_nonneg (show 0≤n-1 by omega) (show 0≤n+1 by omega)]
      have hY : y^2=4*(4*cyclo n+(n^2-1)^2) := by dsimp [y]; linear_combination 16*h
      have hlo : (t-1)^2<4*(4*cyclo n+(n^2-1)^2) := by
        unfold t cyclo
        conv_lhs => rw [hn']
        conv_rhs => rw [hn']
        rw [←sub_pos]
        ring_nf
        positivity
      have hhi : 4*(4*cyclo n+(n^2-1)^2)<(t+1)^2 := by
        unfold t cyclo
        conv_lhs => rw [hn']
        conv_rhs => rw [hn']
        rw [←sub_pos]
        ring_nf
        positivity
      rw [←hY] at hlo hhi
      obtain ⟨hL,hR⟩ := square_between (by omega) hy (by omega) hlo hhi
      have hEq : t=y := by omega
      dsimp [t,y] at hEq
      omega
    · intro h
      let t := 2*n^3-n^2+n
      let y := 2*x+n^2+n
      have ht : 0≤t := by dsimp [t]; linarith only [hn,hN2,hCubic]
      have hy : 0≤y := by dsimp [y]; omega
      have hY : y^2=4*cyclo n+(n^2+n)^2 := by dsimp [y]; linear_combination 4*h
      have hlo : t^2<4*cyclo n+(n^2+n)^2 := by
        unfold t cyclo
        conv_lhs => rw [hn']
        conv_rhs => rw [hn']
        rw [←sub_pos]
        ring_nf
        positivity
      have hhi : 4*cyclo n+(n^2+n)^2<(t+1)^2 := by
        unfold t cyclo
        conv_lhs => rw [hn']
        conv_rhs => rw [hn']
        rw [←sub_pos]
        ring_nf
        positivity
      rw [←hY] at hlo hhi
      obtain ⟨hL,hR⟩ := square_between ht hy (by omega) hlo hhi
      omega

private theorem low_whole_witnesses_impossible {n u v : ℤ} (hn : 28≤n) (hu : u=n+1)
    (hv : u<v) {i j : Fin 7} (hi : i.val<3) (hj : j.val<3) (hij : i≠j)
    (hMul : witness n u v i*witness n u v j=cyclo n) : False := by
  subst u
  have hpv : 0<v := by omega
  have ordered (a b : Fin 7) (ha : a.val<3) (hb : b.val<3) (hab : a.val<b.val)
      (h : witness n (n+1) v a*witness n (n+1) v b=cyclo n) : False := by
    fin_cases a <;> fin_cases b <;> norm_num [witness] at *
    · exact (no_square_of_low_pair (x := v-(n+1)) hn (by omega)).1 (by linear_combination h)
    · exact (no_square_of_low_pair hn hpv).2.1 (by linear_combination h)
    · exact (no_square_of_low_pair (x := v-(n+1)) hn (by omega)).2.2 (by linear_combination h)
  have hne : i.val≠j.val := fun he => hij (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ordered i j hi hj hlt hMul
  · exact ordered j i hj hi hgt (by rwa [mul_comm])

private theorem no_cover_by_two_initial_witnesses {n u v : ℤ} (hn : 28≤n) (hu : u=n+1)
    (hv : u<v) (hvUp : v<(n^2-n+1)*u) {q : Fin 7 → ℤ} {i j : Fin 7}
    (hi : i.val<3) (hj : j.val<3) (hij : i≠j) (hQpos : ∀ k, 0<q k)
    (hQdvd : ∀ k, q k∣witness n u v k) (hMul : q i*q j=cyclo n) : False := by
  let M := n^3+n^2
  have hM : 0<M := by dsimp [M]; positivity
  have hSize : M^2<2*cyclo n := by
    have hShift : n=28+(n-28) := by ring
    unfold M cyclo
    conv_lhs => rw [hShift]
    conv_rhs => rw [hShift]
    rw [←sub_pos]
    generalize hz : n-28=z
    have hZ : 0≤z := by omega
    ring_nf
    positivity
  have hvMax : v≤n^3 := by
    rw [hu] at hvUp
    have hBound : v<n^3+1 := by nlinarith only [hvUp]
    omega
  have hWitness (k : Fin 7) (hk : k.val<3) : witness n u v k<M := by
    have hU : 0<u := by omega
    have hLow := low_initial_witness (v := v) hk hU (by omega : 3≤n)
    rw [hu] at hLow ⊢
    dsimp [M]
    nlinarith only [hLow,hvMax]
  have hWpos (k : Fin 7) : 0<witness n u v k := by
    rw [witness_eq_projective]
    apply ProjectiveCover.witness_positive (by omega) (by omega) hv
    simpa only [mul_comm] using hvUp
  have whole (a b : Fin 7) (ha : a.val<3) (hb : b.val<3)
      (hProd : q a*q b=cyclo n) : q a=witness n u v a := by
    obtain ⟨d,hd⟩ := hQdvd a
    have hdPos : 0<d := (mul_pos_iff_of_pos_left (hQpos a)).mp (hd ▸ hWpos a)
    by_contra! hne
    have hd2 : 2≤d := by
      by_contra! h
      have hd1 : d=1 := by omega
      exact hne (by simpa [hd1] using hd.symm)
    have hDa : 2*q a < M := by
      nlinarith only [hd,hWitness a ha,mul_nonneg (hQpos a).le (show 0≤d-2 by omega)]
    have hDb : q b < M := (Int.le_of_dvd (hWpos b) (hQdvd b)).trans_lt (hWitness b hb)
    nlinarith only [hProd,hSize,mul_lt_mul_of_pos_right hDa (hQpos b),mul_lt_mul_of_pos_left hDb hM]
  have hiWhole := whole i j hi hj hMul
  have hjWhole := whole j i hj hi (by rwa [mul_comm])
  rw [hiWhole,hjWhole] at hMul
  exact low_whole_witnesses_impossible hn hu hv hi hj hij hMul

private theorem support_shape {n u v g : ℤ} (hn : 28≤n) (hg : 0<g) (hu : 0<u)
    (hN : n+1=g*u) (hv : u<v) (hvUp : v<(n^2-n+1)*u) {q : Fin 7 → ℤ} {S : Finset (Fin 7)}
    (hQpos : ∀ i, 0<q i) (hQdvd : ∀ i, q i∣witness n u v i)
    (hProd : (∏ i ∈ S, q i)=cyclo n) :
    2≤S.card ∧ (S.card=2 → ∃ i ∈ S, (4 : ℕ) ≤ i.val) := by
  have hWpos (i : Fin 7) : 0<witness n u v i := by
    rw [witness_eq_projective]
    apply ProjectiveCover.witness_positive (by omega) hu hv
    simpa only [mul_comm] using hvUp
  have hQle (i : Fin 7) := Int.le_of_dvd (hWpos i) (hQdvd i)
  obtain ⟨hSingle,hPair⟩ := cyclo_scale_bounds (by omega : 3≤n)
  have hgu : u≤n+1 := by rw [hN]; nlinarith only [mul_nonneg (show 0≤g-1 by omega) hu.le]
  have h4 : 0≤n^4 := by positivity
  have hWlt (i : Fin 7) : q i<cyclo n :=
    (hQle i).trans_lt ((witness_lt_global (by omega) hu hv hvUp i).trans_le
      ((mul_le_mul_of_nonneg_left hgu h4).trans hSingle.le))
  have hBig : 1<cyclo n := by
    have he : (1:ℤ)≤n^4 := one_le_pow₀ (by omega)
    have hle := mul_le_mul_of_nonneg_right he (show 0≤n+1 by omega)
    nlinarith only [hle,hSingle,hn]
  constructor
  · by_contra! hS
    have h01 : S.card=0 ∨ S.card=1 := by omega
    rcases h01 with h0|h1
    · rw [Finset.card_eq_zero.mp h0] at hProd
      simp at hProd
      omega
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.prod_singleton] at hProd
      linarith only [hProd,hWlt i]
  · intro hCard
    by_contra! hall
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hCard
    have hi : i.val<4 := by have := hall i (by simp); omega
    have hj : j.val<4 := by have := hall j (by simp); omega
    rw [Finset.prod_insert (by simpa using hij),Finset.prod_singleton] at hProd
    have hQi := (hQle i).trans_lt (low_witness_bound (by omega) hu hv hvUp i hi)
    have hQj := (hQle j).trans_lt (low_witness_bound (by omega) hu hv hvUp j hj)
    have hNu : 0<n^2*u := by positivity
    have hsquare (x : ℤ) {y : ℤ} (hx : 0≤x) (hxy : x≤y) : x^2≤y^2 := by
      nlinarith only [mul_nonneg (show 0≤y-x by omega) (show 0≤y+x by omega)]
    have hg1 : g=1 := by
      by_contra hne
      have h2u : 2*u≤n+1 := by rw [hN]; nlinarith only [mul_nonneg (show 0≤g-2 by omega) hu.le]
      have hBase := mul_le_mul_of_nonneg_left (hsquare (2*u) (by omega) h2u) h4
      have hLeft := mul_lt_mul_of_pos_right hQi (hQpos j)
      have hRight := mul_lt_mul_of_pos_left hQj hNu
      nlinarith only [hBase,hPair,hLeft,hRight,hProd]
    have hNoThree (a b : Fin 7) (ha : a.val<3) (hb : b=3)
        (hAB : q a*q b=cyclo n) : False := by
      subst b
      have hS := add_le_add (hQle a) (hQle 3)
      have bound := hsquare (q a+q 3) (by have := hQpos a; have := hQpos 3; omega)
        (hS.trans (low_pair_with_three ha hu (by omega)))
      have hSize := mul_le_mul_of_nonneg_left (hsquare u hu.le hgu) h4
      nlinarith only [bound,hSize,hPair,hAB,sq_nonneg (q a-q 3)]
    have hi3 : i.val<3 := by
      by_contra! h
      have hiEq : i=3 := Fin.ext (by omega)
      have hjLt : j.val<3 := by
        by_contra! hh
        exact hij (hiEq.trans (Fin.ext (by omega) : j=3).symm)
      exact hNoThree j i hjLt hiEq (by rwa [mul_comm])
    have hj3 : j.val<3 := by
      by_contra! h
      exact hNoThree i j hi3 (Fin.ext (by omega)) hProd
    exact no_cover_by_two_initial_witnesses hn (by simpa [hg1] using hN.symm)
      hv hvUp hi3 hj3 hij hQpos hQdvd hProd

private def rawSupportNorm (k : ℕ) (j : ℤ) : ℤ :=
  if k=7 then RamifiedFullSupport.normSeven j else ramifiedNorm k j

/-- The exact six-degree support polynomials after removing the common power of seven. -/
private def supportNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => 16807*j^6-16807*j^5+7203*j^4-1715*j^3+245*j^2-21*j+1
  | 2 => 2401*j^6-2401*j^5+1029*j^4-245*j^3+49*j^2+7*j+1
  | 3 => 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1
  | 4 => 49*j^6-49*j^5+49*j^4+231*j^3+161*j^2+7*j+1
  | 5 => 7*j^6-7*j^5+63*j^4+245*j^3+175*j^2-21*j+1
  | 6 => j^6-j^5+57*j^4+139*j^3+253*j^2-29*j+1
  | 7 => j^6+245*j^4+2499*j^2+7
  | _ => 1

private theorem raw_support_norm_factor {k : ℕ} (hk : 1≤k) (hkTop : k≤7) (j : ℤ) :
    rawSupportNorm k (7*j)=7^(min k 6)*supportNorm k j := by
  interval_cases k <;> norm_num [rawSupportNorm, supportNorm, ramifiedNorm,
    RamifiedFullSupport.normSeven] <;> ring

private theorem unramified_cofactor_data {n m g u v c : ℤ} (hN : n+1=g*u)
    (hM : m+1=g*v) (huv : IsCoprime u v) (hu7 : IsCoprime u (7:ℤ)) (hF : u∣cyclo m)
    {S : Finset (Fin 7)} (hS : S.Nonempty)
    (hQuot : (∏ i ∈ S, witness n u v i)=cyclo n*c) :
    IsCoprime u c ∧
      (g*v)^S.card ≡ 7*(∏ i ∈ S, orientation i)*g^S.card*c [ZMOD u] ∧
      u∣supportNorm S.card ((∏ i ∈ S, orientation i)*g^S.card*c) := by
  let σ := ∏ i ∈ S, orientation i
  have hσ : σ^2=1 := orientation_product_sq S
  let E := n^5-2*n^4+3*n^3-4*n^2+5*n-6
  have hPoly : cyclo n=7+(n+1)*E := by dsimp [E,cyclo]; ring
  have hPhi : (7:ℤ) ≡ cyclo n [ZMOD u] :=
    Int.modEq_iff_dvd.mpr ⟨g*E, by linear_combination hPoly+E*hN⟩
  have hsigned := product_mod_denominator (v := v) hN S
  rw [hQuot] at hsigned
  have hv : σ*v^S.card ≡ 7*c [ZMOD u] := hsigned.symm.trans (hPhi.symm.mul_right c)
  have hC : IsCoprime u c := by
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp hv
    obtain ⟨x,y,hxy⟩ := (show IsCoprime u (v^S.card) from huv.pow_right)
    exact ⟨x-y*σ*q,7*y*σ,by linear_combination hxy+y*σ*hq+y*v^S.card*hσ⟩
  let j := σ*g^S.card*c
  let J := 7*j
  have hPow : (g*v)^S.card ≡ J [ZMOD u] := by
    dsimp only [J,j]
    convert hv.mul_left (σ*g^S.card) using 1
    · rw [mul_pow]
      linear_combination -(g^S.card*v^S.card)*hσ
    · ring
  have hD : u∣(g*v)^S.card-J := dvd_neg.mp (by rw [neg_sub]; exact Int.modEq_iff_dvd.mp hPow)
  have hShift : g*v-1=m := by omega
  have hK : S.card≤7 := by simpa using (Finset.card_le_univ S)
  refine ⟨hC,(by simpa only [J,j,mul_assoc] using hPow),?_⟩
  change u∣supportNorm S.card j
  have hKPos := Finset.one_le_card.mpr hS
  have huPow : IsCoprime u ((7:ℤ)^(min S.card 6)) := hu7.pow_right
  apply huPow.dvd_of_dvd_mul_left
  rw [←raw_support_norm_factor hKPos hK j]
  change u∣rawSupportNorm S.card J
  by_cases hk : S.card=7
  · have hShifted : u∣RamifiedFullSupport.shiftedCyclo (g*v) := by
      change u∣shiftedCyclo (g*v)
      rwa [shiftedCyclo_eq,hShift]
    rw [rawSupportNorm,if_pos hk,←RamifiedFullSupport.norm_seven_identity (g*v)]
    rw [hk] at hD
    exact dvd_add (dvd_mul_of_dvd_right hShifted _) (dvd_mul_of_dvd_right hD _)
  · rw [rawSupportNorm,if_neg hk]
    apply norm_dvd hKPos (by omega) _ hD
    rwa [hShift]

end LittleMimir.A066023.RamifiedFractional

open scoped BigOperators

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1

open LittleMimir.A066023.RamifiedFractional

private def support (q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => q i ≠ 1

private def chart (n m g u v c : ℤ) (q : Fin 7 → ℤ) : Prop :=
  28≤n ∧ 0<g ∧ n+1=g*u ∧ m+1=g*v ∧
  29≤u ∧ u<v ∧ v<(n^2-n+1)*u ∧
  (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) ∧
  IsCoprime u v ∧ IsCoprime u (g*cyclo n) ∧ IsCoprime (7:ℤ) (g*cyclo n) ∧
  (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%14=1) ∧
  u∣cyclo m ∧ cyclo n∣v*cyclo m ∧
  (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧ (∏ i, q i)=cyclo n ∧
  (∀ i k, i≠k → IsCoprime (q i) (witness n u v k)) ∧
  0<c ∧ (∏ i ∈ support q, witness n u v i)=cyclo n*c ∧ IsCoprime u c ∧
  ((g*v)^(support q).card ≡ 7*(∏ i ∈ support q, orientation i)*g^(support q).card*c [ZMOD u]) ∧
  u∣supportNorm (support q).card ((∏ i ∈ support q, orientation i)*g^(support q).card*c)

/-- No two-block cover with at least one of the high witness labels 4, 5, or 6. -/
def H1 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), chart n m g u v c q → (support q).card=2 →
    (∃ i ∈ support q, (4 : ℕ) ≤ i.val) → False

/-- No cover using at least three witnesses, with a norm constraint valid
also for full seven-label support. -/
def H2 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), chart n m g u v c q → 3≤(support q).card → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1_H2_R1.H1
  intro n m g u v hn hg hN hM hu hv hvUp hcap huv hcop hseven hclass huF hFF
  change IsCoprime u (g*cyclo n) at hcop
  change IsCoprime (7:ℤ) (g*cyclo n) at hseven
  change u∣cyclo m at huF
  change cyclo n∣v*cyclo m at hFF
  have huPos : 0<u := by omega
  have hn28 : 28≤n := by
    nlinarith only [hN,hu,mul_nonneg (show 0≤g-1 by omega) huPos.le]
  have hRoot := unramified_reconstruct_root hN hM hcop huF hFF
  obtain ⟨q,hqPos,hqDiv,hqProd,hqCop⟩ := unramified_cover hn hg.ne' hN hM huv hRoot
  let S := support q
  have hSProd : (∏ i ∈ S, q i)=cyclo n := by
    unfold S support
    rw [Finset.prod_filter_ne_one]
    exact hqProd
  obtain ⟨hSize,hShape⟩ := support_shape (by omega) hg huPos hN hv hvUp hqPos hqDiv hSProd
  have hSNonempty : S.Nonempty := Finset.one_le_card.mp (by omega : 1≤S.card)
  have hPhi : 0<cyclo n := hqProd ▸ Finset.prod_pos (fun i _ => hqPos i)
  obtain ⟨c,hc⟩ : cyclo n∣∏ i ∈ S, witness n u v i := by
    rw [←hSProd]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hqDiv i)
  have hcPos : 0<c := by
    have hprod : 0<∏ i ∈ S, witness n u v i := Finset.prod_pos (fun i _ => by
      rw [witness_eq_projective]
      apply LittleMimir.A066023.ProjectiveCover.witness_positive (by omega) huPos hv
      simpa only [mul_comm] using hvUp)
    rw [hc] at hprod
    exact (mul_pos_iff_of_pos_left hPhi).mp hprod
  have hp7 : Prime (7:ℤ) := by norm_num
  have hu7 : IsCoprime u (7:ℤ) := (hp7.coprime_iff_not_dvd.mpr (by
    intro hdiv
    have hh := hclass 7 (by decide) (by simpa only [Nat.cast_ofNat] using hdiv)
    norm_num at hh)).symm
  obtain ⟨huC,hPow,hNorm⟩ := unramified_cofactor_data hN hM huv hu7 huF hSNonempty hc
  have hChart : chart n m g u v c q :=
    ⟨hn28,hg,hN,hM,hu,hv,hvUp,hcap,huv,hcop,hseven,hclass,huF,hFF,
      hqPos,hqDiv,hqProd,hqCop,hcPos,hc,huC,hPow,hNorm⟩
  by_cases ht : S.card=2
  · exact h1 n m g u v c q hChart ht (hShape ht)
  · exact h2 n m g u v c q hChart (by omega : 3≤S.card)

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1
