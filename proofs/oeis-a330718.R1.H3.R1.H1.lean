import OMAReductions.R_oeis_a330718_R1_H3_R1
import Mathlib

/-!
Complete H1 for A330718 mixed composites. Use p-adic descent and a finite band
with no occupied prefixes to classify all positive indices for p = 3, 19, 53.
The checked scan clears only the p-part of each denominator before reducing.
References: https://oeis.org/A330718 and @wispiANt's LTE decomposition
https://github.com/lefttosolve2/open-math-agents/pull/123063 .
The p-adic ball operations and numerator criterion are reused from Deldor14's
A330718 tower work, https://github.com/Deldor14/open-math-agents/tree/fb0f6c4a0eaafb8b33e16c7c95e40fb9f976507f/supplements/2026-12-12/A330718-prime-power-towers .
The finite-band argument adapts the method for A332786 in
https://github.com/Deldor14/open-math-agents/tree/d62d4ef1a0733d321d1f87948f92ffd100e0e03e/supplements/2026-12-12 .
-/

namespace A332786Lift
open Finset

/-- Membership of a rational in the p-adic ball of valuation at least e,
with zero included at every depth. -/
def Deep (p : ℕ) (e : ℤ) (x : ℚ) : Prop := x=0 ∨ e ≤ padicValRat p x

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}

theorem deep_zero (p : ℕ) (a : ℤ) : Deep p a 0 := Or.inl rfl
theorem Deep.weaken (h : Deep p a x) (le : b≤a) : Deep p b x :=
  h.imp_right fun v => le.trans v
theorem deep_exact (p : ℕ) (x : ℚ) : Deep p (padicValRat p x) x := Or.inr le_rfl

theorem Deep.add (h : Deep p a x) (g : Deep p a y) : Deep p a (x+y) := by
  rcases h with rfl|hx
  · simpa using g
  rcases g with rfl|hy
  · exact Or.inr (by simpa using hx)
  by_cases z : x+y=0
  · exact Or.inl z
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add z))

theorem Deep.neg (h : Deep p a x) : Deep p a (-x) := by simpa [Deep] using h
theorem Deep.sub (h : Deep p a x) (g : Deep p a y) : Deep p a (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Deep.mul (h : Deep p a x) (g : Deep p b y) : Deep p (a+b) (x*y) := by
  by_cases x0 : x=0
  · simp [x0,Deep]
  by_cases y0 : y=0
  · simp [y0,Deep]
  exact Or.inr (by rw [padicValRat.mul x0 y0]; exact add_le_add (h.resolve_left x0) (g.resolve_left y0))

theorem deep_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (a : ℤ)
    (h : ∀ i ∈ s, Deep p a (f i)) : Deep p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Deep]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem deep_nat (p n : ℕ) : Deep p 0 n := Or.inr (zero_le_padicValRat_of_nat _)
theorem deep_dvd {n t : ℕ} (h : p^t ∣ n) : Deep p t n := by
  rcases (padicValNat_dvd_iff t n).mp h with rfl|le
  · exact Or.inl (by simp)
  exact Or.inr (by simpa only [padicValRat.of_nat,Nat.cast_le] using le)

theorem inv_unit {n : ℕ} (h : ¬ p ∣ n) : Deep p 0 (n:ℚ)⁻¹ :=
  Or.inr (by simp [padicValRat.inv,padicValNat.eq_zero_of_not_dvd h])

theorem Deep.times_unit (h : Deep p a x) (g : Deep p 0 y) : Deep p a (x*y) := by
  simpa only [add_zero] using h.mul g

theorem deep_of_mul_unit {x y : ℚ} (h : Deep p a (x*y)) (u : padicValRat p y=0) (hy : y ≠ 0) :
    Deep p a x := by
  by_cases hx : x=0
  · exact Or.inl hx
  have v := h.resolve_left (mul_ne_zero hx hy)
  exact Or.inr (by simpa only [padicValRat.mul hx hy,u,add_zero] using v)

end A332786Lift

namespace Harmonic718
open Finset
def total (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, ((2:ℚ)^k-2)/k
end Harmonic718

namespace Tower718
theorem scale_test {p e k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ℚ) :
    (p : ℤ)^k ∣ x.num ↔
      (p : ℚ)^e * x = 0 ∨ (e:ℤ)+k ≤ padicValRat p ((p : ℚ)^e*x) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : x.num ≠ 0 := by
    intro he
    apply hx
    simpa [he] using (Rat.num_div_den x).symm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz : (p:ℚ)^e*x ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hx
  rw [or_iff_right hz, padicValRat.mul (pow_ne_zero _ hpq) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat_def p x]
  constructor
  · intro hd
    have hnum := ((padicValInt_dvd_iff (p:=p) k x.num).mp hd).resolve_left hn
    have hn1 : (p : ℤ) ∣ x.num := (dvd_pow_self _ hk.ne').trans hd
    have hden : ¬ p ∣ x.den := by
      intro hq
      have ha : p ∣ x.num.natAbs := by
        obtain ⟨z,he⟩ := hn1
        rw [he, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_right p _
      exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
    rw [padicValNat.eq_zero_of_not_dvd hden]
    omega
  · intro h
    exact (padicValInt_dvd_iff (p:=p) k x.num).mpr (Or.inr (by omega))
end Tower718

/-! Divisibility is inherited by base-p prefixes. The LTE lemma and the split into p-multiples and units are adapted from @wispiANt, PR 123063 (blob 416c0fcb058d4ece6c67ef75c1af353e88faaef1).
https://github.com/lefttosolve2/open-math-agents/pull/123063
The digit extension adapts the prefix argument for A332786 in Deldor14's earlier supplement.
-/
namespace Mixed718
open A332786Lift Harmonic718
theorem ds_gen (p : ℕ) [Fact p.Prime] (Z n : ℕ) (hn : n ≠ 0)
    (h : p ^ (padicValNat p n + 1) ∣ Z) :
    (Z : ℚ) / n = 0 ∨ 1 ≤ padicValRat p ((Z : ℚ) / n) := by
  rcases Nat.eq_zero_or_pos Z with hZ | hZ
  · left; simp [hZ]
  right
  have hZ' : Z ≠ 0 := by omega
  rw [padicValRat.div (by exact_mod_cast hZ') (by exact_mod_cast hn), padicValRat.of_nat,
    padicValRat.of_nat]
  have := (padicValNat_dvd_iff_le hZ').mp h
  omega

theorem ds_sum (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ 1 ≤ padicValRat p (g i)) :
    ∑ i ∈ s, g i = 0 ∨ 1 ≤ padicValRat p (∑ i ∈ s, g i) := by
  apply Finset.sum_induction g (fun x => x = 0 ∨ 1 ≤ padicValRat p x) _ (Or.inl rfl) h
  intro a b ha hb
  rcases ha with ha | ha
  · simpa [ha] using hb
  rcases hb with hb | hb
  · simpa [hb] using Or.inr ha
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · exact Or.inr (le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab))

theorem ds_lte (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ) (hj : j ≠ 0) :
    p ^ (padicValNat p j + 1) ∣ 2 ^ (p * j) - 2 ^ j := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
  have hferm : p ∣ 2 ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp.out (n := 2)
      ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
    exact (Nat.modEq_iff_dvd' (by omega)).mp h.symm
  have hnd : ¬ p ∣ 2 ^ (p - 1) := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow hd)
    exact hp2 this
  have hv := padicValNat.pow_sub_pow (p := p) (x := 2 ^ (p - 1)) (y := 1) hodd h1 hferm hnd hj
  rw [one_pow] at hv
  have hv1 : 1 ≤ padicValNat p (2 ^ (p - 1) - 1) := by
    have hne : 2 ^ (p - 1) - 1 ≠ 0 := by omega
    exact (padicValNat_dvd_iff_le hne).mp (by simpa using hferm)
  have hne2 : (2 ^ (p - 1)) ^ j - 1 ≠ 0 := by
    have : 1 < (2 ^ (p - 1)) ^ j := Nat.one_lt_pow hj h1
    omega
  have hd : p ^ (padicValNat p j + 1) ∣ (2 ^ (p - 1)) ^ j - 1 :=
    (padicValNat_dvd_iff_le hne2).mpr (by omega)
  have heq : 2 ^ (p * j) - 2 ^ j = 2 ^ j * ((2 ^ (p - 1)) ^ j - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_mul, ← pow_add]
    congr 2
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  rw [heq]
  exact Dvd.dvd.mul_left hd _

theorem prefix_zero {p : ℕ} [pr : Fact p.Prime] (hp2 : p≠2) (m : ℕ) :
    Deep p 1 ((p:ℚ)*total (p*m)-total m) := by
  let hp := pr.out
  set Sm := ∑ k ∈ Finset.Icc 1 m, ((2 : ℚ) ^ k - 2) / k with hSm
  set Spm := ∑ k ∈ Finset.Icc 1 (p * m), ((2 : ℚ) ^ k - 2) / k with hSpm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set A := ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => ¬ p ∣ k), (p : ℚ) * (((2 : ℚ) ^ k - 2) / k)
  set E := ∑ j ∈ Finset.Icc 1 m, (((2 : ℚ) ^ (p * j) - 2 ^ j) / j)
  have himg : (Finset.Icc 1 m).image (fun j => p * j) =
      (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p j⟩
      exact le_trans h1 (Nat.le_mul_of_pos_left j hp.pos)
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp at h1
      · exact h
  have h1 : ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) =
      ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) := by
    rw [← himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have h2 : ∑ j ∈ Finset.Icc 1 m, (p : ℚ) * (((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) =
      Sm + E := by
    rw [hSm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
    ring
  have h3 : (p : ℚ) * Spm = ∑ k ∈ (Finset.Icc 1 (p * m)).filter (fun k => p ∣ k),
      (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) + A := by
    rw [hSpm, Finset.mul_sum, Finset.sum_filter_add_sum_filter_not]
  have hid : (p : ℚ) * Spm = Sm + (A + E) := by
    rw [h3, h1, h2]; ring
  have hR : A + E = 0 ∨ 1 ≤ padicValRat p (A + E) := by
    have hA : A = 0 ∨ 1 ≤ padicValRat p A := by
      apply ds_sum
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1.1
      have hc : (p : ℚ) * (((2 : ℚ) ^ k - 2) / k) = ((p * (2 ^ k - 2) : ℕ) : ℚ) / k := by
        rw [Nat.cast_mul, Nat.cast_sub h2k]; push_cast; ring
      rw [hc]
      apply ds_gen p _ k hk0
      rw [padicValNat.eq_zero_of_not_dvd hk.2, zero_add, pow_one]
      exact dvd_mul_right p _
    have hE : E = 0 ∨ 1 ≤ padicValRat p E := by
      apply ds_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by omega
      have hle : 2 ^ j ≤ 2 ^ (p * j) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left j hp.pos)
      have hc : (((2 : ℚ) ^ (p * j) - 2 ^ j) / j) = ((2 ^ (p * j) - 2 ^ j : ℕ) : ℚ) / j := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hc]
      exact ds_gen p _ j hj0 (ds_lte p hp2 j hj0)
    rcases hA with hA | hA
    · rw [hA, zero_add]; exact hE
    rcases hE with hE | hE
    · rw [hE, add_zero]; exact Or.inr hA
    by_cases hAE : A + E = 0
    · exact Or.inl hAE
    · exact Or.inr (le_trans (le_min hA hE) (padicValRat.min_le_padicValRat_add hAE))
  change Deep p 1 ((p:ℚ)*Spm-Sm)
  rw [hid,add_sub_cancel_left]
  exact hR

theorem term_unit {p : ℕ} [Fact p.Prime] (n : ℕ) (nd : ¬ p ∣ n+1) :
    Deep p 0 (((2:ℚ)^(n+1)-2)/(n+1:ℕ)) := by
  rw [div_eq_mul_inv]
  exact ((by exact_mod_cast deep_nat p (2^(n+1)) : Deep p 0 ((2:ℚ)^(n+1))).sub
    (deep_nat p 2)).times_unit (inv_unit nd)

theorem digit_descent {p : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (n r : ℕ) (hr : r<p) :
    Deep p 1 ((p:ℚ)*total (p*n+r)-total n) := by
  induction r with
  | zero => simpa using prefix_zero hp2 n
  | succ r ih =>
    have nd : ¬p ∣ p*n+r+1 := by
      rw [Nat.add_assoc,Nat.dvd_add_right (dvd_mul_right p n)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hr
    have q := (show Deep p 1 (p:ℚ) from Or.inr (by rw [padicValRat.self hp.out.one_lt])).times_unit
      (term_unit (p*n+r) nd)
    have h := (ih (by omega)).add q
    change Deep p 1 (_*(∑ k ∈ Finset.Icc 1 (p*n+r+1), ((2:ℚ)^k-2)/k)-total n)
    rw [Finset.sum_Icc_succ_top (by omega : 1≤p*n+r+1)]
    convert h using 1 <;> unfold total <;> push_cast <;> ring

theorem parent {p n : ℕ} [hp : Fact p.Prime] (hp2 : p≠2) (hi : Deep p 0 (total n)) :
    Deep p 1 (total (n/p)) := by
  have sm := (show Deep p 1 (p:ℚ) from Or.inr (by rw [padicValRat.self hp.out.one_lt])).times_unit hi
  have d := digit_descent hp2 (n/p) (n%p) (Nat.mod_lt n hp.out.pos)
  rw [Nat.div_add_mod] at d
  simpa only [sub_sub_cancel] using sm.sub d

end Mixed718

namespace Mixed718

structure State where
  den : ℕ
  num : ℕ
  coeff : ℕ
  ok : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨1,0,0,true⟩

/-- At step j the power coefficient is 2^j - 2, starting with 0 at j = 1. -/
def advance (p scale : ℕ) (nodes : List ℕ) (j : ℕ) (s : State) : State :=
  let q := scale*p
  let g := j.gcd scale
  let unit := j/g
  let d := unit*s.den%q
  let u := (unit*s.num+s.den*(scale/g)*s.coeff)%q
  ⟨d,u,(2*s.coeff+2)%q,s.ok && (d%p != 0) && ((u == 0) == nodes.contains j)⟩

def block (p scale : ℕ) (nodes : List ℕ) (start : ℕ) (s : State) : ℕ → State
  | 0 => s
  | k+1 => advance p scale nodes (start+k) (block p scale nodes start s k)

theorem block_append (p scale : ℕ) (nodes : List ℕ) (start a b : ℕ) (s : State) :
    block p scale nodes start s (a+b) = block p scale nodes (start+a) (block p scale nodes start s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change advance p scale nodes (start+(a+b)) (block p scale nodes start s (a+b)) = advance p scale nodes ((start+a)+b) _
    rw [ih,Nat.add_assoc]

theorem extendBlock {p scale n : ℕ} {nodes : List ℕ} (size : ℕ) {s t : State}
    (prev : block p scale nodes 1 initial n = s) (next : block p scale nodes (1+n) s size = t) :
    block p scale nodes 1 initial (n+size) = t := by rw [block_append,prev,next]

def good (p scale B : ℕ) (nodes : List ℕ) := (block p scale nodes 1 initial B).ok=true

theorem data_of_good {p scale B j : ℕ} {nodes : List ℕ} (v : good p scale B nodes) (lo : 0<j) (hi : j≤B) :
    let s := block p scale nodes 1 initial j
    s.den%p≠0 ∧ (s.num=0 ↔ j∈nodes) := by
  induction B with
  | zero => omega
  | succ B ih =>
    change (advance p scale nodes (1+B) (block p scale nodes 1 initial B)).ok=true at v
    simp only [advance,Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at v
    by_cases last : j=B+1
    · subst j
      simp only [block,advance,show 1+B=B+1 by omega] at *
      obtain ⟨⟨_,nd⟩,eq⟩ := v
      refine ⟨nd,?_⟩
      rw [←List.contains_iff_mem,←eq,beq_iff_eq]
    · exact ih v.1.1 (by omega)

end Mixed718

namespace Mixed718
open A332786Lift Harmonic718 Finset

def den (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ((n+1)/(n+1).gcd s)*den s n

def coeff : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*coeff n+2

def num (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ((n+1)/(n+1).gcd s)*num s n + den s n*(s/(n+1).gcd s)*coeff n

theorem coeff_eq (n : ℕ) : (coeff n:ℚ)=(2:ℚ)^(n+1)-2 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    rw [coeff,Nat.cast_add,Nat.cast_mul,ih,pow_succ (2:ℚ) (n+1)]
    push_cast;ring

theorem num_eq (s n : ℕ) : (num s n:ℚ)=(den s n:ℚ)*s*total n := by
  induction n with
  | zero => simp [num,total]
  | succ n ih =>
    let j := n+1
    let g := j.gcd s
    let u := j/g
    let w := s/g
    have hg : j/g*g=j := Nat.div_mul_cancel (Nat.gcd_dvd_left j s)
    have hs : s/g*g=s := Nat.div_mul_cancel (Nat.gcd_dvd_right j s)
    have ww : u*s=w*j := by
      change j/g*s=s/g*j
      calc j/g*s=j/g*(s/g*g) := by rw [hs]
           _=s/g*(j/g*g) := by ring
           _=s/g*j := by rw [hg]
    have wq : (u:ℚ)*s=(w:ℚ)*j := by exact_mod_cast ww
    have jz : (j:ℚ)≠0 := by dsimp [j];positivity
    have eq : total (n+1)=total n+((2:ℚ)^(n+1)-2)/(n+1:ℕ) := by
      rw [total,Finset.sum_Icc_succ_top (by omega : 1≤n+1)];rfl
    rw [num,den,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,coeff_eq,ih,eq]
    change (u:ℚ)*(_*_*_)+_*w*((2:ℚ)^(n+1)-2)=(u:ℚ)*_*s*(_+((2:ℚ)^(n+1)-2)/j)
    have key : (u:ℚ)*s*((2:ℚ)^(n+1)-2)/j=w*((2:ℚ)^(n+1)-2) := by
      rw [wq];field_simp
    linear_combination -(den s n:ℚ)*key

theorem residues (p s n : ℕ) (nodes : List ℕ) :
    let a := block p s nodes 1 initial n
    a.den ≡ den s n [MOD s*p] ∧ a.num ≡ num s n [MOD s*p] ∧ a.coeff ≡ coeff n [MOD s*p] := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hd,hu,he⟩ := ih
    simp only [block,advance,den,num,coeff,Nat.add_comm 1 n]
    exact ⟨(Nat.mod_modEq _ _).trans (hd.mul_left _),
      (Nat.mod_modEq _ _).trans ((hu.mul_left _).add ((hd.mul_right _).mul he)),
      (Nat.mod_modEq _ _).trans ((he.mul_left 2).add_right _)⟩

theorem scale_criterion {p k D U : ℕ} [pr : Fact p.Prime] {x : ℚ}
    (nd : ¬p∣D) (eq : (U:ℚ)=(D:ℚ)*(p:ℚ)^k*x) : p^(k+1)∣U ↔ Deep p 1 x := by
  by_cases z : x=0
  · have u0 : U=0 := by exact_mod_cast (show (U:ℚ)=0 by simp [eq,z])
    simp [u0,z,Deep]
  have dz : D≠0 := fun h => nd (h ▸ dvd_zero _)
  have dn : (D:ℚ)≠0 := by exact_mod_cast dz
  have pn : (p:ℚ)≠0 := by exact_mod_cast pr.out.ne_zero
  have un : (U:ℚ)≠0 := eq ▸ mul_ne_zero (mul_ne_zero dn (pow_ne_zero _ pn)) z
  have uz : U≠0 := by exact_mod_cast un
  have v := congrArg (padicValRat p) eq
  rw [padicValRat.of_nat,padicValRat.mul (mul_ne_zero dn (pow_ne_zero _ pn)) z,
    padicValRat.mul dn (pow_ne_zero _ pn),padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd,
    padicValRat.pow,padicValRat.self pr.out.one_lt] at v
  rw [padicValNat_dvd_iff_le uz,Deep,or_iff_right z]
  simp only [Nat.cast_zero,zero_add,mul_one] at v
  omega

theorem scan_iff {p k B j : ℕ} [pr : Fact p.Prime] {nodes : List ℕ}
    (v : good p (p^k) B nodes) (lo : 0<j) (hi : j≤B) :
    Deep p 1 (total j) ↔ j∈nodes := by
  let s := p^k
  let a := block p s nodes 1 initial j
  obtain ⟨nd,match_⟩ := data_of_good v lo hi
  obtain ⟨hd,hu,_⟩ := residues p s j nodes
  have ndD : ¬p∣den s j := fun h => nd (Nat.mod_eq_zero_of_dvd ((hd.dvd_iff (dvd_mul_left p s)).mpr h))
  have small : a.num < s*p := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
    exact Nat.mod_lt _ (Nat.mul_pos (pow_pos pr.out.pos _) pr.out.pos)
  have hu' : num s j%(s*p)=a.num := Eq.trans (show num s j%(s*p)=a.num%(s*p) from hu.symm) (Nat.mod_eq_of_lt small)
  have eq : (num s j:ℚ)=(den s j:ℚ)*(p:ℚ)^k*total j := by simpa [s] using num_eq s j
  rw [←scale_criterion ndD eq,pow_succ,Nat.dvd_iff_mod_eq_zero]
  change num s j % (s*p) = 0 ↔ _
  rw [hu']
  exact match_

end Mixed718

namespace Mixed718





def nodes3 : List ℕ := [1, 3, 10, 11, 32, 34, 35, 98, 104, 106, 107, 314, 321, 944, 2834, 8504]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_512 : block 3 19683 nodes3 1 initial 512 = ⟨31912, 17334, 46734, true⟩ :=
  extendBlock 512 (rfl : block 3 19683 nodes3 1 initial 0 = initial) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_1024 : block 3 19683 nodes3 1 initial 1024 = ⟨49573, 38799, 15591, true⟩ :=
  extendBlock 512 scan_3_512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_1536 : block 3 19683 nodes3 1 initial 1536 = ⟨48925, 16794, 44892, true⟩ :=
  extendBlock 512 scan_3_1024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_2048 : block 3 19683 nodes3 1 initial 2048 = ⟨45860, 44037, 18456, true⟩ :=
  extendBlock 512 scan_3_1536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_2560 : block 3 19683 nodes3 1 initial 2560 = ⟨8963, 243, 32646, true⟩ :=
  extendBlock 512 scan_3_2048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_3072 : block 3 19683 nodes3 1 initial 3072 = ⟨7126, 4752, 5382, true⟩ :=
  extendBlock 512 scan_3_2560 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_3584 : block 3 19683 nodes3 1 initial 3584 = ⟨29183, 5049, 38940, true⟩ :=
  extendBlock 512 scan_3_3072 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_4096 : block 3 19683 nodes3 1 initial 4096 = ⟨44113, 8559, 51564, true⟩ :=
  extendBlock 512 scan_3_3584 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_4608 : block 3 19683 nodes3 1 initial 4608 = ⟨52624, 6084, 40392, true⟩ :=
  extendBlock 512 scan_3_4096 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_5120 : block 3 19683 nodes3 1 initial 5120 = ⟨55316, 7713, 28725, true⟩ :=
  extendBlock 512 scan_3_4608 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_5632 : block 3 19683 nodes3 1 initial 5632 = ⟨21697, 5895, 23502, true⟩ :=
  extendBlock 512 scan_3_5120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_6144 : block 3 19683 nodes3 1 initial 6144 = ⟨15707, 54990, 26721, true⟩ :=
  extendBlock 512 scan_3_5632 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_6656 : block 3 19683 nodes3 1 initial 6656 = ⟨55078, 41985, 19887, true⟩ :=
  extendBlock 512 scan_3_6144 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_7168 : block 3 19683 nodes3 1 initial 7168 = ⟨1193, 34722, 50520, true⟩ :=
  extendBlock 512 scan_3_6656 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_7680 : block 3 19683 nodes3 1 initial 7680 = ⟨28730, 39204, 31437, true⟩ :=
  extendBlock 512 scan_3_7168 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_8192 : block 3 19683 nodes3 1 initial 8192 = ⟨37844, 19602, 37941, true⟩ :=
  extendBlock 512 scan_3_7680 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_8704 : block 3 19683 nodes3 1 initial 8704 = ⟨57520, 38637, 31287, true⟩ :=
  extendBlock 512 scan_3_8192 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_9216 : block 3 19683 nodes3 1 initial 9216 = ⟨24163, 30501, 16632, true⟩ :=
  extendBlock 512 scan_3_8704 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_9728 : block 3 19683 nodes3 1 initial 9728 = ⟨17491, 44460, 42792, true⟩ :=
  extendBlock 512 scan_3_9216 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_10240 : block 3 19683 nodes3 1 initial 10240 = ⟨47467, 57636, 15375, true⟩ :=
  extendBlock 512 scan_3_9728 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_10752 : block 3 19683 nodes3 1 initial 10752 = ⟨24491, 12645, 16569, true⟩ :=
  extendBlock 512 scan_3_10240 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_11264 : block 3 19683 nodes3 1 initial 11264 = ⟨9628, 44811, 46833, true⟩ :=
  extendBlock 512 scan_3_10752 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_11776 : block 3 19683 nodes3 1 initial 11776 = ⟨46937, 58977, 26112, true⟩ :=
  extendBlock 512 scan_3_11264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_12288 : block 3 19683 nodes3 1 initial 12288 = ⟨3871, 24912, 19584, true⟩ :=
  extendBlock 512 scan_3_11776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_12800 : block 3 19683 nodes3 1 initial 12800 = ⟨1478, 4140, 55896, true⟩ :=
  extendBlock 512 scan_3_12288 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_13312 : block 3 19683 nodes3 1 initial 13312 = ⟨36275, 34143, 1533, true⟩ :=
  extendBlock 512 scan_3_12800 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_13824 : block 3 19683 nodes3 1 initial 13824 = ⟨19009, 25842, 27135, true⟩ :=
  extendBlock 512 scan_3_13312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_14336 : block 3 19683 nodes3 1 initial 14336 = ⟨54761, 35007, 10203, true⟩ :=
  extendBlock 512 scan_3_13824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_14848 : block 3 19683 nodes3 1 initial 14848 = ⟨40661, 12282, 30576, true⟩ :=
  extendBlock 512 scan_3_14336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_15360 : block 3 19683 nodes3 1 initial 15360 = ⟨26774, 34071, 53802, true⟩ :=
  extendBlock 512 scan_3_14848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_15872 : block 3 19683 nodes3 1 initial 15872 = ⟨14297, 3768, 20562, true⟩ :=
  extendBlock 512 scan_3_15360 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_16384 : block 3 19683 nodes3 1 initial 16384 = ⟨3617, 27321, 57837, true⟩ :=
  extendBlock 512 scan_3_15872 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_16896 : block 3 19683 nodes3 1 initial 16896 = ⟨58018, 22557, 9189, true⟩ :=
  extendBlock 512 scan_3_16384 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_17408 : block 3 19683 nodes3 1 initial 17408 = ⟨8807, 22236, 14073, true⟩ :=
  extendBlock 512 scan_3_16896 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_17920 : block 3 19683 nodes3 1 initial 17920 = ⟨20801, 34503, 1668, true⟩ :=
  extendBlock 512 scan_3_17408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_18432 : block 3 19683 nodes3 1 initial 18432 = ⟨5690, 24243, 52218, true⟩ :=
  extendBlock 512 scan_3_17920 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_18944 : block 3 19683 nodes3 1 initial 18944 = ⟨47264, 41262, 29373, true⟩ :=
  extendBlock 512 scan_3_18432 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_19456 : block 3 19683 nodes3 1 initial 19456 = ⟨42710, 5865, 49422, true⟩ :=
  extendBlock 512 scan_3_18944 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_19968 : block 3 19683 nodes3 1 initial 19968 = ⟨44632, 42210, 639, true⟩ :=
  extendBlock 512 scan_3_19456 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_20480 : block 3 19683 nodes3 1 initial 20480 = ⟨9445, 15075, 39489, true⟩ :=
  extendBlock 512 scan_3_19968 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_20992 : block 3 19683 nodes3 1 initial 20992 = ⟨16049, 37953, 7914, true⟩ :=
  extendBlock 512 scan_3_20480 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_21504 : block 3 19683 nodes3 1 initial 21504 = ⟨56663, 16218, 39618, true⟩ :=
  extendBlock 512 scan_3_20992 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_22016 : block 3 19683 nodes3 1 initial 22016 = ⟨6715, 6858, 10887, true⟩ :=
  extendBlock 512 scan_3_21504 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_22528 : block 3 19683 nodes3 1 initial 22528 = ⟨26056, 41931, 12009, true⟩ :=
  extendBlock 512 scan_3_22016 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_23040 : block 3 19683 nodes3 1 initial 23040 = ⟨50168, 5049, 13149, true⟩ :=
  extendBlock 512 scan_3_22528 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_23552 : block 3 19683 nodes3 1 initial 23552 = ⟨54665, 51111, 21570, true⟩ :=
  extendBlock 512 scan_3_23040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_24064 : block 3 19683 nodes3 1 initial 24064 = ⟨38840, 1998, 52230, true⟩ :=
  extendBlock 512 scan_3_23552 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_24576 : block 3 19683 nodes3 1 initial 24576 = ⟨15422, 57969, 14544, true⟩ :=
  extendBlock 512 scan_3_24064 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_25088 : block 3 19683 nodes3 1 initial 25088 = ⟨49126, 19602, 24882, true⟩ :=
  extendBlock 512 scan_3_24576 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_3_25514 : block 3 19683 nodes3 1 initial 25514 = ⟨8755, 39366, 37176, true⟩ :=
  extendBlock 426 scan_3_25088 (by decide +kernel)

theorem good3 : good 3 (3^9) 25514 nodes3 := by
  unfold good
  rw [show 3^9 = 19683 by decide,scan_3_25514]

def nodes19 : List ℕ := [1, 19, 361]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_512 : block 19 6859 nodes19 1 initial 512 = ⟨54155, 59926, 36097, true⟩ :=
  extendBlock 512 (rfl : block 19 6859 nodes19 1 initial 0 = initial) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_1024 : block 19 6859 nodes19 1 initial 1024 = ⟨82713, 89642, 29059, true⟩ :=
  extendBlock 512 scan_19_512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_1536 : block 19 6859 nodes19 1 initial 1536 = ⟨25286, 72010, 59653, true⟩ :=
  extendBlock 512 scan_19_1024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_2048 : block 19 6859 nodes19 1 initial 2048 = ⟨66054, 106343, 95979, true⟩ :=
  extendBlock 512 scan_19_1536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_2560 : block 19 6859 nodes19 1 initial 2560 = ⟨73664, 61484, 117165, true⟩ :=
  extendBlock 512 scan_19_2048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_3072 : block 19 6859 nodes19 1 initial 3072 = ⟨60832, 21508, 21737, true⟩ :=
  extendBlock 512 scan_19_2560 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_3584 : block 19 6859 nodes19 1 initial 3584 = ⟨45268, 190, 46708, true⟩ :=
  extendBlock 512 scan_19_3072 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_4096 : block 19 6859 nodes19 1 initial 4096 = ⟨48228, 56867, 45594, true⟩ :=
  extendBlock 512 scan_19_3584 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_4608 : block 19 6859 nodes19 1 initial 4608 = ⟨36139, 8379, 7885, true⟩ :=
  extendBlock 512 scan_19_4096 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_5120 : block 19 6859 nodes19 1 initial 5120 = ⟨52872, 102296, 111033, true⟩ :=
  extendBlock 512 scan_19_4608 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_5632 : block 19 6859 nodes19 1 initial 5632 = ⟨41140, 6308, 115053, true⟩ :=
  extendBlock 512 scan_19_5120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_6144 : block 19 6859 nodes19 1 initial 6144 = ⟨8935, 69730, 85246, true⟩ :=
  extendBlock 512 scan_19_5632 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_6656 : block 19 6859 nodes19 1 initial 6656 = ⟨117823, 102790, 114048, true⟩ :=
  extendBlock 512 scan_19_6144 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_19_6877 : block 19 6859 nodes19 1 initial 6877 = ⟨68154, 89167, 77351, true⟩ :=
  extendBlock 221 scan_19_6656 (by decide +kernel)

theorem good19 : good 19 (19^3) 6877 nodes19 := by
  unfold good
  rw [show 19^3 = 6859 by decide,scan_19_6877]

def nodes53 : List ℕ := [1, 53, 2809]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_512 : block 53 148877 nodes53 1 initial 512 = ⟨4154293, 4744401, 401461, true⟩ :=
  extendBlock 512 (rfl : block 53 148877 nodes53 1 initial 0 = initial) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_1024 : block 53 148877 nodes53 1 initial 1024 = ⟨1213955, 4660131, 4732970, true⟩ :=
  extendBlock 512 scan_53_512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_1536 : block 53 148877 nodes53 1 initial 1536 = ⟨207438, 4783727, 3204211, true⟩ :=
  extendBlock 512 scan_53_1024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_2048 : block 53 148877 nodes53 1 initial 2048 = ⟨816691, 1185398, 5758814, true⟩ :=
  extendBlock 512 scan_53_1536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_2560 : block 53 148877 nodes53 1 initial 2560 = ⟨5055846, 6168564, 4526440, true⟩ :=
  extendBlock 512 scan_53_2048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_3072 : block 53 148877 nodes53 1 initial 3072 = ⟨1257979, 2348324, 2714690, true⟩ :=
  extendBlock 512 scan_53_2560 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_3584 : block 53 148877 nodes53 1 initial 3584 = ⟨4562834, 4952267, 7579336, true⟩ :=
  extendBlock 512 scan_53_3072 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_4096 : block 53 148877 nodes53 1 initial 4096 = ⟨4861809, 1005622, 901249, true⟩ :=
  extendBlock 512 scan_53_3584 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_4608 : block 53 148877 nodes53 1 initial 4608 = ⟨710309, 2410122, 461977, true⟩ :=
  extendBlock 512 scan_53_4096 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_5120 : block 53 148877 nodes53 1 initial 5120 = ⟨1522782, 2539336, 859684, true⟩ :=
  extendBlock 512 scan_53_4608 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_5632 : block 53 148877 nodes53 1 initial 5632 = ⟨2912972, 746452, 1240837, true⟩ :=
  extendBlock 512 scan_53_5120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_6144 : block 53 148877 nodes53 1 initial 6144 = ⟨408139, 3872869, 605240, true⟩ :=
  extendBlock 512 scan_53_5632 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_6656 : block 53 148877 nodes53 1 initial 6656 = ⟨2415449, 3832907, 1398564, true⟩ :=
  extendBlock 512 scan_53_6144 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_7168 : block 53 148877 nodes53 1 initial 7168 = ⟨5315221, 2208404, 827528, true⟩ :=
  extendBlock 512 scan_53_6656 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_7680 : block 53 148877 nodes53 1 initial 7680 = ⟨6547131, 13409, 932181, true⟩ :=
  extendBlock 512 scan_53_7168 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_8192 : block 53 148877 nodes53 1 initial 8192 = ⟨5783971, 2052054, 7570669, true⟩ :=
  extendBlock 512 scan_53_7680 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_8704 : block 53 148877 nodes53 1 initial 8704 = ⟨1548810, 5301961, 1012399, true⟩ :=
  extendBlock 512 scan_53_8192 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_9216 : block 53 148877 nodes53 1 initial 9216 = ⟨1738609, 2698972, 5378415, true⟩ :=
  extendBlock 512 scan_53_8704 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_9728 : block 53 148877 nodes53 1 initial 9728 = ⟨4595774, 6421798, 6594449, true⟩ :=
  extendBlock 512 scan_53_9216 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_10240 : block 53 148877 nodes53 1 initial 10240 = ⟨7084184, 6695384, 3003104, true⟩ :=
  extendBlock 512 scan_53_9728 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_10752 : block 53 148877 nodes53 1 initial 10752 = ⟨2562158, 541607, 1004599, true⟩ :=
  extendBlock 512 scan_53_10240 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_11264 : block 53 148877 nodes53 1 initial 11264 = ⟨3576642, 7044336, 1987953, true⟩ :=
  extendBlock 512 scan_53_10752 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_11776 : block 53 148877 nodes53 1 initial 11776 = ⟨3163477, 1205326, 3838708, true⟩ :=
  extendBlock 512 scan_53_11264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_12288 : block 53 148877 nodes53 1 initial 12288 = ⟨7817955, 7641328, 5094308, true⟩ :=
  extendBlock 512 scan_53_11776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_12800 : block 53 148877 nodes53 1 initial 12800 = ⟨4276460, 5018305, 5821606, true⟩ :=
  extendBlock 512 scan_53_12288 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_13312 : block 53 148877 nodes53 1 initial 13312 = ⟨2014850, 778782, 7760631, true⟩ :=
  extendBlock 512 scan_53_12800 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_13824 : block 53 148877 nodes53 1 initial 13824 = ⟨1062866, 523852, 5565410, true⟩ :=
  extendBlock 512 scan_53_13312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_14336 : block 53 148877 nodes53 1 initial 14336 = ⟨3811916, 5687642, 3417934, true⟩ :=
  extendBlock 512 scan_53_13824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_14848 : block 53 148877 nodes53 1 initial 14848 = ⟨5476937, 5103741, 2206751, true⟩ :=
  extendBlock 512 scan_53_14336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_15360 : block 53 148877 nodes53 1 initial 15360 = ⟨1693743, 1874133, 5072199, true⟩ :=
  extendBlock 512 scan_53_14848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_15872 : block 53 148877 nodes53 1 initial 15872 = ⟨6001095, 2385106, 6244435, true⟩ :=
  extendBlock 512 scan_53_15360 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_16384 : block 53 148877 nodes53 1 initial 16384 = ⟨5905245, 2488668, 1010687, true⟩ :=
  extendBlock 512 scan_53_15872 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_16896 : block 53 148877 nodes53 1 initial 16896 = ⟨5227517, 3335820, 1016770, true⟩ :=
  extendBlock 512 scan_53_16384 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_17408 : block 53 148877 nodes53 1 initial 17408 = ⟨2236419, 1567952, 2987170, true⟩ :=
  extendBlock 512 scan_53_16896 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_17920 : block 53 148877 nodes53 1 initial 17920 = ⟨1048063, 2196161, 6084164, true⟩ :=
  extendBlock 512 scan_53_17408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_18432 : block 53 148877 nodes53 1 initial 18432 = ⟨3518771, 1153598, 3008728, true⟩ :=
  extendBlock 512 scan_53_17920 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_18944 : block 53 148877 nodes53 1 initial 18944 = ⟨2362937, 7008561, 1579772, true⟩ :=
  extendBlock 512 scan_53_18432 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_19456 : block 53 148877 nodes53 1 initial 19456 = ⟨7566879, 2399522, 7754251, true⟩ :=
  extendBlock 512 scan_53_18944 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_19968 : block 53 148877 nodes53 1 initial 19968 = ⟨4840313, 7593098, 3156362, true⟩ :=
  extendBlock 512 scan_53_19456 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_20480 : block 53 148877 nodes53 1 initial 20480 = ⟨7704224, 4266712, 7617888, true⟩ :=
  extendBlock 512 scan_53_19968 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_20992 : block 53 148877 nodes53 1 initial 20992 = ⟨2129442, 30422, 6830657, true⟩ :=
  extendBlock 512 scan_53_20480 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_21504 : block 53 148877 nodes53 1 initial 21504 = ⟨304777, 756469, 3488927, true⟩ :=
  extendBlock 512 scan_53_20992 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_22016 : block 53 148877 nodes53 1 initial 22016 = ⟨5191752, 943029, 6474685, true⟩ :=
  extendBlock 512 scan_53_21504 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_22528 : block 53 148877 nodes53 1 initial 22528 = ⟨3089925, 7388571, 4891345, true⟩ :=
  extendBlock 512 scan_53_22016 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_23040 : block 53 148877 nodes53 1 initial 23040 = ⟨4424932, 6176408, 7252815, true⟩ :=
  extendBlock 512 scan_53_22528 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_23552 : block 53 148877 nodes53 1 initial 23552 = ⟨4971338, 5881834, 131564, true⟩ :=
  extendBlock 512 scan_53_23040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_24064 : block 53 148877 nodes53 1 initial 24064 = ⟨4575481, 2991373, 620, true⟩ :=
  extendBlock 512 scan_53_23552 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_24576 : block 53 148877 nodes53 1 initial 24576 = ⟨2521608, 6138301, 6497776, true⟩ :=
  extendBlock 512 scan_53_24064 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_25088 : block 53 148877 nodes53 1 initial 25088 = ⟨5592818, 2673691, 4324824, true⟩ :=
  extendBlock 512 scan_53_24576 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_25600 : block 53 148877 nodes53 1 initial 25600 = ⟨4693074, 2338943, 2309635, true⟩ :=
  extendBlock 512 scan_53_25088 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_26112 : block 53 148877 nodes53 1 initial 26112 = ⟨4792945, 2812498, 7743068, true⟩ :=
  extendBlock 512 scan_53_25600 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_26624 : block 53 148877 nodes53 1 initial 26624 = ⟨5057528, 6229143, 3217842, true⟩ :=
  extendBlock 512 scan_53_26112 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_27136 : block 53 148877 nodes53 1 initial 27136 = ⟨6619800, 4729985, 7878224, true⟩ :=
  extendBlock 512 scan_53_26624 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_27648 : block 53 148877 nodes53 1 initial 27648 = ⟨1299271, 7872143, 5810778, true⟩ :=
  extendBlock 512 scan_53_27136 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_28160 : block 53 148877 nodes53 1 initial 28160 = ⟨1704349, 5921584, 4122224, true⟩ :=
  extendBlock 512 scan_53_27648 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_28672 : block 53 148877 nodes53 1 initial 28672 = ⟨4116388, 3611049, 1646809, true⟩ :=
  extendBlock 512 scan_53_28160 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_29184 : block 53 148877 nodes53 1 initial 29184 = ⟨1814968, 2114647, 6976471, true⟩ :=
  extendBlock 512 scan_53_28672 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_29696 : block 53 148877 nodes53 1 initial 29696 = ⟨3675695, 3834179, 7157839, true⟩ :=
  extendBlock 512 scan_53_29184 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_30208 : block 53 148877 nodes53 1 initial 30208 = ⟨64917, 6113126, 6749197, true⟩ :=
  extendBlock 512 scan_53_29696 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_30720 : block 53 148877 nodes53 1 initial 30720 = ⟨723136, 249630, 977569, true⟩ :=
  extendBlock 512 scan_53_30208 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_31232 : block 53 148877 nodes53 1 initial 31232 = ⟨4291742, 4230831, 4866436, true⟩ :=
  extendBlock 512 scan_53_30720 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_31744 : block 53 148877 nodes53 1 initial 31744 = ⟨4545205, 4831533, 5851595, true⟩ :=
  extendBlock 512 scan_53_31232 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_32256 : block 53 148877 nodes53 1 initial 32256 = ⟨6661096, 4695747, 3115341, true⟩ :=
  extendBlock 512 scan_53_31744 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_32768 : block 53 148877 nodes53 1 initial 32768 = ⟨1960055, 1075953, 7127950, true⟩ :=
  extendBlock 512 scan_53_32256 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_33280 : block 53 148877 nodes53 1 initial 33280 = ⟨4150795, 3782716, 7796194, true⟩ :=
  extendBlock 512 scan_53_32768 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_33792 : block 53 148877 nodes53 1 initial 33792 = ⟨2601932, 327222, 7239680, true⟩ :=
  extendBlock 512 scan_53_33280 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_34304 : block 53 148877 nodes53 1 initial 34304 = ⟨1386277, 4998536, 2889206, true⟩ :=
  extendBlock 512 scan_53_33792 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_34816 : block 53 148877 nodes53 1 initial 34816 = ⟨3241677, 2644806, 4702150, true⟩ :=
  extendBlock 512 scan_53_34304 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_35328 : block 53 148877 nodes53 1 initial 35328 = ⟨4008349, 210569, 2796485, true⟩ :=
  extendBlock 512 scan_53_34816 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_35840 : block 53 148877 nodes53 1 initial 35840 = ⟨5548091, 7368961, 2376177, true⟩ :=
  extendBlock 512 scan_53_35328 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_36352 : block 53 148877 nodes53 1 initial 36352 = ⟨2482125, 7831704, 6234208, true⟩ :=
  extendBlock 512 scan_53_35840 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_36864 : block 53 148877 nodes53 1 initial 36864 = ⟨954587, 1530534, 3599937, true⟩ :=
  extendBlock 512 scan_53_36352 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_37376 : block 53 148877 nodes53 1 initial 37376 = ⟨1507301, 5003889, 6960156, true⟩ :=
  extendBlock 512 scan_53_36864 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_37888 : block 53 148877 nodes53 1 initial 37888 = ⟨1985762, 6179482, 2827791, true⟩ :=
  extendBlock 512 scan_53_37376 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_38400 : block 53 148877 nodes53 1 initial 38400 = ⟨3691102, 4692408, 5653640, true⟩ :=
  extendBlock 512 scan_53_37888 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_38912 : block 53 148877 nodes53 1 initial 38912 = ⟨7889251, 6053713, 7718815, true⟩ :=
  extendBlock 512 scan_53_38400 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_39424 : block 53 148877 nodes53 1 initial 39424 = ⟨3968864, 1137963, 7248790, true⟩ :=
  extendBlock 512 scan_53_38912 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_39936 : block 53 148877 nodes53 1 initial 39936 = ⟨7105030, 2897722, 961579, true⟩ :=
  extendBlock 512 scan_53_39424 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_40448 : block 53 148877 nodes53 1 initial 40448 = ⟨4236041, 573460, 6595518, true⟩ :=
  extendBlock 512 scan_53_39936 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_40960 : block 53 148877 nodes53 1 initial 40960 = ⟨138886, 298443, 596850, true⟩ :=
  extendBlock 512 scan_53_40448 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_41472 : block 53 148877 nodes53 1 initial 41472 = ⟨1790871, 6234602, 5824213, true⟩ :=
  extendBlock 512 scan_53_40960 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_41984 : block 53 148877 nodes53 1 initial 41984 = ⟨3158251, 2933497, 6350665, true⟩ :=
  extendBlock 512 scan_53_41472 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_42496 : block 53 148877 nodes53 1 initial 42496 = ⟨4183080, 881602, 4638270, true⟩ :=
  extendBlock 512 scan_53_41984 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_43008 : block 53 148877 nodes53 1 initial 43008 = ⟨2401436, 4136385, 2099890, true⟩ :=
  extendBlock 512 scan_53_42496 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_43520 : block 53 148877 nodes53 1 initial 43520 = ⟨6787878, 1756526, 4975976, true⟩ :=
  extendBlock 512 scan_53_43008 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_44032 : block 53 148877 nodes53 1 initial 44032 = ⟨5231541, 1614380, 3209558, true⟩ :=
  extendBlock 512 scan_53_43520 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_44544 : block 53 148877 nodes53 1 initial 44544 = ⟨345144, 6664061, 2019488, true⟩ :=
  extendBlock 512 scan_53_44032 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_45056 : block 53 148877 nodes53 1 initial 45056 = ⟨5200663, 2678514, 1795558, true⟩ :=
  extendBlock 512 scan_53_44544 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_45568 : block 53 148877 nodes53 1 initial 45568 = ⟨7652654, 3591916, 4061020, true⟩ :=
  extendBlock 512 scan_53_45056 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_46080 : block 53 148877 nodes53 1 initial 46080 = ⟨1675324, 5842773, 1555000, true⟩ :=
  extendBlock 512 scan_53_45568 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_46592 : block 53 148877 nodes53 1 initial 46592 = ⟨1271064, 2252659, 6236563, true⟩ :=
  extendBlock 512 scan_53_46080 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_47104 : block 53 148877 nodes53 1 initial 47104 = ⟨7227349, 4141367, 6839000, true⟩ :=
  extendBlock 512 scan_53_46592 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_47616 : block 53 148877 nodes53 1 initial 47616 = ⟨1644089, 4390679, 1464619, true⟩ :=
  extendBlock 512 scan_53_47104 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_48128 : block 53 148877 nodes53 1 initial 48128 = ⟨3706298, 7009621, 193440, true⟩ :=
  extendBlock 512 scan_53_47616 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_48640 : block 53 148877 nodes53 1 initial 48640 = ⟨36982, 3301635, 845820, true⟩ :=
  extendBlock 512 scan_53_48128 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_49152 : block 53 148877 nodes53 1 initial 49152 = ⟨4399458, 2658056, 3639114, true⟩ :=
  extendBlock 512 scan_53_48640 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_49664 : block 53 148877 nodes53 1 initial 49664 = ⟨4824594, 6273080, 263334, true⟩ :=
  extendBlock 512 scan_53_49152 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_50176 : block 53 148877 nodes53 1 initial 50176 = ⟨2096118, 5731314, 1498063, true⟩ :=
  extendBlock 512 scan_53_49664 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_50688 : block 53 148877 nodes53 1 initial 50688 = ⟨3247991, 2055552, 6548876, true⟩ :=
  extendBlock 512 scan_53_50176 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_51200 : block 53 148877 nodes53 1 initial 51200 = ⟨6295738, 4172107, 4079174, true⟩ :=
  extendBlock 512 scan_53_50688 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_51712 : block 53 148877 nodes53 1 initial 51712 = ⟨69302, 6874683, 232429, true⟩ :=
  extendBlock 512 scan_53_51200 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_52224 : block 53 148877 nodes53 1 initial 52224 = ⟨4672803, 6459693, 3754362, true⟩ :=
  extendBlock 512 scan_53_51712 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_52736 : block 53 148877 nodes53 1 initial 52736 = ⟨3541923, 4597220, 7167435, true⟩ :=
  extendBlock 512 scan_53_52224 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_53248 : block 53 148877 nodes53 1 initial 53248 = ⟨3999427, 3479874, 7691307, true⟩ :=
  extendBlock 512 scan_53_52736 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_53760 : block 53 148877 nodes53 1 initial 53760 = ⟨3112903, 6792639, 972907, true⟩ :=
  extendBlock 512 scan_53_53248 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_54272 : block 53 148877 nodes53 1 initial 54272 = ⟨6722563, 7607620, 132941, true⟩ :=
  extendBlock 512 scan_53_53760 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_54784 : block 53 148877 nodes53 1 initial 54784 = ⟨2298208, 5825124, 4186301, true⟩ :=
  extendBlock 512 scan_53_54272 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_55296 : block 53 148877 nodes53 1 initial 55296 = ⟨6818774, 6727608, 6380345, true⟩ :=
  extendBlock 512 scan_53_54784 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_55808 : block 53 148877 nodes53 1 initial 55808 = ⟨2474275, 2260980, 5036035, true⟩ :=
  extendBlock 512 scan_53_55296 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_56320 : block 53 148877 nodes53 1 initial 56320 = ⟨6475363, 2871275, 6232989, true⟩ :=
  extendBlock 512 scan_53_55808 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_56832 : block 53 148877 nodes53 1 initial 56832 = ⟨5051943, 6560870, 7458390, true⟩ :=
  extendBlock 512 scan_53_56320 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_57344 : block 53 148877 nodes53 1 initial 57344 = ⟨5594482, 5583921, 2239287, true⟩ :=
  extendBlock 512 scan_53_56832 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_57856 : block 53 148877 nodes53 1 initial 57856 = ⟨2554100, 6791367, 2754015, true⟩ :=
  extendBlock 512 scan_53_57344 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_58368 : block 53 148877 nodes53 1 initial 58368 = ⟨1682571, 5056730, 6919333, true⟩ :=
  extendBlock 512 scan_53_57856 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_58880 : block 53 148877 nodes53 1 initial 58880 = ⟨5712650, 4980569, 2630285, true⟩ :=
  extendBlock 512 scan_53_58368 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_59392 : block 53 148877 nodes53 1 initial 59392 = ⟨1265003, 3294533, 1754545, true⟩ :=
  extendBlock 512 scan_53_58880 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_59904 : block 53 148877 nodes53 1 initial 59904 = ⟨2963268, 7204343, 5176934, true⟩ :=
  extendBlock 512 scan_53_59392 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_60416 : block 53 148877 nodes53 1 initial 60416 = ⟨7074196, 1744866, 5671463, true⟩ :=
  extendBlock 512 scan_53_59904 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_60928 : block 53 148877 nodes53 1 initial 60928 = ⟨4073411, 4686790, 7023206, true⟩ :=
  extendBlock 512 scan_53_60416 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_61440 : block 53 148877 nodes53 1 initial 61440 = ⟨7668513, 6666870, 2617342, true⟩ :=
  extendBlock 512 scan_53_60928 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_61952 : block 53 148877 nodes53 1 initial 61952 = ⟨6856146, 5264861, 3600230, true⟩ :=
  extendBlock 512 scan_53_61440 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_62464 : block 53 148877 nodes53 1 initial 62464 = ⟨4394281, 6048519, 6595878, true⟩ :=
  extendBlock 512 scan_53_61952 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_62976 : block 53 148877 nodes53 1 initial 62976 = ⟨2782253, 4409070, 1845861, true⟩ :=
  extendBlock 512 scan_53_62464 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_63488 : block 53 148877 nodes53 1 initial 63488 = ⟨2460690, 4551163, 5587225, true⟩ :=
  extendBlock 512 scan_53_62976 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_64000 : block 53 148877 nodes53 1 initial 64000 = ⟨6291026, 4210055, 7103892, true⟩ :=
  extendBlock 512 scan_53_63488 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_64512 : block 53 148877 nodes53 1 initial 64512 = ⟨6153909, 7526901, 7572139, true⟩ :=
  extendBlock 512 scan_53_64000 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_65024 : block 53 148877 nodes53 1 initial 65024 = ⟨5191303, 672729, 4139907, true⟩ :=
  extendBlock 512 scan_53_64512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_65536 : block 53 148877 nodes53 1 initial 65536 = ⟨6292401, 6570357, 4410714, true⟩ :=
  extendBlock 512 scan_53_65024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_66048 : block 53 148877 nodes53 1 initial 66048 = ⟨4288277, 7077302, 2437185, true⟩ :=
  extendBlock 512 scan_53_65536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_66560 : block 53 148877 nodes53 1 initial 66560 = ⟨5104239, 6799794, 6435048, true⟩ :=
  extendBlock 512 scan_53_66048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_67072 : block 53 148877 nodes53 1 initial 67072 = ⟨2102210, 5226065, 6046968, true⟩ :=
  extendBlock 512 scan_53_66560 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_67584 : block 53 148877 nodes53 1 initial 67584 = ⟨4878501, 3964400, 994880, true⟩ :=
  extendBlock 512 scan_53_67072 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_68096 : block 53 148877 nodes53 1 initial 68096 = ⟨1927824, 4447389, 3972552, true⟩ :=
  extendBlock 512 scan_53_67584 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_68608 : block 53 148877 nodes53 1 initial 68608 = ⟨1178133, 1644590, 4713389, true⟩ :=
  extendBlock 512 scan_53_68096 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_69120 : block 53 148877 nodes53 1 initial 69120 = ⟨1311806, 2301684, 6085488, true⟩ :=
  extendBlock 512 scan_53_68608 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_69632 : block 53 148877 nodes53 1 initial 69632 = ⟨4599111, 108862, 500880, true⟩ :=
  extendBlock 512 scan_53_69120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_70144 : block 53 148877 nodes53 1 initial 70144 = ⟨3586260, 1834224, 2286279, true⟩ :=
  extendBlock 512 scan_53_69632 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_70656 : block 53 148877 nodes53 1 initial 70656 = ⟨626376, 3736712, 6403868, true⟩ :=
  extendBlock 512 scan_53_70144 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_71168 : block 53 148877 nodes53 1 initial 71168 = ⟨5446705, 271996, 4390231, true⟩ :=
  extendBlock 512 scan_53_70656 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_71680 : block 53 148877 nodes53 1 initial 71680 = ⟨1057178, 2141041, 5739712, true⟩ :=
  extendBlock 512 scan_53_71168 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_72192 : block 53 148877 nodes53 1 initial 72192 = ⟨3283451, 5437800, 4927093, true⟩ :=
  extendBlock 512 scan_53_71680 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_72704 : block 53 148877 nodes53 1 initial 72704 = ⟨1753531, 3796602, 2664767, true⟩ :=
  extendBlock 512 scan_53_72192 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_73216 : block 53 148877 nodes53 1 initial 73216 = ⟨4160147, 3469062, 3426291, true⟩ :=
  extendBlock 512 scan_53_72704 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_73728 : block 53 148877 nodes53 1 initial 73728 = ⟨4223095, 5895773, 2992684, true⟩ :=
  extendBlock 512 scan_53_73216 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_74240 : block 53 148877 nodes53 1 initial 74240 = ⟨2009381, 6849614, 359834, true⟩ :=
  extendBlock 512 scan_53_73728 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_74752 : block 53 148877 nodes53 1 initial 74752 = ⟨4249090, 318742, 956958, true⟩ :=
  extendBlock 512 scan_53_74240 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_75264 : block 53 148877 nodes53 1 initial 75264 = ⟨6757691, 6761793, 6146774, true⟩ :=
  extendBlock 512 scan_53_74752 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_75776 : block 53 148877 nodes53 1 initial 75776 = ⟨6106070, 29203, 1271710, true⟩ :=
  extendBlock 512 scan_53_75264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_76288 : block 53 148877 nodes53 1 initial 76288 = ⟨3670279, 6823008, 7706495, true⟩ :=
  extendBlock 512 scan_53_75776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_76800 : block 53 148877 nodes53 1 initial 76800 = ⟨7690143, 1206704, 3957263, true⟩ :=
  extendBlock 512 scan_53_76288 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_77312 : block 53 148877 nodes53 1 initial 77312 = ⟨515567, 1111039, 1181354, true⟩ :=
  extendBlock 512 scan_53_76800 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_77824 : block 53 148877 nodes53 1 initial 77824 = ⟨1773960, 4751768, 2736419, true⟩ :=
  extendBlock 512 scan_53_77312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_78336 : block 53 148877 nodes53 1 initial 78336 = ⟨3815139, 4409282, 1892866, true⟩ :=
  extendBlock 512 scan_53_77824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_78848 : block 53 148877 nodes53 1 initial 78848 = ⟨6009010, 7010681, 10866, true⟩ :=
  extendBlock 512 scan_53_78336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_79360 : block 53 148877 nodes53 1 initial 79360 = ⟨6235044, 954795, 3777184, true⟩ :=
  extendBlock 512 scan_53_78848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_79872 : block 53 148877 nodes53 1 initial 79872 = ⟨2297327, 2048079, 3892267, true⟩ :=
  extendBlock 512 scan_53_79360 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_80384 : block 53 148877 nodes53 1 initial 80384 = ⟨225103, 2355638, 5292354, true⟩ :=
  extendBlock 512 scan_53_79872 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_80896 : block 53 148877 nodes53 1 initial 80896 = ⟨4170378, 6986937, 7648977, true⟩ :=
  extendBlock 512 scan_53_80384 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_81408 : block 53 148877 nodes53 1 initial 81408 = ⟨1689000, 3587464, 2056549, true⟩ :=
  extendBlock 512 scan_53_80896 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_81920 : block 53 148877 nodes53 1 initial 81920 = ⟨2094390, 1589735, 4327337, true⟩ :=
  extendBlock 512 scan_53_81408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_82432 : block 53 148877 nodes53 1 initial 82432 = ⟨306203, 899198, 5702351, true⟩ :=
  extendBlock 512 scan_53_81920 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_82944 : block 53 148877 nodes53 1 initial 82944 = ⟨3647363, 2622970, 5299712, true⟩ :=
  extendBlock 512 scan_53_82432 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_83456 : block 53 148877 nodes53 1 initial 83456 = ⟨7658792, 6916659, 1220926, true⟩ :=
  extendBlock 512 scan_53_82944 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_83968 : block 53 148877 nodes53 1 initial 83968 = ⟨7298664, 3229820, 368970, true⟩ :=
  extendBlock 512 scan_53_83456 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_84480 : block 53 148877 nodes53 1 initial 84480 = ⟨23746, 4086141, 4248350, true⟩ :=
  extendBlock 512 scan_53_83968 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_84992 : block 53 148877 nodes53 1 initial 84992 = ⟨2513259, 6410615, 6444930, true⟩ :=
  extendBlock 512 scan_53_84480 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_85504 : block 53 148877 nodes53 1 initial 85504 = ⟨4120879, 5654782, 1274439, true⟩ :=
  extendBlock 512 scan_53_84992 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_86016 : block 53 148877 nodes53 1 initial 86016 = ⟨320695, 3310009, 7114329, true⟩ :=
  extendBlock 512 scan_53_85504 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_86528 : block 53 148877 nodes53 1 initial 86528 = ⟨5827460, 7309919, 7684099, true⟩ :=
  extendBlock 512 scan_53_86016 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_87040 : block 53 148877 nodes53 1 initial 87040 = ⟨1900772, 5605068, 5948759, true⟩ :=
  extendBlock 512 scan_53_86528 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_87552 : block 53 148877 nodes53 1 initial 87552 = ⟨3888918, 6971037, 1721775, true⟩ :=
  extendBlock 512 scan_53_87040 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_88064 : block 53 148877 nodes53 1 initial 88064 = ⟨5324425, 4294802, 7866833, true⟩ :=
  extendBlock 512 scan_53_87552 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_88576 : block 53 148877 nodes53 1 initial 88576 = ⟨4276520, 7776425, 3572511, true⟩ :=
  extendBlock 512 scan_53_88064 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_89088 : block 53 148877 nodes53 1 initial 89088 = ⟨1826211, 6324967, 1363294, true⟩ :=
  extendBlock 512 scan_53_88576 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_89600 : block 53 148877 nodes53 1 initial 89600 = ⟨2636767, 2419238, 6679461, true⟩ :=
  extendBlock 512 scan_53_89088 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_90112 : block 53 148877 nodes53 1 initial 90112 = ⟨1719454, 5661142, 478979, true⟩ :=
  extendBlock 512 scan_53_89600 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_90624 : block 53 148877 nodes53 1 initial 90624 = ⟨6891929, 6615248, 5008855, true⟩ :=
  extendBlock 512 scan_53_90112 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_91136 : block 53 148877 nodes53 1 initial 91136 = ⟨3491476, 5585617, 2673190, true⟩ :=
  extendBlock 512 scan_53_90624 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_91648 : block 53 148877 nodes53 1 initial 91648 = ⟨6932607, 2978865, 1679541, true⟩ :=
  extendBlock 512 scan_53_91136 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_92160 : block 53 148877 nodes53 1 initial 92160 = ⟨5470910, 245549, 4549256, true⟩ :=
  extendBlock 512 scan_53_91648 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_92672 : block 53 148877 nodes53 1 initial 92672 = ⟨5045580, 7041845, 6125614, true⟩ :=
  extendBlock 512 scan_53_92160 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_93184 : block 53 148877 nodes53 1 initial 93184 = ⟨4647624, 3206553, 6762429, true⟩ :=
  extendBlock 512 scan_53_92672 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_93696 : block 53 148877 nodes53 1 initial 93696 = ⟨7867768, 3718215, 5855161, true⟩ :=
  extendBlock 512 scan_53_93184 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_94208 : block 53 148877 nodes53 1 initial 94208 = ⟨5729417, 468573, 890099, true⟩ :=
  extendBlock 512 scan_53_93696 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_94720 : block 53 148877 nodes53 1 initial 94720 = ⟨6081998, 7823118, 3202356, true⟩ :=
  extendBlock 512 scan_53_94208 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_95232 : block 53 148877 nodes53 1 initial 95232 = ⟨3529885, 5732904, 309248, true⟩ :=
  extendBlock 512 scan_53_94720 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_95744 : block 53 148877 nodes53 1 initial 95744 = ⟨3832466, 4970393, 1802346, true⟩ :=
  extendBlock 512 scan_53_95232 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_96256 : block 53 148877 nodes53 1 initial 96256 = ⟨7231970, 5557633, 1573229, true⟩ :=
  extendBlock 512 scan_53_95744 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_96768 : block 53 148877 nodes53 1 initial 96768 = ⟨1836501, 6543963, 242652, true⟩ :=
  extendBlock 512 scan_53_96256 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_97280 : block 53 148877 nodes53 1 initial 97280 = ⟨5072436, 183221, 362186, true⟩ :=
  extendBlock 512 scan_53_96768 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_97792 : block 53 148877 nodes53 1 initial 97792 = ⟨6056952, 118190, 7539067, true⟩ :=
  extendBlock 512 scan_53_97280 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_98304 : block 53 148877 nodes53 1 initial 98304 = ⟨819912, 217300, 1442260, true⟩ :=
  extendBlock 512 scan_53_97792 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_98816 : block 53 148877 nodes53 1 initial 98816 = ⟨6550669, 5454124, 5666761, true⟩ :=
  extendBlock 512 scan_53_98304 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_99328 : block 53 148877 nodes53 1 initial 99328 = ⟨3217045, 7203548, 2150932, true⟩ :=
  extendBlock 512 scan_53_98816 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_99840 : block 53 148877 nodes53 1 initial 99840 = ⟨7112134, 4686843, 978380, true⟩ :=
  extendBlock 512 scan_53_99328 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_100352 : block 53 148877 nodes53 1 initial 100352 = ⟨3977275, 84005, 5904822, true⟩ :=
  extendBlock 512 scan_53_99840 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_100864 : block 53 148877 nodes53 1 initial 100864 = ⟨4808341, 376459, 7684858, true⟩ :=
  extendBlock 512 scan_53_100352 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_101376 : block 53 148877 nodes53 1 initial 101376 = ⟨6205519, 5953119, 4439588, true⟩ :=
  extendBlock 512 scan_53_100864 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_101888 : block 53 148877 nodes53 1 initial 101888 = ⟨7701799, 6156003, 6745462, true⟩ :=
  extendBlock 512 scan_53_101376 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_102400 : block 53 148877 nodes53 1 initial 102400 = ⟨5046667, 6556630, 4786352, true⟩ :=
  extendBlock 512 scan_53_101888 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_102912 : block 53 148877 nodes53 1 initial 102912 = ⟨3659159, 5355915, 3379946, true⟩ :=
  extendBlock 512 scan_53_102400 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_103424 : block 53 148877 nodes53 1 initial 103424 = ⟨3995192, 6200205, 6913656, true⟩ :=
  extendBlock 512 scan_53_102912 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_103936 : block 53 148877 nodes53 1 initial 103936 = ⟨6046511, 2910601, 3252064, true⟩ :=
  extendBlock 512 scan_53_103424 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_104448 : block 53 148877 nodes53 1 initial 104448 = ⟨3409431, 3272008, 4702666, true⟩ :=
  extendBlock 512 scan_53_103936 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_104960 : block 53 148877 nodes53 1 initial 104960 = ⟨331644, 6368427, 3797686, true⟩ :=
  extendBlock 512 scan_53_104448 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_105472 : block 53 148877 nodes53 1 initial 105472 = ⟨6220219, 894481, 458398, true⟩ :=
  extendBlock 512 scan_53_104960 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_105984 : block 53 148877 nodes53 1 initial 105984 = ⟨2863575, 1817635, 4420657, true⟩ :=
  extendBlock 512 scan_53_105472 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_106496 : block 53 148877 nodes53 1 initial 106496 = ⟨5453110, 6380087, 5964037, true⟩ :=
  extendBlock 512 scan_53_105984 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_107008 : block 53 148877 nodes53 1 initial 107008 = ⟨3828188, 34927, 6991004, true⟩ :=
  extendBlock 512 scan_53_106496 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_107520 : block 53 148877 nodes53 1 initial 107520 = ⟨5229944, 7682138, 965518, true⟩ :=
  extendBlock 512 scan_53_107008 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_108032 : block 53 148877 nodes53 1 initial 108032 = ⟨4297792, 1587721, 4283556, true⟩ :=
  extendBlock 512 scan_53_107520 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_108544 : block 53 148877 nodes53 1 initial 108544 = ⟨2444904, 1752710, 3527143, true⟩ :=
  extendBlock 512 scan_53_108032 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_109056 : block 53 148877 nodes53 1 initial 109056 = ⟨2563457, 7434575, 191676, true⟩ :=
  extendBlock 512 scan_53_108544 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_109568 : block 53 148877 nodes53 1 initial 109568 = ⟨7722245, 4534945, 1827099, true⟩ :=
  extendBlock 512 scan_53_109056 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_110080 : block 53 148877 nodes53 1 initial 110080 = ⟨6656875, 482035, 3222259, true⟩ :=
  extendBlock 512 scan_53_109568 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_110592 : block 53 148877 nodes53 1 initial 110592 = ⟨6930454, 4955977, 6830147, true⟩ :=
  extendBlock 512 scan_53_110080 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_111104 : block 53 148877 nodes53 1 initial 111104 = ⟨1564509, 5779544, 3692115, true⟩ :=
  extendBlock 512 scan_53_110592 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_111616 : block 53 148877 nodes53 1 initial 111616 = ⟨1623314, 4361370, 6810418, true⟩ :=
  extendBlock 512 scan_53_111104 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_112128 : block 53 148877 nodes53 1 initial 112128 = ⟨5938147, 3883098, 536573, true⟩ :=
  extendBlock 512 scan_53_111616 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_112640 : block 53 148877 nodes53 1 initial 112640 = ⟨5138569, 4431277, 6384201, true⟩ :=
  extendBlock 512 scan_53_112128 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_113152 : block 53 148877 nodes53 1 initial 113152 = ⟨5067474, 156933, 5789561, true⟩ :=
  extendBlock 512 scan_53_112640 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_113664 : block 53 148877 nodes53 1 initial 113664 = ⟨2229545, 3518405, 2116488, true⟩ :=
  extendBlock 512 scan_53_113152 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_114176 : block 53 148877 nodes53 1 initial 114176 = ⟨7462902, 6319932, 6934431, true⟩ :=
  extendBlock 512 scan_53_113664 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_114688 : block 53 148877 nodes53 1 initial 114688 = ⟨4274929, 972338, 3329768, true⟩ :=
  extendBlock 512 scan_53_114176 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_115200 : block 53 148877 nodes53 1 initial 115200 = ⟨5060590, 4300844, 2862205, true⟩ :=
  extendBlock 512 scan_53_114688 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_115712 : block 53 148877 nodes53 1 initial 115712 = ⟨860732, 2862954, 1566125, true⟩ :=
  extendBlock 512 scan_53_115200 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_116224 : block 53 148877 nodes53 1 initial 116224 = ⟨3457497, 5110207, 2423137, true⟩ :=
  extendBlock 512 scan_53_115712 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_116736 : block 53 148877 nodes53 1 initial 116736 = ⟨2016299, 4159228, 3460653, true⟩ :=
  extendBlock 512 scan_53_116224 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_117248 : block 53 148877 nodes53 1 initial 117248 = ⟨4568783, 265212, 4248093, true⟩ :=
  extendBlock 512 scan_53_116736 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_117760 : block 53 148877 nodes53 1 initial 117760 = ⟨7399206, 4992123, 6145061, true⟩ :=
  extendBlock 512 scan_53_117248 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_118272 : block 53 148877 nodes53 1 initial 118272 = ⟨2735348, 7683410, 654574, true⟩ :=
  extendBlock 512 scan_53_117760 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_118784 : block 53 148877 nodes53 1 initial 118784 = ⟨3669466, 3927936, 1732730, true⟩ :=
  extendBlock 512 scan_53_118272 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_119296 : block 53 148877 nodes53 1 initial 119296 = ⟨3489216, 3103627, 1490976, true⟩ :=
  extendBlock 512 scan_53_118784 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_119808 : block 53 148877 nodes53 1 initial 119808 = ⟨743847, 7837693, 306075, true⟩ :=
  extendBlock 512 scan_53_119296 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_120320 : block 53 148877 nodes53 1 initial 120320 = ⟨112152, 6599454, 65017, true⟩ :=
  extendBlock 512 scan_53_119808 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_120832 : block 53 148877 nodes53 1 initial 120832 = ⟨4144043, 5329574, 4451063, true⟩ :=
  extendBlock 512 scan_53_120320 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_121344 : block 53 148877 nodes53 1 initial 121344 = ⟨3107717, 1649519, 2173732, true⟩ :=
  extendBlock 512 scan_53_120832 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_121856 : block 53 148877 nodes53 1 initial 121856 = ⟨4763131, 3057676, 1177600, true⟩ :=
  extendBlock 512 scan_53_121344 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_122368 : block 53 148877 nodes53 1 initial 122368 = ⟨7249611, 5390895, 6676544, true⟩ :=
  extendBlock 512 scan_53_121856 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_122880 : block 53 148877 nodes53 1 initial 122880 = ⟨6444102, 4653877, 2786028, true⟩ :=
  extendBlock 512 scan_53_122368 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_123392 : block 53 148877 nodes53 1 initial 123392 = ⟨1846890, 2718105, 6140068, true⟩ :=
  extendBlock 512 scan_53_122880 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_123904 : block 53 148877 nodes53 1 initial 123904 = ⟨5901092, 317470, 4438522, true⟩ :=
  extendBlock 512 scan_53_123392 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_124416 : block 53 148877 nodes53 1 initial 124416 = ⟨2216435, 3293261, 5808670, true⟩ :=
  extendBlock 512 scan_53_123904 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_124928 : block 53 148877 nodes53 1 initial 124928 = ⟨6909750, 752759, 7066196, true⟩ :=
  extendBlock 512 scan_53_124416 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_125440 : block 53 148877 nodes53 1 initial 125440 = ⟨894913, 1803696, 7768794, true⟩ :=
  extendBlock 512 scan_53_124928 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_125952 : block 53 148877 nodes53 1 initial 125952 = ⟨4411822, 4210532, 6861837, true⟩ :=
  extendBlock 512 scan_53_125440 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_126464 : block 53 148877 nodes53 1 initial 126464 = ⟨4574975, 79235, 5145664, true⟩ :=
  extendBlock 512 scan_53_125952 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_126976 : block 53 148877 nodes53 1 initial 126976 = ⟨4471107, 6299951, 1729853, true⟩ :=
  extendBlock 512 scan_53_126464 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_127488 : block 53 148877 nodes53 1 initial 127488 = ⟨3285675, 2174643, 3936804, true⟩ :=
  extendBlock 512 scan_53_126976 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_128000 : block 53 148877 nodes53 1 initial 128000 = ⟨7337842, 7204025, 1410956, true⟩ :=
  extendBlock 512 scan_53_127488 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_128512 : block 53 148877 nodes53 1 initial 128512 = ⟨3327626, 5380613, 2790761, true⟩ :=
  extendBlock 512 scan_53_128000 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_129024 : block 53 148877 nodes53 1 initial 129024 = ⟨7158588, 3865873, 5399297, true⟩ :=
  extendBlock 512 scan_53_128512 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_129536 : block 53 148877 nodes53 1 initial 129536 = ⟨7433703, 4226061, 533740, true⟩ :=
  extendBlock 512 scan_53_129024 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_130048 : block 53 148877 nodes53 1 initial 130048 = ⟨3203243, 2728864, 1881253, true⟩ :=
  extendBlock 512 scan_53_129536 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_130560 : block 53 148877 nodes53 1 initial 130560 = ⟨5831587, 7259675, 553092, true⟩ :=
  extendBlock 512 scan_53_130048 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_131072 : block 53 148877 nodes53 1 initial 131072 = ⟨4741943, 674796, 4320589, true⟩ :=
  extendBlock 512 scan_53_130560 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_131584 : block 53 148877 nodes53 1 initial 131584 = ⟨7079868, 1896499, 438440, true⟩ :=
  extendBlock 512 scan_53_131072 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_132096 : block 53 148877 nodes53 1 initial 132096 = ⟨4279934, 5095473, 6585728, true⟩ :=
  extendBlock 512 scan_53_131584 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_132608 : block 53 148877 nodes53 1 initial 132608 = ⟨5224292, 4875576, 165234, true⟩ :=
  extendBlock 512 scan_53_132096 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_133120 : block 53 148877 nodes53 1 initial 133120 = ⟨4827321, 7620870, 4378489, true⟩ :=
  extendBlock 512 scan_53_132608 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_133632 : block 53 148877 nodes53 1 initial 133632 = ⟨3567797, 4694634, 113777, true⟩ :=
  extendBlock 512 scan_53_133120 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_134144 : block 53 148877 nodes53 1 initial 134144 = ⟨4094214, 3824586, 32082, true⟩ :=
  extendBlock 512 scan_53_133632 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_134656 : block 53 148877 nodes53 1 initial 134656 = ⟨4539941, 3324478, 1636948, true⟩ :=
  extendBlock 512 scan_53_134144 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_135168 : block 53 148877 nodes53 1 initial 135168 = ⟨14505, 7647688, 4128640, true⟩ :=
  extendBlock 512 scan_53_134656 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_135680 : block 53 148877 nodes53 1 initial 135680 = ⟨1871871, 5762478, 3391710, true⟩ :=
  extendBlock 512 scan_53_135168 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_136192 : block 53 148877 nodes53 1 initial 136192 = ⟨5889667, 6072104, 1174722, true⟩ :=
  extendBlock 512 scan_53_135680 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_136704 : block 53 148877 nodes53 1 initial 136704 = ⟨5037639, 737813, 4976400, true⟩ :=
  extendBlock 512 scan_53_136192 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_137216 : block 53 148877 nodes53 1 initial 137216 = ⟨5565892, 290334, 1524423, true⟩ :=
  extendBlock 512 scan_53_136704 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_137728 : block 53 148877 nodes53 1 initial 137728 = ⟨3074602, 3227594, 3318465, true⟩ :=
  extendBlock 512 scan_53_137216 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_138240 : block 53 148877 nodes53 1 initial 138240 = ⟨1016039, 7566492, 2507348, true⟩ :=
  extendBlock 512 scan_53_137728 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_138752 : block 53 148877 nodes53 1 initial 138752 = ⟨1910150, 3117778, 1905457, true⟩ :=
  extendBlock 512 scan_53_138240 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_139264 : block 53 148877 nodes53 1 initial 139264 = ⟨4289802, 2731037, 6412503, true⟩ :=
  extendBlock 512 scan_53_138752 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_139776 : block 53 148877 nodes53 1 initial 139776 = ⟨733648, 3159595, 5746154, true⟩ :=
  extendBlock 512 scan_53_139264 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_140288 : block 53 148877 nodes53 1 initial 140288 = ⟨3433725, 1709833, 4000532, true⟩ :=
  extendBlock 512 scan_53_139776 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_140800 : block 53 148877 nodes53 1 initial 140800 = ⟨7653467, 3327870, 3158287, true⟩ :=
  extendBlock 512 scan_53_140288 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_141312 : block 53 148877 nodes53 1 initial 141312 = ⟨5505908, 3809216, 3447216, true⟩ :=
  extendBlock 512 scan_53_140800 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_141824 : block 53 148877 nodes53 1 initial 141824 = ⟨5310976, 4861796, 1618189, true⟩ :=
  extendBlock 512 scan_53_141312 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_142336 : block 53 148877 nodes53 1 initial 142336 = ⟨591743, 4559802, 6311109, true⟩ :=
  extendBlock 512 scan_53_141824 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_142848 : block 53 148877 nodes53 1 initial 142848 = ⟨6168291, 4935784, 2326942, true⟩ :=
  extendBlock 512 scan_53_142336 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_143360 : block 53 148877 nodes53 1 initial 143360 = ⟨4540817, 166155, 6046258, true⟩ :=
  extendBlock 512 scan_53_142848 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_143872 : block 53 148877 nodes53 1 initial 143872 = ⟨4409126, 1586714, 504173, true⟩ :=
  extendBlock 512 scan_53_143360 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_144384 : block 53 148877 nodes53 1 initial 144384 = ⟨33780, 491098, 4439945, true⟩ :=
  extendBlock 512 scan_53_143872 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_144896 : block 53 148877 nodes53 1 initial 144896 = ⟨344370, 2517023, 3447038, true⟩ :=
  extendBlock 512 scan_53_144384 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_145408 : block 53 148877 nodes53 1 initial 145408 = ⟨6956987, 283391, 5340387, true⟩ :=
  extendBlock 512 scan_53_144896 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_145920 : block 53 148877 nodes53 1 initial 145920 = ⟨960912, 3403660, 3272094, true⟩ :=
  extendBlock 512 scan_53_145408 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_146432 : block 53 148877 nodes53 1 initial 146432 = ⟨4055879, 1824843, 1209301, true⟩ :=
  extendBlock 512 scan_53_145920 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_146944 : block 53 148877 nodes53 1 initial 146944 = ⟨5427348, 5820089, 6392899, true⟩ :=
  extendBlock 512 scan_53_146432 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_147456 : block 53 148877 nodes53 1 initial 147456 = ⟨4059044, 393313, 65366, true⟩ :=
  extendBlock 512 scan_53_146944 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_147968 : block 53 148877 nodes53 1 initial 147968 = ⟨7812833, 199651, 7437268, true⟩ :=
  extendBlock 512 scan_53_147456 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_148480 : block 53 148877 nodes53 1 initial 148480 = ⟨6760889, 4219330, 7467322, true⟩ :=
  extendBlock 512 scan_53_147968 (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem scan_53_148929 : block 53 148877 nodes53 1 initial 148929 = ⟨2549778, 7443850, 5234388, true⟩ :=
  extendBlock 449 scan_53_148480 (by decide +kernel)

theorem good53 : good 53 (53^3) 148929 nodes53 := by
  unfold good
  rw [show 53^3 = 148877 by decide,scan_53_148929]

end Mixed718

namespace Mixed718
open A332786Lift Harmonic718 Tower718 OMA.S_oeis_a330718

/-- Absence of occupied base-p prefixes in [t, pt) propagates to all larger indices. -/
theorem classify {p k t : ℕ} [pr : Fact p.Prime] (hp2 : p≠2) (ht : 0<t)
    {nodes : List ℕ} (bound : ∀ j ∈ nodes, j<t)
    (v : good p (p^k) (p*t-1) nodes) {n : ℕ} (hn : 0<n) :
    (p:ℤ) ∣ a n ↔ n ∈ nodes := by
  have cap : ∀ i : ℕ, Deep p 1 (total i) → i<t := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro d
      by_cases iz : i=0
      · simpa [iz] using ht
      have par := parent hp2 (d.weaken (by decide : (0:ℤ)≤1))
      have small := ih (i/p) (Nat.div_lt_self (by omega) pr.out.one_lt) par
      have lt := (Nat.div_lt_iff_lt_mul pr.out.pos).mp small
      rw [mul_comm t p] at lt
      exact bound i ((scan_iff v (by omega) (by omega)).mp d)
  have link : (p:ℤ) ∣ a n ↔ Deep p 1 (total n) := by
    change (p:ℤ) ∣ (total n).num ↔ Deep p 1 (total n)
    simpa [Deep] using (scale_test (e:=0) pr.out (by decide : 0<1) (total n))
  rw [link]
  have pt : t≤p*t := by simpa using Nat.mul_le_mul_right t pr.out.one_le
  constructor
  · intro h
    have := cap n h
    exact (scan_iff v hn (by omega)).mp h
  · intro h
    have := bound n h
    exact (scan_iff v hn (by omega)).mpr h

theorem three {n : ℕ} (hn : 0<n) : (3:ℤ)∣a n ↔ n∈nodes3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact classify (p:=3) (t:=8505) (k:=9) (by decide) (by decide)
    (by intro j hj; simp only [nodes3,List.mem_cons,List.not_mem_nil,or_false] at hj;omega) good3 hn

theorem nineteen {n : ℕ} (hn : 0<n) : (19:ℤ)∣a n ↔ n∈nodes19 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact classify (p:=19) (t:=362) (k:=3) (by decide) (by decide)
    (by intro j hj; simp only [nodes19,List.mem_cons,List.not_mem_nil,or_false] at hj;omega) good19 hn

theorem fiftythree {n : ℕ} (hn : 0<n) : (53:ℤ)∣a n ↔ n∈nodes53 := by
  letI : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact classify (p:=53) (t:=2810) (k:=3) (by decide) (by decide)
    (by intro j hj; simp only [nodes53,List.mem_cons,List.not_mem_nil,or_false] at hj;omega) good53 hn

end Mixed718

theorem OMA.solution : OMA.R_oeis_a330718_R1_H3_R1.H1 := by
  intro n hn
  exact ⟨Mixed718.three hn,Mixed718.nineteen hn,Mixed718.fiftythree hn⟩
