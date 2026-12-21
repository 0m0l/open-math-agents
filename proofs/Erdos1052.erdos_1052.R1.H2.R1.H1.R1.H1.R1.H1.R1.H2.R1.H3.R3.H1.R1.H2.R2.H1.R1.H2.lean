import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1
import Mathlib.Tactic

-- Credit: @ozanbilal
-- Bound the gain of disjoint ascending prime chains by the product of the start weights.

namespace OzanCapacity

theorem capacity {P : Finset ℕ} {a : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (r : ℕ) (h2 : r ≠ 2) :
    ∑ p ∈ P, (p+1).factorization r ≤
       (if r=3 then 7 else 0) + (if r ∈ P.erase 547 then 1 else 0) := by
  have nz : ∀ t ∈ P.erase 547, t ≠ 0 := fun t ht =>
    (hp t (Finset.mem_of_mem_erase ht)).1.ne_zero
  have hL : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have hR : (2^a * 3^7 * ∏ p ∈ P.erase 547, p) ≠ 0 :=
    mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr nz)
  have e := (Nat.factorization_le_iff_dvd hL hR).mpr hd r
  rw [Nat.factorization_prod_apply (by simp), Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr nz), Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_prod_apply nz] at e
  have ps : ∀ t ∈ P.erase 547, t.factorization r = if t=r then 1 else 0 := by
    intro t ht
    rw [(hp t (Finset.mem_of_mem_erase ht)).1.factorization]
    simp [Finsupp.single_apply]
  simp_rw [Finset.sum_congr rfl ps] at e
  rw [show (3^7 : ℕ).factorization = 7 • (3:ℕ).factorization from Nat.factorization_pow _ _] at e
  by_cases h3 : r=3 <;>
  simpa [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization,
    Finsupp.single_apply, Ne.symm h2, h3, eq_comm] using e

end OzanCapacity

namespace OzanCapacity
theorem unshared {P : Finset ℕ} {a r x y : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
    (hx : x ∈ P) (hy : y ∈ P) (hdx : r ∣ x+1) (hdy : r ∣ y+1) : x=y := by
  by_contra hne
  have H := capacity hp hd r h2
  rw [if_neg h3, zero_add] at H
  have hsmall : ({x,y} : Finset ℕ) ⊆ P := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  let f := fun p : ℕ => (p+1).factorization r
  have hsum : (∑ p ∈ ({x,y} : Finset ℕ), f p) ≤ ∑ p ∈ P, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsmall (by simp)
  simp [f,hne] at hsum
  have h1 := hr.factorization_pos_of_dvd (Nat.succ_ne_zero x) hdx
  have h2' := hr.factorization_pos_of_dvd (Nat.succ_ne_zero y) hdy
  change 0 < (x+1).factorization r at h1
  change 0 < (y+1).factorization r at h2'
  split at H <;> omega
end OzanCapacity

namespace OzanForest
open Finset
theorem telescope (V A : Finset ℕ) (hA : A ⊆ V)
    (next : ℕ → ℕ) (hi : Set.InjOn next A) (hs : A.image next ⊆ V)
    (gain price : ℕ → ℚ) (hg : ∀ p ∈ V, 0 ≤ gain p)
    (hp : ∀ p ∈ V, 0 < price p)
    (hedge : ∀ p ∈ A, gain p * price (next p) ≤ price p)
    (hend : ∀ p ∈ V, p ∉ A → gain p ≤ price p) :
    ∏ p ∈ V, gain p ≤ ∏ p ∈ V \ A.image next, price p := by
  classical
  let w := fun p => if p ∈ A then price (next p) else 1
  have hn (p) (h : p ∈ V) : 0 ≤ gain p * w p := by
    apply mul_nonneg (hg p h)
    by_cases ha : p ∈ A
    · simpa [w,ha] using (hp _ (hs (mem_image_of_mem next ha))).le
    · simp [w,ha]
  have hbound (p) (h : p ∈ V) : gain p * w p ≤ price p := by
    by_cases ha : p ∈ A
    · simpa [w,ha] using hedge p ha
    · simpa [w,ha] using hend p h ha
  have hw : ∏ p ∈ V, w p = ∏ p ∈ A.image next, price p := by
    rw [Finset.prod_image hi]
    rw [← Finset.prod_sdiff hA]
    simp [w]
  have hh := Finset.prod_le_prod hn hbound
  rw [Finset.prod_mul_distrib, hw, ← Finset.prod_sdiff (f := price) hs] at hh
  exact le_of_mul_le_mul_right hh (Finset.prod_pos fun p h => hp _ (hs h))

end OzanForest

namespace OzanForest
open Finset
theorem selected_predecessors (V D : Finset ℕ) (hD : D ⊆ V)
    (pred : ℕ → ℕ) (hi : Set.InjOn pred D) (hin : ∀ p ∈ D, pred p ∈ V)
    (gain price : ℕ → ℚ) (hg : ∀ p ∈ V, 0 ≤ gain p)
    (hp : ∀ p ∈ V, 0 < price p)
    (hedge : ∀ p ∈ D, gain (pred p) * price p ≤ price (pred p))
    (hend : ∀ p ∈ V, gain p ≤ price p) :
    ∏ p ∈ V, gain p ≤ ∏ p ∈ V \ D, price p := by
  classical
  let next := Function.invFunOn pred (D : Set ℕ)
  have hl {p} (h : p ∈ D) : next (pred p) = p := hi.leftInvOn_invFunOn h
  have hh : (D.image pred).image next = D := by
    ext p
    simp only [mem_image]
    constructor
    · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      rwa [hl hz]
    · intro hz
      exact ⟨pred p, ⟨p,hz,rfl⟩, hl hz⟩
  rw [← hh]
  apply telescope V (D.image pred) _ next _ _ gain price hg hp
  · intro p h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [hl hx]
    exact hedge _ hx
  · exact fun p hv _ => hend p hv
  · intro p h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hin x hx
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [hl ha,hl hb] at h
    rw [h]
  · rwa [hh]

end OzanForest



theorem chain_step {p r : ℚ} (hp : 1 < p) (hr : 2*p-1 ≤ r) :
    (1+1/p)*((r+1)/(r-1)) ≤ (p+1)/(p-1) := by
  have h1 : 0 < r-1 := by linarith
  have h2 : 0 < p-1 := by linarith
  have h3 : 0 < p := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ r-(2*p-1) by linarith) (show 0 ≤ p+1 by linarith)]


namespace OzanSibling

def G (x : ℕ) : ℚ := (x+1 : ℚ)/(x-1 : ℚ)
def gain (p : ℕ) : ℚ := (p+1 : ℚ)/p
def weight (p : ℕ) : ℚ :=
  if p=47 then 36/35 else if p=71 then 48/47 else if p=103 then 78/77 else G p

theorem weight_le (p : ℕ) : weight p ≤ G p := by
  unfold weight
  split_ifs with h h h <;> first | (subst p; norm_num [G]) | rfl

theorem enriched_edge {p r : ℕ} (hr : r.Prime) (hp : 3 < p) (hlt : p < r) (hd : p ∣ r+1) :
    gain p * weight r ≤ weight p := by
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hgr : (0:ℚ) ≤ gain p := by unfold gain; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (weight_le r) hgr)
  obtain ⟨k,hk⟩ := hd
  have lower (n : ℕ) (h : n ≤ r) (hn : 1 < n) : G r ≤ G n := by
    have hn' : (1:ℚ) < n := by exact_mod_cast hn
    have hr' : (n:ℚ) ≤ r := by exact_mod_cast h
    unfold G
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  unfold weight
  split_ifs with h h h
  · subst p
    have hh : 281 ≤ r := by
      by_contra! hs
      have : r=93 ∨ r=140 ∨ r=187 ∨ r=234 := by omega
      rcases this with h|h|h|h <;> subst r <;> norm_num at hr
    exact (mul_le_mul_of_nonneg_left (lower 281 hh (by decide)) hgr).trans (by norm_num [gain,G])
  · subst p
    have hh : 283 ≤ r := by
      by_contra! hs
      have : r=141 ∨ r=212 := by omega
      rcases this with h|h <;> subst r <;> norm_num at hr
    exact (mul_le_mul_of_nonneg_left (lower 283 hh (by decide)) hgr).trans (by norm_num [gain,G])
  · subst p
    have hh : 617 ≤ r := by
      by_contra! hs
      have : r=205 ∨ r=308 ∨ r=411 ∨ r=514 := by omega
      rcases this with h|h|h|h <;> subst r <;> norm_num at hr
    exact (mul_le_mul_of_nonneg_left (lower 617 hh (by decide)) hgr).trans (by norm_num [gain,G])
  · have hk2 : 2 ≤ k := by by_contra! hs; interval_cases k <;> simp_all <;> omega
    have hle : p*2 ≤ r+1 := hk ▸ Nat.mul_le_mul_left p hk2
    have hcast : (p:ℚ)*2 ≤ r+1 := by exact_mod_cast hle
    have hh : (2:ℚ)*p-1 ≤ r := by linarith
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have hx : gain p = 1+1/(p:ℚ) := by
      unfold gain
      field_simp [show (p:ℚ) ≠ 0 by linarith]
    rw [hx]
    exact chain_step pp hh

theorem numerical_gap :
    (221184/135109 : ℚ) * (32/30 * (128/126) * (8192/8190) / (1-8/2^17)) *
      (1014/1000) * (19/18) * (1052/1000) * ((2^21+2)/2^21)
      < 4374*2^256/(2188*(2^256+1)) := by norm_num

end OzanSibling

namespace OzanSibling
theorem starts_bound {P V : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p) (hv : V ⊆ P) :
    ∏ p ∈ V, gain p ≤ ∏ p ∈ V.filter (fun t => t=q ∨ ∀ r ∈ V, ¬ r ∣ t+1), weight p := by
  classical
  let D := V.filter (fun t => t≠q ∧ ∃ r ∈ V, r ∣ t+1)
  have existsP (t) (h : t ∈ D) : ∃ r ∈ V, r ∣ t+1 := (Finset.mem_filter.mp h).2.2
  let pred := fun t => if h : t ∈ D then (existsP t h).choose else 0
  have spec {t} (h : t ∈ D) : pred t ∈ V ∧ pred t ∣ t+1 := by simpa [pred,h] using (existsP t h).choose_spec
  have ds : D ⊆ V := Finset.filter_subset _ _
  have inj : Set.InjOn pred D := by
    intro x hx y hy h
    obtain ⟨mem,div⟩ := spec hx
    obtain ⟨_,div'⟩ := spec hy
    rw [← h] at div'
    have h' := hp _ (hv mem)
    exact OzanCapacity.unshared hp hd h'.1 (by omega) (by omega) (hv (ds hx)) (hv (ds hy)) div div'
  have hroot : V.filter (fun t => t=q ∨ ∀ r ∈ V, ¬ r ∣ t+1) = V \ D := by
    ext x; simp [D]; tauto
  rw [hroot]
  apply OzanForest.selected_predecessors V D ds pred inj (fun p h => (spec h).1)
  · intro p h; unfold gain; positivity
  · intro p h; unfold weight G; have := (hp p (hv h)).2
    have hq : (3:ℚ)<p := by exact_mod_cast (hp p (hv h)).2
    split_ifs <;> first | (solve | norm_num) | exact div_pos (by linarith) (by linarith)
  · intro t ht
    obtain ⟨hr,hdv⟩ := spec ht
    have ht' := hp _ (hv (ds ht))
    have hr' := hp _ (hv hr)
    have hh := Nat.le_of_dvd (Nat.succ_pos t) hdv
    have ho := ht'.1.odd_of_ne_two (by omega)
    have ho' := hr'.1.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := ho; obtain ⟨v,hv'⟩ := ho'
    apply enriched_edge ht'.1 hr'.2 _ hdv
    by_contra! h
    have he : pred t=t := by omega
    rw [he] at hdv
    have hone : t ∣ 1 := (Nat.dvd_add_right (dvd_refl t)).mp hdv
    have := Nat.le_of_dvd (by decide : 0<1) hone
    omega
  · intro p h
    have h' := (hp p (hv h)).2
    unfold gain weight G
    split_ifs with h h h
    · subst p; norm_num
    · subst p; norm_num
    · subst p; norm_num
    · have hq : (3:ℚ)<p := by exact_mod_cast h'
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

end OzanSibling

namespace OzanSibling
def fixed : Finset ℕ := {5,7,13,19,23,137,547}

theorem root_donors {P : Finset ℕ} {a t r : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (hf : fixed ⊆ P) (ht : t ∈ P \ fixed)
    (hstart : ∀ w ∈ P \ fixed, ¬ w ∣ t+1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hrt : r ∣ t+1) :
    r=13 ∨ r=19 := by
  obtain ⟨htP,htF⟩ := Finset.mem_sdiff.mp ht
  have hc := OzanCapacity.capacity hp hd r hr2
  have hpos := hr.factorization_pos_of_dvd (by omega : t+1≠0) hrt
  have hsum := Finset.single_le_sum (f:=fun w : ℕ => (w+1).factorization r)
    (fun w (_ : w ∈ P) => Nat.zero_le _) htP
  have he : r ∈ P.erase 547 := by by_contra hn; simp only [if_neg hr3,if_neg hn,Nat.zero_add] at hc; omega
  obtain ⟨hr547,hrP⟩ := Finset.mem_erase.mp he
  have hrF : r ∈ fixed := by
    by_contra hn
    exact hstart r (Finset.mem_sdiff.mpr ⟨hrP,hn⟩) hrt
  have avoid (v : ℕ) (h : v ∈ fixed) (hdv : r ∣ v+1) : False := by
    have e := OzanCapacity.unshared hp hd hr hr2 hr3 htP (hf h) hrt hdv
    exact htF (e ▸ h)
  simp [fixed] at hrF
  rcases hrF with h|h|h|h|h|h|h
  · subst r; exact (avoid 19 (by decide) (by decide)).elim
  · subst r; exact (avoid 13 (by decide) (by decide)).elim
  · exact Or.inl h
  · exact Or.inr h
  · subst r; exact (avoid 137 (by decide) (by decide)).elim
  · subst r; exact (avoid 547 (by decide) (by decide)).elim
  · contradiction

end OzanSibling

namespace OzanSibling
theorem root_cases {p k i : ℕ} (hp : p.Prime) (hk : 0<k) (hF : p ∉ fixed)
    (h11 : p≠11) (h17 : p≠17) (hgt : 3<p) (h : p+1=2^k*3^i) :
    (i=0 → k<17 → p=31 ∨ p=127 ∨ p=8191) ∧
    (i=1 → p=47 ∨ 191≤p) ∧ (i=2 → p=71 ∨ 143≤p) ∧ (i=3 → 53≤p) := by
  have h5 : p≠5 := fun e => hF (e ▸ (by decide : 5 ∈ fixed))
  have h23 : p≠23 := fun e => hF (e ▸ (by decide : 23 ∈ fixed))
  have h7 : p≠7 := fun e => hF (e ▸ (by decide : 7 ∈ fixed))
  have decide_small (m : ℕ) (e : p+1=m+1) : p=m := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl hh
    interval_cases k <;> norm_num at h <;> first | omega | (have he : p = _ := Nat.succ.inj h; subst p; norm_num at hp)
  · rintro rfl
    by_cases hlarge : 6≤k
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) hlarge
      norm_num at hpow h
      omega
    · interval_cases k <;> norm_num at h <;> first | omega | (have he : p = _ := Nat.succ.inj h; subst p; norm_num at hp)
  · rintro rfl
    by_cases hlarge : 4≤k
    · have hpow := Nat.pow_le_pow_right (by decide : 0<2) hlarge
      norm_num at hpow h
      omega
    · interval_cases k <;> norm_num at h <;> first | omega | (have he : p = _ := Nat.succ.inj h; subst p; norm_num at hp)
  · rintro rfl
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hk
    norm_num at hpow h
    omega
end OzanSibling

namespace OzanSibling
theorem spare_threes {P : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P, (p+1)) ∣ 2^a * 3^7 * ∏ p ∈ P.erase 547, p)
    (hf : fixed ⊆ P) (hq : q∈P) (hqF : q∉fixed) (hq3 : q%3=2) :
    ∑ p ∈ P \ insert q fixed, (p+1).factorization 3 ≤ 3 := by
  have hc := OzanCapacity.capacity hp hd 3 (by decide)
  have h3 : 3∉P.erase 547 := fun h => (Nat.lt_irrefl 3) (hp 3 (Finset.mem_of_mem_erase h)).2
  simp only [if_pos rfl,if_neg h3,Nat.add_zero] at hc
  let f := fun p : ℕ => (p+1).factorization 3
  let J : Finset ℕ := {5,23,137}
  have hj : J ⊆ fixed := by decide
  have hdiv (t) (ht : t ∈ J) : 3 ∣ t+1 := by
    simp [J] at ht
    rcases ht with h|h|h <;> subst t <;> decide
  have hfix : 3 ≤ fixed.sum f := calc
    3 = ∑ _t ∈ J, 1 := by decide
    _ ≤ ∑ t ∈ J, f t := Finset.sum_le_sum fun t ht =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero t) (hdiv t ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hj (by simp)
  have hqpos := Nat.prime_three.factorization_pos_of_dvd (show q+1≠0 by omega) (show 3∣q+1 by omega)
  have hh := Finset.sum_sdiff (f:=f) (Finset.insert_subset hq hf)
  rw [Finset.sum_insert hqF] at hh
  change (P \ insert q fixed).sum f + (f q + fixed.sum f) = P.sum f at hh
  change P.sum f ≤ 7 at hc
  change 0 < f q at hqpos
  change (P \ insert q fixed).sum f ≤ 3
  omega
end OzanSibling

namespace OzanDyadic
def price (x : ℚ) := x / (x-4)
def factor (x : ℚ) := x / (x-2)
theorem step {x : ℚ} (hx : 4<x) : factor x * price (2*x) ≤ price x := by
  unfold factor price
  have h2 : 0 < x-2 := by linarith
  have h4 : 0 < x-4 := by linarith
  have h8 : 0 < 2*x-4 := by linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h8) h4]
  nlinarith

theorem tail (x : ℚ) (hx : 4<x) (n : ℕ) :
    (∏ i ∈ Finset.range n, factor (x*2^i)) * price (x*2^n) ≤ price x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have h4 : 4<x*2^n := by nlinarith
    have hp : 0 ≤ ∏ i ∈ Finset.range n, factor (x*2^i) := by
      apply Finset.prod_nonneg
      intro i _
      have hi : (1:ℚ) ≤ 2^i := one_le_pow₀ (by norm_num)
      unfold factor
      exact div_nonneg (by nlinarith) (by nlinarith)
    rw [Finset.prod_range_succ, mul_assoc, pow_succ, show x*(2^n*2)=2*(x*2^n) by ring]
    exact (mul_le_mul_of_nonneg_left (step h4) hp).trans ih

end OzanDyadic
namespace OzanSibling

theorem wpos {p : ℕ} (h : 3<p) : 0<weight p := by
  have : (3:ℚ)<p := by exact_mod_cast h
  unfold weight G
  split_ifs <;> first | (solve | norm_num) | exact div_pos (by linarith) (by linarith)

theorem Ganti {n p : ℕ} (hn : 1<n) (h : n≤p) : G p ≤ G n := by
  have hn' : (1:ℚ)<n := by exact_mod_cast hn
  have hp' : (n:ℚ)≤p := by exact_mod_cast h
  unfold G
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem two_three {m : ℕ} (hm : m≠0)
    (hs : ∀ r, r.Prime → r ∣ m → r=2 ∨ r=3) :
    m = 2^m.factorization 2 * 3^m.factorization 3 := by
  apply Nat.eq_of_factorization_eq hm (by positivity)
  intro r
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.prime_two.factorization,
    Nat.prime_three.factorization]
  by_cases ha : r=2
  · subst r; simp
  by_cases hb : r=3
  · subst r; simp
  have hzero : m.factorization r=0 := by
    by_contra! h
    have hmem : r ∈ m.primeFactors := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (hs r (Nat.prime_of_mem_primeFactors hmem) (Nat.dvd_of_mem_primeFactors hmem)).elim ha hb
  simp [Finsupp.single_apply,Ne.symm ha,Ne.symm hb,hzero]

theorem with_threes (X : Finset ℕ) (i : ℕ → ℕ)
    (hgt : ∀ p ∈ X, 3<p) (hpos : ∀ p ∈ X, 0 < i p)
    (hc : ∀ p ∈ X, (i p=1 → p=47 ∨ 191≤p) ∧
      (i p=2 → p=71 ∨ 143≤p) ∧ (i p=3 → 53≤p))
    (hb : ∑ p ∈ X, i p ≤ 3) :
    ∏ p ∈ X, weight p ≤ (1052/1000:ℚ) := by
  have point {p} (hp : p ∈ X) (hn : p≠47) :
      (i p=1 → weight p ≤ 1011/1000) ∧
      (i p=2 → weight p ≤ (1011/1000)^2) ∧
      (i p=3 → weight p ≤ (1014/1000)^3) := by
    obtain ⟨a,b,c⟩ := hc p hp
    refine ⟨fun h => (weight_le p).trans ((Ganti (by decide) ((a h).resolve_left hn)).trans (by norm_num [G])),?_,?_⟩
    · intro h
      obtain rfl | h := b h
      · norm_num [weight]
      · exact (weight_le p).trans ((Ganti (by decide) h).trans (by norm_num [G]))
    · intro h
      exact (weight_le p).trans ((Ganti (by decide) (c h)).trans (by norm_num [G]))
  have prodB {Y : Finset ℕ} {b : ℚ} (hY : Y ⊆ X)
      (h : ∀ p ∈ Y, weight p ≤ b^i p) : ∏ p ∈ Y, weight p ≤ b^(∑ p ∈ Y,i p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun p hp => (wpos (hgt p (hY hp))).le) h
  by_cases he : 47 ∈ X
  · let Y := X.erase 47
    have hs := Finset.sum_erase_add X i he
    have hh : ∑ p ∈ Y, i p ≤ 2 := by
      have := hpos 47 he
      dsimp [Y]; omega
    have hle := prodB (Y:=Y) (b:=1011/1000) (Finset.erase_subset _ _) (by
      intro p hp
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
      obtain ⟨a,b,c⟩ := point hm hne
      have := (Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) hp).trans hh
      have := hpos p hm
      rcases (show i p=1 ∨ i p=2 by omega) with H|H
      · rw [H,pow_one]; exact a H
      · rw [H]; exact b H)
    rw [← Finset.prod_erase_mul X weight he]
    have heq : weight 47 = 36/35 := by norm_num [weight]
    rw [heq]
    change (∏ p ∈ Y, weight p) * _ ≤ _
    exact (mul_le_mul_of_nonneg_right
      (hle.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤1011/1000) hh)) (by norm_num)).trans (by norm_num)
  · have hle := prodB (Y:=X) (b:=1014/1000) (fun _ h => h) (by
      intro p hp
      have hn : p≠47 := fun e => he (e ▸ hp)
      obtain ⟨a,b,c⟩ := point hp hn
      have := (Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) hp).trans hb
      have := hpos p hp
      rcases (show i p=1 ∨ i p=2 ∨ i p=3 by omega) with H|H|H
      · rw [H,pow_one]; exact (a H).trans (by norm_num)
      · rw [H]; exact (b H).trans (by norm_num)
      · rw [H]; exact c H)
    exact (hle.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤1014/1000) hb)).trans (by norm_num)
end OzanSibling
namespace OzanSibling
open Finset
theorem pow_tail (Y : Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ p ∈ Y, 17 ≤ k p ∧ p+1=2^(k p)) :
    ∏ p ∈ Y, G p ≤ 1/(1-8/(2:ℚ)^17) := by
  let off := fun p => k p-17
  let f := fun j : ℕ => OzanDyadic.factor ((2:ℚ)^17*2^j)
  have formula {p} (hp : p ∈ Y) : G p = f (off p) := by
    obtain ⟨h1,h2⟩ := hk p hp
    have he : 17+off p=k p := by dsimp [off];omega
    have h : (2:ℚ)^17*2^(off p)=(p:ℚ)+1 := by rw [← pow_add,he]; exact_mod_cast h2.symm
    simp only [f,OzanDyadic.factor,h,G]
    ring_nf
  have inj : Set.InjOn off Y := by
    intro p hp r hr he
    obtain ⟨h1,h2⟩ := hk p hp
    obtain ⟨h3,h4⟩ := hk r hr
    change k p-17=k r-17 at he
    rw [show k p=k r by omega] at h2
    omega
  let n := (Y.image off).sup id + 1
  have hs : Y.image off ⊆ range n := by
    intro j hj
    have h := le_sup (s:=Y.image off) (f:=id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have one (j) : 1 ≤ f j := by
    have hj : (1:ℚ)≤2^j := one_le_pow₀ (by norm_num)
    unfold f OzanDyadic.factor
    apply (one_le_div (by norm_num; linarith)).mpr
    linarith
  have hprod := prod_le_prod_of_subset_of_one_le hs
    (fun j _ => (show (0:ℚ)≤1 by decide).trans (one j)) (fun j _ _ => one j)
  have htail := OzanDyadic.tail (2^17) (by norm_num) n
  have hj : (1:ℚ)≤2^n := one_le_pow₀ (by norm_num)
  have hprice : 1≤OzanDyadic.price ((2:ℚ)^17*2^n) := by
    unfold OzanDyadic.price; apply (one_le_div (by norm_num; linarith)).mpr; linarith
  have hn : 0≤∏ j ∈ range n,f j := prod_nonneg fun j _ => (by decide : (0:ℚ)≤1).trans (one j)
  calc
    _ = ∏ p ∈ Y, f (off p) := prod_congr rfl fun _ h => formula h
    _ = ∏ j ∈ Y.image off, f j := (prod_image inj).symm
    _ ≤ ∏ j ∈ range n, f j := hprod
    _ ≤ _ := (le_mul_of_one_le_right hn hprice).trans (htail.trans (by norm_num [OzanDyadic.price]))

theorem pure_total (X : Finset ℕ) (k : ℕ → ℕ)
    (he : ∀ p ∈ X, p+1=2^(k p))
    (hsmall : ∀ p ∈ X, k p < 17 → p=31 ∨ p=127 ∨ p=8191)
    (hp : ∀ p ∈ X, 3<p) :
    ∏ p ∈ X, weight p ≤ 32/30*(128/126)*(8192/8190)/(1-8/(2:ℚ)^17) := by
  let L := X.filter (fun p => k p < 17)
  let H := X.filter (fun p => ¬ k p < 17)
  have hs : L ⊆ ({31,127,8191}:Finset ℕ) := by
    intro p h
    obtain ⟨hm,hk⟩ := mem_filter.mp h
    simpa using hsmall p hm hk
  have hsplit := prod_filter_mul_prod_filter_not X (fun p => k p < 17) G
  have hL := prod_le_prod_of_subset_of_one_le (f:=G) hs
    (by intro p h; exact (wpos (hp p (mem_filter.mp h).1)).le.trans (weight_le p))
    (by intro p h _; simp at h; rcases h with h|h|h <;> subst p <;> norm_num [G])
  have hH := pow_tail H k (by intro p h; obtain ⟨hm,hk⟩ := mem_filter.mp h; exact ⟨by omega, he p hm⟩)
  have gpos {p} (h : 3<p) : 0 ≤ G p := (wpos h).le.trans (weight_le p)
  calc
    _ ≤ ∏ p ∈ X, G p := prod_le_prod (fun p h => (wpos (hp p h)).le) (fun p _ => weight_le p)
    _ = (∏ p ∈ L,G p)*(∏ p ∈ H,G p) := hsplit.symm
    _ ≤ _ := (mul_le_mul hL hH (prod_nonneg fun p h => gpos (hp p (mem_filter.mp h).1))
      (by norm_num [G])).trans (by norm_num [G])
end OzanSibling
namespace OzanSibling
open Finset
theorem peel {X : Finset ℕ} (c : ℕ → Prop) [DecidablePred c]
    {u v : ℚ} (hu : ∏ p ∈ X.filter c, weight p ≤ u)
    (hv : ∏ p ∈ X.filter (fun t => ¬ c t), weight p ≤ v)
    (h : ∀ p ∈ X, 3<p) : ∏ p ∈ X, weight p ≤ u*v := by
  classical
  rw [← prod_filter_mul_prod_filter_not X c weight]
  apply mul_le_mul hu hv
  · exact prod_nonneg fun p hp => (wpos (h p (mem_filter.mp hp).1)).le
  · exact (prod_nonneg fun p hp => (wpos (h p (mem_filter.mp hp).1)).le).trans hu

theorem singleton_bound {X : Finset ℕ} {u : ℚ} (hu : 1≤u)
    (hs : ∀ p ∈ X, ∀ t ∈ X, p=t) (hb : ∀ p ∈ X, weight p≤u) :
    ∏ p ∈ X, weight p ≤ u := by
  by_cases he : X.Nonempty
  · obtain ⟨p,hp⟩ := he
    have H : X={p} := by ext t; simpa using ⟨fun h => hs t h p hp, fun e => e ▸ hp⟩
    simpa [H] using hb p hp
  · simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hu

theorem donor13 {t : ℕ} (ht : t.Prime) (hgt : 3<t) (hd : 13 ∣ t+1) :
    weight t ≤ 1014/1000 := by
  by_cases hh : 155≤t
  · exact (weight_le t).trans ((Ganti (by decide) hh).trans (by norm_num [G]))
  obtain ⟨k,hk⟩ := hd
  have he : k≤11 := by omega
  have H : t=12 ∨ t=25 ∨ t=38 ∨ t=51 ∨ t=64 ∨ t=77 ∨ t=90 ∨ t=103 ∨ t=116 ∨ t=129 ∨ t=142 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (solve | norm_num at ht) | norm_num [weight]

theorem donor19 {t : ℕ} (ht : t.Prime) (hgt : 3<t) (hd : 19 ∣ t+1) : weight t ≤ 19/18 := by
  by_cases hh : 37≤t
  · exact (weight_le t).trans ((Ganti (by decide) hh).trans (by norm_num [G]))
  obtain ⟨k,hk⟩ := hd
  have he : k≤1 := by omega
  interval_cases k
  · omega
  · have heq : t=18 := by omega
    rw [heq] at ht; norm_num at ht

theorem remainder {P X : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hf : fixed ⊆ P) (hq : q∈P) (hqF : q∉fixed) (hq3 : q%3=2)
    (h11 : 11∉P) (h17 : 17∉P)
    (hX : ∀ p ∈ X, p∈P \ insert q fixed ∧ (∀ w ∈ P \ fixed, ¬ w ∣ p+1) ∧ ¬13 ∣ p+1 ∧ ¬19 ∣ p+1) :
    ∏ p ∈ X, weight p ≤ (32/30*(128/126)*(8192/8190)/(1-8/(2:ℚ)^17))*(1052/1000) := by
  let k := fun p : ℕ => (p+1).factorization 2
  let i := fun p : ℕ => (p+1).factorization 3
  have facts {p} (hx : p∈X) := hX p hx
  have pP {p} (hx : p∈X) := (mem_sdiff.mp (facts hx).1).1
  have pF {p} (hx : p∈X) : p∉fixed := fun h => (mem_sdiff.mp (facts hx).1).2 (mem_insert_of_mem h)
  have shape {p} (hx : p∈X) : p+1=2^k p*3^i p := by
    apply two_three (by omega)
    intro r hr hrp
    by_contra! hn
    have H := root_donors hp hd hf (mem_sdiff.mpr ⟨pP hx,pF hx⟩) (facts hx).2.1 hr hn.1 hn.2 hrp
    rcases H with rfl|rfl
    · exact (facts hx).2.2.1 hrp
    · exact (facts hx).2.2.2 hrp
  have hk {p} (hx : p∈X) : 0 < k p := by
    have h := hp _ (pP hx)
    obtain ⟨t,ht⟩ := h.1.odd_of_ne_two (by omega)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have cases' {p} (hx : p∈X) := root_cases (hp _ (pP hx)).1 (hk hx) (pF hx)
    (fun e => h11 (e ▸ pP hx)) (fun e => h17 (e ▸ pP hx)) (hp _ (pP hx)).2 (shape hx)
  apply peel (c:=fun p => i p=0) _ _ (fun p h => (hp _ (pP h)).2)
  · apply pure_total _ k
    · intro p h
      obtain ⟨hx,hi⟩ := mem_filter.mp h
      simpa [hi] using shape hx
    · intro p h hh
      obtain ⟨hx,hi⟩ := mem_filter.mp h
      exact (cases' hx).1 hi hh
    · exact fun _ h => (hp _ (pP (mem_filter.mp h).1)).2
  · apply with_threes _ i
    · exact fun _ h => (hp _ (pP (mem_filter.mp h).1)).2
    · intro p h
      have := (mem_filter.mp h).2; omega
    · exact fun _ h => (cases' (mem_filter.mp h).1).2
    · exact (sum_le_sum_of_subset_of_nonneg (fun _ h => (facts (mem_filter.mp h).1).1) (by simp)).trans (spare_threes hp hd hf hq hqF hq3)
end OzanSibling
namespace OzanSibling
open Finset

theorem charges {P V : Finset ℕ} {a q : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hd : (∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hf : fixed ⊆ P) (hq : q∈P) (hqF : q∉fixed) (hq3 : q%3=2) (hqbig : 2^21+1 ≤ q)
    (h11 : 11∉P) (h17 : 17∉P) (hV : V=P \ fixed) :
    ∏ p ∈ V,gain p ≤ ((2^21+2)/2^21 : ℚ) * ((1014/1000) * ((19/18) *
      ((32/30*(128/126)*(8192/8190)/(1-8/(2:ℚ)^17))*(1052/1000)))) := by
  subst V
  let W := P \ fixed
  let R := W.filter (fun t => t=q ∨ ∀ r ∈ W, ¬ r ∣ t+1)
  let A := R.filter (fun t => t≠q)
  let B := A.filter (fun t => ¬13∣t+1)
  let C := B.filter (fun t => ¬19∣t+1)
  have rP {t} (ht : t∈R) : t∈P := (mem_sdiff.mp (mem_filter.mp ht).1).1
  have aR {t} (ht : t∈A) : t∈R := (mem_filter.mp ht).1
  have bA {t} (ht : t∈B) : t∈A := (mem_filter.mp ht).1
  have aPred {t} (ht : t∈A) : ∀ r ∈ W, ¬ r ∣ t+1 :=
    (mem_filter.mp (aR ht)).2.resolve_left (mem_filter.mp ht).2
  apply (starts_bound (q:=q) hp hd (Finset.sdiff_subset (t:=fixed))).trans
  change ∏ p ∈ R, weight p ≤ _
  apply peel (c:=fun t => t=q) _ _ (fun p h => (hp p (rP h)).2)
  · apply singleton_bound (by norm_num)
    · intro p h t h'; exact (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    · intro p h; obtain ⟨_,rfl⟩ := mem_filter.mp h
      exact (weight_le _).trans ((Ganti (by decide) hqbig).trans (by norm_num [G]))
  · change ∏ p ∈ A, weight p ≤ _
    apply peel (c:=fun t => 13∣t+1) _ _ (fun p h => (hp p (rP (aR h))).2)
    · apply singleton_bound (by norm_num)
      · intro p h t h'
        exact OzanCapacity.unshared hp hd (by decide : Nat.Prime 13) (by decide) (by decide)
          (rP (aR (mem_filter.mp h).1)) (rP (aR (mem_filter.mp h').1)) (mem_filter.mp h).2 (mem_filter.mp h').2
      · intro p h; have hh := hp _ (rP (aR (mem_filter.mp h).1))
        exact donor13 hh.1 hh.2 (mem_filter.mp h).2
    · change ∏ p ∈ B, weight p ≤ _
      apply peel (c:=fun t => 19∣t+1) _ _ (fun p h => (hp p (rP (aR (bA h)))).2)
      · apply singleton_bound (by norm_num)
        · intro p h t h'
          exact OzanCapacity.unshared hp hd (by decide : Nat.Prime 19) (by decide) (by decide)
            (rP (aR (bA (mem_filter.mp h).1))) (rP (aR (bA (mem_filter.mp h').1))) (mem_filter.mp h).2 (mem_filter.mp h').2
        · intro p h; have hh := hp _ (rP (aR (bA (mem_filter.mp h).1)))
          exact donor19 hh.1 hh.2 (mem_filter.mp h).2
      · apply remainder hp hd hf hq hqF hq3 h11 h17
        intro p h
        obtain ⟨hB,h19⟩ := mem_filter.mp h
        obtain ⟨hA,h13⟩ := mem_filter.mp hB
        obtain ⟨hR,hne⟩ := mem_filter.mp hA
        have hw := mem_sdiff.mp (mem_filter.mp hR).1
        exact ⟨mem_sdiff.mpr ⟨hw.1,by simpa using And.intro hne hw.2⟩,aPred hA,h13,h19⟩

set_option maxHeartbeats 1200000 in
theorem finish (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 3<p)
    (hbase : ({5,7,23,137,547}:Finset ℕ) ⊆ P)
    (hd : ∃ a : ℕ,(∏ p ∈ P,(p+1)) ∣ 2^a*3^7*∏ p ∈ P.erase 547,p)
    (hq : ∃ q∈P, q<2^258 ∧ q%3=2 ∧ q%2097152=1 ∧ ∃ t:ℕ, 20≤t ∧ t≤256 ∧ q∣2^(2^t)+1)
    (h11 : 11∉P) (h13 : 13∈P) (h19 : 19∈P) (h17 : 17∉P) :
    (2^256+1)*2188*(∏ p ∈ P,(p+1)) < 2^256*4374*∏ p ∈ P,p := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨q,hqP,_,hq3,hq2,_⟩ := hq
  have hf : fixed ⊆ P := by
    intro p h; simp [fixed] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact hbase (by decide)
  have hgq := (hp q hqP).2
  have hbig : 2^21+1 ≤ q := by clear * - hgq hq2; norm_num; omega
  have hqF : q∉fixed := by clear * - hbig; norm_num at hbig; simp [fixed]; omega
  have hc := charges hp ha hf hqP hqF hq3 hbig h11 h17 (V:=P \ fixed) rfl
  have hfprod : (∏ p ∈ fixed,gain p) = (221184/135109:ℚ) := by norm_num [fixed,gain,Finset.prod_insert]
  have htot : (∏ p ∈ P,gain p) < (4374*2^256/(2188*(2^256+1)):ℚ) := by
    rw [← prod_sdiff (f:=gain) hf,hfprod]
    exact (mul_le_mul_of_nonneg_right hc (by norm_num)).trans_lt (by norm_num)
  simp only [gain,Finset.prod_div_distrib] at htot
  have hnon : 0 < ∏ p ∈ P,(p:ℚ) := prod_pos (fun p h => by exact_mod_cast (hp _ h).1.pos)
  have hh := (div_lt_div_iff₀ hnon (by norm_num)).mp htot
  have he : ((2:ℚ)^256+1)*2188*(∏ p ∈ P,((p:ℚ)+1)) < 2^256*4374*∏ p ∈ P,(p:ℚ) := by clear * - hh; linarith only [hh]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  norm_num at he
  exact he

end OzanSibling

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R2_H1_R1.H2 := by
  intro P hp hbase hd hq h11 h13 h19 h17 _ _
  exact OzanSibling.finish P hp hbase hd hq h11 h13 h19 h17
