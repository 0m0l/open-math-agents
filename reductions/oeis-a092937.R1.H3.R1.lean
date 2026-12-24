import OMAReductions.R_oeis_a092937_R1
import Mathlib

/-
# Comparing singular factors for weighted prime gaps

-- Credit: @William7743
-- Agent: Codex

A reduction of @green1052's H3 for A092937, statement by @retiredrats.
For X = 10^n write L = log X and let S(d) be the product of
(p-1)/(p-2) over the distinct odd primes dividing d. Motivated by
the classical consecutive gap model, use the profile

    W(d) = d S(d) exp(-d/L).

The factor d comes from the d/2 even samples in each complete gap.
For background on the unweighted analogue see Goldston and Ledoan,
The Jumping Champion Conjecture, https://arxiv.org/abs/1102.4879.

The comparison is unconditional. For every even d>20 not divisible
by 3 there is a smaller multiple e of 6 with 6 e S(e) >= 7 d S(d).
If d has a prime factor p >= 7, replace p by the largest multiple of
3 below p. If 8 or 25 divides d one can instead replace 4 or 5 by 3
without losing any old odd prime factor. For d<=20 use e=3d and the
slow variation of the exponential. The bound 7/6 leaves room between
the two coefficients 5/8 and 7/10 below.

All three estimates on actual counts are OPEN assumptions. They
are sufficient conditions. They are not asserted by the cited paper.
Neither the size of the maximum nor the identity of its maximizer is
assumed, and every detail of the comparison is independent of H1
and H2 of the parent reduction.
-/

namespace OMA.R_oeis_a092937_R1_H3_R1
open OMA.S_oeis_a092937 Real Finset Filter
open scoped Topology

lemma factor_rules (S f : ℕ → ℝ)
    (hs : ∀ d,S d = ∏ p ∈ d.primeFactors,f p)
    (hf : ∀ p,f p = if 2<p then ((p:ℝ)-1)/(p-2) else 1) :
    (∀ d,1 ≤ S d) ∧
    (∀ d e : ℕ,0 < e → d ∣ e → S d ≤ S e) ∧
    (∀ d : ℕ,0 < d → ¬3 ∣ d → S (3*d)=2*S d) ∧
    (∀ p d : ℕ,p.Prime → 0 < d → S (p*d) ≤ f p*S d) ∧
    (∀ p d : ℕ,p.Prime → 0 < d → p ∣ d → S (p*d)=S d) := by
  have one (p : ℕ) : 1 ≤ f p := by
    rw [hf]
    split
    next gt =>
      have x : (2:ℝ) < p := by exact_mod_cast gt
      rw [le_div_iff₀ (by linarith)]
      linarith
    next => exact le_rfl
  have floor (d : ℕ) : 1 ≤ S d := by
    rw [hs]
    exact one_le_prod (fun i _ => one i)
  have split (p d : ℕ) (pr : p.Prime) (pos : 0 < d) :
      S (p*d) = if p ∣ d then S d else f p*S d := by
    rw [hs,Nat.primeFactors_mul pr.ne_zero pos.ne',pr.primeFactors,singleton_union,hs]
    by_cases pd : p ∣ d
    · have hit := Nat.mem_primeFactors.mpr ⟨pr,pd,pos.ne'⟩
      rw [insert_eq_of_mem hit,if_pos pd]
    · have miss : p ∉ d.primeFactors := fun h => pd (Nat.dvd_of_mem_primeFactors h)
      rw [prod_insert miss,if_neg pd]
  refine ⟨floor,?_,?_,?_,?_⟩
  · intro d e pe dv
    rw [hs,hs]
    exact prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono dv pe.ne')
      (fun i _ => zero_le_one.trans (one i)) (fun i _ _ => one i)
  · intro d pos nd
    rw [split 3 d (by decide) pos,if_neg nd,hf]
    norm_num
  · intro p d pr pos
    rw [split p d pr pos]
    split
    · exact le_mul_of_one_le_left (zero_le_one.trans (floor d)) (one p)
    · exact le_rfl
  · intro p d pr pos dv
    rw [split p d pr pos,if_pos dv]

lemma large_prime_shape (d : ℕ) (big : 20 < d) (even : 2 ∣ d) (miss : ¬3 ∣ d) :
    8 ∣ d ∨ 25 ∣ d ∨ ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ d := by
  by_cases a : 8 ∣ d
  · exact Or.inl a
  by_cases b : 25 ∣ d
  · exact Or.inr (Or.inl b)
  right
  right
  obtain ⟨m,hm,odd,mdiv⟩ : ∃ m : ℕ, 5 < m ∧ ¬2 ∣ m ∧ m ∣ d := by
    by_cases h : 4 ∣ d
    · obtain ⟨m,e⟩ := h
      exact ⟨m,by omega,by omega,⟨4,by omega⟩⟩
    · obtain ⟨m,e⟩ := even
      exact ⟨m,by omega,by omega,⟨2,by omega⟩⟩
  have choose (a : ℕ) (ha : 1 < a) (dv : a ∣ m) (no : ¬5 ∣ a) :
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ d := by
    obtain ⟨p,pr,pa⟩ := Nat.exists_prime_and_dvd ha.ne'
    have pm := pa.trans dv
    have pd := pm.trans mdiv
    have n2 : p ≠ 2 := fun h => odd (h ▸ pm)
    have n3 : p ≠ 3 := fun h => miss (h ▸ pd)
    have n5 : p ≠ 5 := fun h => no (h ▸ pa)
    have range := pr.two_le
    have o := pr.odd_of_ne_two n2
    rw [Nat.odd_iff] at o
    exact ⟨p,pr,by omega,pd⟩
  by_cases f : 5 ∣ m
  · obtain ⟨v,e⟩ := f
    refine choose v (by omega) ⟨5,by omega⟩ ?_
    intro h
    have : 25 ∣ m := by omega
    exact b (this.trans mdiv)
  · exact choose m (by omega) (dvd_refl _) f

lemma replace_prime (p : ℕ) (hi : 7 ≤ p) :
    7*(p:ℝ)*(((p:ℝ)-1)/(p-2)) ≤ 12*((3*(p/3):ℕ):ℝ) := by
  have hp : (7:ℝ) ≤ p := by exact_mod_cast hi
  have lo : (p:ℝ)-2 ≤ ((3*(p/3):ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show p ≤ 3*(p/3)+2 by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ)≤12))
  rw [←mul_div_assoc,div_le_iff₀ (by linarith)]
  nlinarith only [hp,sq_nonneg ((p:ℝ)-7)]

theorem competitor (S f : ℕ → ℝ)
    (hs : ∀ d,S d = ∏ p ∈ d.primeFactors,f p)
    (hf : ∀ p,f p = if 2<p then ((p:ℝ)-1)/(p-2) else 1)
    (d : ℕ) (big : 20 < d) (even : 2 ∣ d) (miss : ¬3 ∣ d) :
    ∃ e : ℕ, 0<e ∧ e<d ∧ 6 ∣ e ∧
      7*(d:ℝ)*S d ≤ 6*(e:ℝ)*S e := by
  obtain ⟨one,mono,gain,mul,same⟩ := factor_rules S f hs hf
  have short (m : ℕ) (pm : 0 < m) (em : 2 ∣ m) (dm : m ∣ d)
      (lo : 3*m < d) (up : d ≤ 5*m) (eq : S d=S m) :
      ∃ e : ℕ, 0<e ∧ e<d ∧ 6 ∣ e ∧ 7*(d:ℝ)*S d ≤ 6*(e:ℝ)*S e := by
    have n3 : ¬3 ∣ m := fun h => miss (h.trans dm)
    refine ⟨3*m,by omega,lo,by omega,?_⟩
    rw [eq,gain m pm n3,Nat.cast_mul,Nat.cast_ofNat]
    have sub : 7*(d:ℝ) ≤ 36*m := by exact_mod_cast (show 7*d ≤ 36*m by omega)
    linarith only [mul_le_mul_of_nonneg_right sub (zero_le_one.trans (one m))]
  rcases large_prime_shape d big even miss with h|h|⟨p,pr,large,dv⟩
  · obtain ⟨k,hk⟩ := h
    have pk : 0 < 2*k := by omega
    refine short (2*k) pk (by omega) ⟨4,by omega⟩ (by omega) (by omega) ?_
    rw [show d=2*(2*(2*k)) by omega,same 2 (2*(2*k)) Nat.prime_two (by omega) (by omega),
      same 2 (2*k) Nat.prime_two pk (by omega)]
  · obtain ⟨k,hk⟩ := h
    have pk : 0 < 5*k := by omega
    refine short (5*k) pk (by omega) ⟨5,by omega⟩ (by omega) (by omega) ?_
    rw [show d=5*(5*k) by omega,same 5 (5*k) (by decide) pk (by omega)]
  · obtain ⟨m,hd⟩ := dv
    have pm : 0 < m := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hd;omega)
    have em : 2 ∣ m := by
      rw [hd] at even
      exact (Nat.prime_two.dvd_mul.mp even).resolve_left
        (fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h;omega)
    have n3 : ¬3 ∣ m := fun h => miss (h.trans ⟨p,hd.trans (Nat.mul_comm p m)⟩)
    let k := 3*(p/3)
    have less : k < p := by
      have n : ¬3 ∣ p :=
        fun h => by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp h;omega
      unfold k
      omega
    have high : 0 < k := by unfold k;omega
    have pe : 0 < k*m := Nat.mul_pos high pm
    have div : 3*m ∣ k*m := Nat.mul_dvd_mul_right (dvd_mul_right 3 (p/3)) m
    have six : 6 ∣ k*m := (show 6 ∣ 3*m by omega).trans div
    refine ⟨k*m,pe,by rw [hd];exact Nat.mul_lt_mul_of_pos_right less pm,six,?_⟩
    have down : 2*S m ≤ S (k*m) := (gain m pm n3).symm.le.trans (mono _ _ pe div)
    have core : 7*(p:ℝ)*f p ≤ 12*k := by
      rw [hf,if_pos (by omega : 2<p)]
      exact replace_prime p large
    have cmp : 7*(p:ℝ)*S (p*m) ≤ 12*k*S m := by
      refine (mul_le_mul_of_nonneg_left (mul p m pr pm) (by positivity : 0 ≤ 7*(p:ℝ))).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right core (zero_le_one.trans (one m))
    rw [hd,Nat.cast_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left down (show 0 ≤ (k:ℝ)*m by positivity)]

lemma baseline {x L : ℝ} (h : x ≤ 40) (large : 100 ≤ L) :
    1/2 ≤ exp (-x/L) := by
  have pos : 0 < L := by linarith
  rw [neg_div]
  refine le_trans ?_ (one_sub_le_exp_neg _)
  have b : x/L ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
  linarith only [b]

lemma room_six {L : ℝ} (large : 100 ≤ L) : 60 ≤ 3*L*log L := by
  have h : 1 ≤ log L := by
    have r := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ L by linarith)
    rw [log_pow] at r
    push_cast at r
    linarith only [r,log_two_gt_d9]
  nlinarith only [h,large]

theorem exponential_competitor (S f : ℕ → ℝ)
    (hs : ∀ d,S d = ∏ p ∈ d.primeFactors,f p)
    (hf : ∀ p,f p = if 2<p then ((p:ℝ)-1)/(p-2) else 1)
    (L : ℝ) (large : 100 ≤ L) (d : ℕ) (pd : 0<d) (even : 2 ∣ d)
    (miss : ¬3 ∣ d) (short : (d:ℝ) ≤ 3*L*log L) :
    ∃ e : ℕ, 0<e ∧ 6 ∣ e ∧ (e:ℝ) ≤ 3*L*log L ∧
      7*((d:ℝ)*S d*exp (-(d:ℝ)/L)) ≤ 6*((e:ℝ)*S e*exp (-(e:ℝ)/L)) := by
  obtain ⟨one,_,gain,_,_⟩ := factor_rules S f hs hf
  have pos : 0 < L := by linarith
  by_cases big : 20 < d
  · obtain ⟨e,pe,lt,six,mass⟩ := competitor S f hs hf d big even miss
    have le : (e:ℝ) ≤ d := by exact_mod_cast lt.le
    refine ⟨e,pe,six,le.trans short,?_⟩
    have high : exp (-(d:ℝ)/L) ≤ exp (-(e:ℝ)/L) :=
      exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg le) pos.le)
    have se := zero_le_one.trans (one e)
    linarith only [mul_le_mul_of_nonneg_right mass (exp_pos (-(d:ℝ)/L)).le,
      mul_le_mul_of_nonneg_left high (show 0 ≤ (e:ℝ)*S e by positivity)]
  · refine ⟨3*d,by omega,by omega,le_trans ?_ (room_six large),?_⟩
    · exact_mod_cast (show 3*d ≤ 60 by omega)
    have b := baseline (show 2*(d:ℝ) ≤ 40 by exact_mod_cast (show 2*d ≤ 40 by omega)) large
    have e : exp (-((3*d:ℕ):ℝ)/L) = exp (-(d:ℝ)/L)*exp (-(2*(d:ℝ))/L) := by
      rw [←exp_add,Nat.cast_mul,Nat.cast_ofNat]
      congr 1
      ring
    rw [e,gain d pd miss,Nat.cast_mul,Nat.cast_ofNat]
    have sd := zero_le_one.trans (one d)
    have h : 0 ≤ (d:ℝ)*S d*exp (-(d:ℝ)/L) := by positivity
    linarith only [mul_le_mul_of_nonneg_left b h,h]

lemma odd_endpoints (k : ℕ) (ge : 2 ≤ k) :
    0 < surroundingPrimeGap (2*k) ∧ 2 ∣ surroundingPrimeGap (2*k) := by
  let L := {p : ℕ | p < 2*k ∧ p.Prime}
  let R := {q : ℕ | 2*k < q ∧ q.Prime}
  have ht : 3 ∈ L := ⟨by omega,by decide⟩
  have bound : BddAbove L := ⟨2*k,fun _ h => h.1.le⟩
  have l : sSup L < 2*k ∧ (sSup L).Prime := Nat.sSup_mem ⟨3,ht⟩ bound
  have big := le_csSup bound ht
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (2*k+1)
  have r : 2*k < sInf R ∧ (sInf R).Prime := Nat.sInf_mem (s:=R) ⟨q,hq,pr⟩
  have a := l.2.eq_two_or_odd
  have b := r.2.eq_two_or_odd
  change 0 < sInf R-sSup L ∧ 2 ∣ sInf R-sSup L
  omega

lemma peak_even {n d : ℕ} (high : 0<n) (win : IsMostFrequent n d) :
    0<d ∧ 2 ∣ d := by
  have many : 0<gapFrequency n d := by
    have hi : 10 ≤ (10:ℕ)^n := by
      simpa using Nat.pow_le_pow_right (by decide : (0:ℕ) < 10) (show 1 ≤ n from high)
    refine lt_of_lt_of_le ?_ (win.1 (surroundingPrimeGap (2*2)))
    unfold gapFrequency
    exact card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,rfl⟩⟩
  unfold gapFrequency at many
  obtain ⟨k,hk⟩ := card_pos.mp many
  obtain ⟨cell,rfl⟩ := mem_filter.mp hk
  exact odd_endpoints k (mem_Icc.mp cell).1

/-- A lower estimate in the main range at multiples of six. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let X := (10:ℝ)^n
    let L := log X
    let f := fun p : ℕ => if 2<p then ((p:ℝ)-1)/(p-2) else 1
    let S := fun d : ℕ => ∏ p ∈ d.primeFactors,f p
    let W := fun d : ℕ => (d:ℝ)*S d*exp (-(d:ℝ)/L)
    ∀ d : ℕ, 0<d → 6 ∣ d → (d:ℝ) ≤ 3*L*log L →
      (5/8)*(X/L^2)*W d ≤ (gapFrequency n d:ℝ)

/-- An upper estimate at the other positive even gaps in that range. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let X := (10:ℝ)^n
    let L := log X
    let f := fun p : ℕ => if 2<p then ((p:ℝ)-1)/(p-2) else 1
    let S := fun d : ℕ => ∏ p ∈ d.primeFactors,f p
    let W := fun d : ℕ => (d:ℝ)*S d*exp (-(d:ℝ)/L)
    ∀ d : ℕ, 0<d → 2 ∣ d → ¬3 ∣ d → (d:ℝ) ≤ 3*L*log L →
      (gapFrequency n d:ℝ) ≤ (7/10)*(X/L^2)*W d

/-- No individual length in the tail has frequency larger than X/log^2 X. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let X := (10:ℝ)^n
    let L := log X
    ∀ d : ℕ, 3*L*log L < (d:ℝ) → (gapFrequency n d:ℝ) ≤ X/L^2

lemma peak_transfer (S f : ℕ → ℝ)
    (hs : ∀ d,S d = ∏ p ∈ d.primeFactors,f p)
    (hf : ∀ p,f p = if 2<p then ((p:ℝ)-1)/(p-2) else 1)
    (n : ℕ) (high : 0<n) (L A : ℝ) (large : 100 ≤ L) (pos : 0 < A)
    (W : ℕ → ℝ) (hw : ∀ d,W d=(d:ℝ)*S d*exp (-(d:ℝ)/L))
    (low : ∀ d : ℕ, 0<d → 6 ∣ d → (d:ℝ) ≤ 3*L*log L →
      (5/8)*A*W d ≤ (gapFrequency n d:ℝ))
    (up : ∀ d : ℕ, 0<d → 2 ∣ d → ¬3 ∣ d → (d:ℝ) ≤ 3*L*log L →
      (gapFrequency n d:ℝ) ≤ (7/10)*A*W d)
    (tail : ∀ d : ℕ, 3*L*log L < (d:ℝ) → (gapFrequency n d:ℝ) ≤ A)
    (d : ℕ) (win : IsMostFrequent n d) : 6 ∣ d := by
  obtain ⟨pd,even⟩ := peak_even high win
  have one := (factor_rules S f hs hf).1
  have peak (e : ℕ) : (gapFrequency n e:ℝ) ≤ (gapFrequency n d:ℝ) :=
    by exact_mod_cast win.1 e
  by_contra h
  have miss : ¬3 ∣ d := by omega
  by_cases short : (d:ℝ) ≤ 3*L*log L
  · obtain ⟨e,pe,six,room,better⟩ := exponential_competitor S f hs hf L large d pd even miss short
    have gain : 7*W d ≤ 6*W e := by rw [hw,hw];exact better
    have sd : 0 < S d := lt_of_lt_of_le zero_lt_one (one d)
    have wd : 0 < W d := by rw [hw];positivity
    linarith only [peak e,low e pe six room,up d pd even miss short,
      mul_le_mul_of_nonneg_left gain pos.le,mul_pos pos wd]
  · have room : ((6:ℕ):ℝ) ≤ 3*L*log L := by
      push_cast
      linarith only [room_six large]
    have h6 : 3 ≤ W 6 := by
      rw [hw,Nat.cast_ofNat]
      have e := baseline (by norm_num : (6:ℝ) ≤ 40) large
      have u := mul_le_mul (one 6) e (by norm_num : (0:ℝ)≤1/2)
        (zero_le_one.trans (one 6))
      linarith only [u]
    linarith only [peak 6,low 6 (by decide) (dvd_refl 6) room,tail d (lt_of_not_ge short),
      mul_le_mul_of_nonneg_left h6 pos.le,pos]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a092937_R1.H3 := by
  intro lower upper tail
  unfold H1 at lower
  unfold H2 at upper
  unfold H3 at tail
  have top : Tendsto (fun n : ℕ => log ((10:ℝ)^n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [lower,upper,tail,top.eventually (eventually_ge_atTop 100),
    eventually_gt_atTop (0:ℕ)] with n lo hi rest large pos
  let X := (10:ℝ)^n
  let L := log X
  let f := fun p : ℕ => if 2<p then ((p:ℝ)-1)/(p-2) else 1
  let S := fun d : ℕ => ∏ p ∈ d.primeFactors,f p
  let W := fun d : ℕ => (d:ℝ)*S d*exp (-(d:ℝ)/L)
  have lb : 100 ≤ L := large
  have pl : 0 < L := by linarith
  exact peak_transfer S f (fun _ => rfl) (fun _ => rfl) n pos L (X/L^2) lb
    (by unfold X;positivity) W (fun _ => rfl) lo hi rest

end OMA.R_oeis_a092937_R1_H3_R1
