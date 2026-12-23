import OMAReductions.R_oeis_a379748_R1
import Mathlib

-- Credit: @minimumnz
/-!
Every positive integer occurs infinitely often as the number of rectangles with a
prescribed number of square subarrays. A finite height set is realized at large
prime multiples of its parameter. To enlarge it by exactly one height, choose an
arithmetic progression preserving the existing small heights. A divisor sieve
controls the middle heights. Rational spacing on nondegenerate conics controls
the largest heights. All estimates and the construction are unconditional.
-/

namespace RectangleSquareCounts
open Finset Filter OMA.S_oeis_a379748

set_option maxHeartbeats 1500000 in
theorem divisor_estimate : ∃ K : ℕ, 0 < K ∧ ∀ d : ℕ, 0 < d → d.divisors.card^32 ≤ K*d := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 32 (by norm_num : (1:ℝ)<2)).eventually_lt_const (by norm_num : (0:ℝ)<1))
  let B := (T+1)^32+2
  have hB : 0<B := by dsimp [B]; omega
  have power (e : ℕ) : (e+1)^32 ≤ B*2^e := by
    by_cases h : T≤e+1
    · have hi := hT (e+1) h
      change ((e+1:ℕ):ℝ)^32/2^(e+1)<1 at hi
      have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2^(e+1))).mp hi
      rw [one_mul] at hh
      have hk : (e+1)^32 < 2^(e+1) := by exact_mod_cast hh
      rw [pow_succ (2:ℕ) e,Nat.mul_comm (2^e) 2] at hk
      exact hk.le.trans (Nat.mul_le_mul_right (2^e) (Nat.le_add_left 2 _))
    · calc
        _ ≤ (T+1)^32 := Nat.pow_le_pow_left (by omega) _
        _ ≤ B := by dsimp [B]; omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  let L : ℕ := 2^32
  refine ⟨B^L,by positivity,fun d hd => ?_⟩
  have pe (p : ℕ) (hp : p∈d.primeFactors) :
      (d.factorization p+1)^32 ≤ (if p<L then B else 1)*p^(d.factorization p) := by
    let e := d.factorization p
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hs : p<L
    · rw [if_pos hs]
      exact (power e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _))
    · rw [if_neg hs,one_mul]
      calc
        _ ≤ (2^e)^32 := Nat.pow_le_pow_left (show e+1≤2^e from Nat.lt_two_pow_self) _
        _ = L^e := by change (2^e)^32=((2:ℕ)^32)^e; rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have prodsmall : (∏ p ∈ d.primeFactors, if p<L then B else 1) ≤ B^L := by
    rw [← Finset.prod_filter]
    simp only [Finset.prod_const]
    apply Nat.pow_le_pow_right hB
    simpa using Finset.card_le_card (show d.primeFactors.filter (·<L) ⊆ range L from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have fac : (∏ p ∈ d.primeFactors, p^d.factorization p)=d := by
    exact Nat.prod_factorization_pow_eq_self hd.ne'
  rw [Nat.card_divisors hd.ne',←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ d.primeFactors, ((if p<L then B else 1)*p^(d.factorization p)) :=
      Finset.prod_le_prod' pe
    _ ≤ _ := by rw [Finset.prod_mul_distrib,fac]; exact Nat.mul_le_mul_right _ prodsmall

theorem strip {t c z : ℕ} (ht : 0<t) (h : t∣c*z) : t/t.gcd c ∣ z := by
  have he : c*z ≡ c*0 [MOD t] := by simpa using Nat.modEq_zero_iff_dvd.mpr h
  exact Nat.modEq_zero_iff_dvd.mp (he.cancel_left_div_gcd ht)

/- Label a root by its gcd with the first consecutive factor and its quotient interval. -/
theorem local_count {D M X : ℕ} (hd : 0<D) (hm : D.Coprime M) :
    ((range X).filter (fun j => D∣(1+M*(X+j))*(1+M*(X+j)+1))).card ≤ D.divisors.card*(X/D+1) := by
  classical
  let l (j:ℕ) := 1+M*(X+j)
  let g (j:ℕ) := D.gcd (l j)
  let V := (range X).filter fun j => D∣l j*(l j+1)
  change V.card≤_
  rw [←card_range (n:=X/D+1),←card_product]
  apply card_le_card_of_injOn (fun j => (g j,j/D))
  · intro j hj
    obtain ⟨hj,_⟩ := mem_filter.mp (show j∈V from hj)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd.ne'⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hj).le))⟩
  intro i hi j hj he
  have eg : g i=g j := congrArg Prod.fst he
  have eq : i/D=j/D := congrArg Prod.snd he
  have da (k:ℕ) : g k∣l k := Nat.gcd_dvd_right _ _
  have db (k:ℕ) (hk:k∈V) : D/g k∣l k+1 := strip hd (mem_filter.mp hk).2
  have hab : (g i).Coprime (D/g i) := Nat.Coprime.of_dvd_left (da i)
    (Nat.Coprime.of_dvd_right (db i hi) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)))
  have ma : l i ≡ l j [MOD g i] := (Nat.modEq_zero_iff_dvd.mpr (da i)).trans
    (Nat.modEq_zero_iff_dvd.mpr (eg ▸ da j)).symm
  have mb : l i ≡ l j [MOD D/g i] := Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr (db i hi)).trans (Nat.modEq_zero_iff_dvd.mpr (eg ▸ db j hj)).symm)
  have mm := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨ma,mb⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left D (l i))] at mm
  have mj := Nat.ModEq.add_left_cancel' X (Nat.ModEq.cancel_left_of_coprime hm (Nat.ModEq.add_left_cancel' 1 mm))
  have ri := Nat.div_add_mod i D
  have rj := Nat.div_add_mod j D
  change i%D=j%D at mj
  rw [eq,mj] at ri
  exact ri.symm.trans rj

theorem fixed_height {h Q f X : ℕ} (hh : 0<h) :
    let t := h*(h+1)
    let D := t/t.gcd (6*Q)
    let M := 12*f
    ((range X).filter (fun j => t∣3*Q*((1+M*(X+j))*(1+M*(X+j)+1)))).card ≤
      D.divisors.card*(X/D+1) := by
  classical
  dsimp only
  let t := h*(h+1)
  let D := t/t.gcd (6*Q)
  let M := 12*f
  let l (j:ℕ) := 1+M*(X+j)
  let L (j:ℕ) := 1+18*(f*(X+j))+72*(f*(X+j))^2
  let V := (range X).filter (fun j => t∣3*Q*(l j*(l j+1)))
  change V.card ≤ D.divisors.card*(X/D+1)
  have ht : 0<t := by dsimp [t]; positivity
  have hd : 0<D := Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ht)
  have split (j:ℕ) : l j*(l j+1)=2*L j := by dsimp [l,M,L]; ring
  have divides (j:ℕ) (hj:j∈V) : D∣L j := by
    have h := (mem_filter.mp hj).2
    rw [split] at h
    exact strip ht (by convert h using 1 <;> ring)
  by_cases neV : V.Nonempty
  · obtain ⟨a,ha⟩ := neV
    have ml : L a ≡ 1 [MOD 6*f] := by
      apply Nat.ModEq.symm
      apply Nat.modEq_of_dvd' (by dsimp [L]; omega)
      use 3*(X+a)+12*f*(X+a)^2
      dsimp [L]
      rw [show ∀ z w:ℕ,1+z+w-1=z+w by omega]
      ring
    have hc : (L a).Coprime (6*f) := Nat.coprime_of_mul_modEq_one 1 (by simpa using ml)
    have hc2 : (L a).Coprime 2 := Nat.Coprime.of_dvd_right (by use 3*f; ring) hc
    have hm : D.Coprime M := Nat.Coprime.of_dvd_left (divides a ha)
      (by simpa [M,show 12*f=2*(6*f) by ring] using hc2.mul_right hc)
    apply le_trans (Finset.card_le_card (t := (range X).filter (fun j => D∣l j*(l j+1))) ?_) (local_count hd hm)
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,by rw [split]; exact dvd_mul_of_dvd_right (divides j hj) _⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp neV]

def den (Q h : ℕ) : ℕ := h*(h+1)/(h*(h+1)).gcd (6*Q)
theorem den_bounds {Q h : ℕ} (hq : 0<Q) (hh : 0<h) :
    0<den Q h ∧ h^2≤6*Q*(den Q h) ∧ den Q h≤2*h^2 := by
  let t := h*(h+1)
  let g := t.gcd (6*Q)
  have ht : 0<t := by dsimp [t]; positivity
  have hgd : g∣t := Nat.gcd_dvd_left _ _
  have hg : g≤6*Q := Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)
  change 0<t/g ∧ h^2≤6*Q*(t/g) ∧ t/g≤2*h^2
  refine ⟨Nat.div_pos (Nat.le_of_dvd ht hgd) (Nat.gcd_pos_of_pos_left _ ht),?_,?_⟩
  · calc
      _ ≤ t := by dsimp [t]; nlinarith
      _ = g*(t/g) := (Nat.mul_div_cancel' hgd).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hg
  · exact (Nat.div_le_self _ _).trans (by dsimp [t]; nlinarith [Nat.le_mul_self h])

noncomputable def weight (Q h : ℕ) : ℝ := ((den Q h).divisors.card:ℝ)/(den Q h:ℝ)

/- The main terms of the congruence sieve are bounded by a convergent p-series. -/
theorem weight_sum {Q K : ℕ} (hq : 0<Q) (hk : 0<K)
    (bd : ∀ d : ℕ, 0<d → d.divisors.card^32≤K*d) : Summable (weight Q) := by
  let C : ℝ := Real.sqrt (2*K)*(6*Q)
  have hs : Summable (fun h:ℕ => C*(h:ℝ)^(-(3/2):ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1)).mul_left C
  apply Summable.of_nonneg_of_le (fun h => by dsimp [weight]; positivity) _ hs
  intro h
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [weight,den]
  let d := den Q h
  let v := d.divisors.card
  obtain ⟨hd,hl,hu⟩ := den_bounds hq hh
  have hv : v^4 ≤ v^32 := by
    by_cases hz : v=0
    · simp [hz]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  have hv4 : v^4≤K*(2*h^2) := hv.trans ((bd d hd).trans (Nat.mul_le_mul_left _ hu))
  have hv2 : v^2≤(2*K)*h := by
    by_contra! hn
    have hs := Nat.mul_self_lt_mul_self hn
    have hK : 1≤2*K := by omega
    have hK2 := Nat.mul_le_mul_right (h^2) (Nat.le_mul_self (2*K))
    nlinarith only [hs,hv4,hK2]
  have hvR : (v:ℝ) ≤ Real.sqrt (2*K)*Real.sqrt h := by
    rw [←Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hv2
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hlR : (h:ℝ)^2 ≤ (6*Q:ℝ)*d := by exact_mod_cast hl
  have pw : (h:ℝ)^(-(3/2):ℝ)*(h:ℝ)^2=Real.sqrt h := by
    rw [←Real.rpow_two,←Real.rpow_add hhR,show (-(3/2):ℝ)+2=1/2 by norm_num,Real.sqrt_eq_rpow]
  change (v:ℝ)/d ≤ C*(h:ℝ)^(-(3/2):ℝ)
  apply (div_le_iff₀ hdR).mpr
  apply (le_of_mul_le_mul_right (a:=(h:ℝ)^2) · (by positivity))
  calc
    _ ≤ (Real.sqrt (2*K)*Real.sqrt h)*((6*Q:ℝ)*d) := mul_le_mul hvR hlR (by positivity) (by positivity)
    _ = (C*(h:ℝ)^(-(3/2):ℝ)*d)*(h:ℝ)^2 := by dsimp [C]; rw [←pw]; ring

theorem tail_small {Q : ℕ} (hs : Summable (weight Q)) :
    ∃ H, 6*Q<H ∧ ∀ Y : ℕ, ∑ h ∈ Ioc H Y, weight Q h < 1/8 := by
  have hlim := hs.hasSum.tendsto_sum_nat
  have ev := hlim.eventually_const_lt (show (∑' h, weight Q h)-1/8 < ∑' h, weight Q h by linarith)
  obtain ⟨H,hh,hbig⟩ := (ev.and (eventually_gt_atTop (6*Q))).exists
  refine ⟨H,hbig,fun Y => ?_⟩
  have dis : Disjoint (range H) (Ioc H Y) := Finset.disjoint_left.mpr (fun x hx hy =>
    (mem_range.mp hx).asymm (mem_Ioc.mp hy).1)
  have htot := hs.sum_le_tsum (range H ∪ Ioc H Y) (fun x _ => by dsimp [weight]; positivity)
  rw [sum_union dis] at htot
  linarith

/- Sum the root counts over middle heights, retaining a separate bound for the rounding errors. -/
open Classical in
theorem medium_estimate {Q : ℕ} (hq : 0<Q) :
    ∃ H, 6*Q<H ∧ ∀ᶠ N : ℕ in atTop, 2*((range (N^8)).filter (fun j => ∃ h, H<h ∧ h≤N^7 ∧
      h*(h+1)∣3*Q*((1+12*(H+1).factorial*(N^8+j))*(1+12*(H+1).factorial*(N^8+j)+1)))).card < N^8 := by
  classical
  obtain ⟨K,hK,bd⟩ := divisor_estimate
  obtain ⟨H,hH,tail⟩ := tail_small (weight_sum hq hK bd)
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_gt_atTop (2*K*8^32+1)] with N hN
  have hn : 0<N := by omega
  let X := N^8
  let M := 12*(H+1).factorial
  let l (j:ℕ) := 1+M*(X+j)
  let V (h:ℕ) := (range X).filter (fun j => h*(h+1)∣3*Q*(l j*(l j+1)))
  let T := Ioc H (N^7)
  let U := (range X).filter (fun j => ∃ h, H<h ∧ h≤N^7 ∧ h*(h+1)∣3*Q*(l j*(l j+1)))
  change 2*U.card<X
  have incl : U ⊆ T.biUnion V := by
    intro j hj
    obtain ⟨hj,h,hl,hu,hd⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨h,mem_Ioc.mpr ⟨hl,hu⟩,mem_filter.mpr ⟨hj,hd⟩⟩
  have per (h:ℕ) (hh:h∈T) : ((V h).card:ℝ) ≤ (X:ℝ)*weight Q h+(N:ℝ)/8 := by
    let d := den Q h
    let v := d.divisors.card
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
    have hp : 0<h := by omega
    obtain ⟨hd,_,hup⟩ := den_bounds hq hp
    have base : (V h).card ≤ v*(X/d+1) := fixed_height (Q:=Q) (f:=(H+1).factorial) (X:=X) hp
    have hv : 8*v ≤ N := by
      by_contra! hc
      have lo := Nat.pow_lt_pow_left hc (by decide : 32≠0)
      have up : v^32 ≤ K*(2*(N^7)^2) := (bd d hd).trans (Nat.mul_le_mul_left K
        (hup.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))))
      have lim : 8^32*(K*(2*(N^7)^2)) < N^32 := calc
        _ = (2*K*8^32)*N^14 := by ring
        _ < N*N^14 := Nat.mul_lt_mul_of_pos_right ((Nat.le_succ _).trans_lt hN) (by positivity)
        _ = N^15 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
      rw [Nat.mul_pow] at lo
      exact (not_lt_of_ge (Nat.mul_le_mul_left (8^32) up)) (lim.trans lo)
    have hvR : (8:ℝ)*v≤N := by exact_mod_cast hv
    have hbR : ((V h).card:ℝ) ≤ (v:ℝ)*(((X/d:ℕ):ℝ)+1) := by exact_mod_cast base
    calc
      _ ≤ _ := hbR
      _ ≤ (v:ℝ)*((X:ℝ)/d+1) := mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le (le_refl (1:ℝ))) (by positivity)
      _ = (X:ℝ)*weight Q h+v := by change _= (X:ℝ)*((v:ℝ)/d)+v; ring
      _ ≤ _ := by linarith
  have cNat : U.card ≤ ∑ h ∈ T, (V h).card := (card_le_card incl).trans card_biUnion_le
  have cReal : (U.card:ℝ) ≤ ∑ h ∈ T, ((V h).card:ℝ) := by exact_mod_cast cNat
  have cT : T.card ≤ N^7 := by simp [T,Nat.card_Ioc]
  have cTR : (T.card:ℝ) ≤ (N:ℝ)^7 := by exact_mod_cast cT
  have hx : (0:ℝ)<X := by dsimp [X]; positivity
  have final : (U.card:ℝ)<(X:ℝ)/2 := calc
    _ ≤ ∑ h ∈ T, ((X:ℝ)*weight Q h+(N:ℝ)/8) := cReal.trans (sum_le_sum per)
    _ = (X:ℝ)*(∑ h ∈ T, weight Q h)+T.card*((N:ℝ)/8) := by rw [sum_add_distrib,←mul_sum]; simp
    _ < (X:ℝ)*(1/8)+(N:ℝ)^7*((N:ℝ)/8) := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (tail (N^7)) hx) (mul_le_mul_of_nonneg_right cTR (by positivity))
    _ ≤ _ := by dsimp [X]; push_cast; nlinarith only [show 0≤(N:ℝ)^8 by positivity]
  exact_mod_cast (show 2*(U.card:ℝ)<(X:ℝ) by linarith)

/- Two equal slopes on the same nondegenerate conic have identical numerators. -/
end RectangleSquareCounts

theorem OMA.solution : OMA.R_oeis_a379748_R1.H1 := by
  intro Q hq
  first
  | exact RectangleSquareCounts.medium_estimate hq
  | convert RectangleSquareCounts.medium_estimate hq using 0
