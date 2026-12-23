import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Two forced-donor branches for the thin 7933 family

Credit: @Stefan2git. The unitary-divisor product identity is imported from the
merged ancestor. Cancelling the nine prescribed simple odd components leaves
abundance 1073818813 / 2^30. Each other simple prime is 1 modulo 3. A simple
prime can divide at most one other component numerator, so reciprocal mass
along these chains is at most twice the mass of their roots. After accounting
for Mersenne roots and roots involving a repeated prime, the exact abundance
forces a root with nontrivial odd part dividing 223*607*7933 below one million.
A finite certificate leaves exactly 19423 and 63463. Removing the forced donor
from the abundance product raises the floor on other simple odd primes.
-/

open Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2

/-- A simple prime has only one available occurrence in the product of all
component numerators. Selecting one simple divisor from each nonroot
therefore gives an injection. Sum the one-step inequalities directly. -/
theorem root_charge (P R : Finset ℕ) (root : R ⊆ P) (parent : ℕ → ℕ)
    (inside : ∀ q ∈ P \ R, parent q ∈ P)
    (inject : Set.InjOn parent (↑(P \ R) : Set ℕ))
    (step : ∀ q ∈ P \ R, 2 * (1 / ((q:ℚ)-1)) ≤ 1 / ((parent q:ℚ)-1))
    (lower : ∀ q ∈ P, 1 < q) :
    (∑ q ∈ P, 1/((q:ℚ)-1)) ≤ 2 * ∑ q ∈ R, 1/((q:ℚ)-1) := by
  let w : ℕ → ℚ := fun q => 1 / ((q:ℚ)-1)
  have sub : (P \ R).image parent ⊆ P := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact inside q hq
  have oneStep : 2 * (∑ q ∈ P \ R, w q) ≤ ∑ q ∈ P, w q := calc
    _ = ∑ q ∈ P \ R, 2 * w q := Finset.mul_sum ..
    _ ≤ ∑ q ∈ P \ R, w (parent q) := sum_le_sum step
    _ = ∑ q ∈ (P \ R).image parent, w q := (sum_image inject).symm
    _ ≤ ∑ q ∈ P, w q := sum_le_sum_of_subset_of_nonneg sub (by
      intro q hq _
      have h : (1:ℚ)<q := by exact_mod_cast lower q hq
      dsimp [w]
      positivity)
  have split : (∑ q ∈ P \ R, w q) + (∑ q ∈ R,w q) = ∑ q ∈ P,w q :=
    sum_sdiff root
  change (∑ q ∈ P,w q) ≤ 2 * (∑ q ∈ R,w q)
  linarith

theorem half_charge {p q : ℕ} (hp : 1<p) (hq : 2*p≤q+1) :
    2 * (1 / ((q:ℚ)-1)) ≤ 1 / ((p:ℚ)-1) := by
  have h1 : (1:ℚ)<p := by exact_mod_cast hp
  have h2 : 2*(p:ℚ)≤q+1 := by exact_mod_cast hq
  have h3 : (0:ℚ)<q-1 := by linarith
  rw [mul_one_div, div_le_div_iff₀ h3 (by linarith)]
  linarith

theorem sum_le_prod_excess (S : Finset ℕ) (f : ℕ → ℚ) (h : ∀ z, 0≤f z) :
    1 + (∑ z ∈ S, f z) ≤ ∏ z ∈ S, (1+f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    rw [sum_insert fresh,prod_insert fresh]
    have := mul_nonneg (h a) (Finset.sum_nonneg fun z (_:z∈S) => h z)
    nlinarith [mul_le_mul_of_nonneg_left ih (by linarith [h a] : 0 ≤ 1+f a)]

theorem thin_sum (S : Finset ℕ)
    (thin : ∏ z ∈ S, (1 + 5/(z:ℚ)) ≤ 5001/5000) :
    (∑ z ∈ S, 1/(z:ℚ)) ≤ 1/25000 := by
  have h := (sum_le_prod_excess S (fun z => 5/(z:ℚ)) (by intro z; positivity)).trans thin
  have scale : (∑ z ∈ S, 5/(z:ℚ)) = 5*(∑ z ∈ S, 1/(z:ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro z hz
    ring
  rw [scale] at h
  linarith

/-- Divisor splitting as in @wtho704's Erdos1052Mersenne divisor-product
argument, with an arbitrary prime in place of 2. -/
private theorem split_prime {m p n : ℕ} (hp : p.Prime) (h : m ∣ p*n) :
    ∃ u, u ∣ n ∧ (m=u ∨ m=p*u) := by
  by_cases hd : p ∣ m
  · obtain ⟨u,rfl⟩ := hd
    exact ⟨u,Nat.dvd_of_mul_dvd_mul_left hp.pos h,Or.inr rfl⟩
  · exact ⟨m,(hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h,Or.inl rfl⟩

private def coreParts : Finset ℕ := {1,223,607,7933,135361,1769059,4815331,1073818813}

private theorem core_parts {m : ℕ} (hm : m ∣ 1073818813) : m ∈ coreParts := by
  obtain ⟨u,hu,h₁⟩ := split_prime (p:=223) (n:=607*(7933*1)) (by norm_num) hm
  obtain ⟨v,hv,h₂⟩ := split_prime (p:=607) (n:=7933*1) (by norm_num) hu
  obtain ⟨w,hw,h₃⟩ := split_prime (p:=7933) (n:=1) (by norm_num) hv
  have := Nat.dvd_one.mp hw
  subst w
  rcases h₃ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> rcases h₁ with rfl|rfl <;> decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
/-- A root with nontrivial odd part using only unspent core primes is
either one of two exceptional donors or exceeds one million. -/
theorem core_root_certificate {j m q : ℕ} (parts : m ∣ 1073818813) (largePart : 1 < m)
    (eqn : q+1=2^j*m) (lo : 13947≤q) (hi : q≤1000000) (mod3 : q%3=1) (hp : q.Prime) :
    q=19423 ∨ q=63463 := by
  have jlt : j<20 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hj
    have hmul : 2^j ≤ 2^j*m := Nat.le_mul_of_pos_right _ (by omega)
    norm_num at hpow
    omega
  let b : Fin 20 := ⟨j,jlt⟩
  have cert : ∀ m ∈ coreParts, ∀ b : Fin 20, let t := 2^(b:ℕ)*m-1; 1 < m → 13947≤t → t≤1000000 → t%3=1 → t=19423 ∨ t=63463 ∨ 5 ∣ t ∨ 11 ∣ t ∨ 13 ∣ t ∨ 17 ∣ t := by
    decide +kernel
  have hq : 2^(b:ℕ)*m-1=q := by dsimp [b]; omega
  have ok := cert m (core_parts parts) b
  dsimp only at ok
  rw [hq] at ok
  have elim {d : ℕ} (hd : d ∣ q) (pos : 1<d) (lt : d<q) : False := by
    rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega
  rcases ok largePart lo hi mod3 with h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  all_goals exact (elim h (by decide) (by omega)).elim

private def recip (n : ℕ) : ℚ := 1/(n:ℚ)

private theorem recip_pos (n : ℕ) : 0 ≤ recip n := by unfold recip; positivity


private theorem weighted_cover {α β : Type*} [DecidableEq β]
    (T : Finset α) (V : Finset β) (f : α → ℚ) (w : β → ℚ) (decode : β → α)
    (pos : ∀ v, 0 ≤ w v)
    (existsCode : ∀ n ∈ T, ∃ v ∈ V, n=decode v ∧ f n ≤ w v) :
    (∑ n ∈ T,f n) ≤ ∑ v ∈ V,w v := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨n₀,hn₀⟩ := hT
    let enc (n : α) := if hn : n∈T then (existsCode n hn).choose else (existsCode n₀ hn₀).choose
    have spec (n : α) (hn : n∈T) : enc n∈V ∧ n=decode (enc n) ∧ f n ≤ w (enc n) := by
      simpa [enc,hn] using (existsCode n hn).choose_spec
    have inj : Set.InjOn enc (↑T : Set α) := fun x hx y hy he =>
      (spec x hx).2.1.trans ((congrArg decode he).trans (spec y hy).2.1.symm)
    have sub : T.image enc ⊆ V := by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
      exact (spec n hn).1
    calc
      _ ≤ ∑ n ∈ T,w (enc n) := sum_le_sum fun n hn => (spec n hn).2.2
      _ = ∑ v ∈ T.image enc,w v := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => pos v)
  · rw [not_nonempty_iff_eq_empty.mp hT,sum_empty]
    exact sum_nonneg fun v _ => pos v

/-- The input factorizations need not be unique. -/
theorem product_cover (T A B : Finset ℕ)
    (cover : ∀ n ∈ T, ∃ a ∈ A, ∃ b ∈ B, n=a*b) :
    (∑ n ∈ T, recip n) ≤ (∑ a ∈ A, recip a) * (∑ b ∈ B, recip b) := by
  rw [sum_mul_sum,← sum_product']
  apply weighted_cover T (A ×ˢ B) _ _ (fun v => v.1*v.2)
    (fun v => mul_nonneg (recip_pos _) (recip_pos _))
  intro n hn
  obtain ⟨a,ha,b,hb,rfl⟩ := cover n hn
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl,by simp [recip,mul_comm]⟩

/-- A finite set of S-smooth numbers closed under removal of one factor:
its reciprocal mass away from 1 is bounded uniformly in the cutoff. -/
theorem smooth_mass (H S : Finset ℕ) (one : 1∈H)
    (peel : ∀ n ∈ H.erase 1, ∃ z ∈ S, ∃ b ∈ H, n=z*b)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) :
    (∑ n ∈ H.erase 1, recip n) ≤ 1/24999 := by
  have h := product_cover (H.erase 1) S H peel
  have hs := thin_sum S thin
  change (∑ z ∈ S, recip z) ≤ 1/25000 at hs
  have nonneg : 0 ≤ ∑ n ∈ H, recip n := sum_nonneg (fun n _ => recip_pos _)
  have hbound := h.trans (mul_le_mul_of_nonneg_right hs nonneg)
  have split := add_sum_erase H recip one
  have h1 : recip 1 = 1 := by norm_num [recip]
  rw [h1] at split
  linarith

private def smoothBox (S : Finset ℕ) (B : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun n => n.primeFactors ⊆ S)

theorem smooth_box_mass (S : Finset ℕ) (B : ℕ) (bound : 1≤B)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) :
    (∑ n ∈ (smoothBox S B).erase 1, recip n) ≤ 1/24999 := by
  apply smooth_mass _ S (by simp [smoothBox,bound]) _ thin
  intro n hn
  obtain ⟨hne,hmem⟩ := mem_erase.mp hn
  obtain ⟨hnB,hsub⟩ := mem_filter.mp hmem
  obtain ⟨hp,hB⟩ := mem_Icc.mp hnB
  obtain ⟨p,hpr,hdiv⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨b,he⟩ := hdiv
  have bn : b≠0 := by rintro rfl; simp at he; omega
  have pb : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,⟨b,he⟩,by omega⟩
  have bd : b ∣ n := he ▸ dvd_mul_left b p
  refine ⟨p,hsub pb,b,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd hp bd).trans hB⟩,?_⟩,he⟩
  intro r hr
  obtain ⟨hrr,hrb,_⟩ := Nat.mem_primeFactors.mp hr
  exact hsub (Nat.mem_primeFactors.mpr ⟨hrr,hrb.trans bd,by omega⟩)


private def oddParts (S : Finset ℕ) (B : ℕ) : Finset ℕ :=
  (coreParts ×ˢ (smoothBox S B).erase 1).image (fun v => v.1*v.2)

private def coreSum : ℚ := (1+1/223)*(1+1/607)*(1+1/7933)

theorem odd_parts_mass (S : Finset ℕ) (B : ℕ) (large : 65537 ≤ B)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) :
    (∑ m ∈ oddParts S B, recip m) ≤ coreSum/24999 := by
  have cover : ∀ m ∈ oddParts S B, ∃ a ∈ coreParts, ∃ b ∈ (smoothBox S B).erase 1, m=a*b := by
    intro m hm
    obtain ⟨⟨a,b⟩,hv,rfl⟩ := mem_image.mp hm
    exact ⟨a,(mem_product.mp hv).1,b,(mem_product.mp hv).2,rfl⟩
  have h := product_cover _ _ _ cover
  have hval : (∑ m ∈ coreParts, recip m) = coreSum := by norm_num [coreParts,recip,coreSum]
  rw [hval] at h
  have pos : 0 ≤ coreSum := by norm_num [coreSum]
  have h2 := smooth_box_mass S B (by omega) thin
  exact h.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h2 pos)

private theorem mandatory_part (S : Finset ℕ) (B : ℕ) (large : 65537≤B) (forced : 65537∈S) :
    65537 ∈ oddParts S B := by
  have prime : Nat.Prime 65537 := by norm_num
  have h : 65537 ∈ (smoothBox S B).erase 1 := by
    apply mem_erase.mpr
    refine ⟨by decide,mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,large⟩,?_⟩⟩
    simpa [prime.primeFactors] using forced
  exact mem_image.mpr ⟨(1,65537),mem_product.mpr ⟨by decide,h⟩,by simp⟩

private theorem geom_four (D : ℕ) :
    (∑ t ∈ range D,(1/4 : ℚ)^t) ≤ 4/3 := by
  have eq : (∑ t ∈ range D,(1/4 : ℚ)^t) = (4/3)*(1-(1/4:ℚ)^D) := by
    induction D with
    | zero => norm_num
    | succ D ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [eq]
  have hp : 0 ≤ (1/4:ℚ)^D := by positivity
  linarith

private def stride (m : ℕ) := if m%3=2 then 2 else 1
private def coeff (m : ℕ) : ℚ := recip m * if m=65537 then 1/4 else 1/2

private theorem exp_form {q m j : ℕ} (hp : 0<j) (eq : q+1=2^j*m) (md : q%3=1) :
    ∃ t, j=2*t+stride m := by
  have mq : (2^j*m)%3=2 := by rw [← eq,Nat.add_mod,md]
  obtain ⟨t,hj | hj⟩ := Nat.even_or_odd' j
  · rw [hj,pow_mul,Nat.mul_mod] at mq
    have h : (2^2)^t % 3 = 1 := by
      have e : (2^2:ℕ) ≡ 1 [MOD 3] := by decide
      simpa [Nat.ModEq] using e.pow t
    rw [h,one_mul,Nat.mod_mod] at mq
    exact ⟨t-1,by rw [hj,stride,if_pos mq]; omega⟩
  · rw [hj,pow_succ,pow_mul,Nat.mul_mod] at mq
    have h : ((2^2)^t*2)%3=2 := by
      have e : (2^2:ℕ) ≡ 1 [MOD 3] := by decide
      simpa [Nat.ModEq] using (e.pow t).mul_right 2
    rw [h] at mq
    have ne : m%3≠2 := by intro he; rw [he] at mq; contradiction
    exact ⟨t,by rw [hj,stride,if_neg ne]⟩


private theorem coeff_nonneg (m : ℕ) : 0 ≤ coeff m := by
  unfold coeff
  split <;> exact mul_nonneg (recip_pos _) (by norm_num)

private theorem reciprocal_code {q m t : ℕ} (form : q+1=2^(2*t+stride m)*m) :
    recip (q+1) ≤ coeff m * (1/4:ℚ)^t := by
  have one_two : (2:ℚ)⁻¹ = 1/2 := by norm_num
  have four : ((2:ℚ)^2)⁻¹ = 1/4 := by norm_num
  have base : recip (q+1) = recip m * (2:ℚ)⁻¹ ^ (stride m) * (1/4:ℚ)^t := by
    rw [form]
    simp only [recip,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,pow_add,pow_mul,
      mul_inv_rev,←inv_pow,four]
    ring
  rw [base]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold coeff
  apply mul_le_mul_of_nonneg_left _ (recip_pos _)
  by_cases mandatory : m=65537
  · subst m
    norm_num [stride]
  · rw [if_neg mandatory]
    unfold stride
    split <;> norm_num

private theorem coeff_sum (M : Finset ℕ) (forced : 65537∈M) :
    (∑ m ∈ M,coeff m) = (1/2)*(∑ m ∈ M, recip m) - 1/(4*65537) := by
  have scale : (∑ m ∈ M.erase 65537,coeff m) = (1/2)*∑ m ∈ M.erase 65537,recip m := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    simp [coeff,(mem_erase.mp hm).1,mul_comm]
  rw [← add_sum_erase M coeff forced,← add_sum_erase M recip forced,scale]
  norm_num [coeff,recip]
  ring

/-- Weighted parity-sensitive cover for the odd parts involving at least one
repeated prime. Membership in the cover does not require that any root
actually use the mandatory prime. -/
theorem smooth_root_charge (T S : Finset ℕ) (B : ℕ) (large : 65537≤B) (forced : 65537∈S)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (cover : ∀ q ∈ T, 13947≤q ∧ q%3=1 ∧ ∃ m ∈ oddParts S B, ∃ j>0, q+1=2^j*m) :
    (∑ q ∈ T,1/((q:ℚ)-1)) ≤ (13947/13945)*((2/3)*coreSum/24999-1/(3*65537)) := by
  let M := oddParts S B
  let D := T.sup id + 2
  let w (v : ℕ × ℕ) := coeff v.1 * (1/4:ℚ)^v.2
  let dec (v : ℕ × ℕ) := 2^(2*v.2 + stride v.1)*v.1-1
  have eu : (∑ q ∈ T,recip (q+1)) ≤ ∑ v ∈ M ×ˢ range D, w v := by
    apply weighted_cover T _ _ w dec (fun v => mul_nonneg (coeff_nonneg _) (by positivity))
    intro q hq
    obtain ⟨_,mod3,m,hm,j,hj,form⟩ := cover q hq
    obtain ⟨t,ht⟩ := exp_form hj form mod3
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [z,mul_zero] at form
      omega
    have grow := Nat.lt_two_pow_self (n:=j)
    have powle : 2^j ≤ 2^j*m := Nat.le_mul_of_pos_right _ mp
    have maxq : q ≤ T.sup id := Finset.le_sup (f:=id) hq
    have td : t<D := by dsimp only [D]; omega
    refine ⟨(m,t),mem_product.mpr ⟨hm,mem_range.mpr td⟩,?_,?_⟩
    · dsimp [dec]; rw [←ht,←form]; omega
    · exact reciprocal_code (ht ▸ form)
  have split : (∑ v ∈ M ×ˢ range D, w v) = (∑ m ∈ M,coeff m)*(∑ t ∈ range D,(1/4:ℚ)^t) := by
    rw [sum_product,sum_mul_sum]
  have cpos : 0 ≤ ∑ m ∈ M, coeff m := sum_nonneg fun m _ => coeff_nonneg _
  have hrough := (eu.trans_eq split).trans (mul_le_mul_of_nonneg_left (geom_four D) cpos)
  rw [coeff_sum M (mandatory_part S B large forced)] at hrough
  have hm := odd_parts_mass S B large thin
  change (∑ m ∈ M,recip m) ≤ coreSum/24999 at hm
  have target : (∑ q ∈ T,recip (q+1)) ≤ (2/3)*coreSum/24999-1/(3*65537) := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left target (by norm_num : 0 ≤ (13947/13945:ℚ)))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have lo : (13947:ℚ)≤q := by exact_mod_cast (cover q hq).1
  simp only [recip,Nat.cast_add,Nat.cast_one]
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith


private theorem mersenne_shape {q j : ℕ} (lo : 13947≤q) (hp : q.Prime)
    (mod3 : q%3=1) (form : q+1=2^j) : j=17 ∨ ∃ t, j=19+2*t := by
  have hj : 0<j := by by_contra! h; interval_cases j; norm_num at form; omega
  obtain ⟨u,hu⟩ := exp_form (m:=1) hj (by simpa using form) mod3
  norm_num [stride] at hu
  have high : 13<j := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num at small
    omega
  have ne : j≠15 := by
    rintro rfl
    have qval : q=32767 := by norm_num at form; omega
    subst q
    have h := (Nat.dvd_prime hp).mp (show 7 ∣ 32767 by decide)
    omega
  by_cases eq : j=17
  · exact Or.inl eq
  · exact Or.inr ⟨u-9,by omega⟩

theorem mersenne_charge (T : Finset ℕ)
    (cover : ∀ q ∈ T, 13947≤q ∧ q.Prime ∧ q%3=1 ∧ ∃ j, q+1=2^j) :
    (∑ q ∈ T,1/((q:ℚ)-1)) ≤ 1/(2^17-2)+(4/3)/(2^19-2) := by
  let D := T.sup id + 2
  let w : ℕ → ℚ
    | 0 => 1/(2^17-2)
    | t+1 => (1/(2^19-2))*(1/4)^t
  let dec : ℕ → ℕ
    | 0 => 2^17-1
    | t+1 => 2^(19+2*t)-1
  have bound : (∑ q ∈ T,1/((q:ℚ)-1)) ≤ ∑ t ∈ range (D+1),w t := by
    apply weighted_cover _ _ _ w dec
    · intro v
      cases v <;> dsimp [w] <;> positivity
    intro q hq
    obtain ⟨lo,pr,md,j,form⟩ := cover q hq
    rcases mersenne_shape lo pr md form with eq|⟨t,eq⟩
    · subst j
      have shape : q=131071 := by norm_num at form; omega
      subst q
      exact ⟨0,mem_range.mpr (by omega),by decide,by norm_num [w]⟩
    · subst j
      have maxq : q ≤ T.sup id := Finset.le_sup (f:=id) hq
      have grow := Nat.lt_two_pow_self (n:=19+2*t)
      have tD : t+1<D+1 := by dsimp only [D]; omega
      refine ⟨t+1,mem_range.mpr tD,by dsimp [dec]; omega,?_⟩
      have formQ : (q:ℚ)+1=(2:ℚ)^19*4^t := by
        have orig : (q:ℚ)+1=2^(19+2*t) := by exact_mod_cast form
        norm_num [pow_add,pow_mul] at orig ⊢
        exact orig
      have pos : (1:ℚ) ≤ 4^t := one_le_pow₀ (by norm_num)
      have den : (0:ℚ)<q-1 := sub_pos.mpr (by exact_mod_cast (show 1<q by omega))
      change 1/((q:ℚ)-1) ≤ (1/(2^19-2))*(1/4:ℚ)^t
      rw [one_div (4:ℚ),inv_pow,← one_div,one_div_mul_one_div]
      apply one_div_le_one_div_of_le (mul_pos (by norm_num) (by positivity))
      linarith
  have sumEq : (∑ i ∈ range (D+1),w i) = (1/(2^19-2))*(∑ t ∈ range D,(1/4:ℚ)^t)+1/(2^17-2) := by
    rw [sum_range_succ',mul_sum]
  rw [sumEq] at bound
  have g := mul_le_mul_of_nonneg_left (geom_four D) (by norm_num : 0 ≤ (1:ℚ)/(2^19-2))
  linarith

theorem core_charge (T : Finset ℕ) (count : T.card ≤ 3)
    (cover : ∀ q ∈ T, 13947 ≤ q ∧ q%3=1 ∧ q.Prime ∧ ∃ j m, m ∣ 1073818813 ∧ 1 < m ∧ q+1=2^j*m)
    (exc : ∀ q ∈ T, q≠19423 ∧ q≠63463) :
    (∑ q ∈ T,1/((q:ℚ)-1)) ≤ 3/999999 := by
  have h : (∑ q ∈ T,1/((q:ℚ)-1)) ≤ ∑ _q ∈ T,(1/999999:ℚ) := by
    apply sum_le_sum
    intro q hq
    obtain ⟨lo,md,pr,j,m,hm,big,eq⟩ := cover q hq
    have excl := exc q hq
    have lower : 1000000<q := by
      by_contra! small
      rcases core_root_certificate hm big eq lo small md pr with ha|hb <;> omega
    have rat : (1000000:ℚ)<q := by exact_mod_cast lower
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have c : (T.card:ℚ) ≤ 3 := by exact_mod_cast count
  simp only [sum_const,nsmul_eq_mul] at h
  linarith


private theorem union_bound (U V : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ U ∪ V, 0≤w q) :
    (∑ q ∈ U ∪ V,w q) ≤ (∑ q ∈ U,w q) + ∑ q ∈ V,w q := by
  have hi : (∑ q ∈ U ∪ V,w q)+(∑ q ∈ U ∩ V,w q)=(∑ q ∈ U,w q)+(∑ q ∈ V,w q) := sum_union_inter
  have hn : 0≤∑ q ∈ U ∩ V,w q := sum_nonneg fun q hq => hw q (mem_union_left _ (mem_inter.mp hq).1)
  linarith

private theorem product_deficit {α : Type*} (T : Finset α) (w : α → ℚ)
    (hw : ∀ q, 0≤w q) :
    (1-(∑ q ∈ T,w q))*(∏ q ∈ T,(1+w q))≤1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T fresh ih =>
    rw [sum_insert fresh,prod_insert fresh,←mul_assoc]
    have sumpos : 0≤∑ q ∈ T,w q := sum_nonneg fun q _ => hw q
    have prodpos : 0≤∏ q ∈ T,(1+w q) := prod_nonneg fun q _ => by linarith [hw q]
    have le : (1-(w a+∑ q ∈ T,w q))*(1+w a) ≤ 1-∑ q ∈ T,w q := by
      nlinarith [sq_nonneg (w a),mul_nonneg (hw a) sumpos]
    exact (mul_le_mul_of_nonneg_right le prodpos).trans ih

theorem repeated_mass (S : Finset ℕ) (e : ℕ → ℕ)
    (support : ∀ z ∈ S,25000≤z ∧ 2≤e z)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) :
    (∑ z ∈ S,recip (z^(e z))) ≤ 1/625000000 := by
  have h : (∑ z ∈ S,recip (z^(e z))) ≤ (1/25000)*∑ z ∈ S,recip z := by
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨size,ex⟩ := support z hz
    have pc := Nat.pow_le_pow_right (by omega : 0<z) ex
    have mass : 25000*z ≤ z^(e z) := (calc
      25000*z ≤ z*z := Nat.mul_le_mul_right _ size
      _ = z^2 := by ring).trans pc
    have hz' : (0:ℚ)<z := by exact_mod_cast (show 0<z by omega)
    unfold recip
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast mass)
  have hs := thin_sum S thin
  change (∑ z ∈ S,recip z) ≤ 1/25000 at hs
  linarith

private def rootCost (q : ℕ) : ℚ := 1/((q:ℚ)-1)
private def smoothCap : ℚ := (13947/13945)*((2/3)*coreSum/24999-1/(3*65537))
private def merCap : ℚ := 1/(2^17-2)+(4/3)/(2^19-2)
private def cap : ℚ := 2*(smoothCap+merCap+3/999999)+1/625000000+1/2^80

/-- Under the three root estimates, exact residual abundance is impossible.
All prime powers are indexed separately even if their numerical values
were allowed to repeat. -/
theorem incompatible (P R Z M C S : Finset ℕ) (a : ℕ) (e : ℕ → ℕ)
    (allRoots : R ⊆ (Z ∪ M) ∪ C) (odd_pos : ∀ q ∈ (Z∪M)∪C,0<q)
    (charge : (∑ q ∈ P,rootCost q) ≤ 2*(∑ q ∈ R,rootCost q))
    (zcap : (∑ q ∈ Z,rootCost q) ≤ smoothCap) (mcap : (∑ q ∈ M,rootCost q) ≤ merCap)
    (ccap : (∑ q ∈ C,rootCost q) ≤ 3/999999)
    (positive : ∀ q ∈ P,1<q) (repcap : (∑ z ∈ S,recip (z^(e z))) ≤ 1/625000000)
    (a80 : 80≤a)
    (balance : (1+recip (2^a))*(∏ q ∈ P,(1+recip q))*(∏ z ∈ S,(1+recip (z^(e z)))) =
      1073818813/1073741824) : False := by
  have nonneg (q : ℕ) (hq : q≠0) : 0≤rootCost q := by
    have lo : (1:ℚ)≤q := by exact_mod_cast (show 1≤q by omega)
    exact div_nonneg (by norm_num) (by linarith)
  have sumroot := sum_le_sum_of_subset_of_nonneg (f:=rootCost) allRoots (fun q hq _ => nonneg q (odd_pos q hq).ne')
  have u := union_bound (Z∪M) C rootCost (fun q hq => nonneg q (odd_pos q hq).ne')
  have v := union_bound Z M rootCost (fun q hq => nonneg q (odd_pos q (mem_union_left _ hq)).ne')
  have simple : (∑ q ∈ P,recip q) ≤ 2*(smoothCap+merCap+3/999999) := by
    have less : (∑ q ∈ P,recip q) ≤ ∑ q ∈ P,rootCost q := by
      apply sum_le_sum
      intro q hq
      have lo : (1:ℚ)<q := by exact_mod_cast positive q hq
      exact one_div_le_one_div_of_le (by linarith : (0:ℚ)<q-1) (by linarith)
    linarith
  let T : Finset (Option (ℕ ⊕ ℕ)) := insert none
      ((P.image (fun q => some (Sum.inl q))) ∪ (S.image (fun z => some (Sum.inr z))))
  let wt : Option (ℕ ⊕ ℕ) → ℚ
    | none => recip (2^a)
    | some (Sum.inl q) => recip q
    | some (Sum.inr z) => recip (z^(e z))
  have ds : Disjoint (P.image (fun q => (some (Sum.inl q) : Option (ℕ ⊕ ℕ))))
      (S.image (fun z => some (Sum.inr z))) := by
    apply disjoint_left.mpr
    simp
  have no : none ∉ (P.image (fun q => (some (Sum.inl q) : Option (ℕ ⊕ ℕ)))) ∪
      (S.image (fun z => some (Sum.inr z))) := by simp
  have wtpos (x) : 0≤wt x := by
    rcases x with _|x
    · exact recip_pos _
    · rcases x with q|z <;> exact recip_pos _
  have ss : (∑ x ∈ T,wt x) = recip (2^a) + ((∑ q ∈ P,recip q)+(∑ z ∈ S,recip (z^(e z)))) := by
    simp [T,sum_insert no,sum_union ds,sum_image,wt]
  have ps : (∏ x ∈ T,(1+wt x)) = 1073818813/1073741824 := by
    simpa [T,prod_insert no,prod_union ds,prod_image,wt,mul_assoc] using balance
  have bound := product_deficit T wt wtpos
  rw [ss,ps] at bound
  have ac : recip (2^a) ≤ 1/2^80 := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) a80
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh)
  have sumcap : recip (2^a) + ((∑ q ∈ P,recip q)+(∑ z ∈ S,recip (z^(e z)))) ≤ cap := by
    dsimp [cap]
    linarith
  have incompatible : (1-cap)*(1073818813/1073741824)>1 := by
    norm_num [cap,smoothCap,coreSum,merCap]
  linarith


/-- If p occurs to exponent at most one in n, at most one distinct simple
component can spend that occurrence in its numerator. -/
theorem unique_supplier {p n x y : ℕ} (T : Finset ℕ) (hp : p.Prime) (odd : p≠2)
    (once : ¬p^2∣n) (all : (∏ q ∈ T,(q+1)) ∣ 2*n)
    (hx : x∈T) (hy : y∈T) (px : p∣x+1) (py : p∣y+1) : x=y := by
  by_contra ne
  have sub : ({x,y}:Finset ℕ) ⊆ T := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl <;> assumption
  have pair := Finset.prod_dvd_prod_of_subset ({x,y}:Finset ℕ) T (fun q => q+1) sub
  have pair' : (x+1)*(y+1) ∣ 2*n := by simpa [ne] using pair.trans all
  have two : p^2∣2*n := by simpa [pow_two] using (Nat.mul_dvd_mul px py).trans pair'
  have cop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun hd => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  exact once ((cop.pow_left 2).dvd_of_dvd_mul_left two)

/-- Assign every nonroot one of its simple divisors. -/
theorem charge_from_product {n : ℕ} (P R : Finset ℕ) (sub : R ⊆ P)
    (conditions : ∀ p ∈ P,p.Prime ∧ p≠2 ∧ ¬p^2∣n)
    (shift : (∏ q ∈ P,(q+1)) ∣ 2*n)
    (parents : ∀ q ∈ P \ R, ∃ p ∈ P, p∣q+1 ∧ 2*p≤q+1) :
    (∑ q ∈ P,rootCost q) ≤ 2*(∑ q ∈ R,rootCost q) := by
  classical
  let chooseP (q : ℕ) := if h : q∈P \ R then (parents q h).choose else 0
  have spec (q : ℕ) (h : q∈P \ R) : chooseP q∈P ∧ chooseP q∣q+1 ∧ 2*chooseP q≤q+1 := by
    simpa only [chooseP,dif_pos h] using (parents q h).choose_spec
  apply root_charge P R sub chooseP (fun q hq => (spec q hq).1)
  · intro x hx y hy he
    obtain ⟨pr,odd,once⟩ := conditions _ (spec x hx).1
    exact unique_supplier P pr odd once shift (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      (spec x hx).2.1 (he ▸ (spec y hy).2.1)
  · intro q hq
    exact half_charge (conditions _ (spec q hq).1).1.one_lt (spec q hq).2.2
  · exact fun q hq => (conditions _ hq).1.one_lt


private def core : Finset ℕ := {3,5,7,19,31,223,607,3967,7933}
private def num (P S : Finset ℕ) (a : ℕ) (e : ℕ → ℕ) :=
  (1+2^a)*(∏ q ∈ P,(1+q))*(∏ z ∈ S,(1+z^(e z)))
private def den (P S : Finset ℕ) (a : ℕ) (e : ℕ → ℕ) :=
  2^a*(∏ q ∈ P,q)*(∏ z ∈ S,z^(e z))

private theorem reduced_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P S : Finset ℕ)
    (a : ℕ) (e2 : n.factorization 2=a)
    (split : n.primeFactors = insert 2 ((core ∪ P) ∪ S)) (h2 : 2∉((core∪P)∪S))
    (dis1 : Disjoint core P) (dis2 : Disjoint (core∪P) S)
    (once : ∀ q ∈ core∪P,n.factorization q=1) :
    2^30*num P S a n.factorization = 1073818813*den P S a n.factorization := by
  have products (f : ℕ → ℕ) :
      (∏ q ∈ n.primeFactors,f (q^(n.factorization q))) =
        f (2^a)*(((∏ q ∈ core,f q)*(∏ q ∈ P,f q))*(∏ z ∈ S,f (z^(n.factorization z)))) := by
    rw [split,prod_insert h2,prod_union dis2,prod_union dis1,e2]
    have part (T : Finset ℕ) (sub : T ⊆ core∪P) :
        (∏ q ∈ T,f (q^(n.factorization q)))=∏ q ∈ T,f q := by
      apply prod_congr rfl
      intro q hq
      rw [once q (sub hq),pow_one]
    rw [part core subset_union_left,part P subset_union_right]
  have perm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have full := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hn.2.ne'
  have left := products (fun u => 1+u)
  have right := products id
  simp only [id_eq] at right
  have raw := (left.symm.trans perm).trans (congrArg (fun t : ℕ => 2*t) (full.symm.trans right))
  have c1 : (∏ q ∈ core,(1+q))=526861737677291520 := by decide
  have c2 : (∏ q ∈ core,q)=263449757251770495 := by decide
  rw [c1,c2] at raw
  dsimp only [num,den]
  nlinarith only [raw]

private theorem rational_identity (P S : Finset ℕ) (a : ℕ) (e : ℕ → ℕ)
    (posP : ∀ p ∈ P, 0<p) (posS : ∀ z ∈ S, 0<z)
    (eq : 2^30*num P S a e = 1073818813*den P S a e) :
    (1+recip (2^a))*(∏ q ∈ P,(1+recip q))*(∏ z ∈ S,(1+recip (z^e z))) =
      1073818813/1073741824 := by
  have pair (T : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ x ∈ T,0<f x) :
      (∏ x ∈ T,(1+recip (f x)))*(∏ x ∈ T,((f x:ℕ):ℚ)) =
        ∏ x ∈ T,(1+((f x:ℕ):ℚ)) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro x hx
    have nz : ((f x:ℕ):ℚ)≠0 := by exact_mod_cast (pos x hx).ne'
    unfold recip
    field_simp
    ring
  have pp := pair P id posP
  simp only [id_eq] at pp
  have ss := pair S (fun z => z^e z) (fun z hz => pow_pos (posS z hz) _)
  let denQ : ℚ := (den P S a e:ℕ)
  have denPos : 0 < den P S a e := mul_pos (mul_pos (pow_pos (by decide) _) (prod_pos posP))
    (prod_pos (fun z hz => pow_pos (posS z hz) _))
  have denNZ : denQ≠0 := by dsimp only [denQ]; exact_mod_cast denPos.ne'
  have aNZ : ((2^a:ℕ):ℚ)≠0 := by positivity
  have dy : (1+recip (2^a))*((2^a:ℕ):ℚ) = 1+((2^a:ℕ):ℚ) := by
    unfold recip
    field_simp
    ring
  have mulEq : ((1+recip (2^a))*(∏ q ∈ P,(1+recip q))*(∏ z ∈ S,(1+recip (z^e z)))) *
      denQ = (num P S a e:ℕ) := by
    dsimp only [denQ,den,num]
    push_cast
    push_cast at dy ss
    rw [←dy,←pp,←ss]
    ring
  apply mul_right_cancel₀ denNZ
  rw [mulEq]
  change (num P S a e : ℚ) = 1073818813/1073741824*(den P S a e:ℚ)
  have eqQ : (2:ℚ)^30*(num P S a e:ℚ) = 1073818813*(den P S a e:ℚ) := by exact_mod_cast eq
  linarith


private def outside (n : ℕ) (S : Finset ℕ) := n.primeFactors \ insert 2 (core∪S)

private structure Branch (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  repeats : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n
  size : ∀ z ∈ S,25000≤z
  donors : ∀ p ∈ core,p∣n
  exponent : 80≤padicValNat 2 n

private theorem core_info {q : ℕ} (hq : q∈core) : q.Prime ∧ q≠2 ∧ q<25000 := by
  simp only [core,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private theorem outside_info {n q : ℕ} {S : Finset ℕ} (_h : Branch n S) (hq : q∈outside n S) :
    q.Prime ∧ q≠2 ∧ q∣n ∧ q∉core ∧ q∉S := by
  obtain ⟨hn,avoid⟩ := mem_sdiff.mp hq
  obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hn
  simp only [mem_insert,mem_union,not_or] at avoid
  exact ⟨pr,avoid.1,div,avoid.2.1,avoid.2.2⟩

private theorem simple_info {n q : ℕ} {S : Finset ℕ} (h : Branch n S) (hq : q∈core∪outside n S) :
    q.Prime ∧ q≠2 ∧ q∣n ∧ ¬q^2 ∣ n ∧ n.factorization q=1 := by
  have base : q.Prime ∧ q≠2 ∧ q∣n ∧ q∉S := by
    rcases mem_union.mp hq with hc|hx
    · obtain ⟨pr,ne,small⟩ := core_info hc
      exact ⟨pr,ne,h.donors q hc,fun hz => (Nat.not_le_of_gt small) (h.size q hz)⟩
    · obtain ⟨pr,ne,dv,_,ns⟩ := outside_info h hx
      exact ⟨pr,ne,dv,ns⟩
  obtain ⟨pr,ne,dv,ns⟩ := base
  have once : ¬q^2∣n := fun sq => ns ((h.repeats q).mpr ⟨pr,ne,sq⟩)
  have one := pr.factorization_pos_of_dvd h.perfect.2.ne' dv
  have two := pr.pow_dvd_iff_le_factorization (k:=2) h.perfect.2.ne'
  exact ⟨pr,ne,dv,once,by omega⟩

private theorem branch_identity {n : ℕ} {S : Finset ℕ} (h : Branch n S) :
    let P := outside n S
    let a := padicValNat 2 n
    2^30*num P S a n.factorization = 1073818813*den P S a n.factorization := by
  let P := outside n S
  have h0 := h.perfect.2.ne'
  have e2 := Nat.factorization_def n Nat.prime_two
  have two : 2∈n.primeFactors := by
    have power := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) h0).mpr
      (by rw [e2]; have := h.exponent; omega)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by simpa using power,h0⟩
  have ssub : S ⊆ n.primeFactors := by
    intro z hz
    obtain ⟨pr,_,sq⟩ := (h.repeats z).mp hz
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self z (by decide : 2≠0)).trans sq,h0⟩
  have ksub : core ⊆ n.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(core_info hq).1,h.donors q hq,h0⟩
  have split : n.primeFactors=insert 2 ((core∪P)∪S) := by
    ext q
    simp only [P,outside,mem_insert,mem_sdiff,mem_union]
    constructor
    · intro qn
      tauto
    · rintro (rfl|((hk|hx)|hs))
      · exact two
      · exact ksub hk
      · exact hx.1
      · exact ssub hs
  have not2 : 2∉(core∪P)∪S := by
    intro hm
    rcases mem_union.mp hm with hx|hz
    · exact (simple_info h hx).2.1 rfl
    · exact ((h.repeats 2).mp hz).2.1 rfl
  have d1 : Disjoint core P := disjoint_left.mpr (fun q hc hx => (outside_info h hx).2.2.2.1 hc)
  have d2 : Disjoint (core∪P) S := disjoint_left.mpr (fun q hx hz =>
    (simple_info h hx).2.2.2.1 ((h.repeats q).mp hz).2.2)
  exact reduced_identity h.perfect P S _ e2 split not2 d1 d2 (fun q hq => (simple_info h hq).2.2.2.2)

private theorem branch_shift {n : ℕ} {S : Finset ℕ} (h : Branch n S) :
    (∏ q ∈ core∪outside n S,(q+1)) ∣ 2*n := by
  let U := core∪outside n S
  have sub : U⊆n.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(simple_info h hq).1,(simple_info h hq).2.2.1,h.perfect.2.ne'⟩
  have pdiv := prod_dvd_prod_of_subset U n.primeFactors (fun p => 1+p^(n.factorization p)) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h.perfect] at pdiv
  have eq : (∏ q ∈ U,(q+1))=(∏ q ∈ U,(1+q^(n.factorization q))) := by
    apply prod_congr rfl
    intro q hq
    rw [(simple_info h hq).2.2.2.2,pow_one,Nat.add_comm]
  exact eq ▸ pdiv



private theorem branch_rat {n : ℕ} {S : Finset ℕ} (h : Branch n S) :
    (1+recip (2^(padicValNat 2 n)))*(∏ q ∈ outside n S,(1+recip q))*
      (∏ z ∈ S,(1+recip (z^n.factorization z)))=1073818813/1073741824 :=
  rational_identity _ _ _ _ (fun _ hq => (outside_info h hq).1.pos)
    (fun z hz => ((h.repeats z).mp hz).1.pos) (branch_identity h)

private theorem outside_limits {n q : ℕ} {S : Finset ℕ} (h : Branch n S) (hq : q∈outside n S) :
    13947≤q ∧ q%3=1 := by
  have inf := outside_info h hq
  have notCore := inf.2.2.2.1
  let P := outside n S
  let A := 1+recip (2^(padicValNat 2 n))
  let Z := ∏ z ∈ S,(1+recip (z^n.factorization z))
  let V := ∏ p ∈ P,(1+recip p)
  have one (m : ℕ) : 1≤1+recip m := by linarith [recip_pos m]
  have ones : 1≤Z := one_le_prod (fun z _ => one _)
  have onea : 1≤A := one _
  have hpred : 1+recip q ≤ V := by
    change _ ≤ ∏ p ∈ P,(1+recip p)
    rw [←mul_prod_erase P _ hq]
    exact le_mul_of_one_le_right (by linarith [one q]) (one_le_prod (fun p _ => one _))
  have vpos : 0≤V := by linarith [one q]
  have base : V≤A*V*Z := (le_mul_of_one_le_left vpos onea).trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith) vpos) ones)
  have eq : A*V*Z=1073818813/1073741824 := branch_rat h
  have gap := (hpred.trans base).trans_eq eq
  have pos : (0:ℚ)<q := by exact_mod_cast inf.1.pos
  unfold recip at gap
  have mul := (div_le_iff₀ pos).mp (show 1/(q:ℚ) ≤ 76989/1073741824 by linarith)
  have size : 13947≤q := by
    by_contra! sm
    have cast : (q:ℚ)≤13946 := by exact_mod_cast (show q≤13946 by omega)
    linarith
  have n3 : 3∈core∪P := mem_union_left _ (by decide)
  have n5 : 5∈core∪P := mem_union_left _ (by decide)
  have s3 := simple_info h n3
  have n0 : ¬3∣q := by
    intro dv
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three inf.1).mp dv
    omega
  have n2 : ¬3∣q+1 := by
    intro d
    have he := unique_supplier _ s3.1 s3.2.1 s3.2.2.2.1 (branch_shift h)
      (mem_union_right core hq) n5 d (by decide)
    omega
  exact ⟨size,by omega⟩

private def roots (P : Finset ℕ) : Finset ℕ := P.filter (fun q => ∀ p ∈ P, ¬p∣q+1)

private theorem branch_charge {n : ℕ} {S : Finset ℕ} (h : Branch n S) :
    let P := outside n S
    (∑ q ∈ P,rootCost q) ≤ 2*(∑ q ∈ roots P,rootCost q) := by
  let P := outside n S
  have sub : P ⊆ core ∪ P := subset_union_right
  have dvd := (prod_dvd_prod_of_subset P (core∪P) (fun p => p+1) sub).trans (branch_shift h)
  apply charge_from_product P (roots P) (filter_subset ..)
    (fun p hp => ⟨(simple_info h (sub hp)).1,(simple_info h (sub hp)).2.1,
      (simple_info h (sub hp)).2.2.2.1⟩) dvd
  intro q hq
  obtain ⟨qP,hnot⟩ := mem_sdiff.mp hq
  simp only [roots,mem_filter,qP,true_and,not_forall,not_not] at hnot
  obtain ⟨p,hp,dv⟩ := hnot
  obtain ⟨k,form⟩ := dv
  have pd := outside_info h hp
  have qd := outside_info h qP
  obtain ⟨i,pi⟩ := pd.1.odd_of_ne_two pd.2.1
  obtain ⟨j,qj⟩ := qd.1.odd_of_ne_two qd.2.1
  have kl : 2≤k := by
    by_contra! sm
    interval_cases k <;> simp at form; omega
  exact ⟨p,hp,⟨k,form⟩,by rw [form,Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p kl⟩


private def rootBound (P : Finset ℕ) := max 65537 (P.sup id + 1)
private def mersenneType (q : ℕ) := ∃ j : ℕ, q+1=2^j
private def coreType (q : ℕ) := ∃ j m : ℕ, m∣1073818813 ∧ 1 < m ∧ q+1=2^j*m
private def smoothType (S : Finset ℕ) (B q : ℕ) :=
  ∃ m ∈ oddParts S B, ∃ j>0, q+1=2^j*m

private theorem root_types {n q : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hq : q∈roots (outside n S)) :
    mersenneType q ∨ coreType q ∨ smoothType S (rootBound (outside n S)) q := by
  let P := outside n S
  let a := padicValNat 2 n
  let e := n.factorization
  let U := ∏ z ∈ S,z^(e z)
  obtain ⟨qP,avoid⟩ := mem_filter.mp hq
  obtain ⟨j,m,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd (show q+1≠0 by omega)
  have mdiv : m∣q+1 := form ▸ dvd_mul_left m (2^j)
  have jp : 0<j := by
    obtain ⟨i,qi⟩ := (outside_info h qP).1.odd_of_ne_two (outside_info h qP).2.1
    obtain ⟨t,mt⟩ := odd
    by_contra! low
    have z : j=0 := by omega
    rw [z,pow_zero,one_mul] at form
    omega
  have copP : m.Coprime (∏ p ∈ P,p) := Nat.coprime_prod_right_iff.mpr (fun p hp =>
    ((outside_info h hp).1.coprime_iff_not_dvd.mpr (fun bad => avoid p hp (bad.trans mdiv))).symm)
  have cp2 : m.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => odd.not_two_dvd_nat dv)).symm
  have cod : m.Coprime (2^a*(∏ p ∈ P,p)) := Nat.Coprime.mul_right (cp2.pow_right a) copP
  have dP : q+1 ∣ ∏ p ∈ P,(1+p) := by
    rw [Nat.add_comm q 1]
    exact dvd_prod_of_mem (fun p => 1+p) qP
  have dn : m ∣ num P S a e := (mdiv.trans dP).trans
    (dvd_trans (dvd_mul_left _ (1+2^a)) (dvd_mul_right _ _))
  have actual : 2^30*num P S a e=1073818813*den P S a e := branch_identity h
  have dm : m∣1073818813*den P S a e := actual ▸ dn.trans (dvd_mul_left _ (2^30))
  have reorder : 1073818813*den P S a e = (2^a*(∏ p ∈ P,p))*(1073818813*U) := by
    dsimp [den,U]; ring
  have rest : m∣1073818813*U := cod.dvd_of_dvd_mul_left (reorder ▸ dm)
  obtain ⟨c,b,hc,hb,mb⟩ := exists_dvd_and_dvd_of_dvd_mul rest
  by_cases small : b=1
  · rw [small,mul_one] at mb
    by_cases trivial : m=1
    · exact Or.inl ⟨j,by simpa [trivial] using form⟩
    · exact Or.inr (Or.inl ⟨j,m,mb ▸ hc,by have := odd.pos; omega,form⟩)
  · have bpos : 0<b := by
      by_contra! low
      have z : b=0 := by omega
      rw [z,mul_zero] at mb
      exact odd.pos.ne' mb
    have primeSub : b.primeFactors ⊆ S := by
      intro p hp
      obtain ⟨pr,pb,_⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨z,hz,pow⟩ := (pr.prime.dvd_finsetProd_iff (fun z => z^e z)).mp (pb.trans hb)
      have zd := ((h.repeats z).mp hz).1
      have zdvd := pr.dvd_of_dvd_pow pow
      exact ((Nat.prime_dvd_prime_iff_eq pr zd).mp zdvd) ▸ hz
    have bm : b∣m := mb ▸ dvd_mul_left b c
    have bound : b≤rootBound P := (Nat.le_of_dvd (by omega : 0<q+1) (bm.trans mdiv)).trans
      ((Nat.succ_le_succ (Finset.le_sup (f:=id) qP)).trans (le_max_right ..))
    have box : b∈(smoothBox S (rootBound P)).erase 1 :=
      mem_erase.mpr ⟨small,mem_filter.mpr ⟨mem_Icc.mpr ⟨bpos,bound⟩,primeSub⟩⟩
    have om : m∈oddParts S (rootBound P) := mem_image.mpr
      ⟨(c,b),mem_product.mpr ⟨core_parts hc,box⟩,mb.symm⟩
    exact Or.inr (Or.inr ⟨m,om,j,jp,form⟩)


private def coreSlots : Finset ℕ := {223,607,7933}

private theorem slot {q : ℕ} (hc : coreType q) : ∃ p ∈ coreSlots,p∣q+1 := by
  obtain ⟨j,m,cm,pos,form⟩ := hc
  obtain ⟨p,pr,pm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have div : p ∣ 223*(607*7933) := pm.trans cm
  have mem : p∈coreSlots := by
    rcases pr.dvd_mul.mp div with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 223)).mp h
      subst p; decide
    · rcases pr.dvd_mul.mp h with h|h
      · have e := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 607)).mp h
        subst p; decide
      · have e := (Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 7933)).mp h
        subst p; decide
  exact ⟨p,mem,form ▸ pm.trans (dvd_mul_left m (2^j))⟩

private theorem slot_bound {n : ℕ} {S : Finset ℕ} (h : Branch n S) (C : Finset ℕ)
    (hC : ∀ q ∈ C,q ∈ outside n S ∧ coreType q) : C.card≤3 := by
  classical
  have pick (q : ℕ) (hq : q∈C) := slot (hC q hq).2
  let tag q := if hq : q∈C then (pick q hq).choose else 0
  have good (q : ℕ) (hq : q∈C) : tag q∈coreSlots ∧ tag q∣q+1 := by
    simpa only [tag,dif_pos hq] using (pick q hq).choose_spec
  have sub : C.image tag ⊆ coreSlots := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (good q hq).1
  have slots : coreSlots ⊆ core := by decide
  have inj : Set.InjOn tag (↑C : Set ℕ) := by
    intro x hx y hy eq
    have inf := simple_info h (mem_union_left _ (slots (good x hx).1))
    exact unique_supplier _ inf.1 inf.2.1 inf.2.2.2.1 (branch_shift h)
      (mem_union_right _ (hC x hx).1) (mem_union_right _ (hC y hy).1)
      (good x hx).2 (eq ▸ (good y hy).2)
  have count := card_le_card sub
  rw [card_image_of_injOn inj] at count
  exact count.trans_eq (by decide)

/-- If the nine small odd prime factors are simple and the repeated-prime
product has the prescribed budget with 65537 present, at least one
exceptional donor is simple. -/
private theorem forced_donor {n : ℕ} {S : Finset ℕ} (h : Branch n S) (forced : 65537∈S)
    (thin : ∏ z ∈ S,(1+5/(z:ℚ)) ≤ 5001/5000) :
    19423∈outside n S ∨ 63463∈outside n S := by
  classical
  let P := outside n S
  let R := roots P
  let B := rootBound P
  let Z := R.filter (smoothType S B)
  let M := R.filter mersenneType
  let C := R.filter coreType
  have rsub : R⊆P := filter_subset ..
  have zsub : Z⊆R := filter_subset ..
  have msub : M⊆R := filter_subset ..
  have csub : C⊆R := filter_subset ..
  have cover : R ⊆ Z∪M∪C := by
    intro q hq
    rcases root_types h hq with mer|cc|zz
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,mer⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,cc⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,zz⟩))
  have unionSub : Z∪M∪C ⊆ P := (union_subset (union_subset zsub msub) csub).trans rsub
  have forC : ∀ q ∈ C,q∈P ∧ coreType q := fun q hq => ⟨rsub (csub hq),(mem_filter.mp hq).2⟩
  by_contra! fails
  apply incompatible P R Z M C S (padicValNat 2 n) n.factorization cover
    (fun q hq => (outside_info h (unionSub hq)).1.pos) (branch_charge h)
  · apply smooth_root_charge Z S B (le_max_left ..) forced thin
    intro q hq
    have bounds := outside_limits h (rsub (zsub hq))
    exact ⟨bounds.1,bounds.2,(mem_filter.mp hq).2⟩
  · apply mersenne_charge
    intro q hq
    have pP := rsub (msub hq)
    have lim := outside_limits h pP
    exact ⟨lim.1,(outside_info h pP).1,lim.2,(mem_filter.mp hq).2⟩
  · apply core_charge C (slot_bound h C forC)
    · intro q hq
      obtain ⟨pq,kind⟩ := forC q hq
      have lim := outside_limits h pq
      exact ⟨lim.1,lim.2,(outside_info h pq).1,kind⟩
    · intro q hq
      have inside := (forC q hq).1
      exact ⟨fun eq => fails.1 (eq ▸ inside),fun eq => fails.2 (eq ▸ inside)⟩
  · exact fun q hq => (outside_info h hq).1.one_lt
  · apply repeated_mass S _ _ thin
    intro z hz
    obtain ⟨pr,_,sq⟩ := (h.repeats z).mp hz
    exact ⟨h.size z hz,(pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq⟩
  · exact h.exponent
  · exact branch_rat h


private theorem two_components {n d q : ℕ} {S : Finset ℕ} (h : Branch n S)
    (hd : d∈outside n S) (hq : q∈outside n S) (ne : d≠q) :
    (1+recip d)*(1+recip q) ≤ 1073818813/1073741824 := by
  let P := outside n S
  let f (x : ℕ) := 1+recip x
  have one (x : ℕ) : 1≤f x := by dsimp [f]; linarith [recip_pos x]
  have sub : ({d,q}:Finset ℕ) ⊆ P := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have decomp := prod_sdiff (f:=f) sub
  simp [ne] at decomp
  have le : f d*f q ≤ ∏ p ∈ P,f p := by
    rw [←decomp]
    exact le_mul_of_one_le_left (mul_nonneg (one d |>.trans' (by norm_num)) (one q |>.trans' (by norm_num)))
      (one_le_prod (fun p _ => one p))
  have pos : 0≤∏ p ∈ P,f p := prod_nonneg fun p _ => (one p).trans' (by norm_num)
  have extrac : 1≤∏ z ∈ S,f (z^n.factorization z) := one_le_prod fun z _ => one _
  exact (le.trans ((le_mul_of_one_le_left pos (one (2^(padicValNat 2 n)))).trans
    (le_mul_of_one_le_right (mul_nonneg ((one _).trans' (by norm_num)) pos) extrac))).trans_eq (branch_rat h)

private theorem new_floor {n d q : ℕ} {S : Finset ℕ} (h : Branch n S) (hd : d∈outside n S)
    (hq : q∈outside n S) (ne : d≠q) (select : d=19423 ∨ d=63463) :
    (if d=19423 then 49468 else 17876) ≤ q := by
  have budget := two_components h hd hq ne
  have pos : (0:ℚ)<q := by exact_mod_cast (outside_info h hq).1.pos
  by_contra! low
  rcases select with rfl|rfl
  · norm_num [recip] at budget low
    have small : (q:ℚ)≤49467 := by exact_mod_cast (show q≤49467 by omega)
    have gap : 1/(q:ℚ) ≤ (1073818813/1073741824)/(1+1/19423)-1 := by rw [one_div]; linarith
    have := (div_le_iff₀ pos).mp gap
    linarith
  · norm_num [recip] at budget low
    have small : (q:ℚ)≤17875 := by exact_mod_cast (show q≤17875 by omega)
    have gap : 1/(q:ℚ) ≤ (1073818813/1073741824)/(1+1/63463)-1 := by rw [one_div]; linarith
    have := (div_le_iff₀ pos).mp gap
    linarith

/-- In each branch we also get a stricter lower bound on all other simple
odd prime divisors outside the original nine. -/
private def Donor (n d B : ℕ) : Prop :=
  d∣n ∧ n.factorization d=1 ∧
    ∀ q, q.Prime → q≠2 → q∣n → q∉core → n.factorization q=1 → q≠d → B≤q

theorem simple_donor_alternatives {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (sz : ∀ z ∈ S,25000≤z)
    (known : ∀ p ∈ ({3,5,7,19,31,223,607,3967,7933} : Finset ℕ), p∣n)
    (age : 80≤padicValNat 2 n) (forced : 65537∈S)
    (thin : ∏ z ∈ S,(1+5/(z:ℚ)) ≤ 5001/5000) :
    Donor n 19423 49468 ∨ (¬19423∣n ∧ Donor n 63463 17876) := by
  have h : Branch n S := ⟨hn,rep,sz,known,age⟩
  let P := outside n S
  have certify {d : ℕ} (hd : d∈P) (sel : d=19423 ∨ d=63463) :
      Donor n d (if d=19423 then 49468 else 17876) := by
    have facts := simple_info h (mem_union_right core hd)
    refine ⟨facts.2.2.1,facts.2.2.2.2,?_⟩
    intro q prime odd div noncore e1 neq
    have ns : q∉S := by
      intro hs
      have sq := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp ((rep q).mp hs).2.2
      omega
    have qP : q∈P := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,div,hn.2.ne'⟩,
      by simp [odd,noncore,ns]⟩
    exact new_floor h hd qP neq.symm sel
  by_cases present : 19423∣n
  · have ns : 19423∉S := fun hs => (by decide : ¬25000≤19423) (sz _ hs)
    have hd : 19423∈P := mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num,present,hn.2.ne'⟩,
      by simp [core,ns]⟩
    exact Or.inl (certify hd (Or.inl rfl))
  · have hother := (forced_donor h forced thin).resolve_left (fun hp => present (outside_info h hp).2.2.1)
    exact Or.inr ⟨present,certify hother (Or.inr rfl)⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    19423 ∣ n → n.factorization 19423 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ∉ ({3,5,7,19,31,223,607,3967,7933} : Finset ℕ) →
      n.factorization q = 1 → q ≠ 19423 → 49468 ≤ q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    ¬19423 ∣ n → 63463 ∣ n → n.factorization 63463 = 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q ∉ ({3,5,7,19,31,223,607,3967,7933} : Finset ℕ) →
      n.factorization q = 1 → q ≠ 63463 → 17876 ≤ q) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max A B,?_⟩
  intro n hn nsq S rep zsize rho d4 d3 d5 d7 d19 enlarged d16 ne64 d31 filter d223 d607 d3967 a80 thin sz miss8191 d7933 sq7933 a32 nodiv forced v16 v64 v128
  have known : ∀ p ∈ ({3,5,7,19,31,223,607,3967,7933}:Finset ℕ),p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact d3 | exact d5 | exact d7 | exact d19 | exact d31 | exact d223 | exact d607 | exact d3967 | exact d7933
  rcases simple_donor_alternatives hn rep sz known a80 forced thin with one|⟨no19,other⟩
  · exact (first n hn nsq S rep zsize rho d4 d3 d5 d7 d19 enlarged d16 ne64 d31 filter d223 d607 d3967 a80 thin sz miss8191 d7933 sq7933 a32 nodiv forced v16 v64 v128 one.1 one.2.1 one.2.2).trans (le_max_left ..)
  · exact (second n hn nsq S rep zsize rho d4 d3 d5 d7 d19 enlarged d16 ne64 d31 filter d223 d607 d3967 a80 thin sz miss8191 d7933 sq7933 a32 nodiv forced v16 v64 v128 no19 other.1 other.2.1 other.2.2).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R2