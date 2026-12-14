import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R2

/-!
# Two repeated odd prime divisors in Frei's family

Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high

The finite path-weight accounting lemma and the finite geometric-series estimate are adapted from
dtcrb's merged reduction, PR 70583. The root classification, rectangular summation bounds, and
their application to a single arbitrary repeated odd prime are proved here.
-/

namespace FreiTwo

open scoped BigOperators

private theorem split_sum {P I : Finset ℕ} (hi : I ⊆ P) (f : ℕ → ℚ) :
    (∑ q ∈ I, f q) + (∑ q ∈ P \ I, f q) = ∑ q ∈ P, f q := by
  classical
  rw [add_comm, Finset.sum_sdiff hi]

/-- Telescoping additive path weights in a finite directed graph. -/
theorem root_bound (P : Finset ℕ) (g : ℕ → ℕ) (c w : ℕ → ℚ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, g p ∈ P → g p = g q → p = q)
    (hc : ∀ p ∈ P, c p ≤ w p)
    (hedge : ∀ p ∈ P, g p ∈ P → c (g p) + w p ≤ w (g p)) :
    (∑ p ∈ P, c p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  let I := D.image g
  have subD : D ⊆ P := Finset.filter_subset _ _
  have inD : ∀ p ∈ D, g p ∈ P := fun p hp => (Finset.mem_filter.mp hp).2
  have subI : I ⊆ P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact inD q hq
  have injD : Set.InjOn g (D : Set ℕ) := by
    intro p hp q hq hpq
    exact hinj p (subD hp) q (subD hq) (inD p hp) hpq
  have sumc : (∑ p ∈ I, c p) = ∑ p ∈ D, c (g p) := Finset.sum_image injD
  have sumw : (∑ p ∈ I, w p) = ∑ p ∈ D, w (g p) := Finset.sum_image injD
  have hD : (∑ p ∈ D, (c (g p)+w p)) ≤ ∑ p ∈ D, w (g p) :=
    Finset.sum_le_sum (fun p hp => hedge p (subD hp) (inD p hp))
  rw [Finset.sum_add_distrib, ← sumc, ← sumw] at hD
  have hRest : (∑ p ∈ P \ I, c p) ≤ ∑ p ∈ P \ I, w p :=
    Finset.sum_le_sum (fun p hp => hc p (Finset.mem_sdiff.mp hp).1)
  have hRoot : P \ D = P.filter (fun p => g p ∉ P) := by
    ext p
    by_cases hp : p ∈ P <;> simp [D,hp]
  have h1 := split_sum subI c
  have h2 := split_sum subI w
  have h3 := split_sum subD w
  rw [hRoot] at h3
  linarith

private theorem geom_le (p : ℚ) (hp : 1 < p) (N : ℕ) :
    (∑ i ∈ Finset.range N,(1/p)^i) ≤ p/(p-1) := by
  have hpos : 0 < p := by linarith
  have pos : 0 < 1-1/p := by
    have e : 1/p < 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    linarith
  apply le_of_mul_le_mul_right _ pos
  rw [geom_sum_mul_neg]
  have id : p/(p-1)*(1-1/p)=1 := by
    field_simp [hpos.ne',show p-1≠0 by linarith]
  rw [id]
  have hn : 0 ≤ (1/p)^N := by positivity
  linarith

theorem rectangle (S : Finset ℕ) (w : ℕ → ℚ) (f : ℕ × ℕ → ℕ)
    (u v t : ℚ) (hu : 1 < u) (hv : 1 < v) (ht : 0 ≤ t)
    (cover : ∀ q ∈ S, ∃ k : ℕ × ℕ, f k = q ∧ w q ≤ t*(1/u)^k.1*(1/v)^k.2) :
    ∑ q ∈ S, w q ≤ t*(u/(u-1))*(v/(v-1)) := by
  classical
  choose! g hg using cover
  let N := S.sup (fun q => max (g q).1 (g q).2) + 1
  let T := Finset.range N ×ˢ Finset.range N
  have inj : Set.InjOn g (S : Set ℕ) := by
    intro x hx y hy he
    exact (hg x hx).1.symm.trans ((congrArg f he).trans (hg y hy).1)
  have sub : S.image g ⊆ T := by
    rintro k hk
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    have h := Finset.le_sup (f := fun q => max (g q).1 (g q).2) hq
    simp only [T, Finset.mem_product, Finset.mem_range]
    dsimp [N]
    omega
  let a (k : ℕ × ℕ) := t*(1/u)^k.1*(1/v)^k.2
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  calc
    ∑ q ∈ S, w q ≤ ∑ q ∈ S, a (g q) := Finset.sum_le_sum fun q hq => (hg q hq).2
    _ = ∑ k ∈ S.image g, a k := (Finset.sum_image inj).symm
    _ ≤ ∑ k ∈ T, a k := Finset.sum_le_sum_of_subset_of_nonneg sub (by
      intro k _ _; dsimp [a]; positivity)
    _ = t * (∑ i ∈ Finset.range N, (1/u)^i) * (∑ j ∈ Finset.range N, (1/v)^j) := by
      simp only [T,a,Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (geom_le u hu N) ht)
      (geom_le v hv N) (Finset.sum_nonneg (fun _ _ => by positivity))
      (by apply mul_nonneg ht; exact div_nonneg u0.le (by linarith))

def mass (q : ℕ) : ℚ := 2 / ((q : ℚ)-1)

theorem product_bound (S : Finset ℕ) (h : ∑ q ∈ S, (1:ℚ)/q ≤ 16/25) :
    ∏ q ∈ S, (1+(1:ℚ)/q) ≤ (50/49:ℚ)^32 := by
  have hs : ∑ q ∈ S, (1:ℝ)/q ≤ 16/25 := by
    rw [← Rat.cast_le (K := ℝ)] at h
    push_cast at h
    exact h
  have each (q : ℕ) : 1 + (1:ℝ)/q ≤ Real.exp (1/q) := by
    simpa [add_comm] using Real.add_one_le_exp ((1:ℝ)/q)
  have hprod := Finset.prod_le_prod (s := S)
    (f := fun q : ℕ => 1 + (1:ℝ)/q) (g := fun q : ℕ => Real.exp (1/q))
    (fun _ _ => by positivity) (fun q _ => each q)
  rw [← Real.exp_sum] at hprod
  have hE : Real.exp ((1:ℝ)/50) ≤ 50/49 := by
    have hL := Real.add_one_le_exp (-((1:ℝ)/50))
    rw [Real.exp_neg] at hL
    have hp := Real.exp_pos ((1:ℝ)/50)
    rw [le_inv_comm₀ (by norm_num) hp] at hL
    norm_num at hL ⊢
    exact hL
  have up : Real.exp ((16:ℝ)/25) ≤ ((50:ℝ)/49)^32 := by
    calc
      _ = Real.exp ((32:ℕ)*((1:ℝ)/50)) := by norm_num
      _ = _ := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hE _
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact hprod.trans ((Real.exp_le_exp.mpr hs).trans up)

end FreiTwo

namespace FreiTwo
open scoped BigOperators

theorem weight_cell {q d v i j : ℕ} (hd : 2 < d) (hv : 1 ≤ v)
    (h : d * 4^i * v^j ≤ q+1) :
    mass q ≤ (2/((d:ℚ)-2))*(1/4)^i*(1/(v:ℚ))^j := by
  have H : (d:ℚ)*4^i*(v:ℚ)^j ≤ (q:ℚ)+1 := by exact_mod_cast h
  have D : (2:ℚ)<d := by exact_mod_cast hd
  have V : (1:ℚ) ≤ v := by exact_mod_cast hv
  have X : (1:ℚ) ≤ 4^i := one_le_pow₀ (by norm_num)
  have Y : (1:ℚ) ≤ (v:ℚ)^j := one_le_pow₀ V
  have XY : (1:ℚ) ≤ 4^i*(v:ℚ)^j := by nlinarith [mul_nonneg (sub_nonneg.mpr X) (show 0 ≤ (v:ℚ)^j by linarith)]
  have P : 0 < (q:ℚ)-1 := by nlinarith [mul_nonneg (show 0 ≤ (d:ℚ) by linarith) (sub_nonneg.mpr XY)]
  have den : 0 < ((d:ℚ)-2)*(4^i*(v:ℚ)^j) := mul_pos (sub_pos.mpr D) (by linarith)
  rw [div_pow,div_pow,one_pow,one_pow,div_mul_div_comm,div_mul_div_comm]
  simp only [mul_one]
  rw [mul_assoc]
  exact (div_le_div_iff₀ P den).2 (by nlinarith)

theorem code_box (S : Finset ℕ) (d c v w : ℕ)
    (hd : 2 < d) (hc : d ≤ c) (hv : 1 < v) (hw : v ≤ w)
    (hs : ∀ q ∈ S, ∃ i j : ℕ, q+1=c*4^i*w^j) :
    ∑ q ∈ S, mass q ≤ (2/((d:ℚ)-2))*(4/3)*((v:ℚ)/(v-1)) := by
  let f (k : ℕ × ℕ) := c*4^k.1*w^k.2-1
  apply (rectangle S mass f 4 v (2/((d:ℚ)-2)) (by norm_num) (by exact_mod_cast hv)
    (by
      apply div_nonneg (by norm_num)
      have h : (2:ℚ) < d := by exact_mod_cast hd
      linarith) ?_).trans
  · norm_num
  intro q hq
  obtain ⟨i,j,hij⟩ := hs q hq
  refine ⟨(i,j),by dsimp [f]; omega,weight_cell hd (by omega) ?_⟩
  rw [hij]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_left hw _)

def pureCode (q : ℕ) := ∃ i : ℕ, q+1 = 32*4^i

def firstCode (r q : ℕ) := ∃ i j : ℕ, q+1=(4*r)*4^i*(r^2)^j

def secondCode (r q : ℕ) := ∃ i j : ℕ, q+1=(2*r^2)*4^i*(r^2)^j

theorem root_cap (R : Finset ℕ) (r : ℕ) (hr : 5 ≤ r)
    (cover : ∀ q ∈ R, q=7 ∨ pureCode q ∨ firstCode r q ∨ secondCode r q) :
    ∑ q ∈ R, mass q ≤ 16/25 := by
  classical
  let R₁ := R.filter (fun q => q≠7)
  let R₂ := R₁.filter (fun q => ¬ pureCode q)
  let R₃ := R₂.filter (fun q => ¬ firstCode r q)
  have A := Finset.sum_filter_add_sum_filter_not R (fun q => q=7) mass
  have B := Finset.sum_filter_add_sum_filter_not R₁ pureCode mass
  have C := Finset.sum_filter_add_sum_filter_not R₂ (firstCode r) mass
  have S₀ : ∑ q ∈ R.filter (fun q => q=7), mass q ≤ (1/3:ℚ) := by
    by_cases h : 7∈R <;> norm_num [Finset.filter_eq',h,mass]
  have S₁ := code_box (R₁.filter pureCode) 32 32 1024 1024 (by decide) (by decide)
    (by decide) (by decide) (by
      intro q hq
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨i,0,by simpa using hi⟩)
  have V : 25 ≤ r^2 := by nlinarith
  have S₂ := code_box (R₂.filter (firstCode r)) 20 (4*r) 25 (r^2) (by decide) (by omega)
    (by decide) V (fun _ hq => (Finset.mem_filter.mp hq).2)
  have S₃ := code_box R₃ 50 (2*r^2) 25 (r^2) (by decide) (by omega)
    (by decide) V (by
      intro q hq
      obtain ⟨hq2,hc⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1,hb⟩ := Finset.mem_filter.mp hq2
      obtain ⟨hq0,ha⟩ := Finset.mem_filter.mp hq1
      exact ((cover q hq0).resolve_left ha).resolve_left hb |>.resolve_left hc)
  change _ + (∑ q ∈ R₁, mass q) = _ at A
  change _ + (∑ q ∈ R₂, mass q) = _ at B
  change _ + (∑ q ∈ R₃, mass q) = _ at C
  norm_num at S₁ S₂ S₃
  linarith

end FreiTwo

namespace FreiTwo
open scoped BigOperators

theorem root_shape {r q : ℕ} (_hr : r.Prime) (hr5 : 5 ≤ r) (hr3 : r%3=2)
    (hq : q.Prime) (hq3 : q%3=1)
    (hs : (q+1).primeFactors ⊆ ({2,r}:Finset ℕ)) :
    q=7 ∨ pureCode q ∨ firstCode r q ∨ secondCode r q := by
  let a := (q+1).factorization 2
  let j := (q+1).factorization r
  have hdr : (2:ℕ) ≠ r := by omega
  have he : q+1 = 2^a*r^j := by
    calc
      q+1 = ∏ p ∈ (q+1).primeFactors, p^(q+1).factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ p ∈ ({2,r}:Finset ℕ), p^(q+1).factorization p := by
        apply Finset.prod_subset hs
        intro p _ hp
        have h : (q+1).factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hp
        simp [h]
      _ = _ := Finset.prod_pair hdr
  have hodd := hq.odd_of_ne_two (by omega)
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd (by omega)
    (by obtain ⟨k,hk⟩ := hodd; exact ⟨k+1, by omega⟩)
  have hm : 2^(a+j) ≡ q+1 [MOD 3] := by
    rw [he,pow_add]
    exact ((show 2 ≡ r [MOD 3] by exact hr3.symm).pow j).mul_left _
  have hpar : (a+j)%2=1 := by
    by_contra! h
    have E : a+j = 2*((a+j)/2) := by omega
    rw [E,pow_mul] at hm
    change (4^((a+j)/2))%3=(q+1)%3 at hm
    rw [Nat.pow_mod] at hm
    norm_num at hm
    omega
  by_cases hj : j=0
  · rw [hj,pow_zero,mul_one] at he
    have hq2 := hq.two_le
    have h3 : a ≠ 1 := by intro h; rw [h] at he; omega
    by_cases hh : a=3
    · left; rw [hh] at he; omega
    right; left
    refine ⟨(a-5)/2,?_⟩
    have H : a=5+2*((a-5)/2) := by omega
    calc
      q+1 = 2^(5+2*((a-5)/2)) := he.trans (congrArg (fun e : ℕ => 2^e) H)
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  by_cases hh : a%2=0
  · right; right; left
    refine ⟨(a-2)/2,(j-1)/2,?_⟩
    have A : a=2+2*((a-2)/2) := by omega
    have J : j=1+2*((j-1)/2) := by omega
    calc
      q+1 = 2^(2+2*((a-2)/2))*r^(1+2*((j-1)/2)) := by conv_lhs => rw [he,A,J]
      _ = _ := by rw [pow_add,pow_add,pow_mul,pow_mul]; ring
  right; right; right
  refine ⟨(a-1)/2,(j-2)/2,?_⟩
  have A : a=1+2*((a-1)/2) := by omega
  have J : j=2+2*((j-2)/2) := by omega
  calc
    q+1 = 2^(1+2*((a-1)/2))*r^(2+2*((j-2)/2)) := by conv_lhs => rw [he,A,J]
    _ = _ := by rw [pow_add,pow_add,pow_mul,pow_mul]; ring

theorem forest_sum (S : Finset ℕ) {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (hr3 : r%3=2)
    (hs : ∀ q∈S, q.Prime ∧ q%3=1)
    (hdiv : ∀ q∈S, ∀ t ∈ (q+1).primeFactors, t=2 ∨ t=r ∨ t∈S)
    (hunique : ∀ t∈S, ∀ x∈S, ∀ y∈S, t∣x+1 → t∣y+1 → x=y) :
    ∑ q ∈ S, (1:ℚ)/q ≤ 16/25 := by
  classical
  let g (p : ℕ) := if h : ∃ t∈S, t∣p+1 then h.choose else 0
  have gs (p : ℕ) (h : ∃ t∈S, t∣p+1) : g p∈S ∧ g p∣p+1 := by
    simpa only [g,dif_pos h] using h.choose_spec
  have gd (p : ℕ) (hg : g p∈S) : g p∣p+1 := by
    by_cases h : ∃ t∈S, t∣p+1
    · exact (gs p h).2
    have h0 : 0∈S := by simpa [g,h] using hg
    exact (Nat.not_prime_zero (hs 0 h0).1).elim
  apply (root_bound S g (fun q => (1:ℚ)/q) mass ?_ ?_ ?_).trans
  · apply root_cap _ _ hr5
    intro q hq
    obtain ⟨hmem,hout⟩ := Finset.mem_filter.mp hq
    apply root_shape hr hr5 hr3 (hs q hmem).1 (hs q hmem).2
    intro t ht
    rcases hdiv q hmem t ht with h | h | h
    · simp [h]
    · simp [h]
    · exact (hout (gs q ⟨t,h,Nat.dvd_of_mem_primeFactors ht⟩).1).elim
  · intro x hx y hy hmem heq
    exact hunique (g x) hmem x hx y hy (gd x hmem) (heq.symm ▸ gd y (heq ▸ hmem))
  · intro q hq
    have H : (2:ℚ) ≤ q := by exact_mod_cast (hs q hq).1.two_le
    exact (div_le_div_iff₀ (by linarith) (by change 0 < (q:ℚ)-1; linarith)).2 (by linarith)
  · intro q hq ht
    let t := g q
    obtain ⟨d,hd⟩ := gd q ht
    have hp := (hs q hq).1
    have htp := (hs t ht).1
    have qodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by have := (hs q hq).2; omega))
    have todd := Nat.odd_iff.mp (htp.odd_of_ne_two (by have := (hs t ht).2; omega))
    change q+1=t*d at hd
    have hh : 2≤d := by
      by_contra! h
      have h01 : d=0 ∨ d=1 := by omega
      rcases h01 with h0 | h1
      · simp [h0] at hd
      · rw [h1,mul_one] at hd
        omega
    have growth : 2*t≤q+1 := by simpa [mul_comm] using (Nat.mul_le_mul_left t hh).trans hd.ge
    have H : (2:ℚ) ≤ t := by exact_mod_cast htp.two_le
    have G : 2*(t:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast growth
    change (1:ℚ)/t+2/((q:ℚ)-1) ≤ 2/((t:ℚ)-1)
    have step : (2:ℚ)/(q-1) ≤ 1/(t-1) :=
      (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
    have base : (1:ℚ)/t ≤ 1/(t-1) :=
      (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
    linarith [show (2:ℚ)/(t-1) = 1/(t-1)+1/(t-1) by ring]

end FreiTwo

namespace FreiTwo
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R6_H3_R4
open OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R2

def family (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n

def repeated (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun q => 2 ≤ n.factorization q)

private theorem saturation {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1+(1:ℚ)/(p^n.factorization p)))=2 := by
  have hp := upc_formula hn
  have hn0 := hn.2.ne'
  have hd := Nat.prod_primeFactors_pow_factorization hn0
  have hprod : ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) = 2*n := by exact_mod_cast hp
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by exact_mod_cast hd.symm
  have nonzero (p : ℕ) (h : p∈n.primeFactors) : (p:ℚ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)
  calc
    _ = ∏ p ∈ n.primeFactors, ((1+(p:ℚ)^n.factorization p)/((p:ℚ)^n.factorization p)) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [nonzero p h]
      ring
    _ = _ := by
      rw [Finset.prod_div_distrib,hprod,hden]
      field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn0]

private theorem shift_sources {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p∈S ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠r)
    (h1 : ∀ p∈S, n.factorization p=1) :
    (∀ q∈S, ∀ t ∈ (q+1).primeFactors, t=2 ∨ t=r ∨ t∈S) ∧
    (∀ t∈S, ∀ x∈S, ∀ y∈S, t∣x+1 → t∣y+1 → x=y) := by
  let F (p : ℕ) := 1+p^n.factorization p
  have bal : ∏ p ∈ n.primeFactors, F p = 2*n := upc_formula hn
  have f (p : ℕ) (h : p∈S) : F p=p+1 := by simp [F,h1 p h,Nat.add_comm]
  constructor
  · intro q hq t ht
    by_cases ht2 : t=2
    · exact Or.inl ht2
    by_cases htr : t=r
    · exact Or.inr (Or.inl htr)
    apply Or.inr <| Or.inr <| (hS t).2 ⟨?_,ht2,htr⟩
    obtain ⟨htp,htd,_⟩ := Nat.mem_primeFactors.mp ht
    have dv := Finset.dvd_prod_of_mem F ((hS q).1 hq).1
    rw [bal,f q hq] at dv
    have htn := (htp.dvd_mul.mp (htd.trans dv)).resolve_left (by
      intro hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      have := htp.two_le
      omega)
    exact Nat.mem_primeFactors.mpr ⟨htp,htn,hn.2.ne'⟩
  · intro t ht x hx y hy htx hty
    by_contra hxy
    have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ((hS _).1 hx).1
      · exact ((hS _).1 hy).1
    have dv := Finset.prod_dvd_prod_of_subset _ _ F sub
    rw [bal,Finset.prod_pair hxy,f x hx,f y hy] at dv
    have dsq : t^2 ∣ 2*n := (show t^2 ∣ (x+1)*(y+1) by
      simpa only [pow_two] using Nat.mul_dvd_mul htx hty).trans dv
    have htp := Nat.prime_of_mem_primeFactors ((hS t).1 ht).1
    have cop : t.Coprime 2 := (Nat.coprime_primes htp Nat.prime_two).mpr ((hS t).1 ht).2.1
    have hd : t^2 ∣ n := (cop.pow_left 2).dvd_of_dvd_mul_left dsq
    have hg := (htp.pow_dvd_iff_le_factorization hn.2.ne').mp hd
    have := h1 t ht
    omega

theorem two_repeated (n : ℕ) (hn : family n) : 2 ≤ (repeated n).card := by
  classical
  obtain ⟨hup,_,ha,_,_,_,_,hres,r,hr,hr3,hEven,_,_⟩ := hn
  have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  have hrne := (Finset.mem_erase.mp hr).1
  have hr5 : 5 ≤ r := by have := hrp.two_le; omega
  have hre : 2 ≤ n.factorization r := by
    obtain ⟨j,hj⟩ := hEven
    have := upc_fact_ne n r (Finset.mem_erase.mp hr).2
    omega
  by_contra! small
  have hrR : r ∈ repeated n := Finset.mem_filter.mpr ⟨hr,hre⟩
  let S := (n.primeFactors.erase 2).erase r
  have hS (p : ℕ) : p∈S ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠r := by
    simp only [S,Finset.mem_erase, and_comm,and_left_comm]
  have h1 (p : ℕ) (hp : p∈S) : n.factorization p=1 := by
    have H := (hS p).1 hp
    have hpos := upc_fact_ne n p H.1
    by_contra! hne
    have hpR : p ∈ repeated n := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨H.2.1,H.1⟩,by omega⟩
    have := Finset.one_lt_card.mpr ⟨p,hpR,r,hrR,H.2.2⟩
    omega
  have hgood (p : ℕ) (hp : p∈S) : p.Prime ∧ p%3=1 := by
    have H := (hS p).1 hp
    have hg := (hres p (Finset.mem_erase.mpr ⟨H.2.1,H.1⟩)).2
    rw [h1 p hp,pow_one] at hg
    exact ⟨Nat.prime_of_mem_primeFactors H.1,by omega⟩
  obtain ⟨divs,unique⟩ := shift_sources hup S hS h1
  have bound := product_bound S (forest_sum S hrp hr5 hr3 hgood divs unique)
  have eq := saturation hup
  let G (p : ℕ) := 1+(1:ℚ)/((p:ℚ)^n.factorization p)
  change (∏ p ∈ n.primeFactors, G p)=2 at eq
  have ha' : 8 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have htwo : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    have hd : 2^1 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hup.2.ne').mpr (by omega)
    exact ⟨Nat.prime_two,by simpa using hd,hup.2.ne'⟩
  have split := Finset.mul_prod_erase n.primeFactors G htwo
  have split' := Finset.mul_prod_erase (n.primeFactors.erase 2) G hr
  rw [← split,← split'] at eq
  have hsimple : ∏ p ∈ S, G p = ∏ p ∈ S, (1+(1:ℚ)/p) :=
    Finset.prod_congr rfl (fun p hp => by simp [G,h1 p hp])
  change G 2 * (G r * ∏ p ∈ S, G p) = 2 at eq
  rw [hsimple] at eq
  have pow2 : (256:ℚ) ≤ (2:ℚ)^n.factorization 2 :=
    (by norm_num : (256:ℚ) = 2^8).le.trans (pow_le_pow_right₀ (by norm_num) ha')
  have r5 : (5:ℚ) ≤ r := by exact_mod_cast hr5
  have powr : (25:ℚ) ≤ (r:ℚ)^n.factorization r := calc
    _ ≤ (r:ℚ)^2 := by nlinarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hre
  have G2 : G 2 ≤ 257/256 := by
    change 1+(1:ℚ)/((2:ℚ)^n.factorization 2) ≤ _
    have := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)<256) pow2
    linarith
  have Gr : G r ≤ 26/25 := by
    dsimp [G]
    have := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1) (by norm_num : (0:ℚ)<25) powr
    linarith
  have zr : 0 ≤ G r := by dsimp [G]; positivity
  have zP : 0 ≤ ∏ p ∈ S, (1+(1:ℚ)/p) := Finset.prod_nonneg (fun _ _ => by positivity)
  have cap := mul_le_mul G2 (mul_le_mul Gr bound zP (by norm_num))
    (mul_nonneg zr zP) (by norm_num)
  rw [eq] at cap
  norm_num at cap

end FreiTwo

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R2.H1 := by
  exact FreiTwo.two_repeated
