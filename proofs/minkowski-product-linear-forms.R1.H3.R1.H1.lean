import OMAReductions.R_minkowski_product_linear_forms_R1_H3_R1

-- Credit: @shalunov. Lean port of the finite dimensional theorem (Apache-2.0).
-- Source: https://github.com/shalunov/math/tree/96781c0e97040a529571daf089fc3f478e0d7d3e/minkowski-product-linear-forms
-- Original proof by Stanislav Shalunov with GPT-6.3 Astra Persistent. Port by Codex (GPT-6).
-- The target adapts the statement by @tushargupta-hy and R1 by @jsk1004ha.
-- Based on Ordentlich, Weiss and Klartag, and earlier work on the inhomogeneous product.
-- The Brouwer proof is adapted from harfe/fixed-point-theorems-lean4 under MIT.
-- Source: https://github.com/harfe/fixed-point-theorems-lean4
-- Left to Solve. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Copyright (c) 2026 harfe
--
-- Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the 'Software'), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:
--
-- The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.
--
-- THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

section
open Finset
namespace Mnk
noncomputable section
variable {n:ℕ}
abbrev Mat (n:ℕ):=Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n:ℕ):=Fin n→ℝ
def Hit (A:Mat n) (c:Vec n):Prop:=
  ∃ x:Fin n→ℤ,∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n

-- Quantitative arithmetic-geometric mean and the lattice product bound.
lemma log_prod_le_sum_sub {ι:Type*} (s:Finset ι) (g:ι→ℝ)
    (hpos: ∀ i∈s,0< g i):
    Real.log (∏ i∈s,g i) ≤ ∑ i∈s,(g i - 1):=by
  rw [Real.log_prod (fun i hi => (hpos i hi).ne')]
  exact sum_le_sum (fun i hi => Real.log_le_sub_one_of_pos (hpos i hi))
lemma amgm_rigid {ι:Type*} (s:Finset ι) (g:ι→ℝ)
    (hn: ∀ i∈s,0≤ g i) (hp:1 ≤ ∏ i∈s,g i)
    (hs: ∑ i∈s,g i≤(s.card:ℝ)): ∀ i∈s,g i=1:=by
  have hp':0 < ∏ i∈s,g i:=lt_of_lt_of_le zero_lt_one hp
  have hpos: ∀ i∈s,0< g i:=by
    intro i hi
    exact lt_of_le_of_ne (hn i hi) (fun h => hp'.ne' (prod_eq_zero hi h.symm))
  have hl:=Real.log_nonneg hp
  rw [Real.log_prod (fun i hi => (hpos i hi).ne')] at hl
  intro i hi
  by_contra hx
  have hlt:=sum_lt_sum (s:=s)
    (f:=fun j => Real.log (g j)) (g:=fun j => g j - 1)
    (fun j hj => Real.log_le_sub_one_of_pos (hpos j hj))
    ⟨i,hi,Real.log_lt_sub_one_of_pos (hpos i hi) hx⟩
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hlt
  linarith
lemma prod_sq_scaled (x:Vec n):
    (∏ i,(4*x i^2))=((2:ℝ)^n * ∏ i,|x i|)^2:=by
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow,← prod_pow]
  simp only [sq_abs]
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num
lemma closest_rigid (x:Vec n) (h: ∑ i,x i^2≤(n:ℝ)/4)
    (hp:(1:ℝ)/2^n ≤ ∏ i,|x i|): ∀ i,|x i| = 1/2:=by
  have hp1:1≤(2:ℝ)^n * ∏ i,|x i|:=by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity:(0:ℝ)<2^n)).mp hp
  have hu:1 ≤ ∏ i,(4*x i^2):=by
    rw [prod_sq_scaled]
    nlinarith
  have hs:(∑ i,4*x i^2)≤((univ:Finset (Fin n)).card:ℝ):=by
    rw [← mul_sum,card_univ,Fintype.card_fin]
    linarith
  intro i
  have h4:=amgm_rigid univ (fun i => 4*x i^2) (by intros; positivity) hu hs i (mem_univ i)
  nlinarith [sq_abs (x i),abs_nonneg (x i)]
lemma product_lt_of_sq_lt (x:Vec n) (h: ∑ i,x i^2<(n:ℝ)/4):
    ∏ i,|x i| < (1:ℝ)/2^n:=by
  by_contra! hp
  have hrig:=closest_rigid x h.le hp
  have hs: ∑ i,x i^2=(n:ℝ)/4:=by
    have hh: ∀ i,x i^2=(1/2:ℝ)^2:=fun i => by rw [← sq_abs (x i),hrig i]
    simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact h.ne hs
lemma diagonal_hit (d c:Vec n) (hd: ∀ i,d i≠0):
    Hit (Matrix.diagonal d) c:=by
  refine ⟨fun i => round (c i/d i),?_⟩
  have h2:(2:ℝ)^n=(∏ _:Fin n,(2:ℝ)):=by simp
  rw [Matrix.det_diagonal,Finset.abs_prod,h2,← prod_div_distrib]
  apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
  intro i _
  simp only [Matrix.diagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rw [show d i * ↑(round (c i/d i)) - c i =
          d i*((round (c i/d i):ℝ) - c i/d i) by
       rw [mul_sub,mul_div_cancel₀ _ (hd i)],abs_mul,abs_sub_comm]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
    (abs_sub_round (c i/d i)) (abs_nonneg (d i))
end
end Mnk
end
section
open Finset
namespace Mnk
noncomputable section
variable {n:ℕ}
def IsSpin (x:Vec n):Prop:= ∀ i,x i=1∨x i = -1
def Cross (H:Mat n) (x:Vec n):ℝ:=
  ∑ i,∑ j,x i*H i j*x j
def Corner (H:Mat n) (b x:Vec n) (i:Fin n):ℝ:=
  x i*((x i + ∑ j,H i j*x j)+b i)
lemma spin_neg {x:Vec n} (h:IsSpin x):IsSpin (-x):=by
  intro i
  rcases h i with q | q <;> simp [q]
lemma paired (H:Mat n) (b x:Vec n) (h:IsSpin x):
    (∑ i,(Corner H b x i - 1))+(∑ i,(Corner H b (-x) i - 1)) =
      2*Cross H x:=by
  rw [← sum_add_distrib,Cross,mul_sum]
  apply sum_congr rfl
  intro i _
  have he:(∑ j,x i*H i j*x j)=x i * ∑ j,H i j*x j:=by
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [he]
  simp only [Corner,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rcases h i with hi | hi <;> rw [hi] <;> ring
lemma cross_avg (H:Mat n) (hz: ∀ i,H i i=0) (x:Vec n) (k:Fin n) (hk:x k=0):
    Cross H (Function.update x k 1)+Cross H (Function.update x k (-1))=2*Cross H x:=by
  unfold Cross
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hi:i=k <;> by_cases hj:j=k <;>
    simp [hi,hj,hz,hk]
  ring
lemma cross_extend (H:Mat n) (hz: ∀ i,H i i=0) (r:ℝ)
    (hs: ∀ x:Vec n,IsSpin x→ r< Cross H x)
    (x:Vec n) (hx: ∀ i,x i=0∨x i=1∨x i = -1):
    r< Cross H x:=by
  suffices h: ∀ s:Finset (Fin n),∀ x:Vec n,
      (∀ i,x i=0∨x i=1∨x i = -1) →
      (∀ i,i∉s→ x i=1∨x i = -1)→ r< Cross H x by
    exact h univ x hx (fun i hi => (hi (mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y _ h
    exact hs y (fun i => h i (notMem_empty i))
  | @insert k s _ ih =>
    intro y h h'
    by_cases hk:y k=0
    · have aux: ∀ a:ℝ,(a=1∨a = -1)→ r< Cross H (Function.update y k a):=by
        intro a ha
        apply ih
        · intro i
          by_cases hi:i=k
          · rw [hi,Function.update_self]
            exact Or.inr ha
          · rw [Function.update_of_ne hi]
            exact h i
        · intro i hi
          by_cases hik:i=k
          · rw [hik,Function.update_self]; exact ha
          · rw [Function.update_of_ne hik]; exact h' i (by simp [hik,hi])
      linarith [cross_avg H hz y k hk,aux 1 (Or.inl rfl),aux (-1) (Or.inr rfl)]
    · apply ih y h
      intro i hi
      by_cases hik:i=k
      · exact hik.symm ▸ ((h k).resolve_left hk)
      · exact h' i (by simp [hik,hi])
lemma cross_pair (H:Mat n) (hz: ∀ i,H i i=0) (i j:Fin n) (a:ℝ):
    Cross H (fun k => (if k=i then 1 else 0)+(if k=j then a else 0)) =
    a*(H i j+H j i):=by
  simp only [Cross,add_mul,mul_add,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,sum_add_distrib,sum_ite_eq',mem_univ,if_true,hz]
  ring
lemma corner_symm (H:Mat n) (hz: ∀ i,H i i=0) (b:Vec n)
    (hd:1/2≤(1+H).det)
    (hc: ∀ x,IsSpin x→(∀ i,0< Corner H b x i)∧(1+H).det < ∏ i,Corner H b x i):
    0<1 - (1+H).det ∧ ∀ i j,i≠ j → |H i j+H j i| ≤ 2*(1 - (1+H).det):=by
  have hdp:0<(1+H).det:=by linarith
  have hl: ∀ x:Vec n,IsSpin x→ Real.log (1+H).det < ∑ i,(Corner H b x i - 1):=by
    intro x hx
    exact (Real.log_lt_log hdp (hc x hx).2).trans_le
       (log_prod_le_sum_sub univ (Corner H b x) (fun i _ => (hc x hx).1 i))
  have hh: ∀ x:Vec n,IsSpin x→ Real.log (1+H).det< Cross H x:=by
    intro x hx
    linarith [hl x hx,hl (-x) (spin_neg hx),paired H b x hx]
  have hm:Real.log (1+H).det<0:=by
    simpa [Cross] using cross_extend H hz _ hh (0:Vec n) (fun _ => Or.inl rfl)
  have hn:(1+H).det<1:=lt_of_not_ge (fun h => hm.not_ge (Real.log_nonneg h))
  have ht:=Real.log_le_sub_one_of_pos (inv_pos.mpr hdp)
  rw [Real.log_inv] at ht
  have hmul:=mul_le_mul_of_nonneg_left ht hdp.le
  rw [mul_sub,mul_inv_cancel₀ hdp.ne',mul_one] at hmul
  have hlow: -2*(1-(1+H).det)≤ Real.log (1+H).det:=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (neg_nonneg.mpr hm.le)]
  refine ⟨by linarith,?_⟩
  intro i j hij
  have hp: ∀ a:ℝ,a=1∨a= -1→ Real.log (1+H).det< a*(H i j+H j i):=by
    intro a ha
    rw [← cross_pair H hz i j]
    apply cross_extend H hz _ hh
    intro k
    by_cases hi:k=i
    · simp [hi,hij]
    · by_cases hj:k=j
      · simp only [if_neg hi,if_pos hj,zero_add]
        exact Or.inr ha
      · simp [hi,hj]
  exact abs_le.mpr ⟨by linarith [hp 1 (Or.inl rfl)],by linarith [hp (-1) (Or.inr rfl)]⟩
end
end Mnk
end
section
open Finset Equiv Equiv.Perm
namespace Mnk
noncomputable section
variable {n:ℕ}
def DetTerm (H:Mat n) (σ:Perm (Fin n)):ℝ:=
  σ.sign•(∏ i,(1+H) (σ i) i)
lemma det_term_eq (H:Mat n) (hz: ∀ i,H i i=0) (σ:Perm (Fin n)):
    DetTerm H σ=σ.sign•(∏ i∈σ.support,H (σ i) i):=by
  unfold DetTerm
  rw [← prod_subset (subset_univ σ.support) (f:=fun i => (1+H) (σ i) i)
    (fun i _ hi => by
      have hi':=not_ne_iff.mp (mt mem_support.mpr hi)
      simp [hi',hz])]
  have hx:(∏ i∈σ.support,(1+H) (σ i) i) = ∏ i∈σ.support,H (σ i) i:=by
    apply prod_congr rfl
    intro i hi
    simp [mem_support.mp hi]
  rw [hx]
lemma det_term_one (H:Mat n) (hz: ∀ i,H i i=0):DetTerm H 1=1:=by
  rw [det_term_eq H hz]
  simp
lemma det_term_swap (H:Mat n) (hz: ∀ i,H i i=0) {i j:Fin n} (hij:i≠ j):
    DetTerm H (swap i j) = -(H i j*H j i):=by
  rw [det_term_eq H hz,support_swap hij,prod_pair hij,swap_apply_left,swap_apply_right,
    sign_swap hij]
  simp [mul_comm]
lemma det_term_big (H:Mat n) (hz: ∀ i,H i i=0)
    {t:ℝ} (ht:0≤ t) (ht1:t≤1) (hbound: ∀ i j,|H i j| ≤ t)
    (σ:Perm (Fin n)) (hσ:3≤ σ.support.card): -(t^3)≤ DetTerm H σ:=by
  have hprod: |∏ i∈σ.support,H (σ i) i| ≤ t^3:=by
    rw [abs_prod]
    calc
      _ ≤ ∏ _∈σ.support,t:=Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hbound _ _)
      _≤ t^3:=by rw [prod_const]; exact pow_le_pow_of_le_one ht ht1 hσ
  rw [det_term_eq H hz]
  rcases Int.units_eq_one_or σ.sign with hh|hh
  · rw [hh,one_smul]; exact (abs_le.mp hprod).1
  · rw [hh]; simpa using neg_le_neg (abs_le.mp hprod).2
lemma swap_bound (H:Mat n) (hz: ∀ i,H i i=0)
    {t S:ℝ} (ht:0≤ t) (_hS:0< S) (hbound: ∀ i j,|H i j| ≤ t)
    (hsym: ∀ i j,i≠ j → |H i j+H j i| ≤ 2*S)
    {i j:Fin n} (hij:i≠ j):
    H i j ^2 - 2*t*S≤ DetTerm H (swap i j):=by
  rw [det_term_swap H hz hij]
  have h:=mul_le_mul (hbound i j) (hsym i j hij) (abs_nonneg _) ht
  rw [← abs_mul] at h
  nlinarith [(le_abs_self _).trans h]
def permCount (n:ℕ):ℝ:=Fintype.card (Perm (Fin n))
lemma det_obstruction (H:Mat n) (hz: ∀ i,H i i=0)
    (hsmall: ∀ i j,4*permCount n * |H i j| ≤ 1)
    (hd:0<1 - (1+H).det)
    (hsym: ∀ i j,i≠ j → |H i j+H j i| ≤ 2*(1-(1+H).det)):False:=by
  let S:=1 - (1+H).det
  let N:=permCount n
  have hn:1≤ N:=by
    change (1:ℝ) ≤ ↑(Fintype.card (Perm (Fin n)))
    exact_mod_cast Fintype.card_pos (α:=Perm (Fin n))
  have hS:0< S:=hd
  have hne:H≠0:=by
    intro h
    simp [h] at hd
  have hpair: ∃ i j,H i j≠0:=by
    by_contra! hf
    exact hne (Matrix.ext (fun i j => hf i j))
  obtain ⟨a,b,hab⟩:=hpair
  let:Nonempty (Fin n):=⟨a⟩
  obtain ⟨⟨i,j⟩,_,hm⟩:=exists_max_image univ (fun p:Fin n × Fin n => |H p.1 p.2|)
    univ_nonempty
  let t:= |H i j|
  have hbound: ∀ i j,|H i j| ≤ t:=fun i j => hm (i,j) (mem_univ _)
  have ht:0< t:=(abs_pos.mpr hab).trans_le (hbound a b)
  have hij:i≠ j:=by
    intro h
    have hz':H i j=0:=by rw [h,hz]
    exact (abs_pos.mp ht) hz'
  have htN:4*N*t≤1:=hsmall i j
  have ht1:t≤1:=by nlinarith
  let e:=2*t*S+t^3
  have he:0≤ e:=by unfold e; positivity
  have hnn: ∀ σ:Perm (Fin n),0≤ DetTerm H σ+e:=by
    intro σ
    by_cases hs:σ=1
    · rw [hs,det_term_one H hz]; linarith
    have hc:=two_le_card_support_of_ne_one hs
    by_cases hc':σ.support.card=2
    · obtain ⟨k,l,hkl,rfl⟩:=card_support_eq_two.mp hc'
      have hh:=swap_bound H hz ht.le hS hbound hsym hkl
      change 0≤ _+(2*t*S+t^3)
      nlinarith [sq_nonneg (H k l),show 0< t^3 by positivity]
    · have hh:=det_term_big H hz ht.le ht1 hbound σ (by omega)
      unfold e
      nlinarith
  have hp:(swap i j:Perm (Fin n))≠1:=by
    intro h
    have h':=DFunLike.congr_fun h i
    simp [hij.symm] at h'
  have hh:=sum_le_sum_of_subset_of_nonneg (s:={1,swap i j}) (t:=univ)
    (f:=fun σ => DetTerm H σ+e) (subset_univ _) (fun σ _ _ => hnn σ)
  rw [sum_pair hp.symm,det_term_one H hz,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul] at hh
  have hdet:(∑ σ,DetTerm H σ)=(1+H).det:=(Matrix.det_apply _).symm
  rw [hdet] at hh
  have hsw:t^2 - 2*t*S≤ DetTerm H (swap i j):=by
    rw [show t^2=H i j^2 by exact sq_abs _]
    exact swap_bound H hz ht.le hS hbound hsym hij
  have hsum:1+t^2≤(1+H).det+N*e:=by
    change 1+e+(DetTerm H (swap i j)+e)≤(1+H).det+N*e at hh
    have hx:2*t*S≤ e:=le_add_of_nonneg_right (by positivity)
    linarith
  have hupper:N*e≤ S/2+t^2/4:=by
    unfold e
    nlinarith [mul_le_mul_of_nonneg_right htN hS.le,mul_le_mul_of_nonneg_right htN (sq_nonneg t)]
  have heq:(1+H).det=1-S:=by unfold S; ring
  nlinarith
end
end Mnk
end
section
open Finset
namespace Mnk
noncomputable section
variable {n:ℕ}
def offset (H:Mat n) (c:Vec n):Vec n:=
  fun i => 2*c i - ∑ j,(1+H) i j
lemma abs_of_spin (x:Vec n) (h:IsSpin x) (i:Fin n): |x i| = 1:=by
  rcases h i with hx|hx <;> simp [hx]
lemma spin_square (x:Vec n) (h:IsSpin x) (i:Fin n):x i*x i=1:=by
  rcases h i with hx|hx <;> simp [hx]
lemma corner_pos (H:Mat n) (b:Vec n) (hsmall: ∀ i,(∑ j,|H i j|) + |b i| < 1)
    (x:Vec n) (h:IsSpin x) (i:Fin n):0< Corner H b x i:=by
  have hz: |(∑ j,H i j*x j)+b i| < 1:=by
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    apply lt_of_le_of_lt (add_le_add_left (abs_sum_le_sum_abs _ _) _)
    simpa [abs_mul,abs_of_spin x h] using hsmall i
  unfold Corner
  rw [add_assoc,mul_add,spin_square x h i]
  have hb: |x i*((∑ j,H i j*x j)+b i)| < 1:=by
    simpa [abs_mul,abs_of_spin x h] using hz
  linarith [(abs_lt.mp hb).1]
lemma corner_value (H:Mat n) (c x:Vec n) (h:IsSpin x) (z:Fin n→ℤ)
    (hz: ∀ i,2*(z i:ℝ)=1-x i) (i:Fin n):
    |Corner H (offset H c) x i| = 2 * |(∑ j,(1+H) i j*(z j:ℝ)) - c i|:=by
  have aux: ∑ j,(1+H) i j*x j=x i + ∑ j,H i j*x j:=by
    simp [Matrix.one_apply,add_mul,sum_add_distrib,ite_mul]
  have hz':2*(∑ j,(1+H) i j*(z j:ℝ)) =
      (∑ j,(1+H) i j) - (∑ j,(1+H) i j*x j):=by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm,hz j]
    ring
  unfold Corner offset
  rw [abs_mul,abs_of_spin x h,one_mul,← aux]
  have he:(∑ j,(1+H) i j*x j)+(2*c i - ∑ j,(1+H) i j) =
      -(2*((∑ j,(1+H) i j*(z j:ℝ)) - c i)):=by linarith
  rw [he,abs_neg,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
lemma local_center_hit (H:Mat n) (c:Vec n)
    (hz: ∀ i,H i i=0) (hd:1/2≤(1+H).det)
    (hs: ∀ i j,4*permCount n * |H i j| ≤ 1)
    (hc: ∀ i,(∑ j,|H i j|) + |offset H c i| < 1):
    Hit (1+H) c:=by
  by_contra hf
  have hcorner: ∀ x,IsSpin x→(∀ i,0< Corner H (offset H c) x i) ∧
      (1+H).det < ∏ i,Corner H (offset H c) x i:=by
    intro x hx
    have hp:=corner_pos H _ hc x hx
    refine ⟨hp,?_⟩
    let z:Fin n→ℤ:=fun i => if x i=1 then 0 else 1
    have hz': ∀ i,2*(z i:ℝ)=1-x i:=by
      intro i
      rcases hx i with hi|hi <;> norm_num [z,hi]
    have hlt: |(1+H).det| / 2^n < ∏ i,|(∑ j,(1+H) i j*(z j:ℝ)) - c i|:=
      lt_of_not_ge (fun h => hf ⟨z,h⟩)
    have ht:(1+H).det<(2:ℝ)^n*(∏ i,|(∑ j,(1+H) i j*(z j:ℝ)) - c i|):=by
      rw [mul_comm]
      exact lt_of_le_of_lt (le_abs_self _) ((div_lt_iff₀ (by positivity)).mp hlt)
    have eq:(∏ i,Corner H (offset H c) x i) =
        ∏ i,(2 * |(∑ j,(1+H) i j*(z j:ℝ)) - c i|):=by
      apply prod_congr rfl
      intro i _
      rw [← corner_value H c x hx z hz' i,abs_of_pos (hp i)]
    rw [eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact ht
  obtain ⟨hdef,hsym⟩:=corner_symm H hz _ hd hcorner
  exact det_obstruction H hz hs hdef hsym
lemma row_rescale (A:Mat n) (c d:Vec n) (hd: ∀ i,d i≠0)
    (h:Hit (Matrix.diagonal d*A) (fun i => d i*c i)):Hit A c:=by
  obtain ⟨x,hx⟩:=h
  refine ⟨x,?_⟩
  have ht:0 < ∏ i,|d i|:=prod_pos (fun i _ => abs_pos.mpr (hd i))
  have he:(∏ i,|(∑ j,(Matrix.diagonal d*A) i j*(x j:ℝ)) -
      (fun i => d i*c i) i|) =
      (∏ i,|d i|) * ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i|:=by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [Matrix.diagonal_mul,mul_assoc,← mul_sum,← mul_sub,abs_mul]
  rw [he,Matrix.det_mul,Matrix.det_diagonal,abs_mul,abs_prod,mul_div_assoc] at hx
  exact (mul_le_mul_iff_right₀ ht).mp hx
end
end Mnk
end
section
open Filter Topology Finset
namespace Mnk
noncomputable section
variable {n:ℕ}
def VLim (x:ℕ→ Vec n) (y:Vec n):Prop:= ∀ i,Tendsto (fun k => x k i) atTop (𝓝 (y i))
def MLim (A:ℕ→ Mat n) (B:Mat n):Prop:=
  ∀ i j,Tendsto (fun k => A k i j) atTop (𝓝 (B i j))
lemma MLim.tendsto {A:ℕ→ Mat n} {B:Mat n} (h:MLim A B):Tendsto A atTop (𝓝 B):=by
  exact (show Tendsto (fun k i j => A k i j) atTop (𝓝 (fun i j => B i j))
    from tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (h i)))
lemma MLim.det {A:ℕ→ Mat n} {B:Mat n} (h:MLim A B):
    Tendsto (fun k => (A k).det) atTop (𝓝 B.det):=
  (continuous_id.matrix_det (n:=Fin n) (R:=ℝ)).continuousAt.tendsto.comp h.tendsto
lemma center_limit {H:ℕ→ Mat n} {c:ℕ→ Vec n}
    (hh:MLim H 0) (hc:VLim c (fun _ => 1/2)):
    ∀ i,Tendsto (fun k => (∑ j,|H k i j|) + |offset (H k) (c k) i|) atTop (𝓝 0):=by
  intro i
  have h0:Tendsto (fun k => ∑ j,|H k i j|) atTop (𝓝 0):=by
    simpa using tendsto_finsetSum univ (fun j _ => (hh i j).abs)
  have h1:Tendsto (fun k => ∑ j,(1+H k) i j) atTop (𝓝 1):=by
    have hh': ∀ j,Tendsto (fun k => (1+H k) i j) atTop (𝓝 ((1:Mat n) i j)):=by
      intro j
      simpa using (tendsto_const_nhds (x:=(1:Mat n) i j)).add (hh i j)
    simpa [Matrix.one_apply] using tendsto_finsetSum univ (fun j _ => hh' j)
  have ht:=h0.add (((hc i).const_mul 2).sub h1).abs
  norm_num [offset] at ht ⊢
  exact ht
lemma eventual_hit {A:ℕ→ Mat n} {c:ℕ→ Vec n}
    (ha:MLim A 1) (hc:VLim c (fun _ => 1/2)):
    ∀ᶠ k in atTop,Hit (A k) (c k):=by
  let d:ℕ→ Vec n:=fun k i => (A k i i)⁻¹
  let B:=fun k => Matrix.diagonal (d k)*A k
  let H:=fun k => B k - 1
  let y:ℕ→ Vec n:=fun k i => d k i*c k i
  have hdiag: ∀ i,Tendsto (fun k => A k i i) atTop (𝓝 1):=fun i => by simpa using ha i i
  have hd: ∀ i,Tendsto (fun k => d k i) atTop (𝓝 1):=fun i => by
    simpa [d] using (hdiag i).inv₀ one_ne_zero
  have hb:MLim B 1:=by
    intro i j
    simpa [B,Matrix.diagonal_mul] using (hd i).mul (ha i j)
  have hh:MLim H 0:=by
    intro i j
    simpa [H] using (hb i j).sub (tendsto_const_nhds (x:=(1:Mat n) i j))
  have hy:VLim y (fun _ => 1/2):=fun i => by
    simpa [y] using (hd i).mul (hc i)
  have ep: ∀ᶠ k in atTop,∀ i,0< A k i i:=
    eventually_all.mpr (fun i => (hdiag i).eventually_const_lt zero_lt_one)
  have ed: ∀ᶠ k in atTop,1/2<(B k).det:=
    hb.det.eventually_const_lt (by simp; norm_num)
  have es: ∀ᶠ k in atTop,∀ i j,4*permCount n * |H k i j| < 1:=by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    exact ((hh i j).abs.const_mul (4*permCount n)).eventually_lt_const (by simp)
  have ec: ∀ᶠ k in atTop,∀ i,(∑ j,|H k i j|) + |offset (H k) (y k) i| < 1:=
    eventually_all.mpr (fun i => (center_limit hh hy i).eventually_lt_const zero_lt_one)
  filter_upwards [ep,ed,es,ec] with k hk he hs hct
  have hz: ∀ i,H k i i=0:=by
    intro i
    simp [H,B,d,Matrix.diagonal_mul,(hk i).ne']
  have heq:1+H k=B k:=by unfold H; abel
  have he':1/2≤(1+H k).det:=heq.symm ▸ he.le
  have hh':=local_center_hit (H k) (y k) hz he' (fun i j => (hs i j).le) hct
  rw [heq] at hh'
  exact row_rescale (A k) (c k) (d k) (fun i => inv_ne_zero (hk i).ne') hh'
end
end Mnk
end
section
open Filter Topology Finset Matrix
namespace Mnk
noncomputable section
variable {n:ℕ}
def ZVec (x:Vec n):Prop:= ∀ i,∃ z:ℤ,x i=z
def ZMat (A:Mat n):Prop:= ∀ i j,∃ z:ℤ,A i j=z
def ProdErr (A:Mat n) (c x:Vec n):ℝ:= ∏ i,|(c - A *ᵥ x) i|
def Far (A:Mat n) (c:Vec n):Prop:=
  ∀ x,ZVec x→(1:ℝ)/2^n≤ ProdErr A c x
def Cubic (A:Mat n):Prop:=
  ∃ U:Mat n,ZMat U ∧ |U.det| = 1∧(A*U)ᵀ*(A*U)=1
lemma ZVec.add {x y:Vec n} (hx:ZVec x) (hy:ZVec y):ZVec (x+y):=by
  intro i
  obtain ⟨a,ha⟩:=hx i
  obtain ⟨b,hb⟩:=hy i
  exact ⟨a+b,by simp [ha,hb]⟩
lemma ZMat.act {U:Mat n} (hu:ZMat U) {x:Vec n} (hx:ZVec x):ZVec (U *ᵥ x):=by
  intro i
  choose z hz using hu i
  choose w hw using hx
  refine ⟨∑ j,z j*w j,?_⟩
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,hz,hw]
lemma hit_iff (A:Mat n) (c:Vec n):
    Hit A c ↔ ∃ v,ZVec v∧ProdErr A c v ≤ |A.det| / 2^n:=by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun i => (x i:ℝ),fun i => ⟨x i,rfl⟩,?_⟩
    simpa only [ProdErr,Matrix.mulVec,dotProduct,Pi.sub_apply,abs_sub_comm] using hx
  · rintro ⟨v,hv,h⟩
    choose x hx using hv
    exact ⟨x,by simpa only [ProdErr,Matrix.mulVec,dotProduct,Pi.sub_apply,hx,
      abs_sub_comm] using h⟩
lemma hit_change (A U:Mat n) (c b:Vec n) (hu:ZMat U) (hdu: |U.det| = 1)
    (hb:ZVec b) (h:Hit (A*U) (c - A *ᵥ b)):Hit A c:=by
  obtain ⟨v,hv,hv'⟩:=(hit_iff _ _).mp h
  refine (hit_iff _ _).mpr ⟨b+U *ᵥ v,hb.add (hu.act hv),?_⟩
  rw [det_mul,abs_mul,hdu,mul_one] at hv'
  simpa only [ProdErr,mulVec_add,mulVec_mulVec,← sub_sub] using hv'
lemma hit_move (A U:Mat n) (c:Vec n) (hu:ZMat U) (hdu: |U.det| = 1)
    (h:Hit (A*U) c):Hit A c:=by
  apply hit_change A U c 0 hu hdu (fun i => ⟨0,by simp⟩)
  simpa using h
lemma hit_translate (A:Mat n) (c b:Vec n) (hb:ZVec b)
    (h:Hit A (c - A *ᵥ b)):Hit A c:=by
  apply hit_change A 1 c b (by
    intro i j
    by_cases hij:i=j
    · exact ⟨1,by simp [Matrix.one_apply,hij]⟩
    · exact ⟨0,by simp [Matrix.one_apply,hij]⟩) (by simp) hb
  simpa using h
lemma Far.change {A:Mat n} {c:Vec n} (hf:Far A c) {U:Mat n} (hu:ZMat U):
    Far (A*U) c:=by
  intro x hx
  simpa only [ProdErr,mulVec_mulVec] using hf _ (hu.act hx)
lemma Far.translate {A:Mat n} {c:Vec n} (hf:Far A c) {b:Vec n} (hb:ZVec b):
    Far A (c - A *ᵥ b):=by
  intro x hx
  simpa only [ProdErr,mulVec_add,← sub_sub] using hf _ (hb.add hx)
lemma MLim.mulConst {A:ℕ→ Mat n} {B:Mat n} (h:MLim A B) (U:Mat n):
    MLim (fun k => A k*U) (B*U):=by
  intro i j
  simpa only [Matrix.mul_apply] using
    tendsto_finsetSum univ (fun l _ => (h i l).mul_const (U l j))
lemma MLim.act {A:ℕ→ Mat n} {B:Mat n} (h:MLim A B)
    {x:ℕ→ Vec n} {y:Vec n} (hx:VLim x y):
    VLim (fun k => A k *ᵥ x k) (B *ᵥ y):=by
  intro i
  simpa only [Matrix.mulVec,dotProduct] using
    tendsto_finsetSum univ (fun j _ => (h i j).mul (hx j))
lemma MLim.actConst {A:ℕ→ Mat n} {B:Mat n} (h:MLim A B) (x:Vec n):
    VLim (fun k => A k *ᵥ x) (B *ᵥ x):=h.act (x:=fun _ => x) (fun _ => tendsto_const_nhds)
lemma VLim.sub {c x:ℕ→ Vec n} {b y:Vec n} (h:VLim c b) (h':VLim x y):
    VLim (fun k => c k - x k) (b-y):=fun i => (h i).sub (h' i)
lemma far_limit {A:ℕ→ Mat n} {c:ℕ→ Vec n} {B:Mat n} {b:Vec n}
    (ha:MLim A B) (hc:VLim c b) (hdet: ∀ k,|(A k).det| = 1)
    (hf: ∀ k,¬ Hit (A k) (c k)):Far B b:=by
  intro x hx
  have ht:Tendsto (fun k => ProdErr (A k) (c k) x) atTop (𝓝 (ProdErr B b x)):=
    tendsto_finsetProd univ (fun i _ => ((hc.sub (ha.actConst x)) i).abs)
  apply ge_of_tendsto ht
  exact Eventually.of_forall (fun k => le_of_not_gt (fun h =>
    hf k ((hit_iff _ _).mpr ⟨x,hx,by rw [hdet k]; exact h.le⟩)))
end
end Mnk
end
section
open Filter Topology Finset Matrix
namespace Mnk
noncomputable section
variable {n:ℕ}
def Half (n:ℕ):Vec n:=fun _ => 1/2
lemma ortho_sq (O:Mat n) (hO:Oᵀ*O=1) (x:Vec n):
    (∑ i,(O *ᵥ x) i^2) = ∑ i,x i^2:=by
  have h:(O *ᵥ x) ⬝ᵥ (O *ᵥ x)=x ⬝ᵥ x:=by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hO,one_mulVec]
  simpa only [dotProduct,pow_two] using h
lemma sq_quarter {x:Vec n} (h: ∀ i,|x i| = 1/2):
    (∑ i,x i^2)=(n:ℝ)/4:=by
  have hh: ∀ i,x i^2=(1/2:ℝ)^2:=fun i => by rw [← sq_abs (x i),h i]
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
lemma half_diff {a b:ℝ} (ha: |a| = 1/2) (hb: |b| = 1/2): ∃ z:ℤ,a - b=z:=by
  rw [abs_eq (by norm_num:(0:ℝ)≤1/2)] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨0,by norm_num [ha,hb]⟩
  · exact ⟨1,by norm_num [ha,hb]⟩
  · exact ⟨-1,by norm_num [ha,hb]⟩
  · exact ⟨0,by norm_num [ha,hb]⟩
lemma far_center (O:Mat n) (c:Vec n) (hO:Oᵀ*O=1) (hf:Far O c):
    ∃ z,ZVec z∧c - O *ᵥ z=O *ᵥ Half n:=by
  let p:=Oᵀ *ᵥ c
  let z:Vec n:=fun i => round (p i)
  have hz:ZVec z:=fun i => ⟨round (p i),rfl⟩
  have hq:O *ᵥ p=c:=by
    unfold p
    rw [mulVec_mulVec,mul_eq_one_comm.mp hO,one_mulVec]
  have he:O *ᵥ (p - z)=c - O *ᵥ z:=by rw [mulVec_sub,hq]
  have hs:(n:ℝ)/4 ≤ ∑ i,(p-z) i^2:=by
    by_contra! h
    rw [← ortho_sq O hO,he] at h
    exact (product_lt_of_sq_lt _ h).not_ge (hf z hz)
  have hl: ∀ i∈(univ:Finset (Fin n)),(p-z) i^2≤(1/2:ℝ)^2:=by
    intro i _
    rw [sq_le_sq,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
    exact abs_sub_round _
  have hh: ∀ i,|(p-z) i| = 1/2:=by
    have hq':(∑ _:Fin n,(1/2:ℝ)^2)=(n:ℝ)/4:=by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    have heq:=(sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) (hq'.trans_le hs))
    intro i
    apply (sq_eq_sq₀ (abs_nonneg ((p-z) i)) (by norm_num:(0:ℝ)≤1/2)).mp
    rw [sq_abs,heq i (mem_univ i)]
  have hint:ZVec (p-z-Half n):=fun i =>
    half_diff (hh i) (show |Half n i| = 1/2 by norm_num [Half])
  refine ⟨z+(p-z-Half n),hz.add hint,?_⟩
  rw [show z+(p-z-Half n)=p-Half n by abel,mulVec_sub,hq,sub_sub_cancel]
lemma far_rotated (O:Mat n) (hO:Oᵀ*O=1) (hf:Far O (O *ᵥ Half n)):
    ZMat O∧ZVec (O *ᵥ Half n - Half n):=by
  have hbase: ∀ i,|(O *ᵥ Half n) i| = 1/2:=by
    have hq:=(ortho_sq O hO (Half n)).trans (sq_quarter (fun i => by norm_num [Half]))
    apply closest_rigid _ hq.le
    simpa [ProdErr] using hf 0 (fun i => ⟨0,by simp⟩)
  refine ⟨?_,fun i => half_diff (hbase i) (show |Half n i| = 1/2 by norm_num [Half])⟩
  intro i j
  let e:Vec n:=Pi.single j (1:ℝ)
  have he:ZVec e:=by
    intro k
    by_cases h:k=j
    · exact ⟨1,by simp [e,Pi.single_apply,h]⟩
    · exact ⟨0,by simp [e,Pi.single_apply,h]⟩
  have hh: ∀ k,|(Half n - e) k| = 1/2:=by
    intro k
    by_cases h:k=j <;> norm_num [Half,e,Pi.single_apply,h]
  have hs:=(ortho_sq O hO (Half n - e)).trans (sq_quarter hh)
  rw [mulVec_sub] at hs
  have hx:=closest_rigid _ hs.le (hf e he) i
  obtain ⟨z,hz⟩:=half_diff (hbase i) hx
  use z
  simpa [e,Matrix.mulVec_single_one,Matrix.col] using hz
lemma cubic_forces_witness {A:ℕ→ Mat n} {c:ℕ→ Vec n} {B:Mat n} {b:Vec n}
    (ha:MLim A B) (hc:VLim c b) (hdet: ∀ k,|(A k).det| = 1)
    (hcu:Cubic B): ∃ k,Hit (A k) (c k):=by
  by_contra! hf
  obtain ⟨U,hu,hd,hO⟩:=hcu
  let O:=B*U
  have hfar:Far O b:=(far_limit ha hc hdet hf).change hu
  obtain ⟨z,hz,he⟩:=far_center O b hO hfar
  have hf':=hfar.translate hz
  rw [he] at hf'
  obtain ⟨ho,hq⟩:=far_rotated O hO hf'
  have hOt:ZMat Oᵀ:=fun i j => ho j i
  have hdt: |Oᵀ.det| = 1:=by
    have hh:Oᵀ*O=1:=hO
    have he':=congrArg Matrix.det hh
    rw [det_mul,det_transpose,det_one] at he'
    rw [det_transpose]
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,pow_two,he',one_pow]
  have ha':=(ha.mulConst U).mulConst Oᵀ
  rw [show B*U*Oᵀ=1 from mul_eq_one_comm.mp hO] at ha'
  have hc':=(hc.sub ((ha.mulConst U).actConst z)).sub (ha'.actConst (O *ᵥ Half n - Half n))
  change VLim _ (b - O *ᵥ z - (1:Mat n) *ᵥ (O *ᵥ Half n - Half n)) at hc'
  rw [he,one_mulVec,sub_sub_cancel] at hc'
  obtain ⟨k,hk⟩:=(eventual_hit ha' hc').exists
  exact hf k (hit_move _ _ _ hu hd (hit_translate _ _ _ hz
    (hit_move _ _ _ hOt hdt (hit_translate _ _ _ hq hk))))
end
end Mnk
end
section
open Filter Topology Finset Matrix
namespace Mnk
noncomputable section
variable {n:ℕ}
def Stable (A:Mat n):Prop:=
  |A.det| = 1 ∧ ∀ r:ℕ,1≤ r→ r< n → ∀ U:Matrix (Fin n) (Fin r) ℝ,
    (∀ i j,∃ a:ℤ,U i j=a) →
    let G:=(A*U)ᵀ*(A*U)
    G.det≠0→1≤ G.det
def OrbitStability (n:ℕ):Prop:=
  ∀ A:Mat n,|A.det| = 1 →
  ∃ (B:Mat n) (d:ℕ→ Vec n) (U:ℕ→ Mat n),Stable B ∧
    (∀ k,(∀ i,0< d k i)∧(∏ i,d k i)=1∧ZMat (U k) ∧ |(U k).det| = 1) ∧
    MLim (fun k => diagonal (d k)*A*U k) B
def StableCover (n:ℕ):Prop:=
  ∀ B:Mat n,Stable B → ∀ b:Vec n,
    (∀ x,ZVec x→(n:ℝ)/4 ≤ ∑ i,(b-B *ᵥ x) i^2)→ Cubic B
lemma norm_move (A:Mat n) (hA: |A.det| = 1) (d:Vec n) (U:Mat n)
    (h:(∀ i,0< d i)∧(∏ i,d i)=1∧ZMat U ∧ |U.det| = 1):
    |(diagonal d*A*U).det| = 1:=by
  rw [det_mul,det_mul,det_diagonal,abs_mul,abs_mul,h.2.1,hA,h.2.2.2]
  norm_num
lemma coord_residual (A:Mat n) (ha: |A.det| = 1) (c:Vec n):
    ∃ z t:Vec n,ZVec z∧t∈Set.Icc (fun _ => -1/2:Vec n) (fun _ => 1/2:Vec n)
      ∧ c - A *ᵥ z=A *ᵥ t:=by
  have hd:A.det≠0:=fun he => by simp [he] at ha
  let a:=A⁻¹ *ᵥ c
  let z:Vec n:=fun i => round (a i)
  refine ⟨z,a-z,fun i => ⟨round (a i),rfl⟩,?_,?_⟩
  · exact ⟨fun i => by
       change -1/2≤ a i - ↑(round (a i))
       simpa [neg_div] using (abs_le.mp (abs_sub_round (a i))).1,
       fun i => (abs_le.mp (abs_sub_round (a i))).2⟩
  · unfold a
    rw [mulVec_sub,mulVec_mulVec,mul_nonsing_inv A (IsUnit.mk0 _ hd),one_mulVec]
lemma limit_contradiction {A:ℕ→ Mat n} {B:Mat n} (ha:MLim A B)
    (hdet: ∀ k,|(A k).det| = 1) (hB:Stable B)
    (hc:StableCover n) (c:ℕ→ Vec n): ∃ k,Hit (A k) (c k):=by
  by_contra! hf
  choose z t hz ht he using fun k => coord_residual (A k) (hdet k) (c k)
  obtain ⟨v,_,φ,hφ,hv⟩:=(isCompact_Icc).tendsto_subseq ht
  have ha':MLim (A ∘ φ) B:=fun i j => (ha i j).comp hφ.tendsto_atTop
  have hl:VLim (fun k => A (φ k) *ᵥ t (φ k)) (B *ᵥ v):=
    ha'.act (x:=t ∘ φ) (tendsto_pi_nhds.mp hv)
  have hf': ∀ k,¬ Hit (A (φ k)) (A (φ k) *ᵥ t (φ k)):=by
    intro k hk
    rw [← he (φ k)] at hk
    exact hf _ (hit_translate _ _ _ (hz _) hk)
  have hd': ∀ k,|((A ∘ φ) k).det| = 1:=fun k => hdet _
  have hfar:=far_limit ha' hl hd' hf'
  have hcu:Cubic B:=by
    apply hc B hB (B *ᵥ v)
    intro x hx
    by_contra! he'
    exact (product_lt_of_sq_lt _ he').not_ge (hfar _ hx)
  obtain ⟨k,hk⟩:=cubic_forces_witness ha' hl hd' hcu
  exact hf' k hk
lemma witness_of_cover (ho:OrbitStability n) (hc:StableCover n)
    (A:Mat n) (ha: |A.det| = 1) (c:Vec n):Hit A c:=by
  obtain ⟨B,d,U,hB,hdu,hlim⟩:=ho A ha
  obtain ⟨k,hk⟩:=limit_contradiction hlim
    (fun k => norm_move _ ha _ _ (hdu k)) hB hc (fun k i => d k i*c i)
  exact row_rescale _ _ _ (fun i => ((hdu k).1 i).ne')
    (hit_move _ _ _ (hdu k).2.2.1 (hdu k).2.2.2 hk)
lemma normalized_to_all (hn:1≤ n)
    (h: ∀ A:Mat n,|A.det| = 1 → ∀ c,Hit A c)
    (A:Mat n) (ha:A.det≠0) (c:Vec n):Hit A c:=by
  let j:Fin n:=⟨0,hn⟩
  let d:Vec n:=fun i => if i=j then |A.det|⁻¹ else 1
  have hd: ∀ i,d i≠0:=by
    intro i
    by_cases hi:i=j <;> simp [d,hi,ha]
  have hp:(∏ i,d i) = |A.det|⁻¹:=by simp [d]
  have hA: |(diagonal d*A).det| = 1:=by
    rw [det_mul,det_diagonal,abs_mul,hp,abs_inv,abs_abs,inv_mul_cancel₀ (abs_ne_zero.mpr ha)]
  exact row_rescale A c d hd (h _ hA _)
lemma product50_of_geometric_inputs (ho: ∀ n,1≤ n→ n≤50→ OrbitStability n)
    (hc: ∀ n,1≤ n→ n≤50→ StableCover n):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=by
  intro n hn hn'
  exact normalized_to_all hn (witness_of_cover (ho n hn hn') (hc n hn hn'))
end
end Mnk
end
section

-- Brouwer via cubical Sperner. Adapted from harfe (MIT notice above).
structure SpernerCube where
  n:ℕ
  p:ℕ
  RL:(Fin n→ Fin (p+1))→ℕ
  rl_proper: ∀ (I:Fin n→ Fin (p+1)),RL I≤ n ∧
      ∀ (k:Fin n),(I k=0→ RL I≠ k.1)∧(I k=p→ RL I≤ k.1)
namespace SpernerCube
abbrev G (SC:SpernerCube):=Fin SC.n→ Fin (SC.p+1)
end SpernerCube
variable (SC:SpernerCube)
variable {n1:ℕ}
variable {hn1:n1+1=SC.n}
def simplex (m:ℕ) (I:Fin (m+1)→ SC.G):=Function.Injective I
    ∧ ∀ i< m,∀ j:Fin SC.n,(I (Fin.ofNat _ i) j).1≤(I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1≤(I 0 j).1+1
def complete_simplex (m:ℕ) (I:Fin (m+1)→ SC.G):=simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i))={j:ℕ | j≤ m}
def is_face I J:=
    simplex SC n1 I∧simplex SC SC.n J∧Set.range I⊆Set.range J
def is_boundary_face I:= ∃! J,@is_face SC n1 I J
def complete_boundary_face I:=is_boundary_face SC I∧complete_simplex SC n1 I
instance decidableRangeSubset {α β γ:Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (I:α→ γ) (J:β→ γ):Decidable (Set.range I⊆Set.range J):=
  decidable_of_iff (∀ a,∃ b,J b=I a) (by simp [Set.range_subset_iff,Set.mem_range])
instance decidableSimplex (m:ℕ) (I:Fin (m+1)→ SC.G):Decidable (simplex SC m I):=
  inferInstanceAs (Decidable (_∧_))
instance decidableCompleteSimplex (m:ℕ) (I:Fin (m+1)→ SC.G):
    Decidable (complete_simplex SC m I):=
  have:Decidable (Set.range (fun (i:Fin (m+1)) ↦ SC.RL (I i))={j:ℕ | j≤ m}):=
    decidable_of_iff ((∀ i,SC.RL (I i)≤ m) ∧ ∀ c≤ m,∃ i,SC.RL (I i)=c) (by
      simp only [Set.ext_iff,Set.mem_range,Set.mem_ofPred_eq]
      exact ⟨fun h c ↦ ⟨fun ⟨i,hi⟩ ↦ hi ▸ h.1 i,fun hc ↦ h.2 c hc⟩,
        fun h ↦ ⟨fun i ↦ (h _).1 ⟨i,rfl⟩,fun c hc ↦ (h c).2 hc⟩⟩)
  inferInstanceAs (Decidable (_∧_))
instance decidableIsFace (I:Fin (n1+1)→ SC.G) (J:Fin (SC.n+1)→ SC.G):
    Decidable (@is_face SC n1 I J):=
  inferInstanceAs (Decidable (_∧_∧Set.range I⊆Set.range J))
instance decidableIsBoundaryFace (I:Fin (n1+1)→ SC.G):
    Decidable (@is_boundary_face SC n1 I):=
  inferInstanceAs (Decidable (∃ J,@is_face SC n1 I J ∧ ∀ J',@is_face SC n1 I J'→ J'=J))
instance decidableCompleteBoundaryFace (I:Fin (n1+1)→ SC.G):
    Decidable (@complete_boundary_face SC n1 I):=
  inferInstanceAs (Decidable (_∧_))
def case_A (I:Fin (n1 +1)→ SC.G):= ∃ j,∀ k,I k j=0
def case_B (I:Fin (n1 +1)→ SC.G):= ∃ j,∀ k,I k j=Fin.last SC.p
def case_C (I:Fin (n1 +1)→ SC.G):=
    ∃ j,∃ (q:Fin (SC.p+1)),(q≠0∧q≠ Fin.last SC.p) ∧ ∀ k,I k j=q
def case_D (I:Fin (n1 +1)→ SC.G):= ∀ j,∀ q,∃ k,I k j≠ q
lemma one_of_ABCD (I:Fin (n1 +1)→ SC.G):
    case_A SC I∨case_B SC I∨case_C SC I∨case_D SC I:=by {
  by_cases h1:case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j,⟨q,h2⟩⟩:=h1
  by_cases q0:q=0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp:q=Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3:case_C SC I by {
    simp only [h3,true_or,or_true]
  }
  use j,q
}
section simplex_properties
lemma monotone_1_of_simplex {m:ℕ} (I:Fin (m+1)→ SC.G) (hs:simplex SC m I) (i1 i2:Fin (m+1))
    (h1:i1≤ i2): ∀ j,I i1 j≤ I i2 j:=by {
  intro j
  let f:=fun i ↦ I i j
  have h2:= @Fin.monotone_iff_le_succ m _ _ f
  suffices h3:Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3:=(hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast,Nat.mod_eq_of_lt]
}
lemma monotone_2_of_simplex {m:ℕ} (I:Fin (m+1)→ SC.G) (hs:simplex SC m I) (i1 i2:Fin (m+1)):
    i1≤ i2 ↔ ∀ j,I i1 j≤ I i2 j:=by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3:i1≠ i2:=ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}
lemma last_of_simplex {m:ℕ} I (hs:simplex SC m I) j:
    (I (Fin.last m) j).1≤(I 0 j).1+1:=by {
  cases m
  simp only [Fin.last_zero,Fin.isValue,le_add_iff_nonneg_right,zero_le]
  rename_i m
  have h3:0< m+1:=by omega
  exact (hs.2 0 h3 j).2
}
lemma le_add_one_of_simplex {m:ℕ} I (hs:simplex SC m I) (i1 i2:Fin (m+1)) j:
    (I i1 j).1≤(I i2 j).1+1:=by {
  have h1:=last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}
end simplex_properties
lemma p_ne_zero_of_cube {hn1:n1+1=SC.n}:Fin.last SC.p≠0:=by {
  simp only [ne_eq,Fin.last_eq_zero_iff]
  intro h1
  let v:Fin SC.n→ Fin (SC.p+1):=fun _ ↦ 0
  have h3:NeZero SC.n:=by {
    rw [←hn1]
    exact ⟨Nat.succ_ne_zero _⟩
  }
  have h4:v 0=0:=by {rfl}
  have h2:=(SC.rl_proper v).2 0
  simp only [Fin.val_zero,ne_eq,h1,Fin.val_eq_zero_iff,nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}
section simplex_child
def insert_index (j:Fin (SC.n+1)) (a:Fin (n1 +1)):Fin (SC.n+1):=
{ val:=if a.val< j.val then a.val else a.val+1,
  isLt:=by {
    by_cases hlt:a.val< j.val
    {
      simp only [hlt,↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt,↓reduceIte,add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }
def delete_vertex (j:Fin (SC.n+1)) (I:Fin (SC.n+1)→ SC.G):Fin (n1+1)→ SC.G:=
  fun a ↦ I (@insert_index SC n1 hn1 j a)
lemma insert_index_ne j a: @insert_index SC n1 hn1 j a≠ j:=by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt:a.val< j.val
  {
    simp only [hlt,↓reduceIte]
    omega
  }
  {
    simp only [hlt,↓reduceIte,ne_eq]
    omega
  }
}
lemma almost_surjective_of_insert_index (j:Fin (SC.n+1)) (a:Fin (SC.n+1)) (h:a≠ j)
    : ∃ k:Fin (n1+1),a = @insert_index SC n1 hn1 j k:=by {
  unfold insert_index
  by_cases hlt:a.1< j.1
  {
    use (Fin.ofNat _ a.1)
    have h2:a.1=(Fin.ofNat (n1+1) a.1):=by {
      rw [Fin.ofNat_eq_cast,Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2,hlt]
    rfl
  }
  {
    have h2:j.1< a.1:=by {
      have:=Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1:=a.1 - 1
    have h3:a1+1=a.1:=by {
      show a.1 - 1+1=a.1
      omega
    }
    let a1f:=Fin.ofNat (n1+1) a1
    use a1f
    ext
    have h4:a1< n1 +1:=by {
      have h5:=a.2
      show a.1 - 1< n1+1
      omega
    }
    have h6:a1f.1=a1:=by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast,Fin.val_natCast,Nat.mod_succ_eq_iff_lt,Nat.succ_eq_add_one]
      exact h4
    }
    have h5: ¬ (a1f< j.1):=by {
      simp only [not_lt,h6]
      show j.1≤ a.1 - 1
      omega
    }
    simp only [h5,↓reduceIte]
    rw [← h3,h6]
  }
}
lemma insert_index_strict_mono j:StrictMono (@insert_index SC n1 hn1 j):=by {
  intro a b h1
  have h2:a.1< b.1:=by {exact h1}
  have h21:a.1< b.1+1:=by omega
  unfold insert_index
  by_cases h3:a.1< j.1
  {
    by_cases h4:b.1< j.1
    repeat {
      simp only [h3,↓reduceIte,h4,Fin.mk_lt_mk,Fin.val_fin_lt,gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4:b.1< j.1
    {
      simp only [h3,↓reduceIte,h4,Fin.mk_lt_mk,gt_iff_lt]
      omega
    }
    {
      simp only [h3,↓reduceIte,h4,Fin.mk_lt_mk,gt_iff_lt]
      omega
    }
  }
}
lemma insert_index_inj j:Function.Injective (@insert_index SC n1 hn1 j):=by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}
lemma delete_vertex_inj J {hs:simplex SC SC.n J} i1 i2
    (h1: @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J):i1=i2:=by {
  by_contra h2
  obtain ⟨k,h3⟩:= @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}
lemma delete_vertex_simplex J {hs:simplex SC SC.n J} i:
    simplex SC n1 (@delete_vertex SC n1 hn1 i J):=by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}
lemma delete_vertex_is_face J {hs:simplex SC SC.n J} i:
    is_face SC (@delete_vertex SC n1 hn1 i J) J:=by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨i2,hi2⟩:=hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}
lemma is_id_of_strict_mono (m:ℕ) (f:Fin m→ Fin m) (hsm:StrictMono f)
    : ∀ k,f k=k:=by {
  suffices h1: ∀ (a:ℕ),∀ k,k.1< a→ f k=k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1:Function.Injective f:=by {exact StrictMono.injective hsm}
    have h2:Function.Surjective f:=Finite.surjective_of_injective h1
    intro k hk
    have h3 j:j< k→ f j=j:=by {
      intro hj
      apply ha
      omega
    }
    by_cases h4:f k< k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l,h9⟩:=h2 k
    suffices h8:k≤ l by {rwa [← hsm.le_iff_le,h9] at h8}
    by_contra! h6
    have h7:=h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}
lemma is_insert_index_of_strict_mono f (hsm:StrictMono f)
    : ∃ j,f = @insert_index SC n1 hn1 j:=by {
  have h31:Function.Injective f:=by {exact hsm.injective}
  have hns: ∃ j,∀ i,f i≠ j:=by {
    by_contra! h1
    have h2:Function.Surjective f:=by {exact h1}
    have h5:Function.Bijective f:=And.intro h31 h2
    have h4:=Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left,one_ne_zero] at hn1
  }
  obtain ⟨j,hj⟩:=hns
  use j
  have h1: ∀ k1,∃ k2,f k1 = @insert_index SC n1 hn1 j k2:=by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g,hg⟩:=Classical.axiomOfChoice h1
  have h2:StrictMono g:=by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le,hg k1,hg k2]
    have h5:= @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3:=is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k,h3 k]
}
lemma child_simplex_char (I:Fin (n1 +1)→ SC.G) J {hs:simplex SC SC.n J}
    :is_face SC I J ↔ ∃ i,I = @delete_vertex SC n1 hn1 i J:=by {
  apply Iff.intro
  {
    intro h1
    have h2: ∃ (f:Fin (n1+1)→ Fin (SC.n+1)),∀ k,I k=J (f k):=by {
      have h2:=h1.2.2
      have h3: ∀ k,∃ j,I k=J j:=by {
        intro k
        have h4:I k∈Set.range I:=by {
          exact Set.mem_range_self k
        }
        have h3:=h2 h4
        obtain ⟨j,hj⟩:=h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f,hf⟩:=h2
    have h31:Function.Injective f:=by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1,hf k2,h2]
    }
    have h3:StrictMono f:=by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1,← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j,hj⟩:=is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k,hj]
  }
  {
    intro h1
    obtain ⟨i,hi⟩:=h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}
end simplex_child
section cases_ABCD
lemma insert_vertex I (v:SC.G) j:
    ∃ J,I = @delete_vertex SC n1 hn1 j J∧J j=v:=by {
  have h1: ∀ j2,∃ w,(j2=j→ w=v)
      ∧ ∀ i,@insert_index SC n1 hn1 j i=j2→ I i=w:=by {
    intro j2
    by_cases h1:j2=j
    {
      use v
      simp only [implies_true,true_and]
      intro i
      have h3: @insert_index SC n1 hn1 j i≠ j:=by {apply insert_index_ne}
      simp only [h1,h3,IsEmpty.forall_iff]
    }
    {
      have h3: ∃ i,j2 = @insert_index SC n1 hn1 j i:=by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨i,hi⟩:=h3
      use (I i)
      simp only [h1,IsEmpty.forall_iff,true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2,hi]
    }
  }
  obtain ⟨J,h2⟩:=Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}
lemma surround_index (j:Fin (SC.n+1)) (i:Fin (n1+1)) (hij:i.1+1=j.1)
    (hj1:j≠ Fin.last SC.n):((@insert_index SC n1 hn1 j i).1+1=j.1
    ∧ j.1+1 = @insert_index SC n1 hn1 j (i+1)):=by {
  unfold insert_index
  have h2:i.1< j.1:=by omega
  have h3:(i+1).1=i.1+1:=by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1< n1
    have h6:=Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2,↓reduceIte]
    exact hij
  }
  simp only [h3,hij,lt_self_iff_false,↓reduceIte]
}
lemma parent_injective I (hs:simplex SC n1 I) J j
    (h1:I = @delete_vertex SC n1 hn1 j J) (h2:J j∉Set.range I)
    :Function.Injective J:=by {
  have h5 j3:j3≠ j → ∃ i3,j3 = @insert_index SC n1 hn1 j i3
    :=by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3:J j3=J j→ j3=j:=by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3,hi3⟩:=h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8:j1=j
  {
    rw [h8,h7 j2]
    rw [←h8,h4]
  }
  by_cases h9:j2=j
  {
    rw [h9,h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1,hi1⟩:=h5 j1 h8
  obtain ⟨i2,hi2⟩:=h5 j2 h9
  suffices h11:i1=i2 by {rw [hi1,hi2,h11]}
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2,h4]
}
lemma parent_simplex_case_BC I (hs:simplex SC n1 I) J
    (h1:I = @delete_vertex SC n1 hn1 0 J) (h2:J 0≠ I 0)
    (h3: ∀ k,J 0 k≤ I 0 k∧(I (Fin.last n1) k).1≤(J 0 k).1+1):is_face SC I J:=by {
  suffices h4:simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4:J 0∉Set.range I:=by {
    intro h5
    obtain ⟨i1,hi1⟩:=h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro (parent_injective SC I hs J 0 h1 h4)
  have h5 j2:j2< n1+1→ J (Fin.ofNat _ (j2+1))=I (Fin.ofNat _ j2):=by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast,Fin.val_zero,not_lt_zero,↓reduceIte]
    rw [Fin.val_cast_of_lt,Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast,Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6:=h5 n1 (lt_add_one n1)
    have e1:(Fin.ofNat (SC.n+1) (n1+1):Fin (SC.n+1))=Fin.last SC.n:=by
      rw [← hn1]; simp [Fin.ofNat_eq_cast,Fin.natCast_eq_last]
    have e2:(Fin.ofNat (n1+1) n1:Fin (n1+1))=Fin.last n1:=by
      simp [Fin.ofNat_eq_cast,Fin.natCast_eq_last]
    rw [e1,e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_AC I (hs:simplex SC n1 I) J j (hj:j=Fin.last SC.n)
    (h1:I = @delete_vertex SC n1 hn1 j J) (h2:J j≠ I (Fin.last n1))
    (h3: ∀ k,I (Fin.last n1) k≤ J j k∧(J j k).1≤(I 0 k).1+1):is_face SC I J:=by {
  suffices h4:simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4:J j∉Set.range I:=by {
    intro h5
    obtain ⟨i1,hi1⟩:=h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2:j2< SC.n→ J (Fin.ofNat _ j2)=I (Fin.ofNat _ j2):=by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7:(Fin.ofNat (n1+1) j2).1<(Fin.last SC.n).1:=by {
      simp only [Fin.ofNat_eq_cast,Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt,Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro (parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12:j1+1< SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16:j1+1=SC.n:=by omega
    have h13:Fin.ofNat _ j1=Fin.last n1:=by {
      suffices h15:j1=n1 by {
        simp only [h15,Fin.ofNat_eq_cast,Fin.natCast_eq_last]
      }
      omega
    }
    have h14:Fin.ofNat _ (j1+1)=j:=by {
      rw [hj]
      simp only [h16,Fin.ofNat_eq_cast,Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7:J 0=I 0:=by {
      have h6:=h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_D I (hs:simplex SC n1 I) J j i
    (hij:i.1+1=j.1) (h1:I = @delete_vertex SC n1 hn1 j J) (h2:J j∉Set.range I)
    (h3: ∀ k,I i k≤ J j k∧J j k≤ I (i+1) k):is_face SC I J:=by {
  suffices h4:simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3:j3≠ j → ∃ i3,j3 = @insert_index SC n1 hn1 j i3:=by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3:j3≠ j → ∃ i3,I i3=J j3:=by {
    intro h7
    obtain ⟨i3,hi3⟩:=h5 j3 h7
    use i3
    rw [h1,hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5:=h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast,Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6:(@insert_index SC n1 hn1 j i).1+1=j:=by {
      unfold insert_index
      have h7:i.1< j.1:=by omega
      simp only [h7,↓reduceIte]
      exact hij
    }
    by_cases h8:i2=j.1
    {
      convert h5.2
      simp only [h8,Fin.cast_val_eq_self]
      have h11:j≠ Fin.last SC.n:=by {
        suffices h12:j.1≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9:= @surround_index SC n1 hn1 j i hij h11
      rw [h8,h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i+1))
    }
    by_cases h9:i2+1=j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11: ∃ i3,(Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3:=by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12: ∃ i3,(Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3:=by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3,hi3⟩:=h11
    obtain ⟨i4,hi4⟩:=h12
    rw [hi3,hi4]
    suffices h21:I i3 k2≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21:StrictMono (@insert_index SC n1 hn1 j):=by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3,← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11:(J (Fin.last SC.n) k2).1≤(I (Fin.last n1) k2).1:=by {
      simp only [Fin.val_fin_le]
      by_cases h12:Fin.last SC.n=j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨i3,hi3⟩:=h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13:=last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right,Fin.val_fin_le]
    by_cases h14:0=j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3,hi3⟩:=h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}
def coord_change_count (v1 v2:SC.G):=Finset.card {i | v1 i≠ v2 i}
lemma ccc_add {m} I (hs:simplex SC m I) (i1 i2 i3) (h1:i1≤ i2∧i2≤ i3):
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2)+coord_change_count SC (I i2) (I i3):=by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1,h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4:=monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5:=monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1:I i3 k2=I i2 k2 by exact ⟨h1,Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4: ∀ k,I i1 k≤ I i2 k:=monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5:I i1 k1< I i2 k1:=lt_of_le_of_ne (h4 k1) h2
    have h6:(I i3 k1).1≤(I i1 k1).1+1:=by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm (monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}
lemma ccc_pos {m} I (hs:simplex SC m I) i1 i2 (h1:i1≠ i2)
    :0< coord_change_count SC (I i1) (I i2):=by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq,nonpos_iff_eq_zero,Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ,Decidable.not_not,forall_const] at h2
  apply h2
}
def ccc_fun {m} (I:Fin (m+1)→ SC.G) (i:Fin (m+1)):Fin (SC.n+1)
    :=⟨coord_change_count SC (I 0) (I i),by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1≠ I i i_1}
    }⟩
lemma ccc_fun_strict_mono {m} I (hs:simplex SC m I):
    StrictMono (ccc_fun SC I):=by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3:0≤ i1∧i1≤ i2:=⟨(Fin.zero_le i1),(Fin.le_of_lt h1)⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right,gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}
lemma ccc_fun_is_insert_index I (hs:simplex SC n1 I):
    ∃ j,ccc_fun SC I = @insert_index SC n1 hn1 j:=by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}
lemma ccc_fun_case_D_iff {m} I (hs:simplex SC m I):
    case_D SC I↔ccc_fun SC I (Fin.last m)=Fin.last SC.n:=by {
  have h1:(ccc_fun SC I (Fin.last m)=Fin.last SC.n) ↔ ∀ k,I 0 k≠ I (Fin.last m) k:=by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3:SC.n=Fintype.card (Fin SC.n):=by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq,Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ,Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2,hi2⟩:=h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2,⟨q,hq⟩⟩:=h2
    use k2
    rw [hq,hq]
  }
}
lemma last_eq_first_add_one J (hs:simplex SC SC.n J)
    : ∀ k,(J (Fin.last SC.n) k).1=(J 0 k).1+1:=by {
  have h3: ∀ j3,ccc_fun SC J j3=j3:=by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2:=(ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1,hj1⟩:=h2 k (J 0 k)
  have h4:=monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}
lemma delete_vertex_ccc_fun_match J (hs:simplex SC SC.n J) j1 j2
    (h1:ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    :(j1=0→ j2=Fin.last SC.n)∧(j1≠0→ j1=j2):=by {
  let I:= @delete_vertex SC n1 hn1 j1 J
  have hsI:simplex SC n1 I:=by {
    suffices h2:is_face SC I J by {exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos:0< SC.n:=by omega
  by_cases h4:j1=0
  {
    simp only [h4,forall_const,ne_eq,not_true_eq_false,IsEmpty.forall_iff,and_true]
    have h5:I 0=J 1:=by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero,lt_self_iff_false,↓reduceIte,zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1,hi1⟩:= @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8:(ccc_fun SC I i1).1=SC.n:=by {
      unfold I
      rw [h1,← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2:=coord_change_count SC (J 0) (J 1)
    have c2pos:0< c2:=by {
      apply ccc_pos _ _ hs
      simp only [ne_eq,Fin.zero_eq_one_iff,Nat.add_eq_right]
      omega
    }
    let j3:= @insert_index SC n1 hn1 j1 i1
    have h9:(ccc_fun SC J j3).1=c2+SC.n:=by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le,true_and]
      suffices h9:j3≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10:c2+SC.n≤ SC.n:=by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left,nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4,IsEmpty.forall_iff,ne_eq,not_false_eq_true,forall_const,true_and]
  have h2:I 0=J 0:=by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero,Fin.val_pos_iff,zero_add,Fin.mk_eq_zero,
        ite_eq_left_iff,not_lt,Fin.le_zero_iff,one_ne_zero,imp_false]
  }
  have h3: ∀ j3,ccc_fun SC J j3=j3:=by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1,hi1⟩:= @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6:ccc_fun SC I i1=ccc_fun SC J j2:=by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1,h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}
lemma case_D_iff_not_end_1 I (hs:simplex SC n1 I) j
    (h1:ccc_fun SC I = @insert_index SC n1 hn1 j):
    case_D SC I↔j≠0∧j≠ Fin.last SC.n:=by {
  rw [ccc_fun_case_D_iff SC I hs,h1]
  have h2:j≠0:=by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1,h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq,not_true_eq_false,Finset.filter_false,Finset.card_empty,Fin.zero_eta]
  }
  simp only [ne_eq,h2,not_false_eq_true,true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32:Fin.last SC.n≠ j:=fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2,hi2⟩:= @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4:= @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}
lemma case_D_iff_not_end_2 J (hs:simplex SC SC.n J) j:
    case_D SC (@delete_vertex SC n1 hn1 j J)↔j≠0∧j≠ Fin.last SC.n:=by {
  let I:= @delete_vertex SC n1 hn1 j J
  have hsI:simplex SC n1 I:=by {
    suffices h2:is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2,hj2⟩:= @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1:= @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2:j=0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2,ne_eq,not_true_eq_false,Fin.zero_eq_last_iff,false_and,iff_false]
    rw [←h1.1 h2,hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2,← h1.2 h2]
}
lemma same_delete_index_eq_iff J1 J2 j
    (h1: @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    :J1=J2↔J1 j=J2 j:=by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3:j2=j
  rw [h3,h2]
  obtain ⟨i1,hi1⟩:= @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}
lemma case_D_parent_count {hn1:n1+1=SC.n} I (hs:simplex SC n1 I) (h1:case_D SC I)
    :Finset.card {J:Fin (SC.n+1)→ SC.G | is_face SC I J}=2:=by {
  obtain ⟨j1,hj1⟩:= @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2:j1≠0∧j1≠ Fin.last SC.n:=by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3: ∃ (i1:Fin (n1+1)),i1.1+1=j1.1:=by {
    obtain ⟨a,ha⟩:=Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ,Nat.add_right_cancel_iff]
    use ⟨a.1,by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨i1,hi1⟩:=h3
  have h32:i1≤ i1+1:=by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1< n1
    have h3:=Fin.val_lt_last h2.2
    omega
  }
  have h11:= @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12: @insert_index SC n1 hn1 j1 i1≤ j1∧j1 ≤ @insert_index SC n1 hn1 j1 (i1+1):=by {
    rw [Fin.le_def,Fin.le_def,←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3:coord_change_count SC (I i1) (I (i1+1))=2:=by {
    have h3:(@insert_index SC n1 hn1 j1 i1).1+2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1:=by {
      rw [← h11.2,←h11.1]
    }
    have h4:(ccc_fun SC I (i1+1)).1=(ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1+1)):=by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le,true_and,h32]
    }
    rw [← hj1,h4] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4: ∃ k1,∃ k2,k1≠ k2∧{k | I i1 k≠ I (i1 +1) k}={k1,k2}:=by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter,Finset.mem_univ,true_and]
  }
  obtain ⟨k1,⟨k2,h4⟩⟩:=h4
  have hk1:I i1 k1≠ I (i1+1) k1:=by {
    have h5:=Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2:I i1 k2≠ I (i1+1) k2:=by {
    have h5:k2∈({k1,k2}:Set _):=Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3:I i1 k3≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3∧is_face SC I J3∧J3 j1 k3≠ I i1 k3:=by {
    intro h21
    let ins:SC.G:=fun k ↦ if k=k3 then I (i1+1) k else I i1 k
    obtain ⟨J3,hJ3⟩:= @insert_vertex SC n1 hn1 I ins j1
    have h6: ∀ k,I i1 k≤ ins k∧ins k≤ I (i1+1) k:=by {
      intro k
      unfold ins
      have h13:I i1 k3≤ I (i1+1) k3:=monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12:k=k3
      simp only [h12,↓reduceIte,le_refl,and_true,ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12,↓reduceIte,le_refl,true_and,ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22:J3 j1 k3≠ I i1 k3:=by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte,ne_eq]
      exact h21.symm
    }
    have h23: ∃ k4,k3≠ k4∧I i1 k4≠ I (i1+1) k4:=by {
      by_cases h24:k3=k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7:ins∉Set.range I:=by {
      intro h9
      obtain ⟨i2,hi2⟩:=h9
      rw [forall_and,← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13:i2=i1∨i2=i1+1:=by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2,←hi2,h13]
      obtain ⟨k4,hk4⟩:=h23
      apply hk4.2
      rw [←h13,hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1,hJ1⟩:=h5 k1 hk1
  obtain ⟨J2,hJ2⟩:=h5 k2 hk2
  have h6 J3:I = @delete_vertex SC n1 hn1 j1 J3→ is_face SC I J3
    → ∀ k,I i1 k≤ J3 j1 k∧J3 j1 k≤ I (i1+1) k:=by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3:I = @delete_vertex SC n1 hn1 j1 J3∧is_face SC I J3∧J3 j1 k3≠ I i1 k3
      → J3 j1 k3=I (i1+1) k3 ∧ ∀ k4,k3≠ k4→ J3 j1 k4=I i1 k4:=by {
    intro h9
    have h6:=h6 J3 h9.1 h9.2.1
    have h31:=h3
    rw [h9.1] at h31
    have h21:=ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2:2=c1+c2→0< c2→ c1≤1:=by omega
    have h23:coord_change_count SC (I i1) (J3 j1)≤1:=by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24:=le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3,k4
    simp only [ne_eq,Finset.mem_filter,Finset.mem_univ,true_and]
    exact And.intro h9.2.2.symm (And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1,J2
  apply And.intro
  {
    have h71:=(h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9,h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14:=(@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2,hj2⟩:=h14
    rw [hj2] at hj1
    have h13:= @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15:= @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16:j2=j1:=h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1,same_delete_index_eq_iff SC J3 J2 j1]
    have h71:=h7 J1 k1 hJ1
    have h72:=h7 J2 k2 hJ2
    have h18: ∃ k5,J3 j1 k5≠ I i1 k5:=by {
      suffices h19:J3 j1≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19,hj2]
      rfl
    }
    obtain ⟨k5,hk5⟩:=h18
    have h73:=h7 J3 k5 ⟨hj2,⟨hJ3,hk5⟩⟩
    clear h15 h13
    have h19:k5=k1∨k5=k2:=by {
      have h21:I i1 k5≠ I (i1+1) k5:=by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4:_→ SC.G):(J4 j1 k5=I (i1+1) k5 ∧ ∀ k4,k5≠ k4→ J4 j1 k4=I i1 k4)
        → J3 j1=J4 j1:=by {
      intro h21
      apply funext
      intro k6
      by_cases h22:k5=k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22,h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1,←hj2]
    any_goals exact hn1
    rw [←hJ1.1,←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hJ2.2.1
  }
}
lemma unique_const_ABC {hn1:n1+1=SC.n} I (hs:simplex SC n1 I) k1 q1
    (h1: ∀ i,I i k1=q1): ∀ k2,k1≠ k2→ I 0 k2≠ I (Fin.last n1) k2:=by {
  intro k2 h3 h2
  let s:Finset (Fin SC.n):={i | I 0 i≠ I (Fin.last n1) i}
  have h4:n1≤ s.card:=by {
    obtain ⟨j,hj⟩:= @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1≤(ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11:n1< j.1
    simp only [h11,↓reduceIte,le_refl]
    simp only [h11,↓reduceIte,le_add_iff_nonneg_right,zero_le]
  }
  have h6:2≤ sᶜ.card:=by {
    show 1< sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq,Finset.compl_filter,Decidable.not_not,Finset.mem_filter,
        Finset.mem_univ,h2,and_self,true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7:=add_le_add h4 h6
  simp only [Finset.card_add_card_compl,Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}
lemma case_AC_ex_unique I (hs:simplex SC n1 I) k1 q
    (hABC: ∀ i,I i k1=q) (hAC:q≠ Fin.last SC.p)
    : ∃! J,I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J∧is_face SC I J:=by {
  have h1 k2:I 0 k2≠ Fin.last SC.p:=by {
    intro h11
    have h12:k1≠ k2:=by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2:SC.G:=fun k ↦ (I 0 k)+1
  have h2 k:(ins2 k).1=(I 0 k).1+1:=by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1,hJ1⟩:= @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3:J1 (Fin.last SC.n)≠ I (Fin.last n1):=by {
    intro h12
    have h11:I 0 k1=I 0 k1+1:=by {
      show I 0 k1=ins2 k1
      rw [←hJ1.2,h12,hABC,hABC]
    }
    simp only [left_eq_add,Fin.one_eq_zero_iff,Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff,h11]
  }
  have h4:is_face SC I J1:=by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def,h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5:=last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5,h2 k1]
  suffices h6:I 0=J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero,Fin.val_last,zero_add,ite_eq_left_iff,
    not_lt,nonpos_iff_eq_zero,one_ne_zero,imp_false]
  rw [←hn1]
  omega
}
lemma case_B_not_last I (h1:case_B SC I) J
    (h2:I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J∧is_face SC I J):False:=by {
  have h3:=last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1,hk1⟩:=h1
  have h4:I 0=J 0:=by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero,Fin.val_last,zero_add,ite_eq_left_iff,
        not_lt,nonpos_iff_eq_zero,one_ne_zero,imp_false]
    rw [←hn1]
    omega
  }
  have h5:=(J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}
lemma case_BC_ex_unique I (hs:simplex SC n1 I) k1 q
    (hABC: ∀ i,I i k1=q) (hBC:q≠0)
    : ∃! J,I = @delete_vertex SC n1 hn1 0 J∧is_face SC I J:=by {
  have h1 k2:I (Fin.last n1) k2≠0:=by {
    intro h11
    have h12:k1≠ k2:=by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2:SC.G:=fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k:=Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k:(ins2 k).1+1=(I (Fin.last n1) k).1:=by {
    rw [h22]
    apply Nat.sub_one_add_one (Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1,hJ1⟩:= @insert_vertex SC n1 hn1 I ins2 0
  have h3:J1 0≠ I 0:=by {
    intro h12
    have h11:(ins2 k1).1+1=ins2 k1:=by {
      rw [h21 k1,hABC,←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left,one_ne_zero] at h11
  }
  have h4:is_face SC I J1:=by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def,←add_le_add_iff_right 1,h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1),hJ1.2]
  apply funext
  intro k1
  ext
  have h5:=last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6:I (Fin.last n1)=J2 (Fin.last SC.n):=by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last,Fin.val_zero,not_lt_zero,↓reduceIte]
    congr!
  }
  rw [←h6,←h21 k1] at h5
  omega
}
lemma zero_ne_last {hn1:n1+1=SC.n}:0≠ Fin.last SC.n:=by {
  simp only [ne_eq,Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}
lemma case_A_not_zero I (h1:case_A SC I) J
    (h2:I = @delete_vertex SC n1 hn1 0 J∧is_face SC I J):False:=by {
  have h3:=last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1,hk1⟩:=h1
  have h4:I (Fin.last n1)=J (Fin.last SC.n):=by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last,Fin.val_zero,not_lt_zero,↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}
lemma case_ABC_count_disj {hn1:n1+1=SC.n} I k1 q
    (hABC: ∀ i,I i k1=q):Finset.card {J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J∧is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J∧is_face SC I J}:=by {
  have hnd: ¬ case_D SC I:=by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1,and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1,hj1⟩:=h1
    have h2:= @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3:=Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}
lemma case_C_parent_count {hn1:n1+1=SC.n} I (hs:simplex SC n1 I) (h1:case_C SC I)
    :Finset.card {J:Fin (SC.n+1)→ SC.G | is_face SC I J}=2:=by {
  obtain ⟨k1,q,h1⟩:=h1
  have h2:= @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3:= @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}
lemma case_B_parent_count {hn1:n1+1=SC.n} I (hs:simplex SC n1 I) (h2:case_B SC I)
    :Finset.card {J:Fin (SC.n+1)→ SC.G | is_face SC I J}=1:=by {
  obtain ⟨k1,h1⟩:=id h2
  have h4:Fin.last SC.p≠0:= @p_ne_zero_of_cube SC n1 hn1
  have h3:= @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1,h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}
lemma case_A_parent_count {hn1:n1+1=SC.n} I (hs:simplex SC n1 I) (h2:case_A SC I)
    :Finset.card {J:Fin (SC.n+1)→ SC.G | is_face SC I J}=1:=by {
  obtain ⟨k1,h1⟩:=id h2
  have h4:Fin.last SC.p≠0:= @p_ne_zero_of_cube SC n1 hn1
  have h3:= @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1,h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}
end cases_ABCD
lemma boundary_is_A_or_B {hn1:n1+1=SC.n} I (hbf: @is_boundary_face SC n1 I)
    :case_A SC I∨case_B SC I:=by {
  have hs:simplex SC n1 I:=by {
    obtain ⟨J,hJ⟩:=hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1:=one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}
lemma case_B_boundary {hn1:n1+1=SC.n} I (hs:simplex SC n1 I)
    (h1:case_B SC I):is_boundary_face SC I:=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)
lemma parent_count {hn1:n1+1=SC.n} I (hs:simplex SC n1 I):
    Finset.card {J:Fin (SC.n+1)→ SC.G | is_face SC I J}∈{c | c=1∨c=2}:=by {
  simp only [Set.mem_ofPred_eq]
  have h1:=one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end
section
section completeness
lemma complete_simplex_iff {SC} m I(hs:simplex SC m I):
    complete_simplex SC m I ↔ ∀ c,c≤ m → ∃ i,SC.RL (I i)=c:=by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range,h1.2,Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range,Set.toFinset_subset,Finset.coe_image,Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range,c1 c hc]
    }
    let f1:=fun (j:ℕ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range,Finset.coe_image,Finset.coe_univ,Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨i,hi⟩:=h1
    use i
    simp only [Set.coe_toFinset,Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast,Fin.cast_val_eq_self]
  }
}
lemma rl_inj_of_complete {SC} m I (hcs:complete_simplex SC m I):
    ∀ i1 i2,SC.RL (I i1)=SC.RL (I i2)→ i1=i2:=by {
  let f1:Fin (m+1)→ Fin (m+1):=fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1:Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2:=hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a,ha⟩:=hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}
lemma char_complete_face {SC n1 hn1} I J (hs:simplex SC SC.n J):
    complete_simplex SC n1 I∧is_face SC I J
    ↔ ∃ i,I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ),c≤ n1 → ∃ i2,i2≠ i∧SC.RL (J i2)=c:=by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i,hi1⟩:=h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2:=(complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j,hj⟩:=h2
    rw [← hj,hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i,hi1⟩:=h1
    have hface:is_face SC I J:=by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2,hi2⟩:=hi1.2 c hc
    have h3:= @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j,hj⟩:=h3
    use j
    rw [hi1.1,← hi2.2,hj]
    rfl
  }
}
lemma complete_child_uniq {SC n1} {hn1:n1+1=SC.n} J (hcs:complete_simplex SC SC.n J):
    ∃! (I:Fin (n1+1)→ SC.G),complete_simplex SC n1 I∧is_face SC I J:=by {
  have h4: ∃ i,SC.RL (J i)=SC.n:=by {
    rw [← Set.mem_range,hcs.2]
    simp only [Set.mem_ofPred_eq,le_refl]
  }
  obtain ⟨i,hi⟩:=h4
  let I:= @delete_vertex SC n1 hn1 i J
  have hs2:simplex SC n1 I:=by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1:complete_simplex SC n1 I∧is_face SC I J:=by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3:c≤ SC.n:=by omega
      obtain ⟨i2,hi2⟩:=hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4,hi,← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right,nonpos_iff_eq_zero,one_ne_zero,imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨i2,hi2⟩:=h2
  have h2:SC.RL (J i2)=SC.n:=by {
    let c2:=SC.RL (J i2)
    suffices h3: ¬ (c2≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3,hi3⟩:=hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3:i2=i by {
    rw [hi2.1,h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}
lemma incomplete_childs {SC n1} {hn1:n1+1=SC.n} J (hs:simplex SC SC.n J)
    (hnc: ¬ complete_simplex SC SC.n J):
    Even (Finset.card {I:Fin (n1+1)→ SC.G | complete_simplex SC n1 I∧is_face SC I J}):=by {
  let S:Finset _:={I:Fin (n1+1)→ SC.G | complete_simplex SC n1 I∧is_face SC I J}
  let c:=S.card
  suffices h1:c>0→ c=2 by {
    suffices h2:Even c by {exact h2}
    by_cases h3:c>0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1:Finset.Nonempty S:=by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1,h1⟩:=h1
  have hI1S:=h1
  unfold S at h1
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h1
  obtain ⟨i1,hi1⟩:=(@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2:SC.RL (J i1)≤ n1:=by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4:c≤ n1
    {
      obtain ⟨i2,hi2⟩:=hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6:c=SC.n:=le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2,hi2⟩:=hi1.2 (SC.RL (J i1)) h2
  let I2:= @delete_vertex SC n1 hn1 i2 J
  have hI2S:I2∈S:=by {
    unfold S
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3,hi3⟩:=hi1.2 c hc
    by_cases h4:i3=i2
    {
      use i1
      rw [← hi3.2,h4,hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1,I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1,h3]
  }
  ext I3
  simp only [Finset.mem_insert,Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h3
    have h31:=h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨i3,hi3⟩:=h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7: ∀ i4,¬ (I3 = @delete_vertex SC n1 hn1 i4 J)→ i4≠ i3:=by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1,h9]
    }
    have h5:= @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨k1,hk1⟩:=h5 i1 (h7 i1 h4.1)
    obtain ⟨k2,hk2⟩:=h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7:k1=k2 by {
      rw [hk1,hk2,h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1,← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}
lemma complete_boundary_face_last {SC n1} {hn1:n1+1=SC.n} (I:Fin (n1+1)→ SC.G)
    (hcbf:complete_boundary_face SC I):
    ∀ i,∀ j,j.1+1=SC.n→(I i j).1=SC.p:=by {
  intro i j hj
  revert i
  have h3:= @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1:j.1=n1:=by omega
  have h4: ∀ n2,n2≤ n1 → ∃ i,SC.RL (I i)=n2:=by {
    intro n2 hn2
    rw [← Set.mem_range,hcbf.2.2]
    simp only [Set.mem_ofPred_eq,hn2]
  }
  have h6 (j2:Fin SC.n):j2.1≤ n1:=by omega
  cases h3
  {
    rename_i h1
    obtain ⟨j2,hj2⟩:=h1
    exfalso
    obtain ⟨i,hi⟩:=h4 j2.1 (h6 j2)
    have h5:=((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨j2,hj2⟩:=h1
    have hj3 i:(I i j2).1=SC.p:=by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3:j=j2 by {
      intro i
      rw [h3,hj3 i]
    }
    have h3:=SC.rl_proper
    obtain ⟨i,hi⟩:=h4 n1 (Nat.le_refl n1)
    have h5:=((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}
end completeness
section handshake
variable {A B:Type*}
variable [Fintype A] [Fintype B]
lemma handshake_3 (r:A→ B→ Prop) (c:A→ Prop)
    [∀ a b,Decidable (r a b)] [DecidablePred c]
    (h1: ∀ a,c a↔Odd (Finset.card {b | r a b}))
    :Odd (Finset.card {a | c a})↔Odd (∑ a,Finset.card {b | r a b}):=by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}
lemma handshake_2 (r:A→ B→ Prop)
    (c:A→ Prop) (d:B→ Prop)
    [∀ a b,Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1: ∀ a,c a↔Odd (Finset.card {b | r a b}))
    (h2: ∀ b,d b↔Odd (Finset.card {a | r a b})):
    Odd (Finset.card {a | c a})→ Odd (Finset.card {b | d b}):=by {
  intro h3
  have h5: ∑ a,Finset.card {b | r a b} = ∑ b,Finset.card {a | r a b}:=by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a:=r a b
  rw [handshake_3 r2 d h2,←h5]
  rwa [←handshake_3 r c h1]
}
lemma handshake_1 (r:A→ B→ Prop)
    (c1 c2 c3:A→ Prop) (d1 d2:B→ Prop)
    [∀ a b,Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1: ∀ b,d1 b → ∃! a,c2 a∧r a b)
    (h2: ∀ b,d2 b → ¬ d1 b→ Even (Finset.card {a | c2 a∧r a b}))
    (h3: ∀ a,c3 a→ Finset.card {b | r a b}∈{c | c=1∨c=2})
    (h5: ∀ a,c1 a↔(∃! b,r a b)∧c2 a)
    (h6: ∀ a,c2 a→ c3 a) (h7: ∀ b,∀ a,r a b→ d2 b)
    :Odd (Finset.card {a:A | c1 a})→ Odd (Finset.card {b:B | d1 b}):=by {
  let r2 a b:=c2 a∧r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1:c2 a
    unfold r2
    simp only [p1,and_true,true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero,zero_add]
    }
    {
      intro p2
      have p3:=h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false,Nat.not_odd_iff_even,even_two]
    }
    {
      unfold r2
      simp only [p1,and_false,false_and,Finset.filter_false,Finset.card_empty,Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1:d1 b
    {
      simp only [p1,true_iff]
      use 0
      rw [mul_zero,zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1,false_iff]
      intro p2
      have p5:Finset.Nonempty {a | r2 a b}:=by {
        have p3:Odd (Finset.card {a | r2 a b}):=by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero,imp_self]
      }
      have p3:d2 b:=by {
        obtain ⟨a,p6⟩:=p5
        apply h7 b a
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at p6
        exact p6.2
      }
      revert p2
      have p4:=h2 b p3 p1
      simp only [imp_false,Nat.not_odd_iff_even]
      convert p4
    }
  }
}
end handshake
lemma odd_of_boundary_faces SC {n1} {hn1:n1+1=SC.n}:
    Odd (Finset.card {I:Fin (n1+1)→ SC.G | complete_boundary_face SC I})
    → Odd (Finset.card {I | complete_simplex SC SC.n I}):=by {
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}
section induction_step
variable (SC:SpernerCube)
variable {n1:ℕ}
def child_map (v:Fin n1→ Fin (SC.p+1)):SC.G:=fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1+1=SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)
lemma child_map_last (v:Fin n1→ Fin (SC.p +1))
    : ∀ j,j.1+1=SC.n→ child_map SC v j=SC.p:=by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj,↓reduceIte,Fin.val_last]
}
lemma child_map_applied [NeZero SC.n] {hn1:n1+1=SC.n} (v:Fin n1→ Fin (SC.p+1))
    : ∀ (i:Fin n1),child_map SC v (Fin.ofNat _ i.1)=v i:=by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5:i.1+1< SC.n:=by omega
  have h2:i.1< SC.n:=by omega
  have h3:=Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast,h3]
  have h6:i.1+1≠ SC.n:=by omega
  simp only [h6,↓reduceIte,Fin.ofNat_eq_cast,Fin.cast_val_eq_self]
}
lemma child_map_inj {hn1:n1+1=SC.n}:Function.Injective (@child_map SC n1):=by {
  intro v1 v2 h1
  ext i
  have h0:NeZero SC.n:=by {
    rw [← hn1]
    exact ⟨Nat.succ_ne_zero _⟩
  }
  rw [← child_map_applied SC (hn1:=hn1) v1]
  rw [← child_map_applied SC (hn1:=hn1) v2]
  rw [h1]
}
lemma child_map_surj_on {hn1:n1+1=SC.n} w
    (h1: ∀ j,j.1+1=SC.n→ w j=SC.p)
    : ∃ v,@child_map SC n1 v=w:=by {
  have h0:NeZero SC.n:=by {
    rw [← hn1]
    exact ⟨Nat.succ_ne_zero _⟩
  }
  let v2:Fin n1→ Fin (SC.p +1):=fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2:=h1 0
    simp only [Fin.val_zero,zero_add] at h2 hn1
    have h3:i=0:=by {
      have h4:=i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2:=h1 i
    by_cases h3:i.1 +1=SC.n
    {
      simp only [h3,↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3,↓reduceIte,Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4:=i.2
    simp only [← hn1] at h3 h4
    omega
  }
}
abbrev child_cube {hn1:n1+1=SC.n}:SpernerCube where
  n:=n1
  p:=SC.p
  RL:=fun v ↦ SC.RL (child_map SC v)
  rl_proper:=by {
    intro v
    have h0:NeZero SC.n:=by {
      rw [← hn1]
      exact ⟨Nat.succ_ne_zero _⟩
    }
    have h1:=child_map_last SC v
    have h2:=SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3:=(h2.2 (Fin.ofNat _ n1)).2
      have h4:n1< SC.n:=by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3:=h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4:(Fin.ofNat SC.n i.1).1=i.1:=by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }
end induction_step
lemma induction_start (SC:SpernerCube) (h0:0=SC.n)
    :Odd (Finset.card {I | complete_simplex SC SC.n I}):=by {
  use 0
  simp only [mul_zero,zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b:SC.G:=fun _ ↦ 0
  let a:Fin (SC.n+1)→ SC.G:=fun _ ↦ b
  use a
  simp only
  have h1 (x:Fin (SC.n+1)):x=0:=by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j:Fin SC.n):False:=by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1,h1 x2]
  }
  {
    intro i hi j
    exact False.elim (hf j)
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range,nonpos_iff_eq_zero,Set.ofPred_eq_eq_singleton,Set.mem_singleton_iff]
    have h3: ∀ c,SC.RL (a c)=0:=by {
      intro c
      have h2:=(SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim (hf j)
  }
}
lemma strong_cubical_sperner (k:ℕ): ∀ (SC:SpernerCube),k=SC.n →
    Odd (Finset.card {I | complete_simplex SC SC.n I}):=by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2:= @child_cube SC1 k hk1
    have hnz:NeZero SC1.n:=by {
      rw [← hk1]
      exact ⟨Nat.succ_ne_zero _⟩
    }
    have h2:Odd (Finset.card {I | complete_simplex SC2 SC2.n I}):=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1:SC2.G→ SC1.G:=child_map SC1
    let f2:(Fin (k+1)→ SC2.G)→(Fin (k+1)→ SC1.G):=fun a ↦ fun b ↦ f1 (a b)
    have hf1inj:Function.Injective f1:=by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I:complete_boundary_face SC1 (f2 I)↔complete_simplex SC2 SC2.n I:=by {
      unfold complete_boundary_face complete_simplex
      have h_last j k:j.1+1=SC1.n→ f2 I k j=SC1.p:=by {
        apply child_map_last
      }
      have h_bf:simplex SC1 k (f2 I)↔is_boundary_face SC1 (f2 I)∧simplex SC1 k (f2 I):=by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc,←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k:(f2 I k (Fin.ofNat _ j.1))=(I k j):=by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7:=h4 (Fin.ofNat _ j.1)
          rw [h6,h6,h6,h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5:j.1+1=SC1.n
          {
            rw [h_last,h_last,h_last,h_last]
            simp only [le_refl,le_add_iff_nonneg_right,zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7:j.1< SC2.n:=by {
              show j.1< k
              have h6:=j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02:NeZero SC2.n:=by {
              exact NeZero.of_gt hi1
            }
            let j2:Fin SC2.n:=(Fin.ofNat _ j.1)
            have h8:j=(Fin.ofNat _ j2.1):=by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k:(f2 I k j)=(I k j2):=by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6,h6,h6,h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI':complete_simplex SC2 SC2.n I:=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter,Finset.mem_univ,true_and]
      intro J
      simp only [Set.mem_ofPred_eq,Set.mem_image]
      intro h3
      have h4: ∃ I,f2 I=J:=by {
        suffices h6: ∀ i,∃ ii,f1 ii=J i by {
          obtain ⟨I,h5⟩:=Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5:= @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I,h4⟩:=h4
      use I
      simp only [h4,and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }
}
lemma weaker_cubical_sperner SC: ∃ I,complete_simplex SC SC.n I:=by {
  have h1:=strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1,hk1⟩:=h1
  have h2:0<2*k1+1:=by omega
  rw [←hk1,Finset.card_pos] at h2
  obtain ⟨I,hI1⟩:=h2
  use I
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hI1
  exact hI1
}
end
section
variable {n:ℕ}
def unit_cube:={v:Fin n→ℝ | 0≤ v∧v≤1}
noncomputable def rl_point {f: @unit_cube n → @unit_cube n} (x: @unit_cube n):ℕ:=
  match (Finset.min {i | (f x).1 i< x.1 i∨x.1 i=1}) with
    | some k => k.1
    | none => n
lemma reduced_label_props_1 (f: @unit_cube n → @unit_cube n) (x: @unit_cube n)
    : @rl_point n f x≤ n ∧ ∀ k,
    (@rl_point n f x=k.1→(f x).1 k< x.1 k∨x.1 k=1)
    ∧ ((f x).1 k< x.1 k∨x.1 k=1 → @rl_point n f x≤ k.1):=by {
  let s:Finset (Fin n):={i | (f x).1 i< x.1 i∨x.1 i=1}
  let minval:=Finset.min s
  let rlp:=match minval with
    | some k => k.1
    | none => n
  by_cases he:s = ∅
  {
    have h1: @rl_point n f x=n:=by {
      show rlp=n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl,true_and]
    intro k
    have h2:n≠ k.1:=by omega
    simp only [h2,IsEmpty.forall_iff,true_and]
    intro h3
    have h4:k∈s:=by {
      unfold s
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne:s.Nonempty:=Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m,hm⟩:=Finset.min_of_nonempty hne
  have h1: @rl_point n f x=m.1:=by {
    show rlp=m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le',Fin.val_fin_le,true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3:k1∈s by {
      unfold s at h3
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3:k1∈s:=by {
      unfold s
      simp only [Finset.mem_filter,Finset.mem_univ,h2,and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}
lemma reduced_label_props_2 (f: @unit_cube n → @unit_cube n) (x: @unit_cube n)
    : @rl_point n f x≤ n ∧
    ∀ k,(x.1 k=0 → @rl_point n f x≠ k.1)∧(x.1 k=1 → @rl_point n f x≤ k.1):=by {
  have h1:=reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4:=(h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one,or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}
lemma reduced_label_props_3 (f: @unit_cube n → @unit_cube n) (x: @unit_cube n) (k:Fin n)
    :(@rl_point n f x=k→(f x).1 k≤ x.1 k)∧(@rl_point n f x>k→(f x).1 k≥ x.1 k):=by {
  have h1:=(reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}
noncomputable def discrete_map (p:ℕ) (v:Fin n→ Fin (p+1)): @unit_cube n:=
  ⟨fun i ↦ ((v i).1:ℝ)/p,by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def,Pi.le_def,←forall_and]
    intro i
    simp only [Pi.zero_apply,Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩
noncomputable def sperner_cube_of_function (f: @unit_cube n → @unit_cube n)
  (p:ℕ) {ppos:0< p}:SpernerCube where
  n:=n
  p:=p
  RL:=fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper:=by {
    intro v
    let x:=discrete_map p v
    have h1:=reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff,Nat.cast_eq_zero,Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq,Nat.cast_eq_zero]
      omega
    }
  }
lemma dist_discrete_map p (ppos:0< p) (v1 v2:Fin n→ Fin (p+1))
    (h1: ∀ k,(v1 k).1≤(v2 k).1+1∧(v2 k).1≤(v1 k).1+1):
    dist (discrete_map p v1) (discrete_map p v2)≤1/p:=by {
  let x1:=(discrete_map p v1).1
  let x2:=(discrete_map p v2).1
  show dist x1 x2≤1/p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div,inv_nonneg,Nat.cast_nonneg]
  intro k
  have hx1:x1 k=(v1 k).1/p:=by {rfl}
  have hx2:x2 k=(v2 k).1/p:=by {rfl}
  rw [hx1,hx2]
  rw [Real.dist_eq,abs_sub_le_iff]
  have h1k:=(h1 k).1
  have h2k:=(h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add',← add_div]
    have ppos2:0<(p:ℝ):=Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2,←Nat.cast_add_one,Nat.cast_le]
  }
}
lemma nearby_points (f: @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0: @unit_cube n,∀ k,(f x0).1 k≥ x0.1 k ∧
    ∃ xk: @unit_cube n,dist x0 xk≤1 / ↑(p0 +1)∧(f xk).1 k≤ xk.1 k:=by {
  let p:=p0+1
  have ppos:0< p:=by omega
  let SC:= @sperner_cube_of_function n f p ppos
  obtain ⟨I,h3⟩:=weaker_cubical_sperner SC
  have h4 j:j≤ n → ∃ i,SC.RL (I i)=j:=by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0,hi0⟩:=h4 n (Nat.le_refl n)
  let x0:=discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6: @rl_point _ f x0=n:=by exact hi0
    rw [h6]
    simp only [gt_iff_lt,Fin.is_lt]
  }
  obtain ⟨ik,hik⟩:=h4 k.1 k.is_le'
  let xk:=discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5:=le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k,h5 ik i0 k⟩
}
lemma fixed_point_unit_cube (f:C(@unit_cube n,@unit_cube n)): ∃ x,f x=x:=by {
  obtain ⟨x0s,hx0⟩:=Classical.axiomOfChoice (nearby_points f)
  have hc1: ∃ xx: @unit_cube n,∃ (φ:ℕ→ℕ),StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ) Filter.atTop (nhds xx):=by {
    have hc1:IsCompact (@unit_cube n):=isCompact_Icc
    let x0:ℕ→ Fin n→ℝ:=fun i ↦ (x0s i).1
    have h2: ∀ i,x0 i∈unit_cube:=fun i ↦ (x0s i).2
    obtain ⟨a,⟨ha,⟨φ,h3⟩⟩⟩:=hc1.isSeqCompact h2
    use ⟨a,ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx,⟨φ,h2⟩⟩:=hc1
  let y0:=x0s ∘ φ
  let g:Fin n → @unit_cube n→ℝ:=fun k x ↦ x.1 k
  have hc2 k:Continuous (g k):=by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k:xxx.1 k≤(f xxx).1 k:=by {
    show g k xxx≤ g k (f xxx)
    have h6:=(hc2 k).seqContinuous h2.2
    have h7:=(hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k:(f xxx).1 k≤ xxx.1 k:=by {
    show g k (f xxx)≤ g k xxx
    have h5 n:=(hx0 (φ n) k).2
    obtain ⟨yk,h6⟩:=Classical.axiomOfChoice h5
    have h4:Filter.Tendsto yk Filter.atTop (nhds xxx):=by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7:= @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add,Nat.cast_one,one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right,Nat.cast_le,h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7:=(hc2 k).seqContinuous h4
    have h8:=(hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
lemma fixed_point_unit_cube_isFixedPt (f:C(@unit_cube n,@unit_cube n)):
    ∃ x,Function.IsFixedPt f x:=by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f
end
section
lemma homeo_unit_ball {V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s:Set V) (hcvx:Convex ℝ s) (hcmpct:IsCompact s)
    (hni:(interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0:V) 1):=by {
  have h1:=exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2:Bornology.IsBounded s:=IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4:=closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2:=Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}
lemma homeo_of_finrank_eq {V W:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq:Module.finrank ℝ V=Module.finrank ℝ W):
    Nonempty (Metric.closedBall (0:V) 1 ≃ₜ Metric.closedBall (0:W) 1):=by {
  have L:=ContinuousLinearEquiv.ofFinrankEq hreq
  let pL:=L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL:pL=L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1):=rfl
  have h4:Convex ℝ pL:=Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5:IsCompact pL:=by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6:(interior pL).Nonempty:=by {
    rw [hpL,← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball,dist_self,zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1:pL ≃ₜ Metric.closedBall (0:W) 1:=by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7:=homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}
lemma unit_cube_homeo_unit_ball {n}
    :Nonempty (Set.Icc (0:Fin n→ℝ) 1 ≃ₜ Metric.closedBall (0:Fin n→ℝ) 1):=by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1:Set.Icc (0:Fin n→ℝ) 1=Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1):=by
    ext x; simp [Set.mem_Icc,Pi.le_def]
  rw [h1,interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2,by norm_num,by norm_num⟩
lemma homeo_unit_cube_of_convex_compact {V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s:Set V) (hcvx:Convex ℝ s) (hcmpct:IsCompact s) (hne:s.Nonempty)
    : ∃ k,Nonempty (s ≃ₜ Set.Icc (0:Fin k→ℝ) 1):=by {
  have:=hne.coe_sort
  let W:=affineSpan ℝ s
  obtain ⟨ps,hps⟩:=hne
  let pss:W:=⟨ps,mem_affineSpan ℝ hps⟩
  let g2:=AffineIsometryEquiv.constVSub ℝ pss
  let g1:W→ V:=fun x ↦ x.1
  let s2:=g1 ⁻¹' s
  let s3:=g2.symm ⁻¹' s2
  have h32:Convex ℝ s3:=by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34:(interior s3).Nonempty:=by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3:=g1.comp g2.symm
  have h4:Topology.IsEmbedding g3:=by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5:Set.MapsTo g3 s3 s:=by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage,Set.mem_preimage] at h1
  }
  have h6:Function.Surjective (Set.MapsTo.restrict g3 s3 s h5):=by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11:v∈affineSpan ℝ s:=mem_affineSpan ℝ h1
    use ⟨v,h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1:=(h4.restrict h5).toHomeomorphOfSurjective h6
  have h31:IsCompact s3:=by {
    have h51:_→ IsCompact Set.univ:=(Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ,EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩:=homeo_unit_ball s3 h32 h31 h34
  let k:=Module.finrank ℝ W.direction
  obtain ⟨e3⟩:= @unit_cube_homeo_unit_ball k
  have h2:k=Module.finrank ℝ (Fin k→ℝ):=(Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩:=homeo_of_finrank_eq h2
  let e5:=(e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end
section
lemma brouwer_fixed_point {V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s:Set V),Convex ℝ s→ IsCompact s→ Set.Nonempty s →
    ∀ (f:C(s,s)),∃ x,f x=x:=by {
  intro s hcvx hcmpct hne f
  obtain ⟨k,⟨e⟩⟩:=homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g:=(toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y,hy⟩:= @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1:e.symm (e (f (e.symm y)))=e.symm y:=congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
lemma brouwer_fixed_point_isFixedPt {V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s:Set V) (hcvx:Convex ℝ s) (hcmpct:IsCompact s) (hne:Set.Nonempty s)
    (f:C(s,s)):
    ∃ x,Function.IsFixedPt f x:=by
  simpa [Function.IsFixedPt] using brouwer_fixed_point s hcvx hcmpct hne f
lemma brouwer_fixedPoints_nonempty {V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s:Set V) (hcvx:Convex ℝ s) (hcmpct:IsCompact s) (hne:Set.Nonempty s)
    (f:C(s,s)):
    (Function.fixedPoints f).Nonempty:=by
  exact brouwer_fixed_point_isFixedPt s hcvx hcmpct hne f
end
section
open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Flags
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*}
open scoped Classical
def Tight (s:Set E) (p:E):Prop:= ∃ C:ℝ,∀ x∈s,-C ≤ ⟪x,p⟫
def Positive (S:Finset E):Prop:= ∃ w:E,∀ p∈S,(1:ℝ) ≤ ⟪w,p⟫
structure Blocker (ι:Type*) (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d:ℕ) where
  cut:ι→ Set E
  opened: ∀ i,IsOpen (cut i)
  pool:Finset E
  near: ∀ T:ℝ,∃ s:Finset ι,∀ i∉s,∃ p∈pool,∀ x∈cut i,T ≤ ⟪x,p⟫
  rank: ∀ s:Finset ι,(∃ x,∀ i∈s,x∈cut i) → ∀ S:Finset E,S.card< s.card →
      ∃ p,p∉Submodule.span ℝ (S:Set E)∧Tight {y|∀ i∈s,y∈cut i} p
  width: ∀ s:Finset ι,(∃ x,∀ i∈s,x∈cut i)→ s.card≤ d
lemma positive_extend {S:Finset E} {p:E} (h:Positive S)
    (hp:p∉Submodule.span ℝ (S:Set E)):Positive (insert p S):=by
  let K:=Submodule.span ℝ (S:Set E)
  let v:=K.starProjection p
  let z:=p-v
  have hv:v∈K:=by simpa only [v,Submodule.starProjection_apply] using
    (K.orthogonalProjectionOnto p).property
  have hz: ∀ u∈K,⟪z,u⟫=0:=(K.mem_orthogonal' z).mp
    (Submodule.sub_starProjection_mem_orthogonal p)
  have hzp: ⟪z,p⟫≠0:=by
    have hzz:0 < ⟪z,z⟫:=real_inner_self_pos.mpr (sub_ne_zero.mpr (fun e => hp (e.symm ▸ hv)))
    exact ne_of_gt (by simpa only [show ⟪z,z⟫ = ⟪z,p⟫ from
      (inner_sub_right z p v).trans (by rw [hz v hv,sub_zero])] using hzz)
  obtain ⟨w,hw⟩:=h
  refine ⟨w+((1-⟪w,p⟫)/⟪z,p⟫)•z,fun u hu => ?_⟩
  rw [inner_add_left,real_inner_smul_left]
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rw [div_mul_cancel₀ _ hzp]; linarith
  · rw [hz u (Submodule.subset_span hu),mul_zero,add_zero]; exact hw u hu
lemma tight_avoid (A:Set E) (F:Finset (Finset E))
    (h: ∀ S∈F,∃ p,p∉Submodule.span ℝ (S:Set E)∧Tight A p):
    ∃ p,Tight A p ∧ ∀ S∈F,p∉Submodule.span ℝ (S:Set E):=by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,⟨0,by simp⟩,by simp⟩
  | @insert S F _ ih =>
    obtain ⟨p,hp,hf⟩:=ih (fun U hU => h U (Finset.mem_insert_of_mem hU))
    by_cases hs:p∈Submodule.span ℝ (S:Set E)
    · obtain ⟨q,hq,hA⟩:=h S (Finset.mem_insert_self _ _)
      have he: ∀ᶠ t:ℝ in 𝓝[>] 0,∀ U∈F,p+t•q∉Submodule.span ℝ (U:Set E):=by
        refine (Filter.eventually_all_finset F).mpr (fun U hU => ?_)
        have hc:Continuous (fun t:ℝ => p+t•q):=by fun_prop
        exact (hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
          ((Submodule.closed_of_finiteDimensional (Submodule.span ℝ (U:Set E))).isOpen_compl.mem_nhds
            (show (p+(0:ℝ)•q)∉Submodule.span ℝ (U:Set E) by simpa using hf U hU))
      obtain ⟨t,ht,ht'⟩:=(he.and self_mem_nhdsWithin).exists
      have ht0:0< t:=ht'
      refine ⟨p+t•q,?_,fun U hU => ?_⟩
      · obtain ⟨C,hC⟩:=hp
        obtain ⟨D,hD⟩:=hA
        refine ⟨C+t*D,fun x hx => ?_⟩
        rw [inner_add_right,real_inner_smul_right]
        linarith only [hC x hx,mul_le_mul_of_nonneg_left (hD x hx) ht0.le]
      · rcases Finset.mem_insert.mp hU with rfl | hu
        · intro hsub
          let L:=Submodule.span ℝ (U:Set E)
          have hmul:t•q∈L:=by simpa using L.sub_mem hsub hs
          exact hq (by simpa [smul_smul,ht0.ne'] using L.smul_mem t⁻¹ hmul)
        · exact ht U hu
    · exact ⟨p,hp,fun U hU => (Finset.mem_insert.mp hU).elim (fun e => e.symm ▸ hs) (hf U)⟩
end Mnk.Flags
end
end
section
open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Flags
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*}
open scoped Classical
variable {d k:ℕ}
lemma ub (s:Finset ι) (f:ι→ℝ):
    ∃ C:ℝ,0≤ C ∧ ∀ i∈s,f i≤ C:=by
  obtain ⟨B,hB⟩:=(s.image f).finite_toSet.bddAbove
  exact ⟨max 0 B,le_max_left _ _,fun i hi =>
    (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hi))).trans (le_max_right _ _)⟩
lemma pos_uniform (P:Finset E):
    ∃ K:ℝ,0≤ K ∧ ∀ S:Finset E,S⊆P→ Positive S →
      ∃ w:E,‖w‖≤ K ∧ ∀ p∈S,(1:ℝ) ≤ ⟪w,p⟫:=by
  have hw: ∀ S:Finset E,Positive S → ∃ w:E,∀ p∈S,(1:ℝ) ≤ ⟪w,p⟫:=fun _ h => h
  choose! w hw using hw
  obtain ⟨K,hK,hK'⟩:=ub P.powerset (fun S => ‖w S‖)
  exact ⟨K,hK,fun S hs hp => ⟨w S,hK' _ (mem_powerset.mpr hs),hw S hp⟩⟩
lemma threshold (P Q:Finset E) (C:ℝ) (hc:0≤ C):
    ∃ T:ℝ,0≤ T ∧ ∀ S:Finset E,S⊆P→ Positive S → ∀ q∈Q,
      ∀ x:E,T ≤ ⟪x,q⟫→(∀ p∈S,-C ≤ ⟪x,p⟫)→ Positive (insert q S):=by
  obtain ⟨K,hK,hW⟩:=pos_uniform P
  obtain ⟨D,hD,hQ⟩:=ub Q (fun p => ‖p‖)
  refine ⟨1+(C+1)*(K*D),by positivity,fun S hs hu q hq x hx hxs => ?_⟩
  obtain ⟨w,hk,hw⟩:=hW S hs hu
  refine ⟨(C+1)•w+x,fun p hp => ?_⟩
  rw [inner_add_left,real_inner_smul_left]
  rcases Finset.mem_insert.mp hp with rfl | hp
  · have hh:=(abs_real_inner_le_norm w p).trans
      (mul_le_mul hk (hQ p hq) (norm_nonneg p) hK)
    linarith only [hx,mul_le_mul_of_nonneg_left (abs_le.mp hh).1
      (show 0≤ C+1 by linarith)]
  · linarith only [hxs p hp,mul_le_mul_of_nonneg_left (hw p hp)
      (show 0≤ C+1 by linarith)]
def active (A:Blocker ι E d) (s:Finset ι) (x:E):= ∀ i∈s,x∈A.cut i
lemma next_level (A:Blocker ι E d) (P:Finset E) (C:ℝ) (hc:0≤ C) (k:ℕ):
    ∃ (q:Finset ι→ E) (P':Finset E) (C':ℝ),P⊆P'∧C≤ C' ∧
      ∀ s:Finset ι,s.card=k+1 → ∀ x,active A s x →
        q s∈P' ∧ -C' ≤ ⟪x,q s⟫ ∧
        ∀ S:Finset E,S⊆P→ S.card≤ k→ Positive S →
          (∀ p∈S,-C ≤ ⟪x,p⟫)→ Positive (insert (q s) S):=by
  obtain ⟨T,hT,hth⟩:=threshold P A.pool C hc
  obtain ⟨U,hU⟩:=A.near T
  let F:=P.powerset.filter (fun S => S.card≤ k)
  have pick: ∀ s:Finset ι,s.card=k+1→(∃ x,active A s x) →
      ∃ (q:E) (B:ℝ),(s⊆U∨(q∈A.pool∧B=0)) ∧
        ∀ x,active A s x → -B ≤ ⟪x,q⟫ ∧
          ∀ S:Finset E,S⊆P→ S.card≤ k→ Positive S →
            (∀ p∈S,-C ≤ ⟪x,p⟫)→ Positive (insert q S):=by
    intro s hs hact
    by_cases hu:s⊆U
    · obtain ⟨q,⟨B,hq⟩,havoid⟩:=tight_avoid {x|active A s x} F
        (fun S hS => A.rank s hact S
          ((mem_filter.mp hS).2.trans_lt (by omega)))
      exact ⟨q,B,.inl hu,fun x hx => ⟨hq x hx,fun S hp hk hpos _ =>
        positive_extend hpos (havoid S (mem_filter.mpr ⟨mem_powerset.mpr hp,hk⟩))⟩⟩
    · obtain ⟨i,hi,hn⟩:=Finset.not_subset.mp hu
      obtain ⟨q,hq,hq'⟩:=hU i hn
      refine ⟨q,0,.inr ⟨hq,rfl⟩,fun x hx => ?_⟩
      have ht:=hq' x (hx i hi)
      exact ⟨by simpa using hT.trans ht,fun S hp _ hs => hth S hp hs q hq x ht⟩
  choose! q B h using pick
  obtain ⟨D,hD,hb⟩:=ub U.powerset B
  refine ⟨q,P ∪ (A.pool ∪ U.powerset.image q),max C D,
    Finset.subset_union_left,le_max_left _ _,fun s hs x hx => ?_⟩
  obtain ⟨ha,hw⟩:=h s hs ⟨x,hx⟩
  obtain ⟨hc',hw'⟩:=hw x hx
  refine ⟨Finset.mem_union_right _ ?_,le_trans (neg_le_neg ?_) hc',hw'⟩
  · rcases ha with hu|hu
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (mem_powerset.mpr hu))
    · exact Finset.mem_union_left _ hu.1
  · apply le_trans _ (le_max_right _ _)
    rcases ha with hu|hu
    · exact hb s (mem_powerset.mpr hu)
    · exact hu.2.le.trans hD
end Mnk.Flags
end
end
section
open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Flags
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*}
open scoped Classical
variable {d k:ℕ}
structure Picks (A:Blocker ι E d) (k:ℕ) where
  b:Finset ι→ E
  P:Finset E
  C:ℝ
  c0:0≤ C
  bounds: ∀ (s:Finset ι),s.Nonempty→ s.card≤ k → ∀ x,active A s x →
    b s∈P ∧ -C ≤ ⟪x,b s⟫
  good: ∀ (V:Finset (Finset ι)),Set.InjOn Finset.card (V:Set (Finset ι)) →
    ∀ x,(∀ s∈V,s.Nonempty∧s.card≤ k∧active A s x)→ Positive (V.image b)
lemma picks (A:Blocker ι E d) (k:ℕ):Nonempty (Picks A k):=by
  induction k with
  | zero =>
    refine ⟨⟨fun _ => 0,∅,0,le_rfl,fun s hs hk => (not_lt.mpr hk (Finset.card_pos.mpr hs)).elim,
      fun V _ x h => ⟨0,fun p hp => ?_⟩⟩⟩
    obtain ⟨s,hs,_⟩:=Finset.mem_image.mp hp
    exact (not_lt.mpr (h s hs).2.1 (Finset.card_pos.mpr (h s hs).1)).elim
  | succ k ih =>
    obtain ⟨G⟩:=ih
    obtain ⟨q,P,C,hP,hC,hq⟩:=next_level A G.P G.C G.c0 k
    let b:=fun s:Finset ι => if s.card=k+1 then q s else G.b s
    have hold (s:Finset ι) (hs:s.card≤ k):b s=G.b s:=if_neg (by omega)
    have hnew (s:Finset ι) (hs:s.card=k+1):b s=q s:=if_pos hs
    refine ⟨⟨b,P,C,G.c0.trans hC,?_,?_⟩⟩
    · intro s hs hk x hx
      by_cases he:s.card=k+1
      · rw [hnew _ he]
        exact ⟨(hq s he x hx).1,(hq s he x hx).2.1⟩
      · have hk':s.card≤ k:=by omega
        rw [hold s hk']
        obtain ⟨hm,hl⟩:=G.bounds s hs hk' x hx
        exact ⟨hP hm,(neg_le_neg hC).trans hl⟩
    · intro V hin x ha
      by_cases hh: ∃ s∈V,s.card=k+1
      · obtain ⟨s,hs,he⟩:=hh
        let W:=V.erase s
        have hi:Set.InjOn Finset.card (W:Set (Finset ι)):=
          hin.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        have hw: ∀ u∈W,u.Nonempty∧u.card≤ k∧active A u x:=by
          intro u hu
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hu
          obtain ⟨hn,hk,hu'⟩:=ha u hm
          have hf:u.card≠ k+1:=fun h => hne (hin hm hs (h.trans he.symm))
          exact ⟨hn,by omega,hu'⟩
        have hb:W.image b=W.image G.b:=Finset.image_congr (fun u hu => hold u (hw u hu).2.1)
        have him:V.image b=insert (q s) (W.image G.b):=by
          rw [← hb,← hnew s he,← Finset.image_insert]
          exact congrArg (Finset.image b) (Finset.insert_erase hs).symm
        rw [him]
        have hbd: ∀ u∈W,G.b u∈G.P ∧ -G.C ≤ ⟪x,G.b u⟫:=by
          intro u hu
          obtain ⟨hn,hk,hu'⟩:=hw u hu
          exact G.bounds u hn hk x hu'
        refine (hq s he x (ha s hs).2.2).2.2 _
          (Finset.image_subset_iff.mpr (fun u hu => (hbd u hu).1))
          (Finset.card_image_le.trans ?_) (G.good W hi x hw) ?_
        · have hle:W.card≤(Finset.Icc 1 k).card:=by
            apply Finset.card_le_card_of_injOn Finset.card _ hi
            intro u hu
            exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hw u hu).1,(hw u hu).2.1⟩
          simpa [Nat.card_Icc] using hle
        · intro p hp
          obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
          exact (hbd u hu).2
      · have hw: ∀ s∈V,s.Nonempty∧s.card≤ k∧active A s x:=by
          intro s hs
          obtain ⟨hn,hk,hx⟩:=ha s hs
          have hf:s.card≠ k+1:=fun h => hh ⟨s,hs,h⟩
          exact ⟨hn,by omega,hx⟩
        have hb:V.image b=V.image G.b:=Finset.image_congr (fun u hu => hold u (hw u hu).2.1)
        rw [hb]
        exact G.good V hin x hw
end Mnk.Flags
end
end
section
open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Flags
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*}
open scoped Classical
variable {d k:ℕ}
variable (A:Blocker ι E d) (U:Finset ι)
def a (i:ι) (x:E):ℝ:=if (A.cut i)ᶜ.Nonempty then infDist x (A.cut i)ᶜ else 1
lemma a_nonneg (i:ι) (x:E):0≤ a A i x:=by
  unfold a
  split
  · exact infDist_nonneg
  · exact zero_le_one
lemma a_pos (i:ι) (x:E):0< a A i x↔x∈A.cut i:=by
  unfold a
  split
  next hh => simpa using ((A.opened i).isClosed_compl.notMem_iff_infDist_pos
    (x:=x) hh).symm
  next hh =>
    have hm:x∈A.cut i:=by by_contra h; exact hh ⟨x,h⟩
    simp [hm]
lemma a_cont (i:ι):Continuous (a A i):=by
  unfold a
  by_cases h:(A.cut i)ᶜ.Nonempty
  · simp only [if_pos h]; exact continuous_infDist_pt _
  · simp only [if_neg h]; exact continuous_const
def weight (s:Finset ι) (x:E):ℝ:=
    (∏ i∈s,a A i x)*(∏ i∈s,∏ j∈U \ s,max 0 (a A i x - a A j x))
lemma weight_nn (s:Finset ι) (x:E):0≤ weight A U s x:=
  mul_nonneg (prod_nonneg (fun i _ => a_nonneg A i x))
    (prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => le_max_left _ _)))
lemma weight_cont (s:Finset ι):Continuous (weight A U s):=
  (continuous_finsetProd _ (fun i _ => a_cont A i)).mul
    (continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ =>
      continuous_const.max ((a_cont A i).sub (a_cont A j)))))
lemma weight_iff (s:Finset ι) (x:E):
    0< weight A U s x↔active A s x ∧ ∀ i∈s,∀ j∈U \ s,a A j x< a A i x:=by
  unfold weight
  constructor
  · intro h
    constructor
    · intro i hi
      rw [← a_pos]
      by_contra! hm
      have hz:=Finset.prod_eq_zero (f:=fun i => a A i x) hi (hm.antisymm (a_nonneg _ _ _))
      rw [hz,zero_mul] at h; exact lt_irrefl _ h
    · intro i hi j hj
      by_contra! hm
      have hz:=Finset.prod_eq_zero (f:=fun j => max 0 (a A i x - a A j x))
        hj (max_eq_left (sub_nonpos.mpr hm))
      rw [Finset.prod_eq_zero (f:=fun i => ∏ j∈U \ s,max 0 (a A i x - a A j x)) hi hz,mul_zero] at h; exact lt_irrefl _ h
  · rintro ⟨hs,hh⟩
    exact mul_pos (prod_pos (fun i hi => (a_pos A i x).mpr (hs i hi)))
      (prod_pos (fun i hi => prod_pos (fun j hj => lt_max_of_lt_right (sub_pos.mpr (hh i hi j hj)))))
def faces (U:Finset ι):=U.powerset.erase ∅
def live (x:E):=(faces U).filter (fun s => 0< weight A U s x)
lemma live_iff (s:Finset ι) (x:E):
    s∈live A U x↔s.Nonempty∧s⊆U∧active A s x ∧
      ∀ i∈s,∀ j∈U \ s,a A j x< a A i x:=by
  simp [live,faces,weight_iff,Finset.nonempty_iff_ne_empty,and_assoc]
lemma live_nonempty {x:E} (h: ∃ i∈U,x∈A.cut i):(live A U x).Nonempty:=by
  obtain ⟨i,hi,hx⟩:=h
  let s:=U.filter (fun j => x∈A.cut j)
  refine ⟨s,(live_iff A U s x).mpr ⟨⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩⟩,
    Finset.filter_subset _ _,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩⟩
  intro j hj l hl
  have hp:=(a_pos A j x).mpr (Finset.mem_filter.mp hj).2
  obtain ⟨hu,hn⟩:=Finset.mem_sdiff.mp hl
  exact lt_of_le_of_lt (not_lt.mp (fun h => hn (Finset.mem_filter.mpr ⟨hu,(a_pos A l x).mp h⟩))) hp
lemma live_inj (x:E):Set.InjOn Finset.card (live A U x:Set (Finset ι)):=by
  intro s hs t ht he
  obtain ⟨_,hsu,_,hs'⟩:=(live_iff A U s x).mp hs
  obtain ⟨_,htu,_,ht'⟩:=(live_iff A U t x).mp ht
  by_contra hn
  obtain ⟨i,hi,hi'⟩:=Finset.not_subset.mp (mt (fun h:s⊆t =>
    Finset.eq_of_subset_of_card_le h he.ge) hn)
  obtain ⟨j,hj,hj'⟩:=Finset.not_subset.mp (mt (fun h:t⊆s =>
    (Finset.eq_of_subset_of_card_le h he.le).symm) hn)
  exact lt_asymm (hs' i hi j (Finset.mem_sdiff.mpr ⟨htu hj,hj'⟩))
    (ht' j hj i (Finset.mem_sdiff.mpr ⟨hsu hi,hi'⟩))
end Mnk.Flags
end
end
section
open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Flags
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*}
open scoped Classical
variable {d k:ℕ}
variable (A:Blocker ι E d) (U:Finset ι)
def field (G:Picks A d) (x:E):E:=
  ∑ s∈faces U,weight A U s x•G.b s
lemma field_cont (G:Picks A d):Continuous (field A U G):=
  continuous_finsetSum _ (fun s _ => (weight_cont A U s).smul continuous_const)
lemma live_field (G:Picks A d) (x:E):
    field A U G x = ∑ s∈live A U x,weight A U s x•G.b s:=by
  symm
  apply Finset.sum_filter_of_ne
  intro s _ h
  exact lt_of_le_of_ne (weight_nn A U s x) (fun e => h (by rw [←e,zero_smul]))
lemma field_bounds (G:Picks A d) (K:ℝ) (hk:0≤ K)
    (hw: ∀ S:Finset E,S⊆G.P→ Positive S →
      ∃ w:E,‖w‖≤ K ∧ ∀ p∈S,(1:ℝ) ≤ ⟪w,p⟫)
    {x:E} (h: ∃ i∈U,x∈A.cut i):
    0 < ‖field A U G x‖ ∧ -(G.C*K)*‖field A U G x‖ ≤ ⟪x,field A U G x⟫:=by
  let V:=live A U x
  have ha: ∀ s∈V,s.Nonempty∧s.card≤ d∧active A s x:=by
    intro s hs
    obtain ⟨hn,_,hc,_⟩:=(live_iff A U s x).mp hs
    exact ⟨hn,A.width s ⟨x,hc⟩,hc⟩
  have hb: ∀ s∈V,G.b s∈G.P ∧ -G.C ≤ ⟪x,G.b s⟫:=by
    intro s hs
    obtain ⟨hn,hk',hx⟩:=ha s hs
    exact G.bounds _ hn hk' x hx
  obtain ⟨w,hK,hW⟩:=hw _ (Finset.image_subset_iff.mpr (fun s hs => (hb s hs).1))
    (G.good V (live_inj A U x) x ha)
  let L:= ∑ s∈V,weight A U s x
  have hl:0< L:=Finset.sum_pos (fun s hs => (Finset.mem_filter.mp hs).2)
    (live_nonempty A U h)
  have hw':L ≤ ⟪w,field A U G x⟫:=by
    rw [live_field,inner_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [real_inner_smul_right]
    exact le_mul_of_one_le_right (weight_nn _ _ _ _) (hW _ (Finset.mem_image_of_mem G.b hs))
  have hbound:L≤ K*‖field A U G x‖:=
    hw'.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))))
  refine ⟨pos_of_mul_pos_right (hl.trans_le hbound) hk,?_⟩
  have hinner: -G.C*L ≤ ⟪x,field A U G x⟫:=by
    rw [live_field,inner_sum]
    unfold L
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [real_inner_smul_right,mul_comm]
    exact mul_le_mul_of_nonneg_left (hb s hs).2 (weight_nn _ _ _ _)
  exact le_trans (by rw [neg_mul_eq_neg_mul,mul_assoc]
                     exact mul_le_mul_of_nonpos_left hbound (neg_nonpos.mpr G.c0)) hinner
end Mnk.Flags
end
end
section
open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Flags
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*}
open scoped Classical
variable {d k:ℕ}
lemma no_field {C:ℝ} (hc:0≤ C) (f:E→ E) (hf:Continuous f)
    (hb: ∀ x∈closedBall (0:E) (C+1),0 < ‖f x‖ ∧ -C*‖f x‖ ≤ ⟪x,f x⟫):False:=by
  let D:=closedBall (0:E) (C+1)
  have hd:0≤ C+1:=by linarith
  let g:=fun x:D => (-(C+1)/‖f x‖)•f x
  have hmf (x:D):g x∈D:=by
    unfold D g
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_nonneg hd,abs_of_nonneg (norm_nonneg _),div_mul_cancel₀ _ (hb _ x.2).1.ne']
  have hg:Continuous g:=by
    have hcf:=hf.comp (continuous_subtype_val (p:=fun x => x∈D))
    exact (continuous_const.div hcf.norm (fun x => (hb _ x.2).1.ne')).smul hcf
  obtain ⟨x,hx⟩:=brouwer_fixed_point D (convex_closedBall _ _) (isCompact_closedBall _ _)
    (nonempty_closedBall.mpr hd) ⟨fun x => ⟨g x,hmf x⟩,hg.subtype_mk hmf⟩
  have he:(-(C+1)/‖f x‖)•f x=(x:E):=congrArg Subtype.val hx
  have he':=congrArg (fun z => ⟪z,f x⟫) he
  change ⟪(-(C+1)/‖f x‖)•f x,f x⟫ = ⟪(x:E),f x⟫ at he'
  obtain ⟨hp,hl⟩:=hb x x.2
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,←mul_assoc,div_mul_cancel₀ _ hp.ne'] at he'
  linarith only [he',hp,hl]
lemma gap (A:Blocker ι E d): ∃ x:E,∀ i,x∉A.cut i:=by
  by_contra! h
  obtain ⟨G⟩:=picks A d
  obtain ⟨K,hk,hw⟩:=pos_uniform G.P
  obtain ⟨U,hU⟩:=(isCompact_closedBall (0:E) (G.C*K+1)).elim_finite_subcover
    A.cut A.opened (fun x _ => Set.mem_iUnion.mpr (h x))
  apply no_field (mul_nonneg G.c0 hk) _ (field_cont A U G)
  intro x hx
  exact field_bounds A U G K hk hw (by simpa using hU hx)
end Mnk.Flags
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
def vol (X:Matrix I J ℝ):ℝ:=(Xᵀ*X).det
def minor (X:Matrix I J ℝ) (h:J→ I):=(X.submatrix h id).det
lemma det_sum_minor (X:Matrix J I ℝ) (Y:Matrix I J ℝ):
    (X*Y).det = ∑ h:J→ I,(∏ j,X j (h j))*minor Y h:=by
  let D:=(Matrix.detRowAlternating (n:=J) (R:=ℝ)).toMultilinearMap
  have he:D (fun j => ∑ i,X j i•Y i)=(X*Y).det:=by
    have hr:(fun j => ∑ i,X j i•Y i)=X*Y:=by
      ext i j
      simp [Matrix.mul_apply]
    rw [hr]; rfl
  rw [← he,MultilinearMap.map_sum (α:=fun _ => I)]
  apply Finset.sum_congr rfl
  intro h _
  exact D.map_smul_univ (fun j => X j (h j)) (fun j => Y (h j))
lemma minor_mul (X:Matrix K I ℝ) (Y:Matrix I J ℝ) (h:J→ K):
    minor (X*Y) h = ∑ g:J→ I,(∏ j,X (h j) (g j))*minor Y g:=by
  unfold minor
  rw [Matrix.submatrix_mul X Y h id id Function.bijective_id,Matrix.submatrix_id_id]
  exact det_sum_minor _ _
lemma gram_formula (X:Matrix I J ℝ):
    ((Fintype.card J).factorial:ℝ)*vol X = ∑ h:J→ I,minor X h^2:=by
  let f:(J→ I)→ℝ:=fun h => (∏ j,X (h j) j)*minor X h
  have he (σ:Equiv.Perm J):vol X = ∑ h:J→ I,f (h ∘ σ):=by
    rw [show (∑ h:J→ I,f (h ∘ σ)) = ∑ h:J→ I,f h from
      (Equiv.arrowCongr σ.symm (Equiv.refl I)).sum_comp f]
    exact det_sum_minor Xᵀ X
  calc
    _ = ∑ σ:Equiv.Perm J,vol X:=by simp [Fintype.card_perm]
    _ = ∑ σ:Equiv.Perm J,∑ h:J→ I,f (h ∘ σ):=Finset.sum_congr rfl (fun σ _ => he σ)
    _= _:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [sq]
      conv_rhs => lhs; unfold minor; rw [Matrix.det_apply']
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _
      have hm:minor X (h ∘ σ)=((Equiv.Perm.sign σ:ℤ):ℝ)*minor X h:=
        Matrix.det_permute σ (X.submatrix h id)
      simp only [f,hm,Function.comp_apply,Matrix.submatrix_apply,id_eq]
      ring
lemma minor_sq_le (X:Matrix I J ℝ) (h:J→ I):
    minor X h^2≤((Fintype.card J).factorial:ℝ)*vol X:=by
  rw [gram_formula]
  exact Finset.single_le_sum (f:=fun h => minor X h^2) (fun _ _ => sq_nonneg _) (mem_univ h)
lemma vol_nn (X:Matrix I J ℝ):0≤ vol X:=by
  have hp:0<((Fintype.card J).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  apply nonneg_of_mul_nonneg_right _ hp
  rw [gram_formula]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
lemma vol_pos_iff (X:Matrix I J ℝ):0< vol X ↔ ∃ h,minor X h≠0:=by
  have hp:0<((Fintype.card J).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  constructor
  · intro h
    by_contra! hn
    have hs:=mul_pos hp h
    rw [gram_formula] at hs
    simp [hn] at hs
  · rintro ⟨h,hh⟩
    exact pos_of_mul_pos_right ((sq_pos_of_ne_zero hh).trans_le (minor_sq_le X h)) hp.le
lemma minor_right (X:Matrix I J ℝ) (Y:Matrix J J ℝ) (h:J→ I):
    minor (X*Y) h=minor X h*Y.det:=by
  unfold minor
  rw [Matrix.submatrix_mul X Y h id id Function.bijective_id,Matrix.submatrix_id_id,Matrix.det_mul]
lemma vol_right (X:Matrix I J ℝ) (Y:Matrix J J ℝ):vol (X*Y)=vol X*Y.det^2:=by
  unfold vol
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose]
  ring
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K L:Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
def Full (X:Matrix I J ℝ):=Function.Injective X.mulVec
def Over (X:Matrix I J ℝ) (Y:Matrix I K ℝ):= ∃ C:Matrix J K ℝ,Y=X*C
def Z (X:Matrix I J ℝ):= ∀ i j,∃ z:ℤ,X i j=z
lemma full_iff (X:Matrix I J ℝ):Full X↔X.rank=Fintype.card J:=by
  unfold Full
  rw [Matrix.mulVec_injective_iff,linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_cols,eq_comm]
  rfl
lemma full_sq (X:Matrix I I ℝ):Full X↔X.det≠0:=by
  rw [Full,Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
lemma full_pos (X:Matrix I J ℝ):Full X↔0< vol X:=by
  have h:Full X↔Full (Xᵀ*X):=by
    rw [full_iff,full_iff,Matrix.rank_transpose_mul_self]
  rw [h,full_sq]
  exact ⟨fun h => (vol_nn X).lt_of_ne (Ne.symm h),fun h => h.ne'⟩
lemma Full.size {X:Matrix I J ℝ} (h:Full X):Fintype.card J≤ Fintype.card I:=by
  rw [← (full_iff X).mp h]
  exact X.rank_le_card_height
lemma Full.mul {X:Matrix I J ℝ} {Y:Matrix J K ℝ} (h:Full X) (h':Full Y):
    Full (X*Y):=by
  intro u v he
  rw [← mulVec_mulVec,← mulVec_mulVec] at he
  exact h' (h he)
lemma Full.right {X:Matrix I J ℝ} {Y:Matrix J K ℝ} (h:Full (X*Y)):Full Y:=by
  intro u v he
  apply h
  rw [← mulVec_mulVec,← mulVec_mulVec,he]
lemma Full.has_minor {X:Matrix I J ℝ} (h:Full X): ∃ g,minor X g≠0:=
  (vol_pos_iff X).mp ((full_pos X).mp h)
lemma Full.col {X:Matrix I J ℝ} (h:Full X):LinearIndependent ℝ X.col:=
  Matrix.mulVec_injective_iff.mp h
lemma minor_injective {X:Matrix I J ℝ} {h:J→ I} (hh:minor X h≠0):
    Function.Injective h:=by
  intro i j he
  by_contra hn
  exact hh (Matrix.det_zero_of_row_eq hn (by ext k; simp [he]))
lemma Over.trans {X:Matrix I J ℝ} {Y:Matrix I K ℝ} {U:Matrix I L ℝ}
    (h:Over X Y) (h':Over Y U):Over X U:=by
  obtain ⟨C,rfl⟩:=h
  obtain ⟨D,rfl⟩:=h'
  exact ⟨C*D,Matrix.mul_assoc _ _ _⟩
lemma Over.left {X:Matrix I J ℝ} {Y:Matrix I K ℝ} (h:Over X Y) (A:Matrix L I ℝ):
    Over (A*X) (A*Y):=by
  obtain ⟨C,rfl⟩:=h
  exact ⟨C,(Matrix.mul_assoc _ _ _).symm⟩
lemma Over.pull_minor {X:Matrix I J ℝ} {Y:Matrix I K ℝ}
    (h:Over X Y) (hy:Full Y) {f:J→ I} (hf:minor X f≠0):
    ∃ g:K→ I,minor Y g≠0∧Set.range g⊆Set.range f:=by
  obtain ⟨C,rfl⟩:=h
  have hc:Full ((X*C).submatrix f id):=by
    rw [Matrix.submatrix_mul X C f id id Function.bijective_id,Matrix.submatrix_id_id]
    exact ((full_sq _).mpr hf).mul hy.right
  obtain ⟨g,hg⟩:=hc.has_minor
  exact ⟨f ∘ g,hg,Set.range_comp_subset_range _ _⟩
lemma Z.mul {X:Matrix I J ℝ} {Y:Matrix J K ℝ} (hx:Z X) (hy:Z Y):Z (X*Y):=by
  intro i k
  choose a ha using hx i
  choose b hb using fun j => hy j k
  exact ⟨∑ j,a j*b j,by simp [Matrix.mul_apply,ha,hb]⟩
lemma Z.one:Z (1:Matrix I I ℝ):=by
  intro i j
  change ∃ z:ℤ,(1:Matrix I I ℝ) i j=z
  rw [Matrix.one_apply]
  by_cases h:i=j
  · exact ⟨1,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩
lemma Z.det {X:Matrix I I ℝ} (h:Z X): ∃ z:ℤ,X.det=z:=by
  choose f hf using h
  refine ⟨(Matrix.of f).det,?_⟩
  simp [Matrix.det_apply',hf]
lemma Z.det_ge {X:Matrix I I ℝ} (h:Z X) (hf:Full X):1≤ X.det^2:=by
  obtain ⟨a,ha⟩:=h.det
  have hn:=(full_sq X).mp hf
  rw [ha] at hn ⊢
  have hh:a≠0:=by exact_mod_cast hn
  have ht:(1:ℤ)≤ a^2:=by nlinarith [sq_pos_of_ne_zero hh]
  exact_mod_cast ht
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K L:Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
lemma vol_stack (X:Matrix I J ℝ) (Y:Matrix K J ℝ):
    vol X≤ vol (X.fromRows Y):=by
  have hp:0<((Fintype.card J).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ hp
  rw [gram_formula,gram_formula]
  let f:(J→ I)→(J→ I ⊕ K):=fun g => Sum.inl ∘ g
  have hf:Function.Injective f:=fun g h he => funext (fun i => Sum.inl.inj (congrFun he i))
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s:=univ.image f)
    (fun h => sq_nonneg (minor (X.fromRows Y) h)))
  rw [Finset.sum_image hf.injOn]
  exact le_rfl
lemma vol_orth_add (X Y:Matrix I J ℝ) (h:Xᵀ*Y=0):vol X≤ vol (X+Y):=by
  have he:Yᵀ*X=0:=by simpa using congrArg Matrix.transpose h
  have hh:vol (X.fromRows Y)=vol (X+Y):=by
    unfold vol
    rw [Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows,Matrix.transpose_add,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h,he,add_zero,zero_add]
  exact (vol_stack X Y).trans hh.le
def fit (B:Matrix I J ℝ) (X:Matrix I K ℝ):=(Bᵀ*B)⁻¹*(Bᵀ*X)
def residual (B:Matrix I J ℝ) (X:Matrix I K ℝ):=X-B*fit B X
lemma fit_orth {B:Matrix I J ℝ} (h:Full B) (X:Matrix I K ℝ):
    Bᵀ*residual B X=0:=by
  have hd:IsUnit (Bᵀ*B).det:=IsUnit.mk0 _ ((full_pos B).mp h).ne'
  unfold residual fit
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,
    Matrix.one_mul,sub_self]
lemma gram_split {B:Matrix I J ℝ} (h:Full B) (X:Matrix I K ℝ):
    vol (B.fromCols X)=vol B*vol (residual B X):=by
  let D:=Matrix.fromBlocks (1:Matrix J J ℝ) (-fit B X) 0 (1:Matrix K K ℝ)
  have hd:D.det=1:=by simp [D]
  have he:B.fromCols X*D=B.fromCols (residual B X):=by
    have hD:D=(Matrix.fromCols (Matrix.fromRows (1:Matrix J J ℝ) (0:Matrix K J ℝ)) (Matrix.fromRows (-fit B X) 1)):=by
      ext i j; cases i <;> cases j <;> rfl
    rw [hD,Matrix.mul_fromCols,Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows,
      Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.mul_neg,Matrix.mul_one,
      add_comm,←sub_eq_add_neg]
    rfl
  have hev:=vol_right (B.fromCols X) D
  rw [he,hd,one_pow,mul_one] at hev
  rw [← hev]
  unfold vol
  rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols,fit_orth h,
    Matrix.det_fromBlocks_zero₁₂]
lemma residual_mono {B:Matrix I J ℝ} {U:Matrix I K ℝ} (X:Matrix I L ℝ)
    (hb:Full B) (hu:Over B U):vol (residual B X)≤ vol (residual U X):=by
  obtain ⟨C,rfl⟩:=hu
  let D:=fit B X - C*fit (B*C) X
  have he:residual (B*C) X=residual B X+B*D:=by
    unfold residual D
    rw [Matrix.mul_sub,Matrix.mul_assoc B C]
    abel
  have hh:(residual B X)ᵀ*(B*D)=0:=by
    have h':(residual B X)ᵀ*B=0:=by simpa using congrArg Matrix.transpose (fit_orth hb X)
    rw [← Matrix.mul_assoc,h',Matrix.zero_mul]
  rw [he]; exact vol_orth_add _ _ hh
lemma gram_pair {B:Matrix I J ℝ} {U:Matrix I K ℝ} (X:Matrix I L ℝ)
    (hb:Full B) (hu:Full U) (ho:Over B U):
    vol U*vol (B.fromCols X)≤ vol (U.fromCols X)*vol B:=by
  rw [gram_split hb,gram_split hu]
  calc
    _≤ vol U*(vol B*vol (residual U X)):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (residual_mono X hb ho) (vol_nn B)) (vol_nn U)
    _= _:=by ring
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K L:Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
def liftZ (z:I→ℤ):I→ℝ:=fun i => z i
def linearLift (I:Type*):(I→ℤ) →ₗ[ℤ] (I→ℝ) where
  toFun:=liftZ
  map_add':=by intros; ext; simp [liftZ]
  map_smul':=by intros; ext; simp [liftZ]
lemma liftZ_inj:Function.Injective (liftZ (I:=I)):=by
  intro x y h
  ext i
  exact Int.cast_injective (α:=ℝ) (congrFun h i)
@[simp] lemma liftZ_zero:liftZ (0:I→ℤ)=0:=by ext; simp [liftZ]
lemma Z.trans {X:Matrix I J ℝ} (h:Z X):Z Xᵀ:=fun i j => h j i
lemma integral_null {X:Matrix I J ℝ} (h:Z X) (hn: ¬ Full X):
    ∃ z:J→ℤ,z≠0∧X *ᵥ liftZ z=0:=by
  have hz:(Xᵀ*X).det=0:=by
    exact le_antisymm (not_lt.mp (mt (full_pos X).mpr hn)) (vol_nn X)
  choose g hg using h.trans.mul h
  let G:Matrix J J ℤ:=Matrix.of g
  have hg':(G.det:ℝ)=(Xᵀ*X).det:=by simp [G,Matrix.det_apply',hg]
  have hd:G.det=0:=by exact_mod_cast hg'.trans hz
  obtain ⟨z,hz',hgz⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hz'':(Xᵀ*X) *ᵥ liftZ z=0:=by
    rw [← liftZ_zero,← hgz]
    ext i
    simp [liftZ,Matrix.mulVec,dotProduct,G,hg]
  refine ⟨z,hz',dotProduct_self_eq_zero.mp ?_⟩
  have hh:=congrArg (fun v => liftZ z ⬝ᵥ v) hz''
  simpa only [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    dotProduct_zero] using hh
def bmat (B:Module.Basis J ℤ (J→ℤ)):Matrix J J ℝ:=
  Matrix.of fun i j => (B j i:ℝ)
lemma bmat_z (B:Module.Basis J ℤ (J→ℤ)):Z (bmat B):=fun i j => ⟨B j i,rfl⟩
lemma bmat_unit (B:Module.Basis J ℤ (J→ℤ)):(bmat B).det^2=1:=by
  let e:=Pi.basisFun ℤ J
  let M:=e.toMatrix B
  let N:=B.toMatrix e
  have he:M*N=1:=(e.toMatrix_mul_toMatrix B e).trans e.toMatrix_self
  have hu:IsUnit M.det:=isUnit_iff_exists_inv.mpr ⟨N.det,((Matrix.det_mul _ _).symm.trans
    ((congrArg Matrix.det he).trans Matrix.det_one))⟩
  have hd:(bmat B).det=(M.det:ℝ):=by
    simp [bmat,M,e,Matrix.det_apply',Module.Basis.toMatrix_apply,Pi.basisFun_repr]
  rcases Int.isUnit_iff.mp hu with h|h <;> rw [hd,h] <;> norm_num
lemma vol_reorder (X:Matrix I J ℝ) (e:K ≃ J):
    vol (X.submatrix id e)=vol X:=by
  unfold vol
  rw [Matrix.transpose_submatrix,←Matrix.submatrix_mul Xᵀ X e id e Function.bijective_id,
    Matrix.det_submatrix_equiv_self]
lemma Z.cut {X:Matrix I J ℝ} (hx:Z X) (f:K→ I) (g:L→ J):Z (X.submatrix f g):=
  fun i j => hx (f i) (g j)
lemma Z.join {X:Matrix I J ℝ} {Y:Matrix I K ℝ} (h:Z X) (g:Z Y):Z (X.fromCols Y):=by
  intro i j
  cases j with
  | inl j => exact h i j
  | inr j => exact g i j
def coeff (M:Submodule ℝ (I→ℝ)):Submodule ℤ (I→ℤ):=
    (M.restrictScalars ℤ).comap (linearLift I)
lemma coeff_mem {M:Submodule ℝ (I→ℝ)} {v:I→ℤ}:
    v∈coeff M↔liftZ v∈M:=Iff.rfl
lemma bmat_head {M:Submodule ℝ (J→ℝ)} (B:Module.Basis.SmithNormalForm (coeff M) J r)
    {i:J} (hi:i∈Set.range B.f):(bmat B.bM).col i∈M:=by
  obtain ⟨u,rfl⟩:=hi
  have ha:B.a u≠0:=by
    intro hz
    exact B.bN.ne_zero u (Subtype.ext (by rw [B.snf,hz,zero_smul];rfl))
  have h:liftZ (B.bN u).val∈M:=coeff_mem.mp (B.bN u).property
  have he:liftZ (B.bN u).val=(B.a u:ℝ)•(bmat B.bM).col (B.f u):=by
    rw [B.snf]
    ext j
    simp [liftZ,bmat]
  rw [he] at h
  simpa [smul_smul,ha] using M.smul_mem (B.a u:ℝ)⁻¹ h
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
lemma bmat_tail {M:Submodule ℝ (J→ℝ)} (B:Module.Basis.SmithNormalForm (coeff M) J r)
    (e:K→ J) (he:Function.Injective e) (hne: ∀ i,e i∉Set.range B.f)
    (z:K→ℤ) (hz:(bmat B.bM).submatrix id e *ᵥ liftZ z∈M):z=0:=by
  let y:= ∑ i,z i•B.bM (e i)
  have hy:y∈coeff M:=by
    rw [coeff_mem]
    have heq:liftZ y=(bmat B.bM).submatrix id e *ᵥ liftZ z:=by
      ext j
      simp [liftZ,y,Matrix.mulVec,dotProduct,bmat,Finset.sum_apply,mul_comm]
    exact heq.symm ▸ hz
  ext i
  have hh:B.bM.coord (e i) y=0:=
    B.repr_eq_zero_of_notMem_range ⟨y,hy⟩ (hne i)
  change z i=0
  rw [show y = ∑ j,z j•B.bM (e j) from rfl,map_sum,Finset.sum_eq_single i] at hh
  · rw [map_smul] at hh
    simpa [Module.Basis.coord_apply] using hh
  · intro j _ hn
    rw [map_smul]
    simp [Module.Basis.coord_apply,he.ne hn,(he.ne hn).symm]
  · simp
lemma over_of_cols (X:Matrix I J ℝ) (Y:Matrix I K ℝ)
    (h: ∀ j,Y.col j∈LinearMap.range X.mulVecLin):Over X Y:=by
  choose f hf using h
  exact ⟨Matrix.of (fun i j => f j i),by ext i j; exact (congrFun (hf j) i).symm⟩
lemma over_mulvec {X:Matrix I J ℝ} {Y:Matrix I K ℝ} (h:Over X Y) (v:K→ℝ):
    Y *ᵥ v∈LinearMap.range X.mulVecLin:=by
  obtain ⟨C,rfl⟩:=h
  exact ⟨C *ᵥ v,Matrix.mulVec_mulVec v _ _⟩
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
abbrev Head (T:Finset J):={j:J // j∈T}
abbrev Tail (T:Finset J):={j:J // j∉T}
def first (T:Finset J) (M:Matrix I J ℝ):Matrix I (Head T) ℝ:=
  M.submatrix id Subtype.val
def last (T:Finset J) (M:Matrix I J ℝ):Matrix I (Tail T) ℝ:=
  M.submatrix id Subtype.val
lemma head_plus_tail (T:Finset J):
    Fintype.card (Head T)+Fintype.card (Tail T)=Fintype.card J:=by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun j => j∈T))
lemma partition_cols (T:Finset J) (M:Matrix I J ℝ):
    Matrix.fromCols (first T M) (last T M)=M.submatrix id (Equiv.sumCompl (fun j => j∈T)):=by
  ext i j
  cases j <;> rfl
lemma adapt (X:Matrix I J ℝ) (Y:Matrix I K ℝ) (hx:Z X) (hy:Z Y)
    (hfy:Full Y) (hne: ¬ Over Y X):
    ∃ (B:Module.Basis J ℤ (J→ℤ)) (T:Finset J),
      Over Y (X*first T (bmat B))∧Full (Y.fromCols (X*last T (bmat B))) ∧
        Fintype.card (Head T)< Fintype.card J:=by
  let M:=(LinearMap.range Y.mulVecLin).comap X.mulVecLin
  obtain ⟨r,B⟩:=(coeff M).smithNormalForm (Pi.basisFun ℤ J)
  let T:=Finset.univ.image B.f
  have ht (j:J):j∈T↔j∈Set.range B.f:=by simp [T,Set.mem_range]
  refine ⟨B.bM,T,?_,?_,?_⟩
  · apply over_of_cols
    intro j
    exact bmat_head B ((ht j.val).mp j.property)
  · by_contra h0
    have hz:=hy.join (hx.mul ((bmat_z B.bM).cut id (Subtype.val:Tail T→ J)))
    obtain ⟨z,hn,hz'⟩:=integral_null hz h0
    rw [Matrix.fromCols_mulVec,← Matrix.mulVec_mulVec] at hz'
    have he:(bmat B.bM).submatrix id (Subtype.val:Tail T→ J) *ᵥ liftZ (z ∘ Sum.inr)∈M:=by
      refine ⟨-liftZ (z ∘ Sum.inl),?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_neg]
      exact (neg_eq_of_add_eq_zero_right hz')
    have hzt:=bmat_tail B Subtype.val Subtype.val_injective
      (fun j => mt (ht j.val).mpr j.property) (z ∘ Sum.inr) he
    have hzt':liftZ z ∘ Sum.inr=0:=by
      change liftZ (z ∘ Sum.inr)=0
      rw [hzt,liftZ_zero]
    rw [hzt',Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero] at hz'
    have hzf:z ∘ Sum.inl=0:=
      liftZ_inj (hfy (hz'.trans (by rw [liftZ_zero,Matrix.mulVec_zero])))
    apply hn
    ext j
    cases j with
    | inl j => exact congrFun hzf j
    | inr j => exact congrFun hzt j
  · by_contra! hcard
    have hu:T=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa [Head] using hcard)
    have hov:Over Y (X*bmat B.bM):=by
      apply over_of_cols
      intro j
      exact bmat_head B ((ht j).mp (by rw [hu]; exact mem_univ j))
    have hdet:=bmat_unit B.bM
    have hne':(bmat B.bM).det≠0:=by intro h; simp [h] at hdet
    exact hne (hov.trans ⟨(bmat B.bM)⁻¹,by rw [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hne'),Matrix.mul_one]⟩)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
structure Pack (n:ℕ) where
  k:ℕ
  X:Matrix (Fin n) (Fin k) ℝ
  z:Z X
  full:Full X
lemma Pack.le (p:Pack n):p.k≤ n:=by simpa using p.full.size
def gram (A:Mat n) (p:Pack n):=vol (A*p.X)
lemma gram_pos {A:Mat n} (ha:A.det≠0) (p:Pack n):0< gram A p:=
  (full_pos _).mp (((full_sq _).mpr ha).mul p.full)
lemma convert_frame (A:Mat n) (U:Matrix (Fin n) J ℝ) (h:Z U) (hu:Full U):
    ∃ p:Pack n,p.k=Fintype.card J∧gram A p=vol (A*U):=by
  let e:=(Fintype.equivFin J).symm
  have hf:Full (U.submatrix id e):=by
    rw [full_pos,vol_reorder]; exact (full_pos _).mp hu
  refine ⟨⟨Fintype.card J,U.submatrix id e,h.cut id e,hf⟩,rfl,?_⟩
  change vol (A*U.submatrix id e)= _
  rw [show A*(U.submatrix id e)=(A*U).submatrix id e by
    rw [Matrix.submatrix_mul A U id id e Function.bijective_id,Matrix.submatrix_id_id],
    vol_reorder]
lemma Full.head {X:Matrix I J ℝ} {Y:Matrix I K ℝ} (h:Full (X.fromCols Y)):Full X:=by
  intro u v he
  have hh:Sum.elim u (0:K→ℝ)=Sum.elim v (0:K→ℝ):=h (by
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.fromCols_mulVec_sumElim,he])
  exact funext (fun i => congrFun hh (Sum.inl i))
lemma rebasis_eq (X:Matrix I J ℝ) (B:Module.Basis J ℤ (J→ℤ)) (T:Finset J):
    vol (Matrix.fromCols (X*first T (bmat B)) (X*last T (bmat B)))=vol X:=by
  rw [← Matrix.mul_fromCols,partition_cols,
    show X*((bmat B).submatrix id (Equiv.sumCompl (fun j => j∈T))) =
      (X*bmat B).submatrix id (Equiv.sumCompl (fun j => j∈T)) by
        rw [Matrix.submatrix_mul X (bmat B) id id _ Function.bijective_id,Matrix.submatrix_id_id],
    vol_reorder,vol_right,bmat_unit,mul_one]
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
open scoped MatrixOrder
def root (P:Matrix I J ℝ):Matrix J J ℝ:=CFC.sqrt (Pᵀ*P)
lemma root_gram (P:Matrix I J ℝ):(root P)ᵀ*root P=Pᵀ*P:=by
  have h:0≤ Pᵀ*P:=Matrix.nonneg_iff_posSemidef.mpr
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P)
  have he:(root P)ᵀ=root P:=by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosSemidef.isHermitian (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (Pᵀ*P)))
  rw [he]
  exact CFC.sqrt_mul_sqrt_self _ h
def upper (B:Matrix J J ℝ) (C:Matrix K K ℝ) (W:Matrix J K ℝ):Matrix (J ⊕ K) (J ⊕ K) ℝ:=
  Matrix.fromBlocks B W 0 C
lemma upper_gram (B:Matrix J J ℝ) (C:Matrix K K ℝ) (W:Matrix J K ℝ):
    (upper B C W)ᵀ*upper B C W =
    Matrix.fromBlocks (Bᵀ*B) (Bᵀ*W) (Wᵀ*B) (Wᵀ*W+Cᵀ*C):=by
  simp [upper,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
lemma qr {P:Matrix I J ℝ} (h:Full P) (Q:Matrix I K ℝ):
    ∃ (B:Matrix J J ℝ) (C:Matrix K K ℝ) (W:Matrix J K ℝ),
      Bᵀ*B=Pᵀ*P∧Cᵀ*C=(residual P Q)ᵀ*residual P Q ∧
      (upper B C W)ᵀ*upper B C W=(P.fromCols Q)ᵀ*(P.fromCols Q):=by
  refine ⟨root P,root (residual P Q),root P*fit P Q,root_gram _,root_gram _,?_⟩
  have h₂:Pᵀ*Q=Pᵀ*P*fit P Q:=by
    have t:=fit_orth h Q
    rwa [residual,Matrix.mul_sub,← Matrix.mul_assoc,sub_eq_zero] at t
  have h₃:Qᵀ*P=(fit P Q)ᵀ*(Pᵀ*P):=by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using congrArg Matrix.transpose h₂
  have h₄:(residual P Q)ᵀ*residual P Q=Qᵀ*Q - (fit P Q)ᵀ*(Pᵀ*P)*fit P Q:=by
    rw [show (residual P Q)ᵀ=Qᵀ-(fit P Q)ᵀ*Pᵀ by rw [residual,Matrix.transpose_sub,Matrix.transpose_mul],
      Matrix.sub_mul,Matrix.mul_assoc,fit_orth h,Matrix.mul_zero,sub_zero,
      residual,Matrix.mul_sub,← Matrix.mul_assoc,h₃]
  rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols,upper_gram,root_gram,root_gram,h₄,h₂,h₃,
    Matrix.transpose_mul,← Matrix.mul_assoc,root_gram,Matrix.mul_assoc _ _ (root P),root_gram,
    Matrix.mul_assoc _ _ (root P*_),← Matrix.mul_assoc (root P)ᵀ,root_gram,← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc,add_sub_cancel]
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
lemma vol_sq (X:Matrix I I ℝ):vol X=X.det^2:=by
  simp [vol,sq]
lemma vol_mul {V:Matrix J K ℝ} (hv:Fintype.card J=Fintype.card K)
    (X:Matrix I J ℝ):vol (X*V)=vol X*vol V:=by
  let e:J ≃ K:=Fintype.equivOfCardEq hv
  rw [← vol_reorder (X*V) e,← vol_reorder V e,Matrix.submatrix_mul X V id id e
    Function.bijective_id,Matrix.submatrix_id_id,vol_right,vol_sq]
structure Uni (U:Matrix I J ℝ):Prop where
  eq:Fintype.card I=Fintype.card J
  z:Z U
  unit:vol U=1
lemma Uni.full {U:Matrix I J ℝ} (h:Uni U):Full U:=
  (full_pos _).mpr (by rw [h.unit];norm_num)
lemma Uni.vol {U:Matrix I J ℝ} (h:Uni U) (X:Matrix K I ℝ):
    vol (X*U)=vol X:=by rw [vol_mul h.eq,h.unit,mul_one]
def back (U:Matrix I J ℝ):Matrix J I ℝ:=(Uᵀ*U)⁻¹*Uᵀ
lemma Uni.l {U:Matrix I J ℝ} (h:Uni U):back U*U=1:=by
  have hd:IsUnit (Uᵀ*U).det:=IsUnit.mk0 _ ((full_pos _).mp h.full).ne'
  rw [back,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd]
lemma Uni.rightInv {U:Matrix I J ℝ} (h:Uni U):U*back U=1:=
  (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.eq)).mpr h.l
lemma Z.inv_one {X:Matrix I I ℝ} (h:Z X) (hd:X.det=1):Z X⁻¹:=by
  rw [Matrix.inv_def,hd,Ring.inverse_one,one_smul]
  intro i j
  rw [Matrix.adjugate_apply]
  apply Z.det
  intro r c
  by_cases hr:r=j
  · subst r
    by_cases hc:c=i
    · exact ⟨1,by simp [hc]⟩
    · exact ⟨0,by simp [hc]⟩
  · simpa [hr] using h r c
lemma Uni.backwards {U:Matrix I J ℝ} (h:Uni U):Uni (back U):=by
  exact ⟨h.eq.symm,((h.z.trans.mul h.z).inv_one h.unit).mul h.z.trans,
    by rw [← h.vol (back U),h.l,vol_sq,Matrix.det_one,one_pow]⟩
lemma Uni.mul {U:Matrix I J ℝ} {V:Matrix J K ℝ} (h:Uni U) (hv:Uni V):
    Uni (U*V):=⟨h.eq.trans hv.eq,h.z.mul hv.z,(hv.vol U).trans h.unit⟩
lemma Uni.cut {U:Matrix I J ℝ} (h:Uni U) (e:K ≃ J):
    Uni (U.submatrix id e):=
  ⟨h.eq.trans (Fintype.card_congr e).symm,h.z.cut id e,(vol_reorder U e).trans h.unit⟩
lemma Uni.one:Uni (1:Matrix I I ℝ):=
  ⟨rfl,Z.one,by rw [vol_sq,Matrix.det_one,one_pow]⟩
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K L:Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
lemma Over.size {X:Matrix I J ℝ} {Y:Matrix I K ℝ} (h:Over X Y) (hy:Full Y):
    Fintype.card K≤ Fintype.card J:=by
  obtain ⟨C,rfl⟩:=h
  exact hy.right.size
lemma Over.swap {X Y:Matrix I J ℝ} (h:Over X Y) (hy:Full Y):Over Y X:=by
  obtain ⟨C,rfl⟩:=h
  exact ⟨C⁻¹,by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _
    (IsUnit.mk0 _ ((full_sq _).mp hy.right)),Matrix.mul_one]⟩
lemma Over.cut {X:Matrix I J ℝ} {Y:Matrix I K ℝ} (h:Over X Y) (e:L→ K):
    Over X (Y.submatrix id e):=by
  obtain ⟨C,rfl⟩:=h
  exact ⟨C.submatrix id e,by rw [Matrix.submatrix_mul X C id id e Function.bijective_id,
    Matrix.submatrix_id_id]⟩
lemma Uni.coordinates {P:Matrix I J ℝ} {Q:Matrix I K ℝ} (h:Uni (P.fromCols Q))
    {D:Matrix J L ℝ} (hz:Z (P*D)):Z D:=by
  have he:D.fromRows (0:Matrix K L ℝ) =
      back (P.fromCols Q)*(P*D):=by
    have ht:P*D=P.fromCols Q*D.fromRows (0:Matrix K L ℝ):=by
      rw [Matrix.fromCols_mul_fromRows,Matrix.mul_zero,add_zero]
    rw [ht,← Matrix.mul_assoc,h.l,Matrix.one_mul]
  exact fun i j => (show Z (D.fromRows (0:Matrix K L ℝ)) by
    rw [he]; exact h.backwards.z.mul hz) (Sum.inl i) j
lemma saturated {Y:Matrix (Fin n) (Fin r) ℝ} (hy:Z Y) (hf:Full Y) (hr:r< n)
    (hs:r+s=n):
    ∃ (P:Matrix (Fin n) (Fin r) ℝ) (Q:Matrix (Fin n) (Fin s) ℝ),
      Uni (P.fromCols Q)∧Over Y P ∧ ∀ A:Mat n,vol (A*P)≤ vol (A*Y):=by
  have hn: ¬ Over Y 1:=fun h => by
    have:=h.size Uni.one.full
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨B,T,hp,hq,_⟩:=adapt (1:Mat n) Y Z.one hy hf hn
  rw [Matrix.one_mul] at hp hq
  have hu:Uni (Matrix.fromCols (first T (bmat B)) (last T (bmat B))):=by
    rw [partition_cols]
    exact (show Uni (bmat B) from ⟨rfl,bmat_z B,(vol_sq _).trans (bmat_unit B)⟩).cut _
  have hc:=head_plus_tail T
  have hc':=hp.size hu.full.head
  have hc'':=hq.size
  simp only [Fintype.card_sum,Fintype.card_fin] at hc hc' hc''
  let e:Fin r ≃ Head T:=Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)
  let f:Fin s ≃ Tail T:=Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)
  let P:=(first T (bmat B)).submatrix id e
  let Q:=(last T (bmat B)).submatrix id f
  have he:Uni (P.fromCols Q):=by
    have heq:P.fromCols Q=(Matrix.fromCols (first T (bmat B)) (last T (bmat B))).submatrix
        id (Equiv.sumCongr e f):=by
      ext i j
      cases j <;> rfl
    rw [heq]; exact hu.cut _
  have ho:=hp.cut e
  refine ⟨P,Q,he,ho,?_⟩
  intro A
  obtain ⟨D,hD⟩:=ho.swap he.full.head
  have hdz:Z D:=he.coordinates (by rw [← hD]; exact hy)
  have hdf:Full D:=(show Full (P*D) by rw [← hD];exact hf).right
  rw [hD,← Matrix.mul_assoc,vol_right]
  exact le_mul_of_one_le_right (vol_nn _) (hdz.det_ge hdf)
end Mnk.Frame
end
end
section
open Finset Real
namespace Mnk.Cert
noncomputable section
def W:ℕ:=1000000
def H:ℕ:=500
def B:ℕ:=100000000
def grad (x:ℕ):ℝ:=(x:ℝ)/H
def unit (x:ℕ):ℝ:=(x:ℝ)/W
def lg (x:ℕ):ℝ:=(x:ℝ)/B
lemma Wpos:0<(W:ℝ):=by norm_num [W]
lemma Hpos:0<(H:ℝ):=by norm_num [H]
lemma Bpos:0<(B:ℝ):=by norm_num [B]
lemma grad_pos {a:ℕ} (ha:0< a):0< grad a:=
  div_pos (by exact_mod_cast ha) Hpos
lemma unit_nn (a:ℕ):0≤ unit a:=
  div_nonneg (Nat.cast_nonneg a) Wpos.le
lemma unit_pos {a:ℕ} (ha:0< a):0< unit a:=
  div_pos (by exact_mod_cast ha) Wpos
lemma grad_mono {a b:ℕ} (h:a≤ b):grad a≤ grad b:=
  div_le_div_of_nonneg_right (by exact_mod_cast h) Hpos.le
lemma unit_mono {a b:ℕ} (h:a≤ b):unit a≤ unit b:=
  div_le_div_of_nonneg_right (by exact_mod_cast h) Wpos.le
def taylor (y:ℕ):ℕ→ℕ
 | 0 => 1
 | n+1 => y^(n+1)+(n+1)*B*taylor y n
lemma taylor_eq (y n:ℕ):
    (taylor y n:ℝ)=((n.factorial:ℝ)*B^n) *
      ∑ i∈range (n+1),(lg y)^i/i.factorial:=by
  have hB:=Bpos
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    rw [taylor,sum_range_succ,Nat.factorial_succ,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_mul,ih]
    have hn:0<((n+1:ℕ):ℝ):=by positivity
    have hf:0<(n.factorial:ℝ):=by positivity
    simp only [lg,div_pow]
    field_simp
    ring
def logOK (x y:ℕ):Bool:=
  decide (x*(Nat.factorial 16)*B^16≤ H*taylor y 16)
lemma log_sound {x y:ℕ} (hx:0< x) (h:logOK x y=true):
    log (grad x)≤ lg y:=by
  have hB:=Bpos
  have hH:=Hpos
  have hl:0≤ lg y:=div_nonneg (Nat.cast_nonneg _) hB.le
  have hs:=sum_le_exp_of_nonneg hl 17
  apply (Real.log_le_iff_le_exp (grad_pos hx)).mpr
  apply le_trans _ hs
  have hq:(x:ℝ)*(Nat.factorial 16:ℝ)*(B:ℝ)^16≤ H*(taylor y 16:ℝ):=by
    unfold logOK at h
    exact_mod_cast of_decide_eq_true h
  have hf:0<(Nat.factorial 16:ℝ):=by positivity
  rw [taylor_eq] at hq
  unfold grad
  rw [div_le_iff₀ hH]
  apply (mul_le_mul_iff_left₀ (mul_pos hf (pow_pos hB 16))).mp
  convert hq using 1 <;> first | rfl | ring
def bound (c t m:ℝ):ℝ:=2 - 2/ c - (1+t)*log c/2+t*m
lemma bound_interval {l h c t m z:ℝ} (hl:0< l) (hlc:l≤ c) (hch:c≤ h)
    (ht:0≤ t) (hb:z≤ bound l t m) (he:z≤ bound h t m):
    z≤ bound c t m:=by
  have hc:=hl.trans_le hlc
  have hh:=hc.trans_le hch
  have ht':0≤1+t:=by linarith
  by_cases hmid:(1+t)*c≤4
  · have hg:=Real.log_le_sub_one_of_pos (div_pos hc hl)
    rw [Real.log_div hc.ne' hl.ne'] at hg
    have hk:(1+t)*(c/l-1)≤4/l - 4/ c:=by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hlc) (sub_nonneg.mpr hmid)]
    have hk':=(mul_le_mul_of_nonneg_left hg ht').trans hk
    unfold bound at *
    simp only [div_eq_mul_inv] at hk' hb he ⊢
    linarith
  · have hg:=Real.log_le_sub_one_of_pos (div_pos hc hh)
    rw [Real.log_div hc.ne' hh.ne'] at hg
    have hk:(1+t)*(c/h-1)≤4/h - 4/ c:=by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hch) (sub_nonneg.mpr (le_of_not_ge hmid))]
    have hk':=(mul_le_mul_of_nonneg_left hg ht').trans hk
    unfold bound at *
    simp only [div_eq_mul_inv] at hk' hb he ⊢
    linarith
lemma bound_segment {c t T t' m z:ℝ} (hl:t≤ t') (hu:t'≤ T)
    (ha:z≤ bound c t m) (hb:z≤ bound c T m):
    z≤ bound c t' m:=by
  unfold bound at *
  by_cases h:0≤ m-log c/2
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr (le_of_not_ge h))]
end
end Mnk.Cert
end
section
open Real
namespace Mnk.Cert
noncomputable section
def ptOK (d z x y T R:ℕ):Bool:=decide
  (2*B*W*x*(d+1)*z+4*B*W^2*d*H+d*W*x*(W+T)*y ≤
    4*B*W^2*d*x+2*B*d*x*T*R)
def target (d z:ℕ):ℝ:=((d:ℝ)+1)*unit z/d
set_option maxHeartbeats 600000 in
lemma point_sound {d z x y T R:ℕ} (hd:0< d) (hx:0< x)
    (hy:log (grad x)≤ lg y) (hp:ptOK d z x y T R=true):
    target d z≤ bound (grad x) (unit T) (unit R):=by
  have hD:(0:ℝ)< d:=by exact_mod_cast hd
  have hW:=Wpos
  have hH:=Hpos
  have hB:=Bpos
  have hX:(0:ℝ)< x:=by exact_mod_cast hx
  have hq:(2:ℝ)*B*W*x*(d+1)*z+4*B*W^2*d*H+(d:ℝ)*W*x*((W:ℝ)+T)*y ≤
      4*(B:ℝ)*W^2*d*x+2*B*d*x*T*R:=by
    unfold ptOK at hp
    exact_mod_cast of_decide_eq_true hp
  have hu:=mul_le_mul_of_nonneg_left hy (show 0≤1+unit T by linarith [unit_nn T])
  unfold bound
  suffices hs:target d z≤2-2/grad x-(1+unit T)*lg y/2+unit T*unit R by
    linarith
  unfold target unit lg grad
  field_simp
  linarith only [hq]
def lowOK (d l t:ℕ):Bool:=decide (H*t^(d-1)≤ l*W^(d-1))
def highOK (p h t:ℕ):Bool:=decide (h*W^p≤ H*t^p)
def childOK (l t j:ℕ):Bool:=decide (4*W*j≤3*l*t)
lemma low_sound {d l t:ℕ} {c u:ℝ} (hd:1< d) (hu:0≤ u)
    (hl:grad l≤ c) (hc:c≤ u^(d-1)) (h:lowOK d l t=true):unit t≤ u:=by
  have hW:=Wpos
  have hH:=Hpos
  have hq:(H:ℝ)*(t:ℝ)^(d-1)≤(l:ℝ)*W^(d-1):=by
    unfold lowOK at h
    exact_mod_cast of_decide_eq_true h
  have hs:(unit t)^(d-1)≤ grad l:=by
    rw [unit,grad,div_pow,div_le_div_iff₀ (pow_pos hW _) hH]
    simpa only [mul_comm (H:ℝ)] using hq
  exact le_of_pow_le_pow_left₀ (by omega:d-1≠0) hu (hs.trans (hl.trans hc))
lemma high_sound {p r h t:ℕ} {c u:ℝ} (hp:0< p) (hr:p≤ r)
    (hu:1≤ u) (hh:c≤ grad h) (hc:u^r≤ c) (ha:highOK p h t=true):
    u≤ unit t:=by
  have hW:=Wpos
  have hH:=Hpos
  have hq:(h:ℝ)*(W:ℝ)^p≤(H:ℝ)*(t:ℝ)^p:=by
    unfold highOK at ha
    exact_mod_cast of_decide_eq_true ha
  have hs:grad h≤(unit t)^p:=by
    rw [unit,grad,div_pow,div_le_div_iff₀ hH (pow_pos hW _)]
    simpa only [mul_comm (H:ℝ)] using hq
  exact le_of_pow_le_pow_left₀ hp.ne' (unit_nn t)
    ((pow_le_pow_right₀ hu hr).trans (hc.trans (hh.trans hs)))
lemma child_sound {l t j:ℕ} {c u a:ℝ} (hl:grad l≤ c) (ht:unit t≤ u)
    (ha:3*c*u/4≤ a) (h:childOK l t j=true):grad j≤ a:=by
  have hW:=Wpos
  have hH:=Hpos
  have hq:4*(W:ℝ)*j≤3*(l:ℝ)*t:=by
    unfold childOK at h
    exact_mod_cast of_decide_eq_true h
  have hs:grad j≤3*grad l*unit t/4:=by
    unfold unit grad
    field_simp
    linarith only [hq]
  refine hs.trans (le_trans ?_ ha)
  have hl':0≤ grad l:=div_nonneg (Nat.cast_nonneg _) hH.le
  have hu:=(unit_nn _).trans ht
  have hc:=hl'.trans hl
  have ht':=unit_nn t
  gcongr
end
end Mnk.Cert
end
section
open Real
namespace Mnk.Cert
abbrev Profile:=List (ℕ × ℕ)
def Safe (p:Profile) (c m:ℝ):Prop:=
  0≤ m ∧ ∀ x∈p,grad x.1≤ c→ unit x.2≤ m
def offered (p:Profile) (a z:ℕ):Bool:=
  decide (z=0) || p.any (fun x => decide (x.1≤ a∧z≤ x.2))
lemma offer_sound {p:Profile} {c m:ℝ} {a z:ℕ} (h:Safe p c m)
    (ha:grad a≤ c) (hx:offered p a z=true):unit z≤ m:=by
  simp only [offered,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hx
  rcases hx with rfl | ⟨v,hv,hva,hz⟩
  · simpa [unit] using h.1
  · exact (unit_mono hz).trans (h.2 v hv ((grad_mono hva).trans ha))
def shrinks (p q:Profile):Bool:=p.all (fun x => offered q x.1 x.2)
lemma shrink_sound {p q:Profile} {c m:ℝ} (h:shrinks p q=true)
    (hq:Safe q c m):Safe p c m:=by
  simp only [shrinks,List.all_eq_true] at h
  exact ⟨hq.1,fun x hx ha => offer_sound hq ha (h x hx)⟩
structure Part where
  top:ℕ
  high:ℕ
  demand:ℕ
structure Block where
  lo:ℕ
  hi:ℕ
  z:ℕ
  loglo:ℕ
  loghi:ℕ
  low:ℕ
  child:ℕ
  parts:List Part
def Part.ok (d:ℕ) (P:ℕ→ Profile) (b:Block) (p:ℕ) (a:Part):Bool:=
  decide (p≤ a.top∧a.top< d) &&
  highOK p b.hi a.high &&
  offered (P a.top) b.child a.demand &&
  ptOK d b.z b.lo b.loglo b.low a.demand &&
  ptOK d b.z b.hi b.loghi b.low a.demand &&
  ptOK d b.z b.lo b.loglo a.high a.demand &&
  ptOK d b.z b.hi b.loghi a.high a.demand
def partsOK (d:ℕ) (P:ℕ→ Profile) (b:Block) (p:ℕ):List Part→ Bool
 | [] => decide (p=d)
 | a::as => a.ok d P b p && partsOK d P b (a.top+1) as
def Block.ok (d:ℕ) (P:ℕ→ Profile) (b:Block):Bool:=
  decide (0< b.lo∧b.lo< b.hi) &&
  logOK b.lo b.loglo && logOK b.hi b.loghi &&
  lowOK d b.lo b.low &&
  childOK b.lo b.low b.child &&
  partsOK d P b 1 b.parts
lemma part_exists {d p r:ℕ} {P:ℕ→ Profile} {b:Block} {ls:List Part}
    (h:partsOK d P b p ls=true) (hp:0< p) (hr:p≤ r) (hd:r< d):
    ∃ (k:ℕ) (a:Part),0< k∧k≤ r∧r≤ a.top∧a.ok d P b k=true:=by
  induction ls generalizing p with
  | nil => simp only [partsOK,decide_eq_true_eq] at h; omega
  | cons a ls ih =>
    simp only [partsOK,Bool.and_eq_true] at h
    by_cases he:r≤ a.top
    · exact ⟨p,a,hp,hr,he,h.1⟩
    · exact ih h.2 (by omega) (by omega)
def Branch (P:ℕ→ Profile) (d:ℕ) (c m:ℝ):Prop:=
  ∃ (r:ℕ) (t v w:ℝ),0< r∧r< d∧1≤ t∧c≤ t^(d-1)∧t^r≤ c ∧
    3*c*t/4≤ v∧(∀ q,r≤ q→ q< d→ Safe (P q) v w) ∧
    ((d:ℝ)+1)*m≥ d*bound c t w
lemma block_sound {d:ℕ} {P:ℕ→ Profile} {b:Block} {c m:ℝ} (hd:1< d)
    (hb:b.ok d P=true) (hc:grad b.lo≤ c) (hc':c≤ grad b.hi)
    (hbr:Branch P d c m):unit b.z≤ m:=by
  simp only [Block.ok,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨hl,hlt⟩,hlogl⟩,hlogh⟩,hlo⟩,hch⟩,hparts⟩:=hb
  obtain ⟨r,t,v,w,hr,hrd,ht,htl,hth,hv,hw,hm⟩:=hbr
  obtain ⟨k,a,hk,hkr,hra,ha⟩:=part_exists hparts (by decide) hr hrd
  simp only [Part.ok,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨_,had⟩,hhi⟩,hoff⟩,h00⟩,h01⟩,h10⟩,h11⟩:=ha
  have htn:0≤ t:=by linarith
  have LL:=low_sound hd htn hc htl hlo
  have HH:=high_sound hk hkr ht hc' hth hhi
  have hR:=offer_sound (hw _ hra had) (child_sound hc LL hv hch) hoff
  have hd':0< d:=by omega
  have hh:=hl.trans hlt
  have h₀:=log_sound hl hlogl
  have h₁:=log_sound hh hlogh
  have hq:=bound_segment LL HH
    (bound_interval (grad_pos hl) hc hc' (unit_nn b.low)
      (point_sound hd' hl h₀ h00) (point_sound hd' hh h₁ h01))
    (bound_interval (grad_pos hl) hc hc' (unit_nn a.high)
      (point_sound hd' hl h₀ h10) (point_sound hd' hh h₁ h11))
  have hr':bound c t (unit a.demand)≤ bound c t w:=by
    unfold bound
    linarith [mul_le_mul_of_nonneg_left hR htn]
  have hD:(0:ℝ)< d:=by exact_mod_cast hd'
  have hk':=(div_le_iff₀ hD).mp (hq.trans hr')
  exact (mul_le_mul_iff_right₀ (show 0<(d:ℝ)+1 by positivity)).mp (by linarith)
end Mnk.Cert
end
section
namespace Mnk.Cert
structure Card where
  start:ℕ
  cut:ℕ
  cap:ℕ
  maxz:ℕ
  blocks:List Block
def sufficesFor (R:Profile) (top z:ℕ):Bool:=
  R.all (fun x => decide (x.1< top→ x.2≤ z))
def tilesOK (d:ℕ) (P:ℕ→ Profile) (cut start:ℕ):List Block→ Bool
 | [] => decide (start=cut)
 | b::bs => decide (start=b.lo) && b.ok d P &&
    sufficesFor (P d) b.hi b.z && tilesOK d P cut b.hi bs
def Card.ok (d:ℕ) (P:ℕ→ Profile) (t:Card):Bool:=
  decide (1< d∧t.start≤2*H) &&
  shrinks (P d) (P (d-1)) &&
  offered (P d) (2*H) 1 &&
  (P d).all (fun x => decide (t.start≤ x.1)) &&
  sufficesFor (P d) t.cap t.maxz &&
  tilesOK d P t.cut t.start t.blocks
lemma grad_small {x y:ℕ} (h:grad x< grad y):x< y:=
  lt_of_not_ge (fun he => h.not_ge (grad_mono he))
lemma profile_low {R:Profile} {top z:ℕ} {c m:ℝ}
    (hs:sufficesFor R top z=true) (hc:c< grad top) (hm:unit z≤ m):
    Safe R c m:=by
  simp only [sufficesFor,List.all_eq_true,decide_eq_true_eq] at hs
  exact ⟨(unit_nn _).trans hm,fun x hx hxc =>
    (unit_mono (hs x hx (grad_small (hxc.trans_lt hc)))).trans hm⟩
lemma tiles_sound {d cut start:ℕ} {P:ℕ→ Profile} {bs:List Block} {c m:ℝ}
    (hd:1< d) (h:tilesOK d P cut start bs=true)
    (hc:grad start≤ c) (he:c< grad cut) (hbr:Branch P d c m):
    Safe (P d) c m:=by
  induction bs generalizing start with
  | nil => simp only [tilesOK,decide_eq_true_eq] at h; subst start; exact (he.not_ge hc).elim
  | cons b bs ih =>
    simp only [tilesOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,hb⟩,hs⟩,hrest⟩:=h
    by_cases hh:c< grad b.hi
    · exact profile_low hs hh (block_sound hd hb hc hh.le hbr)
    · exact ih hrest (le_of_not_gt hh)
def Spectrum (t:Card) (c m:ℝ):Prop:=
  c< grad t.cap∧(grad t.cut≤ c→ unit t.maxz≤ m)
lemma card_sound {d:ℕ} {P:ℕ→ Profile} {t:Card} {c m:ℝ}
    (h:t.ok d P=true) (hs:Spectrum t c m)
    (he:c<2→0< m) (hbr:Branch P d c m):
    Safe (P d) c m∧0< m:=by
  simp only [Card.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hd,hstart⟩,_⟩,ho⟩,hlow⟩,hsuf⟩,hbs⟩:=h
  have h2:grad (2*H)=2:=by norm_num [grad,H]
  have hx:Safe (P d) c m:=by
    by_cases hh:c< grad t.start
    · have hp:=he (hh.trans_le ((grad_mono hstart).trans h2.le))
      exact ⟨hp.le,fun x hv hxc => (hh.not_ge ((grad_mono (hlow x hv)).trans hxc)).elim⟩
    by_cases hc:c< grad t.cut
    · exact tiles_sound hd hbs (le_of_not_gt hh) hc hbr
    · exact profile_low hsuf hs.1 (hs.2 (le_of_not_gt hc))
  refine ⟨hx,?_⟩
  by_cases hct:c<2
  · exact he hct
  exact (unit_pos (by decide:0<1)).trans_le
    (offer_sound hx (h2.le.trans (le_of_not_gt hct)) ho)
lemma card_shrinks {d:ℕ} {P:ℕ→ Profile} {t:Card} (h:t.ok d P=true):
    shrinks (P d) (P (d-1))=true:=by
  simp only [Card.ok,Bool.and_eq_true] at h
  exact h.1.1.1.1.2
end Mnk.Cert
end
section
namespace Mnk.Cert
open Real
def piLo: ℚ:=314159/100000
def piHi: ℚ:=314160/100000
lemma piLo_pos:0<(piLo:ℝ):=by norm_num [piLo]
lemma piLo_lt:(piLo:ℝ)< π:=by
  apply lt_trans _ Real.pi_gt_d6
  norm_num [piLo]
lemma piHi_gt:π<(piHi:ℝ):=by
  apply Real.pi_lt_d4.trans_le
  norm_num [piHi]
def g2:ℕ → ℚ
 | 0 => 1
 | 1 => piHi/4
 | k+2 => (((k+2:ℕ):ℚ)/2)^2*g2 k
lemma gamma_upper (k:ℕ):
    (Real.Gamma ((k:ℝ)/2+1))^2≤(g2 k:ℝ):=by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [g2,Real.Gamma_one]
    | 1 =>
      simp only [g2,Nat.cast_one,Rat.cast_div,Rat.cast_ofNat]
      rw [Real.Gamma_add_one (by norm_num:(1:ℝ)/2≠0),Real.Gamma_one_half_eq,mul_pow,
        sq_sqrt Real.pi_pos.le]
      linarith [piHi_gt]
    | k+2 =>
      have h:=ih k (by omega)
      have hx:(0:ℝ)<((k+2:ℕ):ℝ)/2:=by positivity
      rw [g2,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
        Real.Gamma_add_one hx.ne',mul_pow]
      conv_lhs =>
        arg 2
        rw [show ((k+2:ℕ):ℝ)/2=(k:ℝ)/2+1 by push_cast; ring]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
def HermiteBound (d:ℕ) (c:ℝ):Prop:=
  (c*π/2)^d≤(Real.Gamma ((d:ℝ)/2+2))^2
def capOK (d cap:ℕ):Bool:=
  decide (g2 (d+2)<((cap:ℚ)/H*piLo/2)^d)
lemma cap_sound {d cap:ℕ} {c:ℝ} (h:capOK d cap=true) (hc:HermiteBound d c):
    c< grad cap:=by
  unfold capOK at h
  have hq:(g2 (d+2):ℝ)<(grad cap*(piLo:ℝ)/2)^d:=by
    have hx:=(Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true h)
    simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      grad] using hx
  have hg:=gamma_upper (d+2)
  rw [show ((d+2:ℕ):ℝ)/2+1=(d:ℝ)/2+2 by push_cast; ring] at hg
  by_contra! hx
  have hp:0≤ grad cap:=div_nonneg (Nat.cast_nonneg _) Hpos.le
  have hpi:=piLo_pos
  have hπ:=piLo_lt
  have hc':=hp.trans hx
  have hi:(grad cap*(piLo:ℝ)/2)^d≤(c*π/2)^d:=by gcongr
  exact (hq.trans_le (hi.trans (hc.trans hg))).false
end Mnk.Cert
end
section
namespace Mnk.Cert
open Real
def oddProd:ℕ→ℕ
 | 0 => 1
 | m+1 => (2*m+1)*oddProd m
def energyPower (m:ℕ):ℕ:=2*m+2
def turn (m:ℕ):ℕ:=m*(m-1)
def ratio {K:Type} [Field K] (p:K) (m:ℕ) (z c:K):K:=
  4*p^2*(2*(m:K)+1)*z*c
def wave {K:Type} [Field K] (m:ℕ) (X:K):K:=
  X^(2*m-1)*(X-(turn m:K))
def crossing {K:Type} [Field K] [LT K] [LE K] (p:K) (d m:ℕ) (E z c u:K):Prop:=
  (turn m:K)< ratio p m z c ∧
  wave m (ratio p m z c)*(p^2*c*((d:K)-u-12*d*z)^2)^2 ≥
    (12*((d:K)-u)*E*(oddProd m:K)^2)^2
def waveOK (d m z cut delta E:ℕ):Bool:=
  let r:=(z:ℚ)/1000
  let a:=(cut:ℚ)/H
  let u:=(delta:ℚ)/W
  let X:=ratio piLo m r a
  decide (0< z∧0< cut∧22≤ d∧d< energyPower m ∧
    12*d*r<(d:ℚ)-u∧(turn m:ℚ)< X ∧
    wave m X*(piLo^2*a*((d:ℚ)-u-12*d*r)^2)^2 ≥
      (12*((d:ℚ)-u)*E*(oddProd m:ℚ)^2)^2)
noncomputable def stepZ (z:ℕ):ℝ:=(z:ℝ)/1000
lemma wave_sound {d m z cut delta E:ℕ} {c:ℝ}
    (h:waveOK d m z cut delta E=true) (hc:grad cut≤ c):
    0< stepZ z∧0< c∧22≤ d∧d< energyPower m ∧
    12*(d:ℝ)*stepZ z< d-unit delta ∧
    crossing π d m (E:ℝ) (stepZ z) c (unit delta):=by
  simp only [waveOK,decide_eq_true_eq] at h
  obtain ⟨hz,ha,hd,hk,hu,hx,hw⟩:=h
  have hz':0< stepZ z:=by unfold stepZ; positivity
  have ha':=grad_pos ha
  have hc':=ha'.trans_le hc
  have hπ:=piLo_pos
  have hpi:=piLo_lt.le
  have hu':12*(d:ℝ)*stepZ z< d-unit delta:=by
    have hq:=(Rat.cast_lt (K:=ℝ)).mpr hu
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
      stepZ,unit] using hq
  let A:=ratio (piLo:ℝ) m (stepZ z) (grad cut)
  have hx':(turn m:ℝ)< A:=by
    have hq:=(Rat.cast_lt (K:=ℝ)).mpr hx
    simpa only [A,ratio,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_pow,
      Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,stepZ,grad] using hq
  have hw':(12*((d:ℝ)-unit delta)*E*(oddProd m:ℝ)^2)^2 ≤
      wave m A*((piLo:ℝ)^2*grad cut*((d:ℝ)-unit delta-12*d*stepZ z)^2)^2:=by
    have hq:=(Rat.cast_le (K:=ℝ)).mpr hw
    simpa only [A,ratio,wave,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_pow,
      Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,stepZ,grad,unit] using hq
  have hinc:A≤ ratio π m (stepZ z) c:=by unfold A ratio; gcongr
  refine ⟨hz',hc',hd,hk,hu',hx'.trans_le hinc,hw'.trans ?_⟩
  have hA:0≤ A:=(Nat.cast_nonneg _).trans hx'.le
  have hA':0≤ A - (turn m:ℝ):=sub_nonneg.mpr hx'.le
  have hx0:=hA.trans hinc
  have hx1:=sub_nonneg.mpr (hx'.le.trans hinc)
  unfold wave
  gcongr
end Mnk.Cert
end
section
namespace Mnk.Cert
open Real
def Oscillatory (d m:ℕ) (Z z c u:ℝ):Prop:=
  12*d*z< d-u →
  ∃ v:ℝ,0≤ v ∧
    π^2*c*((d:ℝ)-u-12*d*z)^2≤12*((d:ℝ)-u)*v ∧
    wave m (ratio π m z c)*v^2≤(Z*(oddProd m:ℝ)^2)^2
lemma cross_barrier {d m:ℕ} {Z z c u δ:ℝ} (hc:0< c) (hz:0≤ z)
    (hδ:12*(d:ℝ)*z< d-δ)
    (h:crossing π d m Z z c δ) (hs:Oscillatory d m Z z c u):
    δ≤ u:=by
  by_contra! hu
  let p:=12*(d:ℝ)*z
  let x:=(d:ℝ)-u
  let b:=(d:ℝ)-δ
  let w:=wave m (ratio π m z c)
  have hp:0≤ p:=by unfold p; positivity
  have hp':p< b:=hδ
  have hb:=hp.trans_lt hp'
  have hxb:b< x:=by unfold b x; linarith
  have hx:=hb.trans hxb
  have hw:0< w:=by
    have hR:0< ratio π m z c:=(Nat.cast_nonneg _).trans_lt h.1
    exact mul_pos (pow_pos hR _) (sub_pos.mpr h.1)
  obtain ⟨v,hv,hpair,hwave⟩:=hs (hp'.trans hxb)
  have hk:x*(b-p)^2< b*(x-p)^2:=by
    have hbp:p^2< b*x:=by
      nlinarith [mul_lt_mul_of_pos_left hp' hb,mul_nonneg hp (sub_nonneg.mpr hp'.le),
        mul_lt_mul_of_pos_left hxb hb]
    nlinarith only [mul_pos (sub_pos.mpr hxb) (sub_pos.mpr hbp)]
  have ht:π^2*c*(b-p)^2<12*b*v:=by
    apply (mul_lt_mul_iff_right₀ hx).mp
    calc
      x*(π^2*c*(b-p)^2)=π^2*c*(x*(b-p)^2):=by ring
      _< π^2*c*(b*(x-p)^2):=mul_lt_mul_of_pos_left hk (by positivity)
      _=b*(π^2*c*(x-p)^2):=by ring
      _≤ b*(12*x*v):=mul_le_mul_of_nonneg_left hpair hb.le
      _=x*(12*b*v):=by ring
  have hsq:=(sq_lt_sq₀ (by positivity:0≤ π^2*c*(b-p)^2) (by positivity)).mpr ht
  have hlt:=mul_lt_mul_of_pos_left hsq hw
  have hcontr:w*(π^2*c*(b-p)^2)^2<(12*b*Z*(oddProd m:ℝ)^2)^2:=by
    calc
      _< w*(12*b*v)^2:=hlt
      _=(12*b)^2*(w*v^2):=by ring
      _≤(12*b)^2*(Z*(oddProd m:ℝ)^2)^2:=
        mul_le_mul_of_nonneg_left hwave (sq_nonneg _)
      _= _:=by ring
  exact hcontr.not_ge h.2
end Mnk.Cert
end
section
namespace Mnk.Cert
open Real
def coast {K:Type} [Field K] (r t:K):K:=
  1 - ((r^2+t^2-1/2)/(2*r*t))^2
noncomputable def hundred (r:ℕ):ℝ:=(r:ℝ)/100
def value {K:Type} [Field K] (d s:ℕ) (r t w:K):K:=
  w^2*16*r^(2*s+2)*t^2*(coast r t)^(d+1)
def price {K:Type} [Field K] (d:ℕ) (r t p:K):K:=
  ((d:K)+1)^2*2*p*d*(1-(((d-1:ℕ):K)/((d:K)+3))*coast r t)^2
def Edge (d s:ℕ) (r t w:ℝ):Prop:=
  0< coast r t∧price d r t π≤ value d s r t w
def edgeOK (d s r t w:ℕ):Bool:=
  let a:=(r:ℚ)/100
  let b:=(t:ℚ)/100
  decide (0< coast a b∧price d a b piHi≤ value d s a b w)
lemma edge_sound {d s r t w:ℕ} (h:edgeOK d s r t w=true):
    Edge d s (hundred r) (hundred t) w:=by
  simp only [edgeOK,decide_eq_true_eq] at h
  have hc:=(Rat.cast_lt (K:=ℝ)).mpr h.1
  have hp:=(Rat.cast_le (K:=ℝ)).mpr h.2
  simp only [price,value,coast,Rat.cast_pow,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] at hc hp
  constructor
  · exact hc
  · apply le_trans _ hp
    have hπ:=piHi_gt.le
    unfold price hundred coast
    gcongr
structure Arc where
  top:ℕ
  center:ℕ
  weight:ℕ
def Arc.ok (d s a:ℕ) (r:Arc):Bool:=
  decide (a< r.top∧10000≤2*r.center^2) &&
    edgeOK d s a r.center r.weight && edgeOK d s r.top r.center r.weight
def tailCost {K:Type} [Field K] (d s:ℕ) (p:K):K:=
  2*p*((d:K)+1)*2^d*((d:K)+1)^2*(s:K)^2
def tailValue {K:Type} [Field K] (d s:ℕ) (r w:K):K:=
  w^2*((s-d:ℕ):K)^2*r^(2*(s-d))
def tailOK (d s r w:ℕ):Bool:=
  decide (tailCost d s piHi≤ tailValue d s ((r:ℚ)/100) w)
lemma tail_sound {d s r w:ℕ} (h:tailOK d s r w=true):
    tailCost d s π≤ tailValue d s (hundred r) w:=by
  unfold tailOK at h
  have hp:=(Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true h)
  simp only [tailCost,tailValue,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at hp
  apply le_trans _ hp
  have hπ:=piHi_gt.le
  unfold tailCost
  gcongr
def sweep (d s start last:ℕ):List Arc→ Bool
 | [] => tailOK d s start last
 | r::rs => r.ok d s start && sweep d s r.top last rs
def cost (last:ℕ):List Arc→ℕ
 | [] => last
 | r::rs => r.weight+cost last rs
end Mnk.Cert
end
section
namespace Mnk.Cert
abbrev Cases:=ℕ→ℝ→ℝ→ Prop→ Prop
def Optimal (E:Cases) (d:ℕ) (a m:ℝ):Prop:=
  ∀ c' m' e',E d c' m' e'→ a≤ c'→ m≤ m'
def Attains (E:Cases) (d:ℕ):Prop:=
  ∀ c m e,E d c m e →
  ∃ c' m' e',E d c' m' e'∧c≤ c'∧Optimal E d c m'
def Basic (E:Cases) (d:ℕ):Prop:=
  ∀ c m e,E d c m e→0≤ m∧(m≤0→ e)
def Split (E:Cases) (d:ℕ) (c m:ℝ) (e:Prop):Prop:=
  ∃ i j v w a b f g,0< i∧i< d∧0< j∧j< d ∧
    E i v a f∧E j w b g∧c≤ w∧a+b≤ m∧(m≤0→ f→ g→ e)
def Interior (E:Cases) (d:ℕ) (c m:ℝ):Prop:=
  (c<2→0< m) ∧
  ∃ r t v w f,0< r∧r< d∧1≤ t∧c≤ t^(d-1)∧t^r≤ c ∧
    3*c*t/4≤ v∧E r v w f∧((d:ℝ)+1)*m≥ d*bound c t w
structure Geometry (E:Cases):Prop where
  base: ∀ c m e,E 1 c m e→ c=1∧0≤ m∧e
  compact: ∀ d,1< d→ d≤50→ Attains E d
  step: ∀ d,1< d→ d≤50→(∀ i,0< i→ i< d→ Basic E i) →
    ∀ a c m e,E d c m e→ a≤ c→ Optimal E d a m →
      Split E d c m e∨Interior E d c m
def Spectral (E:Cases) (T:ℕ→ Card):Prop:=
  ∀ d,1< d→ d≤50 → ∀ c m e,E d c m e→ Spectrum (T d) c m
structure Register (P:ℕ→ Profile) (T:ℕ→ Card):Prop where
  init: ∀ x∈P 1,1< grad x.1
  checked: ∀ d,1< d→ d≤50→(T d).ok d P=true
variable {E:Cases} {P:ℕ→ Profile} {T:ℕ→ Card}
variable {d:ℕ}
def Exact (E:Cases) (P:ℕ→ Profile) (d:ℕ):Prop:=
  ∀ c m e,E d c m e→ Safe (P d) c m∧(m≤0→ e)
lemma Exact.basic (h:Exact E P d):Basic E d:=
  fun c m e he => ⟨(h c m e he).1.1,(h c m e he).2⟩
lemma relax (hh:Register P T) {r q:ℕ} {v w:ℝ}
    (hr:0< r) (h:Safe (P r) v w) (hrq:r≤ q) (hq:q≤50):
    Safe (P q) v w:=by
  induction q,hrq using Nat.le_induction with
  | base => exact h
  | succ q _ ih =>
    exact shrink_sound (card_shrinks (hh.checked _ (by omega) hq)) (ih (by omega))
lemma exact_at_minimum (g:Geometry E) (s:Spectral E T) (hh:Register P T)
    (hd:1< d) (hd':d≤50)
    (ih: ∀ i,0< i→ i< d→ Exact E P i)
    {a c m:ℝ} {e:Prop} (he:E d c m e) (ha:a≤ c) (hm:Optimal E d a m):
    Safe (P d) c m∧(m≤0→ e):=by
  have hstep:=g.step d hd hd' (fun i hi hi' => (ih i hi hi').basic) a c m e he ha hm
  rcases hstep with hsplit | hint
  · obtain ⟨i,j,v,w,x,y,f,f',hi,hid,hj,hjd,hef,hef',hw,hxy,heq⟩:=hsplit
    obtain ⟨hx,hx'⟩:=(ih i hi hid) _ _ _ hef
    obtain ⟨hy,hy'⟩:=(ih j hj hjd) _ _ _ hef'
    have hxy':=add_nonneg hx.1 hy.1
    have hsafe:=relax hh hj hy hjd.le hd'
    have hym:y≤ m:=by linarith only [hx.1,hxy]
    refine ⟨⟨hxy'.trans hxy,fun u hu huc => (hsafe.2 u hu (huc.trans hw)).trans hym⟩,?_⟩
    intro h
    exact heq h (hx' (by linarith only [hy.1,hxy,h])) (hy' (hym.trans h))
  · obtain ⟨helem,r,t,v,w,f,hr,hrd,ht,hl,hu,hw,hf,hineq⟩:=hint
    have hsafe:=((ih r hr hrd) _ _ _ hf).1
    have hbr:Branch P d c m:=⟨r,t,v,w,hr,hrd,ht,hl,hu,hw,
      fun q hq hqd => relax hh hr hsafe hq (hqd.le.trans hd'),hineq⟩
    obtain ⟨hu',hpos⟩:=card_sound (hh.checked d hd hd') (s _ hd hd' _ _ _ he) helem hbr
    exact ⟨hu',fun h => (hpos.not_ge h).elim⟩
lemma exact_of_geometry (g:Geometry E) (s:Spectral E T) (hh:Register P T)
    (hd:0< d) (hd':d≤50):Exact E P d:=by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h:d=1
    · subst d
      intro c m e he
      obtain ⟨rfl,hm,hq⟩:=g.base c m e he
      exact ⟨⟨hm,fun x hx hv => ((hh.init x hx).not_ge hv).elim⟩,fun _ => hq⟩
    have hd1:1< d:=by omega
    have ih': ∀ i,0< i→ i< d→ Exact E P i:=
      fun i hi hid => ih _ hid hi (hid.le.trans hd')
    have all: ∀ c m e,E d c m e→ Safe (P d) c m:=by
      intro c m e he
      obtain ⟨c',m',e',he',hc',hm'⟩:=g.compact d hd1 hd' _ _ _ he
      have hx:=(exact_at_minimum g s hh hd1 hd' ih' he' hc' hm').1
      have hle:=hm' c m e he le_rfl
      exact ⟨hx.1.trans hle,fun x hq hv => (hx.2 x hq (hv.trans hc')).trans hle⟩
    intro c m e he
    refine ⟨all c m e he,?_⟩
    intro hm
    have opt:Optimal E d c m:=fun v w f hf _ => hm.trans (all v w f hf).1
    exact (exact_at_minimum g s hh hd1 hd' ih' he le_rfl opt).2 hm
end Mnk.Cert
end
section
open MeasureTheory Finset Matrix Set Filter Topology
open scoped ENNReal
noncomputable section
local instance m50TorusMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50TorusHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50TorusProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
namespace Mnk
variable {n:ℕ}
abbrev Tor (n:ℕ):=UnitAddTorus (Fin n)
abbrev Euc (n:ℕ):=EuclideanSpace ℝ (Fin n)
def μ (n:ℕ):Measure (Tor n):=volume
instance instHaar (n:ℕ):Measure.IsAddHaarMeasure (μ n):=by unfold μ; infer_instance
instance instProb (n:ℕ):IsProbabilityMeasure (μ n):=by unfold μ; infer_instance
def circle (x:Vec n):Tor n:=fun i => (x i:UnitAddCircle)
lemma quotient_circle:IsOpenQuotientMap (@circle n):=by
  have h: ∀ _:Fin n,IsOpenQuotientMap (fun x:ℝ => (x:UnitAddCircle)):=
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact IsOpenQuotientMap.piMap (f:=fun _:Fin n => fun x:ℝ => (x:UnitAddCircle)) h
lemma circle_sub (x y:Vec n):circle (x-y)=circle x - circle y:=by
  ext i
  exact AddCircle.coe_sub 1 (x i) (y i)
lemma circle_add (x y:Vec n):circle (x+y)=circle x+circle y:=by
  ext i
  exact AddCircle.coe_add 1 (x i) (y i)
lemma circle_ker {x y:Vec n} (h:circle x=circle y):ZVec (x-y):=by
  have h0:circle (x-y)=0:=by rw [circle_sub,h,sub_self]
  intro i
  have he:((x-y) i:UnitAddCircle)=0:=congrFun h0 i
  obtain ⟨z,hz⟩:=(AddCircle.coe_eq_zero_iff 1).mp he
  exact ⟨z,by simpa [zsmul_eq_mul] using hz.symm⟩
lemma ZVec.sub {x y:Vec n} (hx:ZVec x) (hy:ZVec y):ZVec (x-y):=by
  intro i
  obtain ⟨a,ha⟩:=hx i
  obtain ⟨b,hb⟩:=hy i
  exact ⟨a-b,by simp [ha,hb]⟩
lemma zzero:ZVec (0:Vec n):=fun _ => ⟨0,by simp⟩
def squared (x:Vec n):ℝ:= ∑ i,x i^2
def eImage (A:Mat n) (x:Vec n):Euc n:=WithLp.toLp 2 (A *ᵥ x)
def lat (A:Mat n):Set (Euc n):=eImage A '' {x | ZVec x}
def q (A:Mat n) (x:Vec n):ℝ:=Metric.infDist (eImage A x) (lat A)^2
lemma sq_nonnegative (x:Vec n):0≤ squared x:=sum_nonneg (fun _ _ => sq_nonneg _)
lemma q_nonneg (A:Mat n) (x:Vec n):0≤ q A x:=sq_nonneg _
lemma sq_dist_iff (A:Mat n) (x z:Vec n):
    dist (eImage A x) (eImage A z)^2=squared (A *ᵥ (x-z)):=by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,mulVec_sub]
  rfl
lemma q_le (A:Mat n) (x:Vec n) {z:Vec n} (hz:ZVec z):
    q A x≤ squared (A *ᵥ (x-z)):=by
  rw [← sq_dist_iff]
  exact (sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).mpr
    (Metric.infDist_le_dist_of_mem (show eImage A z∈lat A from ⟨z,hz,rfl⟩))
lemma le_q (A:Mat n) (x:Vec n) {r:ℝ}
    (h: ∀ z,ZVec z→ r≤ squared (A *ᵥ (x-z))):r≤ q A x:=by
  by_cases hr:r≤0
  · exact hr.trans (q_nonneg A x)
  have hh:Real.sqrt r≤ Metric.infDist (eImage A x) (lat A):=by
    refine (Metric.le_infDist (show (lat A).Nonempty from ⟨eImage A 0,0,zzero,rfl⟩)).mpr ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg,Real.sq_sqrt (le_of_not_ge hr),sq_dist_iff]
    exact h z hz
  exact (Real.sq_sqrt (le_of_not_ge hr)).symm.trans_le
    ((sq_le_sq₀ (Real.sqrt_nonneg r) Metric.infDist_nonneg).mpr hh)
lemma q_fiber_le (A:Mat n) {x y:Vec n} (h:circle x=circle y):q A x≤ q A y:=by
  apply le_q
  intro z hz
  have hh:=q_le A x ((circle_ker h).add hz)
  rwa [show x - (x-y+z)=y-z by abel] at hh
lemma cont_q (A:Mat n):Continuous (q A):=by
  have he:Continuous (eImage A):=
    (PiLp.continuous_toLp 2 (fun _:Fin n => ℝ)).comp
      (continuous_const.matrix_mulVec continuous_id)
  exact ((Metric.continuous_infDist_pt (lat A)).comp he).pow 2
def Q (A:Mat n) (x:Tor n):ℝ:=
  q A (Classical.choose (quotient_circle.surjective x))
@[simp] lemma Q_circle (A:Mat n) (x:Vec n):Q A (circle x)=q A x:=by
  have hh:=Classical.choose_spec (quotient_circle.surjective (circle x))
  exact le_antisymm (q_fiber_le A hh) (q_fiber_le A hh.symm)
lemma cont_Q (A:Mat n):Continuous (Q A):=by
  apply quotient_circle.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def,Q_circle] using cont_q A
def M (A:Mat n):ℝ:= ∫ x,Q A x ∂μ n
lemma Q_integrable (A:Mat n):Integrable (Q A) (μ n):=
  (cont_Q A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end Mnk
end
end
section
namespace Mnk.Cert
open Real Finset
def Separated {d:ℕ} (V:Finset (Euc d)):Prop:=
  (∀ x∈V,1 ≤ ‖x‖)∧(∀ x∈V,∀ y∈V,x≠ y→1≤ dist x y)
def Epstein (d s:ℕ) (Z:ℝ):Prop:=
  ∀ V:Finset (Euc d),Separated V → ∑ x∈V,(‖x‖^s)⁻¹≤ Z
def SlabBound:Prop:=
  ∀ (d s:ℕ),22≤ d→ d< s →
    ∀ (l h t w:ℝ),1≤ l→ l≤ h→0≤ t→1≤2*t^2→0≤ w →
      Edge d s l t w→ Edge d s h t w →
      ∀ V:Finset (Euc d),Separated V→(∀ x∈V,l ≤ ‖x‖ ∧ ‖x‖≤ h) →
        ∑ x∈V,(‖x‖^s)⁻¹≤ w
def TailBound:Prop:=
  ∀ (d s:ℕ),22≤ d→ d< s →
    ∀ (r w:ℝ),1≤ r→0≤ w→ tailCost d s π≤ tailValue d s r w →
      ∀ V:Finset (Euc d),Separated V→(∀ x∈V,r ≤ ‖x‖) →
        ∑ x∈V,(‖x‖^s)⁻¹≤ w
lemma Separated.mono {d:ℕ} {V W:Finset (Euc d)} (h:Separated V) (hs:W⊆V):
    Separated W:=⟨fun x hx => h.1 x (hs hx),fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩
lemma sweep_sound (hb:SlabBound) (ht:TailBound) {d s a w:ℕ} {bs:List Arc}
    (hd:22≤ d) (hs:d< s) (ha:1≤ hundred a)
    (h:sweep d s a w bs=true)
    (V:Finset (Euc d)) (hV:Separated V) (hl: ∀ x∈V,hundred a ≤ ‖x‖):
    ∑ x∈V,(‖x‖^s)⁻¹≤(cost w bs:ℝ):=by
  classical
  induction bs generalizing a V with
  | nil => exact ht d s hd hs _ _ ha (Nat.cast_nonneg w) (tail_sound h) V hV hl
  | cons b bs ih =>
    simp only [sweep,Arc.ok,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hab,hc⟩,h1⟩,h2⟩,hrest⟩:=h
    have hp:hundred a≤ hundred b.top:=by unfold hundred; gcongr
    have ha':=ha.trans hp
    have hnn:0≤ hundred b.center:=by unfold hundred; positivity
    have hsq:1≤2*(hundred b.center)^2:=by
      have hc':(10000:ℝ)≤2*(b.center:ℝ)^2:=by exact_mod_cast hc
      unfold hundred
      linarith
    let p:=fun x:Euc d => ‖x‖≤ hundred b.top
    have hseg:=hb d s hd hs _ _ _ _ ha hp hnn hsq (Nat.cast_nonneg b.weight)
      (edge_sound h1) (edge_sound h2) (V.filter p) (hV.mono (filter_subset _ _))
      (by intro x hx; exact ⟨hl x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    have htail:=ih ha' hrest (V.filter (fun x => ¬p x)) (hV.mono (filter_subset _ _))
      (by intro x hx; exact (not_le.mp (mem_filter.mp hx).2).le)
    rw [cost,Nat.cast_add,← sum_filter_add_sum_filter_not V p]
    exact add_le_add hseg htail
structure Plan where
  m:ℕ
  z:ℕ
  lastW:ℕ
  bins:List Arc
def Plan.ok (d:ℕ) (c:Card) (p:Plan):Bool:=
  capOK d c.cap &&
    (decide (c.cap≤ c.cut) ||
      (waveOK d p.m p.z c.cut c.maxz (cost p.lastW p.bins) &&
        sweep d (energyPower p.m) 100 p.lastW p.bins))
def Hermite (E:Cases):Prop:=
  ∀ d,1< d→ d≤50 → ∀ c u e,E d c u e→ HermiteBound d c
def Smooth (E:Cases):Prop:=
  ∀ d,22≤ d→ d≤50 → ∀ c u e,E d c u e →
    ∀ (m:ℕ) (z Z:ℝ),0< z→0< c→ d< energyPower m →
      (turn m:ℝ)< ratio π m z c→ Epstein d (energyPower m) Z →
      Oscillatory d m Z z c u
lemma spectral_of_plan {E:Cases} {T:ℕ→ Card} {p:ℕ→ Plan}
    (hplan: ∀ d,1< d→ d≤50→(p d).ok d (T d)=true)
    (hH:Hermite E) (hf:Smooth E) (ha:SlabBound) (hb:TailBound):
    Spectral E T:=by
  intro d hd hd' c u e he
  have h:=hplan d hd hd'
  simp only [Plan.ok,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have hc:=cap_sound h.1 (hH d hd hd' c u e he)
  refine ⟨hc,?_⟩
  intro hcut
  rcases h.2 with hno | ⟨hw,hb'⟩
  · exact (hc.not_ge ((grad_mono hno).trans hcut)).elim
  obtain ⟨hz,hc',hd22,hm,hu,hcross⟩:=wave_sound hw hcut
  have hzsum:Epstein d (energyPower (p d).m) (cost (p d).lastW (p d).bins:ℝ):=by
    intro V hV
    exact sweep_sound ha hb hd22 hm (by norm_num [hundred]) hb' V hV
      (by simpa [hundred] using hV.1)
  exact cross_barrier hc' hz.le hu hcross
    (hf d hd22 hd' c u e he _ _ _ hz hc' hm hcross.1 hzsum)
end Mnk.Cert
end
section
namespace Mnk.Cert

-- Packed arithmetic data. Each word stores values and endpoint differences.
-- The reconstructed witnesses are checked by Card.ok via kernel reduction.
def mrow (cap w:Nat):Nat→ Nat→ Nat→ Profile
 | 0,_,_ => [(cap,100000000)]
 | n+1,x,b =>
   let t:=b >>> 20
   (x,b % 1048576):: mrow cap w n (x+t % (1 <<< w)) (t >>> w)
def row1:Profile:=[(501,100000000)]
def row2:=mrow 637 6 23 510 0x3b295730c3de5c40ef8f1039a5c40dd7e1033ee450c35c0c2d81c30b0f6142ac744096000821e04307c2e081d15c306e830819040205cd40813ac03041b6100c1c4201d700805e8820094b
def row3:=mrow 709 6 47 510 0x293ec1410b40d052ba3048a3a28427556049a5bc624519147b1a831d944086ece431b7f90c6c69431a56c0867b8421973f085fb9c4178e1085c12831688910571a4414e6d0c510a0313586104a3a830f797103be3c40e69710375f840cfb91430d7030b6070c2c3d820a3cb0c289c03096000c217e8307c2e081d15c306e830819040205cd40813ac03041b6100c1c4201d700805e8820094b
def row4:=mrow 780 4 69 510 0x65472e650b7465031064f5d284a6b254830d64787d34607f644ccb243d643434d2342eff24191a63b83753b43173848953688b534ebc433cb0431416a2f91262d03442ba3032a4ad72849f724f434235903227be421e7b32121141ec6a21e59031d94421b55441a6ef51a27b419659217ee74178e121704a316889415c69414e6d3144283135864128ea30f79740ef8f40e69740dd7e40cfb950c35c30b60730b0f620a3cb30a2703096003085fa307c2e207457306e83206410205cd4204eb03041b6403071201d702017a220094b
def row5:=mrow 850 5 74 510 0x10c717695f5837aececc56817d4ac1dcc5472e2298f79d42dd0ca062024f5d22266e48d29ac8690832e4607f49fbb2a0f4c44e7706e53b43119c24490dd564a6d116534ebc219e5810c505945f22442d03421596f94a6908c5093e824f43211ac80c89ef864374422071311002e0475c50a3a15031bfc710daaa1069bbca344f641965910bf73905e38442e09431688920ae3490539b46288503135862094750c3de5c81df1e40e697206ebf1033ee4a186b830b60718587b0828f2c6144e03096001842fd0c1f0b840e8ae306e831032080817350409d603041b620183888075c0402f4420094b
def row6:=mrow 919 5 86 510 0x6f86ecc7888863b28e9dbe1358dcdf936bc18631c5da57d60debb3b2c5a05f2ac6cba9583b90a8e5c453f341298f7894ba086a0d2214fe502a708b0d2f310294ba864a19932347521126ccc8268293f76541e98894ed76c6750bc43908f19c24490dd56486d11613688b29a75e10cf2c086282c82f91231681a10acb7c65348482849f4127a1908d640443f342219e608f6c91478b98c3a15031bfc710daaa1069bbca344f641965910bf73905e38442e09431688920ae3490539b46288503135862094750c3dd8c81df1e40e697206ebf1033ee4a186b830b60718587b0828f2c6144e03096001842fd0c1f0b840e8ae306e831032080817350409d603041b61818388c075c0402f4420094b
def row7:=mrow 987 5 91 510 0x423cd0a70c2d2f81a0b4bed2131f0dd98f1110c7651d3b7c26b1b9bf16d7830868156631c5da57d60d2bb3b265b26262d02f956365ccac1dc454e1f1aa3780550d10aa671e4504c2327ab09132b04a9798814a5d43250cc8d1443168936664134149fbb290f4c44878d9c53b5db19d42f10e423c67091243755929b44594d3af086796033031b397c8908b7638c5a06832b08d214d2120a127cc49e8622370c211ac8107c360c3c5cc61d0a818dfe3886d550834dde51a27b20cb2c885fb9c82f1c221704a18b44490571a4829cda314428189ac3104a3a861eec640ef8f20734b90375f8819f7250c35c185b038c2b6f841479630a270184b000c217e860f85c207457183741881904040b9a8204eb01820db0c0c1c4603ae040094b
def row8:=mrow 1054 5 98 511 0x193d50199858f5ca3142e41dc1f1e6849877e36c30b49a0cdb1f0341697da4253e1bb39e22218eca3a76f84d63737e2daf0610d02acc638bb4afac1a576764cb64c485a05f22ca41156365ccac1dc5542683299c7894bc946a098414f8583278b51132b04a9798874a1991a28862d126ccc8268243f76529f32010f4c44878d9c53b5db19d42f10e423c67091243755929b4458cd3af0468986433cb019818d9cbe44905a06832b08d194d211ca127c44bfae624f43111b86108033883e1b061e2e620e425146ff1c436aa841a6ef28d13d906596442fdce3178e118b8250c5a22482b8d2414e6d18a2140c4d6188251d430f73e2077c78c39a5c81bafc50cfb92861ae0c2d81c615b7c50a270184b000c2159460f85c207457183741881904040b9a8204eb01820db0c0c1c4603ae03005d8
def row9:=mrow 1121 5 106 511 0x2f5c79bba4744ecf540666163d728c50b907704c79a11a2e30930efc6d861693419b63e0682d2fb484a7c37643c44419dd37cceca3a67489c3b7c26b1b9bf16d7830868156631c5da17d60d4bb3b265b26242d02f9163df04acc2c455ee42aae8b154f00cca671e5504c20a7c2c193c5a889958214bcc4225c5d9d2866468a218b449b33202d010fdd94a7cc8043d31121e36710ed76c276bb633a85e21c8478ce122486eab253688b19a75e08d130c86796033031b397c891cb40d065611a429a4229424f88a127c44bfae624f4311023d908033883e1b061e2e618e425186ec40436aa841a6ef20ce3b146596442fdce3178e118b8250c5a22482b8d2414e6d18a2140c4d6188251d410f73e2877c79039a5c81b68650cfb92861ae0c2d81c615b7c40a270204b000c2159460f208207457183741881904040b9a8204eb01820db0c0c1c4603ae03005d8
def row10:=mrow 1187 5 107 511 0x36f3aba96ac0f1b5607d571e6b6a4263748e8939ea8054d346e66163d728c50b907704c79a11a2e30930efc6d861693419b63e0682d2fb484a7c37643c44419dd37cceca3a67489c3b7c26b1b9bf16d7830868156631c5da17d60d4bb3b265b2622ad02f9d63df04acc2c455ee4529e019947708aa098414f8583278b5113260429798844b8bb3a50ccb9126cca80b4053f76529f32010f4c44878d9c53b5db19d42f10e423c67091243755919b44588d654c669d782344c3219e580cc0c6ce5f22472d0341958468ca54d505093e2259a72127a18483cb86408f64200ce20f86c1878b9863909461bb1010daaa1068da88338ec5192b010bf738c5e38462e09431688920ae3490539b4628850313586209475183be3c81cd2e40db432867dc9430d70616c0e30adbe1851381425800610aca307904283741881904040b9a8204eb01820db0c0c1c4603ae03005d8
def row11:=mrow 1253 6 121 511 0x3c138f8b02ac5fbceae22f3ab83bceae96d581ceae3cd32adb4cda90983a91d10da1ac24e7aa00a9a68d466163c29858f1a561105946281a476c4b90770263cd0868b8c2261df8c8861692e0cdb0f81a0b25f690867bff411e513487888819dd37c67651d19d227076f84d31b9bf0b6bc1821a0558c638bb217d60c55d9d915726e865b262156817c358f7c095f0c84566161157b90753c03094accc751dc2154130814f8580d3c5a834d21c113260414bcc4112e2ec74a19939126cc5405a014fdd9453e64010f4c4443c6ce10ed76c13b5db0cea17843908f0ce12244375590cda22c2359530cd3af02344c310cf2c033031b1cbe44862d03410ac23432953520a127c2259a70893d0c320f2e0c811ec4200ce107c36061e2e60c7212861bb10086a0d441a36a1065dcc5192b0085fb9c3178e10c5c12831688910571a4414aad0c510a0313586104a3a860e9dc103810440dae41033ee450c35c102d81c30adbe0c289c04096001021594307904141ba0c2064100817350204eb00c106d820307110075c03005d8
def row12:=mrow 1319 6 124 511 0x6f3bf05dcc67d3704e3e2c0ab172f3ab8eb71df66d581ccb0b863ab8f34cab6d336a4260ea47443686b0939ea802a69a3489858f126163c795db41a561103946280a518a0691db12e41dc098f3421a2e3089877e322185a4b8336c3e0682c97da4219effd047944d21e22206774df19d947467489c1dbe134c6e6fc2daf060868156318e2ec85f583157676455c815196c98855a05f0d63df0257c321159858455ee4154f00c452b331d477085504c2053e16034dd4a0d3487044c981052f31044b8bb1d28664a449b309126cc7405a014fdd9453e64010f4c4443c6ce14ed76c33a85e10e185c33848910dd56433688b08d654c334ebc08d130c433cb00cc0c6c72f91218b40d042b08d0ca54d482849f089669c1215561083cb832047b108033841f0d81878b9831c84a186e7f021a8281068da84197731464ac0217ee70c5e38431704a0c5a224415c690c52ab44144280c4d6184128ea18372f480dae41033ee450c35c102d81c30adbe0c289c04096001021594307904141ba0c2064100817350204eb00c106d820307110071bc3002dc
def row13:=mrow 1384 6 125 514 0x19d6b8a8b47e2e1cefc177319f4dc138f4702ac51c0ab172f3ab8eb71df66d581ccb0b863ab8f34cab6d336a4260ea47443686b08b9ea80226ec4ca9a68d1a6163c697b061e5611069503616518a0691db12e41dc098f3421a2e3089877e322185a4b825e8260682c67f8d725f690867bff411e513487888819dd37c67651d19d227076f84d31b9bf0b6bc1821a0558c638bb217d60c55d9d9157205465b262156817c358f7c1959858455ee4154f00c452b331d477082504c2113e16034dd4a0d3487044c981052f31044b8bb1d28664a449b310ff51853fb8914fdd9453e64010f4c4443c6ce14ed76c33a85e1ce12244375590cda22c2359530cd3af02344c310cf2c033031b18be44852d03418ac23432953520a127c1259a70486918520f2e0c811ec4200ce107c36061e2e60c7212861b9fc086a0a041a36a1065dcc5192b0085f8bc3178e10c5c1283168890c571a4414aad10510a0313586104a3a860dcbd203593040cc361030d7040b607102b6f830a27010258004081ab0c1e410506e8308180c0205cd40813ac02041b60c0c1c4401c6f
def row14:=mrow 1449 6 131 514 0x12e16fc93765264d6b8a8b47e2e1cefc177319f4dc138f8b02ac5cbceae3adc77d9b56072ac2e182b0b8632b8f342ae3cd32adb4c6a90981ea4260ea47443686b08b9ea80226ec4c69a68d2a6163c697b061e56110b946281a476c4b90770163cd0848ce0b1a2e308986bf722185a5081a0b120187067f8d725f690867bff431e22205774df05dd37c67651d19d227076f84d31b9bf0b6bc1821a0558c638bb217d60c55d9d9157205465b262156817c258f7c055f0d46566161157b90253b2e0d4c7e0452b331147708351dc2094130844f8580d3752834d21c113260414bcc4112e2ec74a1991d126cc240ba914ff51853f85714fdd9453e64010f4c4443c6ce14ed76c33a85e18e12245375590cda22c2359530cd3af02344c310cf2c033031b18be44852d03414ac23442930e20a127c221a461483b9032047b108033841f0d81878b9831c84a186e7f021a8281068da84197731464ac0217e2f0c5dd9c31704a0c5a224315c691052ab4314428104d6184128ea18362d480d05e10330d840c35c102c8cc40adbe0c288ac40960010200cc307581141ba0c405cd40813ac02041b60c0b55c401c6f
def row15:=mrow 1513 6 131 514 0x2be5f1b9f85bf24dd949935ae2a2d1f8b873bf054cc67d27319f4dc138f8b02ac5cbceae3adc77d9b560732c2e18eae3cd32adb4cda90983a91d10da1ac22e7aa0089bb131a69a34e97b060a5ec187958442e518a0691db12e41dc058f342123382c68b8c246185a4e80f6c1a0187067f8d725f690867bff431df8844774df09dd37c67651d11d227017489c21be13476e6fc15b629076bc1811a3f84868156318e2ec85f583157676455c815196c98855a05f0d5f0d46566160957b902554f8154c7e0452b331d477082504c2113e16034dd4a0d3487044c981052f31044b8bb19286648449b30902ea453fd4614fe15c53f4df10f990053d31110f1b3853b5db0cea17863848914dba2c33688b08d654c334ebc08d130c433cb00cbf2e462f91210b40d062b08d0ca4c3882849f0c86918420ee410811ec4200ce107c36011e042147753c31c84a186e7f061a36a1065dcc518b1d085f8bc217767105c1283168890c571a4214aad14510a0413586104a3a840d653183417860cc361430d7050b0a8102b6f830a22b0c25800308033141d078406e830c16b902053bb0813ac02041b60c0af50401c6f
def row16:=mrow 1577 6 133 515 0x3aea0365f97c6dae5f1b9f85bf24dd949935ae2a2d1f8b873bf052cc67d2f24f1cdc138f8b02ac55bceae1ef3ab8eb669466d581ccb0b863ab8f34caad8e36a4260ea47443686b08b9ea80226ec4c69a68d325c5d0496fef1e56110b946281a476c4790770124033858f342123382c68b8c24616134780b02360187067f8d725f690867bff449dd37c67651d15d227086ef2a1db9bf056d8a41daf060468fe121a05588638bb117ff2485f583157676455c815196c98835a05f155f0d465661611553e04530c8154accc551dc209429582504c2113e16034dd4a0d3487034c981053260414bcc4112e2ec64a1991511e90540ba914ff51883f4df18f990053cc8d10f1b3853b5db0cea1784384891cda22c33688b08d654c334ebc08d130c233cb008cbac892f91210b40d062b08d0ca4c3872849f04874c0321a461083b904201fa108033841f0d8047810851dcae0c7212861b9fc1868a6c4197731462c74217e2f085dd1441704a0c5a224315c690851dc0514428104d6184128ea1034fb060d05e183249c50bc8f1c2b6f850a22b0c25800307ffe0c1d078506e831016a082053bb0813ac02041b60c09670301c6f
def row17:=mrow 1642 6 143 515 0x1bf4038d7a80dabea0367397c6d5e5f1b9f85bf24dd949935ae2a2d1f8b6b3bf047ccedb23319f4acc67d2f24f1cdc0b928b02ac56bceae1af3ab8eb669466d581ccb033d3ab8f34caa53736a42605a47441a91d101a47442686b086a06411a7aa0059c560226e37459a68d0669a35096fef1e56110b946281a476c4790770124033848f342063cd0848ce0b1a2e30918584d1e02c08d8035919fd64c97da4219effd057704e19db254776c9519d947457489c3db9bf056d8a41daf0604688a019a05586638bb1186f0045ffc9217d60c55d9d9157205465b262096817c1596fc155f0d43566160d56b484554f8114c32055241b0d4770825136409429582504c2113e16034dd4a0d3357444c981052f31044b8bb192866454353c1502ea453fd4620fd37c63e06324f1b3853b5db0cea17843848928d90c42359530cd27102344c308cf2c0232eb21cbe44832cff60caf13862b08d0ca4c3872849f04874c0321a461083b908200ce107c36011e04214772b831c84a186e7f061a29b1065dcc518824085ee542177450c5c1284168890c571a4714428104d6184128ea0834fb080d05e18319c050bc8f1c2a6e8409b341025800307ffe0c1d0785065b510159ec20516d0813ac02041b60c08df4301c6f
def row18:=mrow 1705 6 137 515 0x39f40385bd00e0bf4038e3a80da8ea0368797c6d0e5f1b9f85bf24dd949935ae299d1f8b433bf053cefc11f33b6cecc67d13319f4bc93c79b02ac5bbceae2aee2fceb669466d581c8af47a12bd1e8eae3cd2aa7540fa90983291d109a132a1a8190469ea80167158089b8dd1269a3429a68d365bfbca958442e518a06909bd1e41dc04900ce163cd0848ce0b1a2e308e850ab0e0e138780b0235ff1b057f59329f690867bff415dc13937651d15d2270f6e20115b629076bc1829a05586631811186f0045fcbd217d60c55d9d9117205475b2620d65bf0557c350d59858355ad211553e04530c8214770825136409429582504c2113e16034dbc20d3357444c981052f31044b8bb192866434290009050f45405da14ff51883f4df18f725093c53514ec38c33a85e10e1224c3595308d27103344c308cf2c0232eb21cbe44862bc4e18ac23432930e18a127c221d300c86918420ee4207f28041f0d8047810851dcae0c7212861b9fc1468a6c5197731462090117b950c5dd1431704a105a224315c6918510a051358610497a020d170203417860c45e142f23c70a7c310253e44093b60c1fff830741e20157e830507a0813ac02041b60c07ec4301c6f
def row19:=mrow 1769 7 134 515 0x67d503b5f403851e8070c7d00e287501b0bea0360bd406c4f97c6c9f2f8d8be5f1b29c2df84f85bf0b6eca48edd94949ad7143f47e2d3677e087cefc11f98cfa2b2d72c5e49e3a5c0ab13979d5c2aee2fc75b34a19b56070f5e8f44eb8f34554b480fa90981948e883e8190434f540059c56011371ba1a69a345cb4640c958441728c503641dc0248067058f3420919c161a2e3084424ca098384e0f0160449fd64c53ed21067bff40aee09c4dd796c2ba44e0f6db540adb1481daf060533f7e86630fc08c3780117f2f442fac1855d9d908b902a156c9882ac9f28557c3504acc2c05598581aad6904554f808a55da214602c1289b20250a5604a0984113e1601a6de1034cd5d089894a052f310225c5d864a1990683c4209050f42a0106853fd46107e9be14f40d051e29a853ac6a06750bc10e122421a9df8434fe30c693880cd0218119e580232eb20c5f2241caf138315846832930e0c5093e0486ac8210d230420ee4103f124107c36030ee57031c84a0c373f81467ed028ca218518824082ec1a0c5bbe420b4448315c690c28850144cb10209199050d05e12188bc1c2f23c30505809092c8060fffc0c1d07818297a85050b00a09d6008106d8180f0c0301c6f
def row20:=mrow 1833 7 137 515 0x4cfaa078be80706bd00e17fa01c44ea0361dd406c1fa80d82f501b02ea0363fcbe362f97c6c3f2f8d95e16fc25c2df867765245eeca492d6b8a25ad7142743b2c2e876581d0ecb359df82373bf043677e08fcbcc81596b961724f1c3649e397c0ab11d7b6d872f3ab855dc5f8eb6062336ac0e1ebb98c9d71e699a90980d48e881a885d87d0320869ea800b38ac0226e37434d346869626b0b2b978325611054a3140e90770092019c163cd08246705868b8c211086a0260e1383c0262897f1e012fcc1229f690833dffa05768d310ebc102dd4a4c2ba44e146d8a40ed7830299aa4433187e0461bc008bf97a117d60c22fac1855d9d908b902a156c98822c7778657c3506acc2c0d56b4822aa7c04525a214a26c80942958128261044f858069b7840d320d8226252814bcc4089717619286642a0a1e8a3fd460a7e9be20f40d041dca9043ab540c750bc10e122441a7f186345ec0a6796008cbac8317c89072bc4e0c5611a0ca4c3829424f8221ab20842fd41083b9040fabb041f0d80c3b37c0c7212830dcfe0519cc90a3273a146209030b77c8516889062b8d218510a028982284120be0a18e361c3025c385e47840a0b01a1216e0c1fff8183a0f0304e8e120931a0c106d8180f0c0301c6f
def row21:=mrow 1896 7 137 515 0x41faa0795f540ecbd00e0f7a01c13f403857e8070b7a80d99f501b1de5f1b17cbe361f97c6c172f8d99e16fc1dc2df89376524b6b5c50ed6b8a1ba1d960743b2c0e876596cefc11f9df821b3bf041677e099cb5cb0d9278e1724f1cbe05588ebdb6c3978acc2aee2fc75af890bb56071d6ac0e6ab8f346d45490ca87b20d48e881a885d8650320899ea800b38ac0226e37434d3468b95cbc152b08832518a07480d904900ce0b1e684123382c345c610883d8f130709c1e001804bf8f00f7da4208f859419effd02bb1988875e0816ea52615d2270a36a08066bc1816cd502198c3f0230de0045fb3910beb0609767643ae40a845b2620ab1dde195f0d41ab30b0355ad208aa9f00d493ac5a871b8250a5604a0984113e1601a6de1074c4a50297988112e2ec3250cc8540bbb147f65814fd37c41e62b033b71d0476e3a34e947021c2448834cd1086815a14ce88c119d118132eb20265d6418be448395e27062b08d065261c10a127c190d5904215c60841dc80c7d57428f8d2841f0d80c3a91e0c7212830dcfe0519c130a3273a146209028b64984168890a2b8d218510a028971d0411e840a18a901c2f498385d6184099990c11efc1c1fff8303a0f04047480a08c341810270180f0c0301b07
def row22:=mrow 1959 6 138 515 0xefea81eef403877d00e12f40381fd00e05f403817d00e04f403873d00e31ea036bfa80d99e5f1b3397c6c6e5f1b0f97c6c2e5f1b0797c6cee16fc4785bf08e16fc5b76524eda8755b5ae28ed4c903f43b2dacefc1333bf045cefc1073bf041cefc1672d72cbc93c75702ac50bdb6c72efd54abb8bf3ad7c497b560772b8f356a87b22691d106a2176328190499ea80167158089b8dd1a69a3529584432518a0393f2732403386900ce163cd0848c8c11a2e30918384e1dfec9097f1e03df3fe8a7bff435d782107489c25b3a90b6c51219af0608665760d9031c5630fc1586f0045fb391d7d60c15efc7097676475c5bf0d6c4a4658eef155f0d4156a660d59858355ad211553e03520902d438dc250a56094130844f8580936f0884bdb1152e2ec64a1991502eec73fb2c08fecb013fb2c14fd37c63c8ce08f233853b71d14e657c6398b618e122483464b10d02b4732eb208cbac862f9121caf13842b08d14a4c3842849f0c864a44215c61083b9031f55d147bb4841ee0e1873f4831c84a146e7f06199f91464e74518824245a224515a3e18510a05129da10478fc50c4041c2f49870ba111026220608d291c1fff86072a024118686038b70c078603013fc
def row23:=mrow 2022 6 123 515 0x2efaa07d3ea81ecf40385fd00e31f40386bd00e1bea0365fa80daeea036c797c6e7e16fc37765249dd949935ae28ed4c903f40860ecefc14b3bf047cefc17f2d72c8c93c70b24f1c1c93c75702ac50bdb6c62ee94cebb8bf3ad7c497b513b36b8e34fae0224aa1ec84a54452691d106a2176327e22099ea80167158089b8dd1a69a34d9584446518a0393f274a3efa858f342123157068b8c2460cddc77f65325fc780f7cb2c29e021cd75a5241cfda496c9f42db0af866bc1821985083640c7158c3f056172d117ece475f583057bf1c25d7b81d70e6c35b1291163bbc557c350d5a9983566160d56b484554f80d477b8d50a56094130844f8580936f0884bd6f152d8b854a1991902eeca3fb2c14fd37c83c6b40cedc7423b71d2ce62d863848920d0d784340ad24c90a842f91224af13842b08d14a2ff842849f0c859a44215c61083b9031f55d247b06461ce650c7179c51b9fc1865c1c51939d146209091635b1456108314428204a720411e3f142ff54e0ba111024744608d291c1fa6c607143241186860264c0c078603013fc
def row24:=mrow 2085 7 119 515 0x147ea81ccfb7519bf6ea339e807067d00e0a7a01c0af40380fe80707fd00e0afa01c20ea03629d406cb3a80d98f2f8da7e16fc21bb292137652416eca494d6b8a21ad7143b532407e810c11cefc12d9df82772d72c6e49e395c0ab1217b6d862ee94c75bf240eb5f122f6999436b8e3475701111a87b20d4a88a2691d103510bb0c9f888133d500167039044dc6e869a68d1b2b08846518a01c9f93928f76c0b1e6841e2e3081c1fed9182eff20fe3c03df1af053bead8d75a5220e6dcc19b18384b615f076bc1808d703619947742b206385630fc0ac25ea117ece442f7e3895c32606b62521163bbc2abc250256a6608acc2c0d56b4822aa7c0351a4b1aa0d8a0941308227c2c024dbc21a96c5c152866432044b073fb2c047f65804fecb029fa6f883c08f0a76e3a2ce62d831c2448c340ad126217010be448495b89032b08d0c5111c10a127c290ae30620ee4063eaba247a6fc30e732831c3b50a373f80c6549838c9ce8618824122c11a1455bd018a2140c11e3f0a17b4a382e84450469487078390c0e0022410e3c300f0c06013fc
def row25:=mrow 2148 7 120 515 0x63f540f1fea81cdfb75199f6ea345e80705fd00e067a01c0af403811e807013d00e0ffa01c14f403839d406c57a80d86f501b14e7b1e1dcf63cc797c6c670b7e0de16fc2fbb292376e3e09eb5c511d6b8a1da99203f40860a677e093cefc13b96b961b23f442e47e882c8fd12b8156242f6db0c5dd298eb7e481d6be245ed22ac3571c687ae38d1d5c044329f2981d34b402a69680d4a0402691d103510bb099f888193d500166f2ec44dc6e869a68d1b2b08846518a01c9f93978f3420f1682e0e0ff6c8c156c907ee670ef851c21eecac53bead8d75a521ae493c25b18384b5fda8b6b81b0cc93cc159031c2b187e0560f6c08bf672217bf1c4ae193035b12908b1dde115d3d81ab533045661606ab5a411553e01a8ac10e504c20a9f0b00936f086a55a2844a1990e80e5c3cfd37c61db8e813b71d167259c18e1224619f8d09308ad085f22424ad72c195846882849f0e42938188323c18f5d7891e7940c39cca0c706a028dcfe0a191bb0c30c8c3855bd018a2140c11ca80a16d76382d3445044a987076330c0ddb0240c040300b1786013fc
def row26:=mrow 2211 7 116 515 0xbff540f03ea81d07b75194f6ea355e80703bd00e12fa01c1df403829e807087a80d897501b0bea03629cf63c3b9ec798f2f8d93e16fc0dc2df85f7496c6edc7c19d6b8a17ad7143b532407e7d7593cefc1299df82772d72c3e459886c8b31298156246f6db07ddd2997b7e481d6be243acea307d71c687ae38d1d5c044329e2a42d34b405a4f510d48e88128ce403510bb099f4a7113d5001275ec43cdc6e819b8dd03371ba126c0b434d34689958442b28c500e4fc9cbc78ca0a83fdb2304e0241f9c2843dd95877b79e2eeb4a435c7954935fda8b6b5c80ac8862199031c2b187e05607e408bf30e217bf1c4ae0bc835af7b08b1dde115b8c81ab384845661606ab5a411553e01a89ea054fae51c9f0b00936f086a55a2844a1990e801023cfc0b041daab853b55716723a018e1224219b438832bf00c6097e08c12fc09825f842f912185611a209e87c31070b0720a9d063d5ae247964410e732871c1a80a373f82863ef430c2460e1567e062885030457c89858cd8a089530e0e158181b7144815568c013fc
def row27:=mrow 2273 7 119 515 0x103ea81e87d503b7faa074bedd463fdba8ce7a01c11f40381be807097d00e0e7a01c13f403849d406c43a80d857501b17e7b1e17cf63c2f97c6c6f2f8d85e5f1b43c2df82785bf0170b7e01e16fc1fba4b6236fbe436dc7c07db8f833ad7142f5ae2876a6480fcfaeb499df82832d72c6e0d6794c0ab1237a2ce3eedb0d2daf890eb3807275c1de46b80884d3b5103a76a20b4d2d01693d4435210184a33900d442ec267c43844f540049d7b11336a86126c0b434d346899584413285123250a241c9f93968edf8031dbf00e0f4003c1e2211824b020fce143dede786ba9bb0a748b81ae38de49af0ec5b577d89640c70ec61f81581f9022fc5c885efc70eb4f320d6537c32c77784567f80cacc2c1156b4822aa7c0350dc2269f0b00936f086a52b5844a0a90e7f3363cfb70c61daab813b557167195018e12242198bd88326e50c5fd120cbfa24217c890c2abad104f43e1882b7839054e831ead7123c768087399438e0d4051b9fc1431d8e1860bc808a30e881451f102885030449989857508a0866e100da60141b3144813e50c013fc
def row28:=mrow 2336 7 112 515 0xf3f540f2bea81d67d5039af6ea31fedd462fdba8d1fa01c2bf40383fe80703fb2ec09765d812ea0362dd406c3ba80d847501b21e5f1b21cbe362797c6c2f2f8dabe16fc03c2df80785bf07ee92d90db8f80bb71f06b5ae2856b5c50ed4c901f9f496933bf05065ae58dc1acf298156246f459c7ddb6191b5bdc236b5d246ce01c9d707791adccd194ed44169a5a025229107a3e510746720068ce403510bb099ea80093d5002275ec44cd8f2049b02d0d34d1a2655390c49f93958ea880b07a001e0de008c1258107e70a1ef689a35d40a453a2b78d717cc24d71fa2daa2644b1ecb87630fc0ac0fc8117e2e442f7e3875a38506b29be196317452b30b045593e08aa9f00d42060127b638a4ed810a9d4a209399f0126de10f4a0a9127efea3cfae1451daab833b557167138818e1224219662883249f125f58610be44861505b882654b1a411ba307894410e732871c1a80a373f81c62e6848c0ba01144c61028794204f564608787930a9551410cdc341af604812a60c013fc
def row29:=mrow 2398 7 116 515 0xb5f540f4bea81e17d503a9faa072fedd463bdba8c47b75187f6ea32fe807043d00e14fa01c1df403823d976043b2ec0c7501b13ea03619d406c1fa80d88f2f8d97e5f1b19cbe361b97c6c272f8d81e5f1b5bc2df83f7496c66d91789db22f1bad714435ae282eb5c502d6b8a1da99203f3e92d2677e09acb5cb118359e1b06b3c8e055899bd1671f76d8646d6f708dad7491b36aa275c1de46b669c653b5105a69680d47ca20e8f9443519c805a21761b3d5002675ec46cd816869a68d132a3765a4eff40c9dfe8193bfd2b1d028320dbf08c1258107e70a1ef66be35d344853a28b8d715b914d6fe821ac0785347920863cbd12c61f8157e10862f7e38759fb906b29be1962aa852b22104556a008aa9f00d40b34127b638a4ed810e9c4680936f087a4f2a893f1560e7d2da1cfa5b409f4b6893b5570876aae28e1f5409c3ea86384890864f1420c8ae4697c890c294c8104a20a3481c8460f00b821ce650e38350146e7f038c45089180b8062870c384e544608238130a9551410cdc341aea84812970c011c5
def row30:=mrow 2460 7 110 515 0x22fd503ccfaa079ff540ef7ea81d2fd503b3f6ea303edd463bd00e087a01c0df40384de807073d00e0a765d80decbb03bd406c43a80d857501b07ea0364dcbe363397c6c3f2f8d82e5f1b07cbe360797c6d6f0b7e0fdd25b1bb5cfa236b9f4ceb5c507d6b8a09ad71437532400ea6480fcfa4b499df826b2d72c760bf211c0ab1337a0bc3eed8648dadee11b5ae91b66a8c42b83bc3d70778cac3541b4ed44269a5a04d1af684a2cef05459de16885d86cf3bc899d7b11b3605a1a69a344ca7628f938f713271ee563a05064191211824b020fce143decd7c6ba49e09745171ce2b7249a8d485342c208632c212c61f8117e10862f7e3815d6dd08b32b4196537c32c37a8a5628a10aa9f00d3f75c127b63854e4131c9b78429265dc2a4779143e837087d06e30ed55c09daab873863a0870c7418e12246190c08d2f764185165420940d06902f90c1de930439a7a1c706a028cb7a901803e0628138384dc08608071130a93d14108c4341aea848124d0c0118a
def row31:=mrow 2522 7 107 515 0xcfea81e0fd503cdfaa079bf540ee3ea81d27d503b3f6ea303edd4643d00e077a01c0df40384de807073d00e08f65d80eecbb03fd406c43a80d857501b1ae5f1b2bcbe362f97c6d170b7e0ae16fc2bba4b61f7496c7ed48186da90329ad714275ae2826b5c503d6b8a1da99203f3e92cfe77e09fcb5cb1d826624702ac4a5e0ff05bc1fe1f76c3252d6ba445ad7482b5ae92366a8c5eb3cd8455c6104ab8c2194d55c2a9a5a06d167782a2cef0b442ec227928c2cf103079d7b11f3605a1a69a343ca5fd82946e11126760164cec05c99d80e8e5260b1bb822e0c890a412580f7e70a20f66be21d19f073a28b8e715b924d349e29a16108b187e045f84218bdf8e0575b7452c92786581190aaaa8a35553e01a7c97824f4ce269b24a2925ad02a4674103e7b90e7cf7204f9ee459daab823b5571e7091238c82c0697ae88c26315104a0683480d5070e69e8c196f51e2ffb010500fc709af78c0fb8e261527a28203a06834c6150118a
def row32:=mrow 2584 7 89 515 0x73faa0789f540f2fea81e3fd503abfaa0743f540ecbdba8c0fb75181f6ea37de807083d00e09765d811ecbb017d9760a7a515c874a2ba8e523925ca4727f820106f040212dc93115b92625768ad086b5c50bd6b8a2fa99203f3e92cfe76a210cb5cb0f96b964704cc4b6055893bc0a32b76c3232d6ba46dad7484b5ae92566a8c5eb2398655c6116a69680d449f43a885d86cf103079d443113563a3669a343ca4ad82946e13125d6a3a391742c6ee08b8291f29049603df9c2883d9af96745171ce2b7249a5fd05342c21162fde22badba29636ec32bf3b12554f80a9e99c4d364944a497e0648afe2c7cf7208f9ee431d917073b22e1e705e41cc3e30a17aa38b2631512488da307d52478d7640c193231e2af12104ee587094730c0f81d1011e3c54202486833c71500fba
def row33:=mrow 2646 7 89 515 0x2cfaa0781f540eebea81e2fd503cdfaa0783f540ea3ea81cefd503b4f6ea37fe80707fd00e0d75f0a14ebe1427d27dc5fa4fb87f49f724e473a2dc8e74677fe449effc891dc87117b90e2276760466cec091d6b8a15ad71437528f42ea51e83d4a3d03a947a07528f47e7d259fceaea2196b961f2d72c8e066496c0ab1277814656ed864edad7492b35462f591cc32ae308b534b414a21761b3bf1c1e743ecacd34689946e131253f4323917414722e858ddc13f049603df9c2883d9af8d745172ee2b7241a5fd05342c2106272b28b5b382962bb832bcad1250f930a9e15c213569c3264c2854a8ce0a925f82922ae849ea3c143b22e107645c3ce05c83987c6142f3e4164baf82090bf868f8c50f1aec8162f45a40559a07894730d0f69b1411e3c541ff746825af9500e33
def row34:=mrow 2708 7 85 515 0x28faa0771f540f13ea81ddfd503c6faa0795f540ef3ea81d2fd5039afaa0769edd4703d00e0f7a01c19eba112bd742253a4fb8bf49f70ee93ee49c8e745b91ce8eeffc88fdff9125b90e22b721c4aece2892d6b8a13ad7145f520247e7d259fce8a92396b961b2d72d3e055893bc0a31f76c325ad6ba4759aa30ab35460566a8c42b2398a55c6111a6968094d2d0667d4cc6cedca879cdd62b2beb62651228849363888fd460d1c8ba22391742c6ee09180f011cfd6663df9c2883d9af8d743682ee2b7241a3dec5342c2106226018b13181d610507aa0ad1450ede1a9ab4e1931e2c8a455d0c3d478227617a2cec2f479b0a307308e0285e5942c975f040fa7e9c1adc8162e9f840548e078903c8d0f2861411e3c501f0dc7022fb1500d96
def row35:=mrow 2770 7 80 515 0x31f540e8bea81d3fd503aefaa078df540eefea81e37d503c9faa076df540e8fea81cdfd503b4f6ea37fe80707fd00e13f5d08a4e93ee25d27dc7391ce8ef239d18dff912fbff2273721c4feb5c511d6b8a11ad7145f402087e7d2593cde90199993e4b2d72c2e5ae588bea671d7c57c46f8af90ddb0c97b5ae93566a8c76ae3083d5c6113a460e193a6823673e7c9cc7b71895f5b2524d8e1e49b1c94722e848e45d1d01e0259fa4807bf385107904716e827665c56e48347bd8b5dfbe1ebbc9a31615903ac20a0f53c7628a163e4d31e2c8a43890c3d478327528248d68b021847002308e002611c050bc638492daa8a1f4fd1a35330285bcc100a20f960ed212011e3c501e40c7021711500d96
def row36:=mrow 2832 7 78 515 0x27d50381faa0703f540e0bea81c1fd50385faa0711f540e2bea81c87d50399faa0739f540e97ea81d5fd503c3faa0771f540f0fea81e3fd503b9faa0749f540f1bdba8d87a01c26f40383be8070c3a4fb8ef49f72ae473a3bc8e74c77be24bed3a290d47b21fa8f646347554ee804122cde903796b9642fa99cfdeca693ba1511d742a24ad6ba4c59aa305b35460566a8c5aad9d475102b93a14543339f3e366354434c6a89895d3d3324ae25a389147407809e7e70a2ef0fa02dcfcb8cb8adc8b68f7b3abbc9a3961591527af38f4864c188f5e654f51e0c9d31412357390e5e1da50bc1b8492daa8a1f4fd1a34e0a584c7248091729a0ed21201182850152a0701f449500d96
def row37:=mrow 2894 7 71 536 0x7e27400fc4e802f89d00bf13a033e27408fc4e81af89d047f13a0d3e2741cfc4e857f89d0a1f13a173e27424fc4e80ef89d015f13a0b3d00e0f7a01c14f403821e8070afd00e107a01c25e6a946bcd5288b8e85d2f1d0b9fdef8923ae844635d088fea0f318d1d5539a01048f37a38de5ae590bea673f7b29a86e3b7c95ad749fb354663428a85673e7cec9cbb149397609272ec46395bc8c66a19b80f013cfca205de17645b9e2319715b916d1ef67577319627af3854f5e71690c9825219301243260c47af32a7a30264dc55891a95f1b2f06e124b6aa287d3f468d1cb16131c92024410683b485202a540e03ad2
def row38:=mrow 2955 8 62 536 0x1f403801f403802f403804f403808f403815f403835f40385cf40387cf403880f40387ff403834f403826f40381ef403813f403811f40382bf403822f40383be3a1740e3a1726e3a1728d2cb332d2cb343cc06110c963012c963007c963023bea671fbd94d21b8edf12b59f318b354605b354602b354631a14543f92f011c8e56f118cce21b80d1c1e7bf2b177820c24715b90b68f7b0d5db19105db192a4f5e7074f5e70e484d407484d401484d40c47af32e371561234ef80d2cccb0e27db50925b55171a22e16131c910122081a0ed2124054500e038af
def row39:=mrow 3017 8 46 536 0x3ed24902ed24906ed24910ed24927ed24960ed249c4ed249caed24970ed24954ed24987e3a1741e3a1725e3a173bc988354c98831dc963013c963008c963023bea6722b8edf1eb8edf31b354631a14543f92f011c8e56f118c8cf397bf2b1777efd246ca1f0b68f7b1d5d9812d4f5e7044f5e70c480f60a480f60b47af32f370fd1234d030d2cccb1725b55171a22e16131c910119e11a0ed2124051ac0e035b9
def row40:=mrow 3078 9 35 536 0x1eb8e85d6dc742f28e3a175a71d0b9cf8e85c9dc742e31e3a172064b18167258c04b92c6011c963003e4b1811ee3b7c3971dbe31aea7518d0a2a0fe4b194391c5d60e86c311e3df9585ddf7c85ed1ef61d5d7fc0ea78610513c3082c8faa80b47af3179b72b048d283c1a599961725b550b8cf5d1003b48448075d00e01fe5
def row41:=mrow 3140 10 28 564 0x9a75f0a10dd7c282ab5f0a044c9630167258c025c9630176e3b7c1db8edf0c6982b031a14540fe4a0a01c8dfb003a1b0c43c7bd8605ddeec82f68ed905975b44075d6d11491ebcc2535fec028d7fb012330dd034b332c1725b5505c66d001b0def20803654c1b03051
def row42:=mrow 3201 10 24 564 0x9af258c16fc96302e3258c058c963008f258c05eb8edf072e3b7c31a60ac0c6851506986c310f1ebd0c1077acc01ddeb302f66e2d07573cb42647af30811ebcc0547af307cbdae0292f6b8034b332c490def2080363541b03051
def row43:=mrow 3263 10 18 564 0xac2e3b7dcdb8edf312e3b7c4cb8edf076e3b7c3da1454096851505e83f03179bedf4105a07817d1ebcc2247af30191ebcc2327ac90c8665044d0d20f070332601b02f8a
def row44:=mrow 3324 10 10 591 0xb62972ee0ea5cbb3be972ecc083f03099b8328485a0781911a63c234698f08c9e7b89b0b821
def row45:=mrow 3385 11 7 591 0x122e41d00c0c1f818ac83f0304cdc19433d079dc119175589b05fe8
def row46:=mrow 3447 10 5 746 0x2e47873bbcde1ced097873b3d4e5c8c2322eab
def row47:=mrow 3508 11 3 746 0x14b5795b8eaaf2b711822eab
def row48:=mrow 3569 11 3 746 0x17c106890bc917558d922eab
def row49:=mrow 3630 11 3 760 0x12008ad157c115a28dd22b45
def row50:=mrow 3691 10 2 1000 0xe6001f43f3007d0
def profiles:Nat→ Profile
 | 1 => row1
 | 2 => row2
 | 3 => row3
 | 4 => row4
 | 5 => row5
 | 6 => row6
 | 7 => row7
 | 8 => row8
 | 9 => row9
 | 10 => row10
 | 11 => row11
 | 12 => row12
 | 13 => row13
 | 14 => row14
 | 15 => row15
 | 16 => row16
 | 17 => row17
 | 18 => row18
 | 19 => row19
 | 20 => row20
 | 21 => row21
 | 22 => row22
 | 23 => row23
 | 24 => row24
 | 25 => row25
 | 26 => row26
 | 27 => row27
 | 28 => row28
 | 29 => row29
 | 30 => row30
 | 31 => row31
 | 32 => row32
 | 33 => row33
 | 34 => row34
 | 35 => row35
 | 36 => row36
 | 37 => row37
 | 38 => row38
 | 39 => row39
 | 40 => row40
 | 41 => row41
 | 42 => row42
 | 43 => row43
 | 44 => row44
 | 45 => row45
 | 46 => row46
 | 47 => row47
 | 48 => row48
 | 49 => row49
 | 50 => row50
 | _ => []
def mrt (p s:Nat):Nat→ Nat→ Nat
 | 0,a => a
 | n+1,a =>
   let b:=a+(1 <<< n)
   mrt p s n (if 500*b^p≤ s then b else a)
def mroot (x p:Nat):Nat:=
  if p=1 then 2000*x else mrt p (x*1000000^p) 21 1000000
def ms (t:Nat):Nat→ Nat
 | 0 => 0
 | n+1 => ms t n+t^(2*n+1)/((2*n+1)*10000000000000000^(2*n))
def mlog (x:Nat):Nat:=
  let j:=if x≥2000 then 2 else if x≥1000 then 1 else 0
  let y:=500 <<< j
  let t:=10000000000000000*(x-y)/(x+y)
  2+(6931471805599453*j+2*ms t 9)/100000000
def mget (a:Nat):Profile→ Nat→ Nat
 | [],r => r
 | p::ps,r => if p.1≤ a then mget a ps p.2 else r
def mpart (x a p q:Nat):Part:=
  ⟨q,mroot x p+1,mget a (profiles q) 0⟩
def mparts (d x a:Nat):Nat→ Nat→ Nat→ List Part
 | 0,p,_ => [mpart x a p (d-1)]
 | n+1,p,k =>
   let q:=k % 64
   mpart x a p q:: mparts d x a n (q+1) (k >>> 6)
def mblocks (d cut:Nat):Profile→ Nat→ List Block
 | [],_ => []
 | x::xs,k =>
   match xs with
   | [] => []
   | y::_ =>
     let h:=if y.2=100000000 then cut else y.1
     let t:=mroot x.1 (d-1) - 1
     let a:=3*x.1*t/4000000
     let n:=k % 16
     ⟨x.1,h,x.2,mlog x.1,mlog h,t,a,mparts d h a n 1 (k >>> 4)⟩::
       mblocks d cut xs (k >>> (4+6*n))
def card2:Card:=⟨510,637,637,169331,mblocks 2 637 row2 0x0⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card2_ok:Card.ok 2 profiles card2=true:=by decide +kernel
def card3:Card:=⟨510,709,709,257044,mblocks 3 709 row3 0x441104411044110441104411044110441100000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card3_ok:Card.ok 3 profiles card3=true:=by decide +kernel
def card4:Card:=⟨510,780,780,345902,mblocks 4 780 row4 0x210840210842108421084210842108421084210441104411044110441104411044110441104411000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card4_ok:Card.ok 4 profiles card4=true:=by decide +kernel
def card5:Card:=⟨510,850,850,407739,mblocks 5 850 row5 0xc4210842108421084210c2208430882108421084110441104411044110441104411044110441104411000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card5_ok:Card.ok 5 profiles card5=true:=by decide +kernel
def card6:Card:=⟨510,919,919,508790,mblocks 6 919 row6 0x1040310c440c83108421102208421102208440c8408821084308830882108421084110441104411044110441104411044110441104411044110000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card6_ok:Card.ok 6 profiles card6=true:=by decide +kernel
def card7:Card:=⟨510,987,987,586562,mblocks 7 987 row7 0x5101045110431144410c431143210220845088211422102214321422102210220c220c2208421084210842104411044110441104411044110441104411044110441104411000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card7_ok:Card.ok 7 profiles card7=true:=by decide +kernel
def card8:Card:=⟨511,1054,1054,649856,mblocks 8 1054 row8 0x1840511845110461144310c4310c42108421142208460c85088408840884088210c220842108421084210841104411044110441104411044110441104411044110441104411000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card8_ok:Card.ok 8 profiles card8=true:=by decide +kernel
def card9:Card:=⟨511,1121,1121,713677,mblocks 9 1121 row9 0x1c4005118441104411842104510c4310c4311c510309421084508870c86088508850884088408830883088210842108421084210841104411044110441104411044110441104411044110441104411044110000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card9_ok:Card.ok 9 profiles card9=true:=by decide +kernel
def card10:Card:=⟨511,1187,1187,773806,mblocks 10 1187 row10 0x1c481144411044110460c850c8510c4310c4310847088708870886088508850884088308830883088210842108421084110441104411044110441104411044110441104411044110441104411000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card10_ok:Card.ok 10 profiles card10=true:=by decide +kernel
def card11:Card:=⟨511,1253,1253,791439,mblocks 11 1253 row11 0x1c40711c4611444110491084118421832143214320c43118320c480882108480887088608860885088508840884088210c220c220c220c22084210842108421044110441104411044110441104411044110441104411044110441104411000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card11_ok:Card.ok 11 profiles card11=true:=by decide +kernel
def card12:Card:=⟨511,1319,1319,847809,mblocks 12 1319 row12 0x284009118471144511045110441183214320c4310c490c850c8311c22084a0888088708860885088508840884088308830883088308821084210842108421084210441104411044110441104411044110441104411044110441104411000000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card12_ok:Card.ok 12 profiles card12=true:=by decide +kernel
def card13:Card:=⟨514,1384,1384,879498,mblocks 13 1384 row13 0x9101c4a1204b114451144411444110441143214320c4310c460c8a1840d080c85088b08890887088608850885088408840883088308830882108421084210842108421044110441104411044110441104411044110441104411044110441100000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card13_ok:Card.ok 13 profiles card13=true:=by decide +kernel
def card14:Card:=⟨514,1449,1449,923388,mblocks 14 1449 row14 0xb12440071204c128451144412c421444110450c850c8614330c4310c450c8a1c5103524408c5088a0888088708860885088508840884088408830883088308830883088210842108421084210842104411044110441104411044110441104411044110441104411044110000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card14_ok:Card.ok 14 profiles card14=true:=by decide +kernel
def card15:Card:=⟨514,1513,1513,941851,mblocks 15 1513 row15 0x244c24881244b11c4c1887118451304228421044110450c850c8614330c481440d081440d0310c4a0c870c83120408c9102324221c221822142214221022102210220c220c220c220842108421084210842108421044110441104411044110441104411044110441104411044110441100000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card15_ok:Card.ok 15 profiles card15=true:=by decide +kernel
def card16:Card:=⟨515,1577,1577,958518,mblocks 16 1577 row16 0xe12440b2089128491184b18871184511045110441104310c4310c43120322850cc3138710241822302224221c22182214221422102210220c220c220c220c220842108421084210842108421084110441104411044110441104411044110441104411044110441100000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card16_ok:Card.ok 16 profiles card16=true:=by decide +kernel
def card17:Card:=⟨515,1642,1642,999480,mblocks 17 1642 row17 0xd1344f2c8c13c4711c481184612862144611044110441104410c4311440cc310c4d0c860c8b14330c481023242238222c2220221c221822142214221022102210220c220c220842108421084210842108421084210842104411044110441104411044110441104411044110441104411000000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card17_ok:Card.ok 17 profiles card17=true:=by decide +kernel
def card18:Card:=⟨515,1705,1705,999480,mblocks 18 1705 row18 0x2c4a138b230822847124461184a18851144513c52104810841104310c4310c4f0c860c8c1840d071023342234222c221c221822182214221022102210220c220c220842108421084210842108421084210841104411044110441104411044110441104411044110441100000000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card18_ok:Card.ok 18 profiles card18=true:=by decide +kernel
def card19:Card:=⟨515,1769,1769,1026567,mblocks 19 1769 row19 0xe100204911c4611846114451144f10841104410c4310c4310c501433286103444710243c22302228221c221822142214221022102208430883088308821084210842108421084210842108421044110441104411044110441104411044110441104411044110000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card19_ok:Card.ok 19 profiles card19=true:=by decide +kernel
def card20:Card:=⟨515,1833,1833,1026567,mblocks 20 1833 row20 0xd1002449124471184a188914851144513442104411c420c4310c4310c4313450ccf2051035142238222c22282220221c22182214221422102210220c220c220c22084210842108421084210842108411044110441104411044110441104411044110441100000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card20_ok:Card.ok 20 profiles card20=true:=by decide +kernel
def card21:Card:=⟨515,1896,1896,1026567,mblocks 21 1896 row21 0xd1484f1204911c4612862245214451144d10841104410c4310c4310c4313850cc91433142234222c2224221c22182214221422102210220c220c220c220c220842108421084210842108411044110441104411044110441104411044110441104411000000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card21_ok:Card.ok 21 profiles card21=true:=by decide +kernel
def card22:Card:=⟨515,1816,1959,1026567,mblocks 22 1816 row22 0x2851138481487224461245214451144c1084110460c8310c4310c480c8a1840c2524224c223422282224221c221822182214221422102210220c220c220c220c220c2208421084210842108421044110441104411044110441104411044110441104411044110000000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card22_ok:Card.ok 22 profiles card22=true:=by decide +kernel
def card23:Card:=⟨515,1855,2022,1026567,mblocks 23 1855 row23 0x50400a1444e1204612449148511445130421044118320c4310c431243234818510309c90891088c088a088808870886088608850884088408840883088308830883088308821084210842108421044110441104411044110441104411044110441100000000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card23_ok:Card.ok 23 profiles card23=true:=by decide +kernel
def card24:Card:=⟨515,1890,2085,1026567,mblocks 24 1890 row24 0x584015288c1344711848114451144512c4210460c8310c4311c40cc3120323481840c2644d2881c61440c2a4422302228222022182214221022102210220c220c220c220c220c2208421084210842104411044110441104411044110441104411044110000000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card24_ok:Card.ok 24 profiles card24=true:=by decide +kernel
def card25:Card:=⟨515,1929,2148,1026567,mblocks 25 1929 row25 0x3c4c1444a1304a11c461204511c5214441104410c4310c43158610340c5424610309942c81851030a0f088b08890888088608850884088408840883088308830883088308821084210842104411044110441104411044110441100000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card25_ok:Card.ok 25 profiles card25=true:=by decide +kernel
def card26:Card:=⟨515,1968,2211,1026567,mblocks 26 1968 row26 0x30401128912491248e12848118461205214441104410c4310c4313481840c26602238222c2224221c22182214221022102210220c220c220c220c2208421084210842104411044110441104411044110441104411000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card26_ok:Card.ok 26 profiles card26=true:=by decide +kernel
def card27:Card:=⟨515,2008,2273,1026567,mblocks 27 2008 row27 0x304010248e128471204e1886114471485114441104310c4310c431607102444222c2224221c22182214221022102210220c220c220c220842108421084110441104411044110441104411044110000000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card27_ok:Card.ok 27 profiles card27=true:=by decide +kernel
def card28:Card:=⟨515,2048,2336,1026567,mblocks 28 2048 row28 0x4c4141030532c9513c92384a11c4611445114441104310c4310c43124408cf088a088808870886088508840884088308830883088210842108421084210441104411044110441104411044110000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card28_ok:Card.ok 28 profiles card28=true:=by decide +kernel
def card29:Card:=⟨515,2088,2398,1026567,mblocks 29 2088 row29 0x6c40132c941244811c4d188c188c1885114441104310c4310c5314330c470891088a08880886088508840884088308830883088210842108421084110441104411044110441104411044110000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card29_ok:Card.ok 29 profiles card29=true:=by decide +kernel
def card30:Card:=⟨515,2131,2460,1026567,mblocks 30 2131 row30 0x1513c4f102c4e1204811c461306214451104410c4310c4310c4a0891088a08880886088508850884088210c220c220842108421084210441104411044110441104411000000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card30_ok:Card.ok 30 profiles card30=true:=by decide +kernel
def card31:Card:=⟨515,2171,2522,1026567,mblocks 31 2171 row31 0x3c573880e12c541204811c4711c50188b18851145310841104310c4310c43128222822202218221422084408830883088210842108421044110441104411044110000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card31_ok:Card.ok 31 profiles card31=true:=by decide +kernel
def card32:Card:=⟨515,2214,2584,1026567,mblocks 32 2214 row32 0x68b250a26492204711c4b188511452108410c4310c4313071440d49088a08850884088408830882108421084110441104411044110000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card32_ok:Card.ok 32 profiles card32=true:=by decide +kernel
def card33:Card:=⟨515,2255,2646,1026567,mblocks 33 2255 row33 0x17160b2284811c4612052205214441104311c40cc311c40cce088b08850884088408821084210842108421044110441104411000000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card33_ok:Card.ok 33 profiles card33=true:=by decide +kernel
def card34:Card:=⟨515,2299,2708,1026567,mblocks 34 2299 row34 0x1710304b1284811c4e18861144814851344224320c43110320c5a1433382228221c2208421084210842104411044110441100000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card34_ok:Card.ok 34 profiles card34=true:=by decide +kernel
def card35:Card:=⟨515,2340,2770,1026567,mblocks 35 2340 row35 0x1017c4a12046134622052205210490c8310c450c8311832802228221c220842108421084110441104411044110000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card35_ok:Card.ok 35 profiles card35=true:=by decide +kernel
def card36:Card:=⟨515,2385,2832,1026567,mblocks 36 2385 row36 0x211505012c542888134622052104410c440c83148322c221822084210841104411044110000000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card36_ok:Card.ok 36 profiles card36=true:=by decide +kernel
def card37:Card:=⟨536,2425,2894,1018320,mblocks 37 2425 row37 0x5c4f1284f1c8e1c9118861104410c470c83160322c220c220c220842108421044110441100000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card37_ok:Card.ok 37 profiles card37=true:=by decide +kernel
def card38:Card:=⟨536,2470,2955,999480,mblocks 38 2470 row38 0x1614c624052184411c320c4317032084b24230c220c22084210842104411044110000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card38_ok:Card.ok 38 profiles card38=true:=by decide +kernel
def card39:Card:=⟨536,2509,3017,971337,mblocks 39 2509 row39 0x58531890148611c320c4a0c8f0c8b24230c220c220842108411044110000000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card39_ok:Card.ok 39 profiles card39=true:=by decide +kernel
def card40:Card:=⟨536,2553,3078,932375,mblocks 40 2553 row40 0x58461405218470c83128322822084308821084110441100000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card40_ok:Card.ok 40 profiles card40=true:=by decide +kernel
def card41:Card:=⟨564,2590,3140,883752,mblocks 41 2590 row41 0x584613c5214470c83128323c2228908c21044110441100000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card41_ok:Card.ok 41 profiles card41=true:=by decide +kernel
def card42:Card:=⟨564,2633,3201,824880,mblocks 42 2633 row42 0x544411c3214321850cc312422084210841104411000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card42_ok:Card.ok 42 profiles card42=true:=by decide +kernel
def card43:Card:=⟨564,2668,3263,757471,mblocks 43 2668 row43 0x29100000544510c40210842100000⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card43_ok:Card.ok 43 profiles card43=true:=by decide +kernel
def card44:Card:=⟨591,2711,3324,679099,mblocks 44 2711 row44 0x29102c441444410842100⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card44_ok:Card.ok 44 profiles card44=true:=by decide +kernel
def card45:Card:=⟨591,2746,3385,591680,mblocks 45 2746 row45 0xaca21c4414442100⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card45_ok:Card.ok 45 profiles card45=true:=by decide +kernel
def card46:Card:=⟨746,2786,3447,493371,mblocks 46 2786 row46 0xa8471104210⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card46_ok:Card.ok 46 profiles card46=true:=by decide +kernel
def card47:Card:=⟨746,2820,3508,386414,mblocks 47 2820 row47 0xb49210411⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card47_ok:Card.ok 47 profiles card47=true:=by decide +kernel
def card48:Card:=⟨746,2860,3569,268836,mblocks 48 2860 row48 0xb87210411⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card48_ok:Card.ok 48 profiles card48=true:=by decide +kernel
def card49:Card:=⟨760,2893,3630,142149,mblocks 49 2893 row49 0xbea20c411⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card49_ok:Card.ok 49 profiles card49=true:=by decide +kernel
def card50:Card:=⟨1000,2931,3691,2000,mblocks 50 2931 row50 0xac431⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma card50_ok:Card.ok 50 profiles card50=true:=by decide +kernel
end Mnk.Cert
end
section
namespace Mnk.Cert
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def cards:ℕ→ Card
 | 2 => card2
 | 3 => card3
 | 4 => card4
 | 5 => card5
 | 6 => card6
 | 7 => card7
 | 8 => card8
 | 9 => card9
 | 10 => card10
 | 11 => card11
 | 12 => card12
 | 13 => card13
 | 14 => card14
 | 15 => card15
 | 16 => card16
 | 17 => card17
 | 18 => card18
 | 19 => card19
 | 20 => card20
 | 21 => card21
 | 22 => card22
 | 23 => card23
 | 24 => card24
 | 25 => card25
 | 26 => card26
 | 27 => card27
 | 28 => card28
 | 29 => card29
 | 30 => card30
 | 31 => card31
 | 32 => card32
 | 33 => card33
 | 34 => card34
 | 35 => card35
 | 36 => card36
 | 37 => card37
 | 38 => card38
 | 39 => card39
 | 40 => card40
 | 41 => card41
 | 42 => card42
 | 43 => card43
 | 44 => card44
 | 45 => card45
 | 46 => card46
 | 47 => card47
 | 48 => card48
 | 49 => card49
 | 50 => card50
 | _ => card2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma certificate50:Register profiles cards:=by
  constructor
  · intro x hx
    simp only [profiles,row1,List.mem_singleton] at hx
    subst x
    norm_num [grad,H]
  · intro d hd hd'
    interval_cases d
    · exact card2_ok
    · exact card3_ok
    · exact card4_ok
    · exact card5_ok
    · exact card6_ok
    · exact card7_ok
    · exact card8_ok
    · exact card9_ok
    · exact card10_ok
    · exact card11_ok
    · exact card12_ok
    · exact card13_ok
    · exact card14_ok
    · exact card15_ok
    · exact card16_ok
    · exact card17_ok
    · exact card18_ok
    · exact card19_ok
    · exact card20_ok
    · exact card21_ok
    · exact card22_ok
    · exact card23_ok
    · exact card24_ok
    · exact card25_ok
    · exact card26_ok
    · exact card27_ok
    · exact card28_ok
    · exact card29_ok
    · exact card30_ok
    · exact card31_ok
    · exact card32_ok
    · exact card33_ok
    · exact card34_ok
    · exact card35_ok
    · exact card36_ok
    · exact card37_ok
    · exact card38_ok
    · exact card39_ok
    · exact card40_ok
    · exact card41_ok
    · exact card42_ok
    · exact card43_ok
    · exact card44_ok
    · exact card45_ok
    · exact card46_ok
    · exact card47_ok
    · exact card48_ok
    · exact card49_ok
    · exact card50_ok
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma moment_bound50 {E:Cases} (g:Geometry E) (s:Spectral E cards)
    {d:ℕ} (hd:0< d) (hd':d≤50):Basic E d:=
  (exact_of_geometry g s certificate50 hd hd').basic
end Mnk.Cert
end
section
namespace Mnk.Cert
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan2:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan2_ok:Plan.ok 2 card2 plan2=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan3:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan3_ok:Plan.ok 3 card3 plan3=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan4:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan4_ok:Plan.ok 4 card4 plan4=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan5:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan5_ok:Plan.ok 5 card5 plan5=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan6:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan6_ok:Plan.ok 6 card6 plan6=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan7:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan7_ok:Plan.ok 7 card7 plan7=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan8:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan8_ok:Plan.ok 8 card8 plan8=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan9:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan9_ok:Plan.ok 9 card9 plan9=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan10:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan10_ok:Plan.ok 10 card10 plan10=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan11:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan11_ok:Plan.ok 11 card11 plan11=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan12:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan12_ok:Plan.ok 12 card12 plan12=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan13:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan13_ok:Plan.ok 13 card13 plan13=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan14:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan14_ok:Plan.ok 14 card14 plan14=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan15:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan15_ok:Plan.ok 15 card15 plan15=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan16:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan16_ok:Plan.ok 16 card16 plan16=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan17:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan17_ok:Plan.ok 17 card17 plan17=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan18:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan18_ok:Plan.ok 18 card18 plan18=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan19:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan19_ok:Plan.ok 19 card19 plan19=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan20:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan20_ok:Plan.ok 20 card20 plan20=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan21:Plan:=⟨0,0,0,[]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan21_ok:Plan.ok 21 card21 plan21=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan22:Plan:=⟨15,75,2528,[⟨114,76,159284⟩,⟨130,95,40377⟩,⟨148,115,10043⟩,⟨169,138,2623⟩,⟨193,163,660⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan22_ok:Plan.ok 22 card22 plan22=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan23:Plan:=⟨15,75,8170,[⟨114,76,239699⟩,⟨130,95,69415⟩,⟨148,115,19717⟩,⟨169,138,5881⟩,⟨193,163,1694⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan23_ok:Plan.ok 23 card23 plan23=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan24:Plan:=⟨16,75,6087,[⟨114,76,359879⟩,⟨130,95,91602⟩,⟨148,115,22848⟩,⟨169,138,6006⟩,⟨193,163,1520⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan24_ok:Plan.ok 24 card24 plan24=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan25:Plan:=⟨16,75,19574,[⟨114,76,539157⟩,⟨130,95,156744⟩,⟨148,115,44642⟩,⟨169,138,13402⟩,⟨193,163,3882⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan25_ok:Plan.ok 25 card25 plan25=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan26:Plan:=⟨17,75,14464,[⟨114,76,806144⟩,⟨130,95,205952⟩,⟨148,115,51502⟩,⟨169,138,13626⟩,⟨193,163,3466⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan26_ok:Plan.ok 26 card26 plan26=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan27:Plan:=⟨17,75,46322,[⟨114,76,1203122⟩,⟨130,95,351003⟩,⟨148,115,100214⟩,⟨169,138,30281⟩,⟨193,163,8820⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan27_ok:Plan.ok 27 card27 plan27=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan28:Plan:=⟨18,75,33989,[⟨114,76,1792505⟩,⟨130,95,459479⟩,⟨148,115,115171⟩,⟨169,138,30667⟩,⟨193,163,7845⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan28_ok:Plan.ok 28 card28 plan28=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan29:Plan:=⟨18,75,108452,[⟨114,76,2666330⟩,⟨130,95,780369⟩,⟨148,115,223304⟩,⟨169,138,67907⟩,⟨193,163,19892⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan29_ok:Plan.ok 29 card29 plan29=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan30:Plan:=⟨19,75,79082,[⟨114,76,3960176⟩,⟨130,95,1018223⟩,⟨148,115,255779⟩,⟨169,138,68538⟩,⟨193,163,17632⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan30_ok:Plan.ok 30 card30 plan30=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan31:Plan:=⟨19,75,251527,[⟨114,76,5873576⟩,⟨130,95,1724074⟩,⟨148,115,494381⟩,⟨169,138,151288⟩,⟨193,163,44566⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan31_ok:Plan.ok 31 card31 plan31=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan32:Plan:=⟨20,75,182398,[⟨114,76,8699907⟩,⟨130,95,2243148⟩,⟨148,115,564622⟩,⟨169,138,152241⟩,⟨193,163,39385⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan32_ok:Plan.ok 32 card32 plan32=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan33:Plan:=⟨20,75,578490,[⟨114,76,12870159⟩,⟨130,95,3787948⟩,⟨148,115,1088331⟩,⟨169,138,335112⟩,⟨193,163,99269⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan33_ok:Plan.ok 33 card33 plan33=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan34:Plan:=⟨21,75,417430,[⟨114,76,19016958⟩,⟨130,95,4915944⟩,⟨148,115,1239741⟩,⟨169,138,336336⟩,⟨193,163,87494⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan34_ok:Plan.ok 34 card34 plan34=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan35:Plan:=⟨21,75,1320578,[⟨114,76,28068162⟩,⟨130,95,8281623⟩,⟨148,115,2383811⟩,⟨169,138,738509⟩,⟨193,163,219980⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan35_ok:Plan.ok 35 card35 plan35=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan36:Plan:=⟨22,75,948677,[⟨114,76,41383617⟩,⟨130,95,10723523⟩,⟨148,115,2709183⟩,⟨169,138,739471⟩,⟨193,163,193428⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan36_ok:Plan.ok 36 card36 plan36=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan37:Plan:=⟨22,75,2994474,[⟨114,76,60954839⟩,⟨130,95,18026747⟩,⟨148,115,5197919⟩,⟨169,138,1620096⟩,⟨193,163,485236⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan37_ok:Plan.ok 37 card37 plan37=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan38:Plan:=⟨23,75,2142524,[⟨114,76,89696419⟩,⟨130,95,23294788⟩,⟨148,115,5895162⟩,⟨169,138,1618799⟩,⟨193,163,425762⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan38_ok:Plan.ok 38 card38 plan38=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan39:Plan:=⟨23,75,6749139,[⟨114,76,131871054⟩,⟨130,95,39084309⟩,⟨148,115,11288400⟩,⟨169,138,3539535⟩,⟨193,163,1065927⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan39_ok:Plan.ok 39 card39 plan39=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan40:Plan:=⟨24,75,4811308,[⟨114,76,193709146⟩,⟨130,95,50413722⟩,⟨148,115,12778693⟩,⟨169,138,3530004⟩,⟨193,163,933492⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan40_ok:Plan.ok 40 card40 plan40=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan41:Plan:=⟨24,75,15128332,[⟨114,76,284311571⟩,⟨130,95,84437526⟩,⟨148,115,24425878⟩,⟨169,138,7704519⟩,⟨193,163,2332821⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan41_ok:Plan.ok 41 card41 plan41=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan42:Plan:=⟨25,76,10748636,[⟨114,76,416964402⟩,⟨130,95,108732743⟩,⟨148,115,27603733⟩,⟨169,138,7670585⟩,⟨193,163,2039445⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan42_ok:Plan.ok 42 card42 plan42=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan43:Plan:=⟨25,76,33741115,[⟨114,76,611052661⟩,⟨130,95,181827104⟩,⟨148,115,52677981⟩,⟨169,138,16714270⟩,⟨193,163,5088213⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan43_ok:Plan.ok 43 card43 plan43=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan44:Plan:=⟨26,76,23899555,[⟨114,76,894844751⟩,⟨130,95,233789926⟩,⟨148,115,59439612⟩,⟨169,138,16614647⟩,⟨193,163,4441307⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan44_ok:Plan.ok 44 card44 plan44=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan45:Plan:=⟨26,76,74909616,[⟨114,76,1309541933⟩,⟨130,95,390386832⟩,⟨148,115,113265078⟩,⟨169,138,36149387⟩,⟨193,163,11063936⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan45_ok:Plan.ok 45 card45 plan45=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan46:Plan:=⟨27,77,52910526,[⟨114,76,1915165067⟩,⟨130,95,501256862⟩,⟨148,115,127623094⟩,⟨169,138,35882576⟩,⟨193,163,9643375⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan46_ok:Plan.ok 46 card46 plan46=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan47:Plan:=⟨27,77,165610145,[⟨114,76,2799108679⟩,⟨130,95,835897275⟩,⟨148,115,249448260⟩,⟨169,138,77964828⟩,⟨193,163,23989902⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan47_ok:Plan.ok 47 card47 plan47=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan48:Plan:=⟨28,77,116670045,[⟨114,76,4088566003⟩,⟨130,95,1071926351⟩,⟨148,115,273294834⟩,⟨169,138,77287878⟩,⟨193,163,20882058⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan48_ok:Plan.ok 48 card48 plan48=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan49:Plan:=⟨28,78,364711995,[⟨114,76,5968569752⟩,⟨130,95,1785363365⟩,⟨148,115,558778056⟩,⟨169,138,167717992⟩,⟨193,163,51882591⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan49_ok:Plan.ok 49 card49 plan49=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plan50:Plan:=⟨29,78,256314845,[⟨114,76,8708177040⟩,⟨130,95,2286802497⟩,⟨148,115,583812991⟩,⟨169,138,166060848⟩,⟨193,163,45106324⟩]⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma plan50_ok:Plan.ok 50 card50 plan50=true:=by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def plans:ℕ→ Plan
 | 2 => plan2
 | 3 => plan3
 | 4 => plan4
 | 5 => plan5
 | 6 => plan6
 | 7 => plan7
 | 8 => plan8
 | 9 => plan9
 | 10 => plan10
 | 11 => plan11
 | 12 => plan12
 | 13 => plan13
 | 14 => plan14
 | 15 => plan15
 | 16 => plan16
 | 17 => plan17
 | 18 => plan18
 | 19 => plan19
 | 20 => plan20
 | 21 => plan21
 | 22 => plan22
 | 23 => plan23
 | 24 => plan24
 | 25 => plan25
 | 26 => plan26
 | 27 => plan27
 | 28 => plan28
 | 29 => plan29
 | 30 => plan30
 | 31 => plan31
 | 32 => plan32
 | 33 => plan33
 | 34 => plan34
 | 35 => plan35
 | 36 => plan36
 | 37 => plan37
 | 38 => plan38
 | 39 => plan39
 | 40 => plan40
 | 41 => plan41
 | 42 => plan42
 | 43 => plan43
 | 44 => plan44
 | 45 => plan45
 | 46 => plan46
 | 47 => plan47
 | 48 => plan48
 | 49 => plan49
 | 50 => plan50
 | _ => plan2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma spectralCertificate: ∀ d,1< d→ d≤50→(plans d).ok d (cards d)=true:=by
  intro d hd hd'
  interval_cases d
  · exact plan2_ok
  · exact plan3_ok
  · exact plan4_ok
  · exact plan5_ok
  · exact plan6_ok
  · exact plan7_ok
  · exact plan8_ok
  · exact plan9_ok
  · exact plan10_ok
  · exact plan11_ok
  · exact plan12_ok
  · exact plan13_ok
  · exact plan14_ok
  · exact plan15_ok
  · exact plan16_ok
  · exact plan17_ok
  · exact plan18_ok
  · exact plan19_ok
  · exact plan20_ok
  · exact plan21_ok
  · exact plan22_ok
  · exact plan23_ok
  · exact plan24_ok
  · exact plan25_ok
  · exact plan26_ok
  · exact plan27_ok
  · exact plan28_ok
  · exact plan29_ok
  · exact plan30_ok
  · exact plan31_ok
  · exact plan32_ok
  · exact plan33_ok
  · exact plan34_ok
  · exact plan35_ok
  · exact plan36_ok
  · exact plan37_ok
  · exact plan38_ok
  · exact plan39_ok
  · exact plan40_ok
  · exact plan41_ok
  · exact plan42_ok
  · exact plan43_ok
  · exact plan44_ok
  · exact plan45_ok
  · exact plan46_ok
  · exact plan47_ok
  · exact plan48_ok
  · exact plan49_ok
  · exact plan50_ok
end Mnk.Cert
end
section
open Finset Matrix MeasureTheory
namespace Mnk
noncomputable section
variable {n:ℕ}
lemma sq_par (A:Mat n) (x y:Vec n):
    squared (A *ᵥ (x-y))+squared (A *ᵥ (x+y)) =
    2*squared (A *ᵥ x)+2*squared (A *ᵥ y):=by
  simp only [squared,mulVec_add,mulVec_sub,Pi.add_apply,Pi.sub_apply,Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)
lemma qpar (A:Mat n) (x y:Vec n):
    q A y+q A (x+x-y)≤2*q A x+2*q A (x-y):=by
  have h:(q A y+q A (x+x-y))/2 - q A x≤ q A (x-y):=by
    apply le_q
    intro v hv
    have h':(q A y+q A (x+x-y))/2 - squared (A *ᵥ (x-y-v))≤ q A x:=by
      apply le_q
      intro z hz
      have hp:=sq_par A (x-z) (x-y-v)
      rw [show x-z-(x-y-v)=y-(z-v) by abel,
          show x-z+(x-y-v)=x+x-y-(z+v) by abel] at hp
      linarith [q_le A y (hz.sub hv),q_le A (x+x-y) (hz.add hv)]
    linarith
  linarith
lemma Qpar (A:Mat n) (x y:Tor n):
    Q A y+Q A (x+x-y)≤2*Q A x+2*Q A (x-y):=by
  obtain ⟨x,rfl⟩:=quotient_circle.surjective x
  obtain ⟨y,rfl⟩:=quotient_circle.surjective y
  simp only [← circle_add,← circle_sub,Q_circle]
  exact qpar A x y
lemma integral_double {f:Tor n→ℝ} (hf:Continuous f):
    (∫ x,f (x+x) ∂μ n) = ∫ x,f x ∂μ n:=by
  have hm:=Measure.measurePreserving_zsmul (μ n) (by decide:(2:ℤ)≠0)
  have hi:=integral_map (μ:=μ n) hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hm.map_eq] at hi
  simpa [two_zsmul] using hi.symm
lemma tor_integrable {f:Tor n→ℝ} (hf:Continuous f):Integrable f (μ n):=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma Q_le_three_M (A:Mat n) (y:Tor n):Q A y≤3*M A:=by
  have hs:Continuous (fun x:Tor n => Q A (x-y)):=
    (cont_Q A).comp (continuous_id.sub continuous_const)
  have hsd:Continuous (fun x:Tor n => Q A (x+x-y)):=
    hs.comp (continuous_id.add continuous_id)
  have h₁:Integrable (fun _:Tor n => Q A y) (μ n):=integrable_const _
  have h₂:=tor_integrable hsd
  have h₃:=(Q_integrable A).const_mul (2:ℝ)
  have h₄:=(tor_integrable hs).const_mul (2:ℝ)
  have hi:=integral_mono (h₁.add h₂) (h₃.add h₄) (fun x => Qpar A x y)
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_add h₃ h₄,integral_const_mul,
    integral_double hs,integral_sub_right_eq_self (Q A) y,integral_const,
    probReal_univ,one_smul] at hi
  unfold M
  linarith
def StableMom (n:ℕ):Prop:=
  ∀ A:Mat n,Stable A→(n:ℝ)/12≤ M A→ Cubic A
lemma stableCover_of_stableMom (h:StableMom n):StableCover n:=by
  intro A hA b hb
  have hd:A.det≠0:=fun he => by simpa [he] using hA.1
  have hm:(n:ℝ)/4≤ q A (A⁻¹ *ᵥ b):=by
    apply le_q
    intro z hz
    rw [mulVec_sub,mulVec_mulVec,mul_nonsing_inv _ (IsUnit.mk0 _ hd),one_mulVec]
    exact hb _ hz
  have hs:=Q_le_three_M A (circle (A⁻¹ *ᵥ b))
  rw [Q_circle] at hs
  exact h A hA (by linarith)
lemma product50_of_moments (ho: ∀ n,1≤ n→ n≤50→ OrbitStability n)
    (hc: ∀ n,1≤ n→ n≤50→ StableMom n):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_geometric_inputs ho (fun n hn hn' => stableCover_of_stableMom (hc n hn hn'))
end
end Mnk
end
section
open Matrix
namespace Mnk
open Cert
noncomputable section
variable {n:ℕ}
def dual (A:Mat n):Mat n:=(A⁻¹)ᵀ
def short (A:Mat n):ℝ:=
  sInf {r | ∃ z:Vec n,ZVec z∧z≠0∧squared (A *ᵥ z)=r}
def stableCases:Cases:=fun d c u e =>
  ∃ A:Mat d,Stable A∧c=short (dual A)∧u=d - 12*M A∧(e↔Cubic A)
lemma moments50 (g:Geometry stableCases) (hH:Hermite stableCases)
    (hf:Smooth stableCases) (ha:SlabBound) (hb:TailBound)
    (d:ℕ) (hd:0< d) (hd':d≤50):StableMom d:=by
  have s:=spectral_of_plan spectralCertificate hH hf ha hb
  have h:=moment_bound50 g s hd hd'
  intro A hA hm
  exact (h _ _ (Cubic A) ⟨A,hA,rfl,rfl,Iff.rfl⟩).2 (by linarith)
lemma product50_of_kernel_certificate
    (ho: ∀ n,1≤ n→ n≤50→ OrbitStability n)
    (g:Geometry stableCases) (hH:Hermite stableCases)
    (hf:Smooth stableCases) (ha:SlabBound) (hb:TailBound):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_moments ho (moments50 g hH hf ha hb)
end
end Mnk
end
section
open Finset Real
open scoped RealInnerProductSpace
namespace Mnk
variable {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma pairEnergy (S:Finset ι) (f:ι→ E):
    ∑ i∈S,∑ j∈S,dist (f i) (f j)^2 =
      2*(S.card:ℝ)*(∑ i∈S,‖f i‖^2) - 2*‖∑ i∈S,f i‖^2:=by
  simp_rw [dist_eq_norm,norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
  ring
lemma pairPacking (S:Finset ι) (f:ι→ E) (x:E) (ρ:ℝ) (hp:0< ρ)
    (h: ∀ i∈S,∀ j∈S,i≠ j→ ρ≤ dist (f i) (f j)^2):
    (∑ i∈S,(ρ - 2*dist x (f i)^2))≤ ρ:=by
  classical
  by_cases hS:S.Nonempty
  · let g:=fun i => x - f i
    have h1:(S.card:ℝ)*((S.card:ℝ)*ρ-ρ) ≤ ∑ i∈S,∑ j∈S,dist (g i) (g j)^2:=by
      calc
        _ = ∑ _i∈S,((S.card:ℝ)*ρ-ρ):=by rw [sum_const,nsmul_eq_mul]
        _≤ _:=by
          refine sum_le_sum (fun i hi => ?_)
          calc
            _ = ∑ j∈S,(ρ - if i=j then ρ else 0):=by
              rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hi]
            _≤ _:=by
              refine sum_le_sum (fun j hj => ?_)
              by_cases he:i=j
              · simp [he]
              · rw [if_neg he,sub_zero]
                have hh:=h i hi j hj he
                rw [dist_eq_norm] at hh ⊢
                rw [show g i-g j=f j-f i by unfold g; abel,norm_sub_rev]
                exact hh
    rw [pairEnergy] at h1
    have hpS:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr hS
    apply (mul_le_mul_iff_right₀ hpS).mp
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    simp only [dist_eq_norm]
    change _*(_*ρ - 2 * ∑ i∈S,‖g i‖^2)≤ _
    nlinarith only [h1,sq_nonneg ‖∑ i∈S,g i‖]
  · simpa [not_nonempty_iff_eq_empty.mp hS] using hp.le
lemma packing (S:Finset ι) (f:ι→ E) (x:E) (ρ:ℝ) (hp:0< ρ)
    (h: ∀ i∈S,∀ j∈S,i≠ j→ ρ≤ dist (f i) (f j)^2):
    (∑ i∈S,max (ρ - 2*dist x (f i)^2) 0)≤ ρ:=by
  classical
  let p:=fun i => 0≤ ρ - 2*dist x (f i)^2
  have hs:=pairPacking (S.filter p) f x ρ hp
    (fun i hi j hj => h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1)
  rw [sum_filter] at hs
  convert hs using 1
  exact sum_congr rfl (fun i _ => by simp [max_def]; split <;> split <;> linarith)
end Mnk
end
section
open MeasureTheory Matrix Finset Real Metric Set Filter Topology
open scoped ENNReal
namespace Mnk
variable {n:ℕ}
lemma det_abs_ne {A:Mat n} (h: |A.det| = 1):A.det≠0:=by
  intro hz
  simp [hz] at h
lemma eImage_injective {A:Mat n} (h:A.det≠0):Function.Injective (eImage A):=
  (WithLp.toLp_injective 2).comp (Matrix.mulVec_injective_of_isUnit
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)))
lemma eImage_preserving {A:Mat n} (h: |A.det| = 1):
    MeasurePreserving (eImage A) volume volume:=by
  refine (PiLp.volume_preserving_toLp (Fin n)).comp
    (show MeasurePreserving A.toLin' volume volume from ⟨?_,?_⟩)
  · exact (continuous_const.matrix_mulVec continuous_id).measurable
  · rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (det_abs_ne h),abs_inv,h,inv_one,
      ENNReal.ofReal_one,one_smul]
noncomputable section
abbrev stdLat (n:ℕ):=Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
abbrev dom (n:ℕ):=ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))
lemma stdLat_integer (g:stdLat n):ZVec (g:Vec n):=by
  intro i
  have h:=ZSpan.repr_floor_apply (Pi.basisFun ℝ (Fin n)) (g:Vec n) i
  rw [ZSpan.floor_eq_self_of_mem _ _ g.property,Pi.basisFun_repr] at h
  exact ⟨_,h⟩
lemma volume_dom (n:ℕ):volume (dom n)=1:=by
  rw [dom,ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp
lemma density_bound {A:Mat n} (hA: |A.det| = 1)
    {f:Euc n→ℝ} (hf:Integrable f volume) {c:ℝ} (hc:0≤ c)
    (h: ∀ x:Vec n,∀ S:Finset (stdLat n),∑ g∈S,f (eImage A ((g:Vec n)+x))≤ c):
    (∫ x,f x)≤ c:=by
  have hp:=eImage_preserving hA
  have hi:Integrable (fun x => f (eImage A x)) volume:=(hp.integrable_comp hf.1).mpr hf
  let _:VAddInvariantMeasure (stdLat n) (Vec n) volume:=
    inferInstanceAs (VAddInvariantMeasure (stdLat n).toAddSubgroup (Vec n) volume)
  have hdom:IsAddFundamentalDomain (stdLat n) (dom n) volume:=
    ZSpan.isAddFundamentalDomain _ _
  rw [← hp.integral_comp (hp.measurable.measurableEmbedding
    (eImage_injective (det_abs_ne hA))) f,hdom.integral_eq_tsum'' _ hi]
  refine tsum_le_of_sum_le' hc ?_
  intro S
  have hj: ∀ g∈S,Integrable (fun x => f (eImage A (g +ᵥ x))) (volume.restrict (dom n)):=
    fun g _ => (hi.comp_add_left (g:Vec n)).integrableOn
  rw [← integral_finsetSum S hj]
  calc
    _ ≤ ∫ _x:Vec n in dom n,c:=
      integral_mono (integrable_finsetSum _ hj)
        (integrableOn_const (by rw [volume_dom]; exact ENNReal.one_ne_top)) (fun x => h x S)
    _=c:=by rw [setIntegral_const,measureReal_def,volume_dom,ENNReal.toReal_one,one_smul]
lemma short_nonneg (A:Mat n):0≤ short A:=by
  unfold short
  by_cases hb:{r:ℝ | ∃ z:Vec n,ZVec z∧z≠0∧squared (A *ᵥ z)=r}.Nonempty
  · refine le_csInf hb ?_
    rintro r ⟨z,_,_,rfl⟩
    exact sq_nonnegative _
  · simp [Set.not_nonempty_iff_eq_empty.mp hb]
lemma short_le (A:Mat n) {z:Vec n} (hz:ZVec z) (hne:z≠0):
    short A≤ squared (A *ᵥ z):=by
  refine csInf_le ?_ ⟨z,hz,hne,rfl⟩
  refine ⟨0,?_⟩
  rintro r ⟨x,_,_,rfl⟩
  exact sq_nonnegative _
lemma lattice_pack {A:Mat n} (hA: |A.det| = 1) (hc:0< short A):
    (∫ x:Euc n,max (short A - 2*‖x‖^2) 0)≤ short A:=by
  refine density_bound hA ?_ hc.le ?_
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (.of_support_subset_isCompact (isCompact_closedBall 0 (√(short A))) ?_)
    intro x hx
    simp only [Function.mem_support,ne_eq] at hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by
      by_contra! h
      exact hx (max_eq_right (by linarith)))
  · intro x S
    have sep: ∀ g∈S,∀ k∈S,g≠ k→ short A≤ dist
        (eImage A (g:Vec n)) (eImage A (k:Vec n))^2:=by
      intro g _ k _ h
      rw [sq_dist_iff]
      exact short_le A ((stdLat_integer g).sub (stdLat_integer k)) (sub_ne_zero.mpr
        (fun h' => h (Subtype.ext h')))
    have h:=packing S (fun g => eImage A (g:Vec n)) (-(eImage A x)) (short A) hc sep
    apply le_trans _ h
    refine sum_le_sum fun g _ => le_of_eq ?_
    rw [dist_comm,dist_eq_norm,sub_neg_eq_add]
    simp [eImage,Matrix.mulVec_add,WithLp.toLp_add]
end
end Mnk
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {J:Type*} [Fintype J] [DecidableEq J]
structure Link (A:Mat n) (B:Mat r) (C:Mat s) (W:Matrix (Fin r) (Fin s) ℝ) where
  U:Matrix (Fin n) (Fin r ⊕ Fin s) ℝ
  uni:Uni U
  gram:(A*U)ᵀ*(A*U)=(upper B C W)ᵀ*upper B C W
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
lemma Link.card (h:Link A B C W):r+s=n:=by simpa using h.uni.eq.symm
lemma Link.det (h:Link A B C W):A.det^2=B.det^2*C.det^2:=by
  have he:vol (A*h.U)=vol (upper B C W):=congrArg Matrix.det h.gram
  rwa [h.uni.vol,vol_sq,vol_sq,upper,Matrix.det_fromBlocks_zero₂₁,mul_pow] at he
lemma Link.invert (h:Link A B C W) (ha:A.det≠0):B.det≠0∧C.det≠0:=by
  have he:=(h.det.symm.trans_ne (pow_ne_zero 2 ha))
  exact ⟨fun hb => he (by simp [hb]),fun hc => he (by simp [hc])⟩
lemma sq_gram {P:Matrix (Fin n) J ℝ} (x:J→ℝ):
    squared (P *ᵥ x)=x ⬝ᵥ (Pᵀ*P) *ᵥ x:=by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp only [squared,sq,dotProduct]
lemma Link.sq (h:Link A B C W) (x:Vec r) (y:Vec s):
    squared (A *ᵥ h.U *ᵥ (Sum.elim x y)) =
    squared (B *ᵥ x+W *ᵥ y)+squared (C *ᵥ y):=by
  rw [Matrix.mulVec_mulVec,sq_gram,h.gram,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose,upper,Matrix.fromBlocks_mulVec]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.zero_mulVec,
    zero_add,squared,_root_.sq]
  rfl
lemma link_of_split (ha:A.det≠0)
    {P:Matrix (Fin n) (Fin r) ℝ} {Q:Matrix (Fin n) (Fin s) ℝ}
    (hu:Uni (P.fromCols Q)):
    ∃ (B:Mat r) (C:Mat s) (W:Matrix (Fin r) (Fin s) ℝ) (h:Link A B C W),
      h.U=P.fromCols Q∧Bᵀ*B=(A*P)ᵀ*(A*P):=by
  obtain ⟨B,C,W,hb,_,hg⟩:=qr (((full_sq _).mpr ha).mul hu.full.head) (A*Q)
  rw [← Matrix.mul_fromCols] at hg
  exact ⟨B,C,W,⟨_,hu,hg.symm⟩,rfl,hb⟩
lemma split_pack (ha:A.det≠0) {Y:Matrix (Fin n) (Fin r) ℝ} (hy:Z Y) (hf:Full Y)
    (hr:r< n) (hs:r+s=n):
    ∃ (B:Mat r) (C:Mat s) (W:Matrix (Fin r) (Fin s) ℝ) (h:Link A B C W),
      Over Y (h.U.submatrix id Sum.inl)∧B.det^2≤ vol (A*Y):=by
  obtain ⟨P,Q,hu,ho,hg⟩:=saturated hy hf hr hs
  obtain ⟨B,C,W,h,he,hb⟩:=link_of_split ha hu
  refine ⟨B,C,W,h,?_,?_⟩
  · rw [he]; exact ho
  · rw [←vol_sq,vol,hb];exact hg A
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
abbrev Rows (n r:ℕ):=Fin r→ Fin n
abbrev Key (n:ℕ):=Σ r:ℕ,Rows n r→ℝ
def key (A:Mat n) (p:Pack n):Key n:=
  ⟨p.k,fun h => |minor (A*p.X) h|⟩
abbrev Mark (A:Mat n):=Set.range (key A)
def mark (A:Mat n) (p:Pack n):Mark A:=⟨key A p,p,rfl⟩
def rep {A:Mat n} (v:Mark A):Pack n:=v.2.choose
@[simp] lemma key_rep {A:Mat n} (v:Mark A):key A (rep v)=v.val:=v.2.choose_spec
@[simp] lemma mark_rep {A:Mat n} (v:Mark A):mark A (rep v)=v:=Subtype.ext (key_rep v)
@[simp] lemma key_rank (A:Mat n) (p:Pack n):(key A p).1=p.k:=rfl
lemma small_Z (c:ℝ):Set.Finite {x:ℝ | (∃ z:ℤ,x=z) ∧ |x| ≤ c}:=by
  apply ((Set.finite_Icc (-⌈c⌉) ⌈c⌉).image (fun z:ℤ => (z:ℝ))).subset
  rintro x ⟨⟨z,rfl⟩,hz⟩
  have hh:=hz.trans (Int.le_ceil _)
  exact ⟨z,abs_le.mp (by exact_mod_cast hh),rfl⟩
lemma finite_keys (A:Mat n) (ha:A.det≠0) (D: ∀ r,Rows n r→ℝ):
    Set.Finite {v:Mark A | ∀ h,|minor (A*(rep v).X) h| ≤ D (rep v).k h}:=by
  let b: ∀ r,Rows n r→ℝ:=fun r h =>
    ∑ g:Rows n r,|∏ j,A⁻¹ (h j) (g j)| * D r g
  let Q:=fun r => {y:Rows n r→ℝ | ∀ h,(∃ z:ℤ,y h=z) ∧ |y h| ≤ b r h}
  have hQ (r:ℕ):(Q r).Finite:=Set.Finite.pi' (fun h => small_Z (b r h))
  let f: ∀ r,(Rows n r→ℝ)→ Key n:=fun r y =>
    ⟨r,fun h => |∑ g:Rows n r,(∏ j,A (h j) (g j))*y g|⟩
  have hf:Set.Finite (⋃ r∈Set.Iic n,f r '' Q r):=
    (Set.finite_Iic n).biUnion (fun r _ => (hQ r).image (f r))
  apply Set.Finite.of_injOn (f:=Subtype.val) _ Subtype.val_injective.injOn hf
  intro v hv
  let p:=rep v
  have hq:minor p.X∈Q p.k:=by
    intro h
    refine ⟨(p.z.cut h id).det,?_⟩
    have he:minor p.X h =
        ∑ g:Rows n p.k,(∏ j,A⁻¹ (h j) (g j))*minor (A*p.X) g:=by
      rw [← minor_mul,← Matrix.mul_assoc,Matrix.nonsing_inv_mul A (IsUnit.mk0 _ ha),Matrix.one_mul]
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro g _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv g) (abs_nonneg _)
  refine Set.mem_iUnion.mpr ⟨p.k,Set.mem_iUnion.mpr ⟨p.le,?_⟩⟩
  refine ⟨minor p.X,hq,?_⟩
  exact (show f p.k (minor p.X)=key A p from
    congrArg (Sigma.mk p.k) (funext (fun h => congrArg abs (minor_mul A p.X h).symm))).trans (key_rep v)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
lemma first_int (hn:0< n): ∃ z:Vec n,ZVec z∧z≠0:=by
  let i:Fin n:=⟨0,hn⟩
  exact ⟨fun _ => 1,fun _ => ⟨1,by simp⟩,fun he => one_ne_zero (congrFun he i)⟩
lemma short_ge (hn:0< n) (A:Mat n) {m:ℝ}
    (h: ∀ z:Vec n,ZVec z→ z≠0→ m≤ squared (A *ᵥ z)):m≤ short A:=by
  obtain ⟨z,hz,hnz⟩:=first_int hn
  refine le_csInf ⟨_,z,hz,hnz,rfl⟩ ?_
  rintro x ⟨y,hy,hy',rfl⟩
  exact h y hy hy'
lemma sq_coord (x:Vec n) (i:Fin n): |x i| ≤ Real.sqrt (squared x):=
  Real.le_sqrt_of_sq_le (by
    rw [sq_abs]
    exact Finset.single_le_sum (f:=fun i => x i^2) (fun _ _ => sq_nonneg _) (mem_univ i))
lemma short_finite {A:Mat n} (ha:A.det≠0) (m:ℝ):
    Set.Finite {z:Vec n | ZVec z∧z≠0∧squared (A *ᵥ z)≤ m}:=by
  let b:Fin n→ℝ:=fun i => ∑ j,|A⁻¹ i j| * Real.sqrt m
  refine (Set.Finite.pi' (fun i => small_Z (b i))).subset ?_
  rintro z ⟨hz,_,hm⟩ i
  refine ⟨hz i,?_⟩
  have he:z i = ∑ j,A⁻¹ i j*(A *ᵥ z) j:=by
    change z i=(A⁻¹ *ᵥ A *ᵥ z) i
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.one_mulVec]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((sq_coord _ j).trans (Real.sqrt_le_sqrt hm)) (abs_nonneg _)
lemma shortest (hn:0< n) {A:Mat n} (ha:A.det≠0):
    ∃ z:Vec n,ZVec z∧z≠0∧short A=squared (A *ᵥ z):=by
  obtain ⟨b,hb,hb'⟩:=first_int hn
  obtain ⟨z,⟨hz,hz',hm⟩,hl⟩:=Set.exists_min_image _ (fun v => squared (A *ᵥ v))
    (short_finite ha (squared (A *ᵥ b))) ⟨b,hb,hb',le_rfl⟩
  refine ⟨z,hz,hz',le_antisymm (short_le A hz hz') (short_ge hn _ ?_)⟩
  intro y hy hy'
  exact (le_total (squared (A *ᵥ y)) (squared (A *ᵥ b))).elim
    (fun h => hl y ⟨hy,hy',h⟩) hm.trans
lemma short_pos (hn:0< n) {A:Mat n} (ha:A.det≠0):0< short A:=by
  obtain ⟨z,_,hz,he⟩:=shortest hn ha
  rw [he]
  by_contra! h
  have hu:A *ᵥ z=0:=by
    ext i
    have hi:=sq_coord (A *ᵥ z) i
    rw [Real.sqrt_eq_zero_of_nonpos h] at hi
    exact abs_nonpos_iff.mp hi
  exact hz (((full_sq _).mpr ha) (hu.trans (Matrix.mulVec_zero _).symm))
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
abbrev vecCol (v:Vec n):Matrix (Fin n) (Fin 1) ℝ:=Matrix.of fun i _ => v i
lemma col_mul (A:Mat n) (v:Vec n):A*vecCol v=vecCol (A *ᵥ v):=by
  ext i j; rfl
lemma col_vol (v:Vec n):vol (vecCol v)=squared v:=by
  simp [vol,vecCol,Matrix.det_fin_one,Matrix.mul_apply,squared,_root_.sq]
lemma col_full {v:Vec n} (hv:v≠0):Full (vecCol v):=by
  rw [full_pos,col_vol]
  by_contra! h
  apply hv
  ext i
  have hi:=sq_coord v i
  rw [Real.sqrt_eq_zero_of_nonpos h] at hi
  exact abs_nonpos_iff.mp hi
lemma Link.zact (h:Link A B C W) {x:Vec r} {y:Vec s} (hx:ZVec x) (hy:ZVec y):
    ZVec (h.U *ᵥ Sum.elim x y):=by
  intro i
  choose a ha using h.uni.z i
  have hv: ∀ j,∃ z:ℤ,Sum.elim x y j=z:=by
    rintro (j|j)
    · exact hx j
    · exact hy j
  choose b hb using hv
  exact ⟨∑ j,a j*b j,by simp [Matrix.mulVec,dotProduct,ha,hb]⟩
lemma Link.length (h:Link A B C W) {x:Vec r} {y:Vec s} (hx:ZVec x) (hy:ZVec y)
    (hn:x≠0∨y≠0):
    short A≤ squared (B *ᵥ x+W *ᵥ y)+squared (C *ᵥ y):=by
  rw [← h.sq]
  apply short_le A (h.zact hx hy)
  intro he
  have he':=h.uni.full (he.trans (Matrix.mulVec_zero h.U).symm)
  exact hn.elim (fun h => h (funext fun i => congrFun he' (Sum.inl i)))
    (fun h => h (funext fun i => congrFun he' (Sum.inr i)))
lemma one_len (D:Mat 1) (x:Vec 1):squared (D *ᵥ x)=D.det^2*x 0^2:=by
  simp [squared,Matrix.mulVec,dotProduct,Matrix.det_fin_one,mul_pow]
lemma one_lt {D:Mat 1}:short D≤ D.det^2:=by
  have hz:ZVec (fun _:Fin 1 => 1):=fun _ => ⟨1,by simp⟩
  simpa [one_len] using short_le D hz (by simp [funext_iff])
lemma one_eq (D:Mat 1):short D=D.det^2:=by
  refine le_antisymm one_lt (short_ge (by decide) _ ?_)
  intro z hz hn
  obtain ⟨m,hm⟩:=hz 0
  have hm':m≠0:=by
    intro h
    apply hn
    ext i
    fin_cases i
    simpa [h] using hm
  have hi:(1:ℤ)≤ m^2:=by nlinarith [sq_pos_of_ne_zero hm']
  rw [one_len,hm]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hi)
lemma first_link (hs:0< s) (he:1+s=n) (ha:A.det≠0):
    ∃ (D:Mat 1) (C:Mat s) (V:Matrix (Fin 1) (Fin s) ℝ) (_:Link A D C V),
      D.det^2=short A:=by
  obtain ⟨z,hz,hn,hz'⟩:=shortest (by omega) ha
  obtain ⟨D,C,V,h,_,hl⟩:=split_pack ha (Y:=vecCol z) (fun i _ => hz i)
    (col_full hn) (by omega) he
  rw [col_mul,col_vol,← hz'] at hl
  refine ⟨D,C,V,h,le_antisymm hl ?_⟩
  have ht:ZVec (fun _:Fin 1 => 1):=fun _ => ⟨1,by simp⟩
  have hf:=h.length ht zzero (Or.inl (by simp [funext_iff]))
  rw [Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,one_len] at hf
  simpa [squared] using hf
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
lemma submod {A:Mat n} (ha:A.det≠0) (p q:Pack n) (hn: ¬ Over q.X p.X):
    ∃ u v:Pack n,u.k< p.k∧u.k+v.k=p.k+q.k ∧
      gram A u*gram A v≤ gram A p*gram A q:=by
  obtain ⟨B,T,ho,hh,ht⟩:=adapt p.X q.X p.z q.z q.full hn
  let U:=p.X*first T (bmat B)
  let V:=p.X*last T (bmat B)
  have hu:Full U:=by
    apply Full.head (Y:=V)
    rw [full_pos,rebasis_eq]
    exact (full_pos _).mp p.full
  have hz:Z U:=p.z.mul ((bmat_z B).cut _ _)
  have hz':Z V:=p.z.mul ((bmat_z B).cut _ _)
  obtain ⟨u,hu',hgu⟩:=convert_frame A U hz hu
  obtain ⟨v,hv',hgv⟩:=convert_frame A (q.X.fromCols V) (q.z.join hz') hh
  refine ⟨u,v,?_,?_,?_⟩
  · simpa [hu'] using ht
  · have hs:=head_plus_tail T
    rw [hu',hv',Fintype.card_sum,Fintype.card_fin]
    rw [Fintype.card_fin] at hs
    omega
  · rw [hgu,hgv,Matrix.mul_fromCols]
    have he:vol ((A*U).fromCols (A*V))=gram A p:=by
      unfold U V gram
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rebasis_eq]
    exact (gram_pair (A*V) (((full_sq _).mpr ha).mul q.full)
      (((full_sq _).mpr ha).mul hu) (ho.left A)).trans (by rw [he];exact le_rfl)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
def mu (x:Euc n):=(∑ i,x i)/(n:ℝ)
def dlog (x:Euc n) (i:Fin n):=x i - mu x
def scale (x:Euc n):Vec n:=fun i => exp (dlog x i)
def dil (A:Mat n) (x:Euc n):Mat n:=diagonal (scale x)*A
def fact (x:Euc n) (h:Rows n r):=exp (∑ j,dlog x (h j))
lemma dil_prod (hn:0< n) (x:Euc n): ∏ i,scale x i=1:=by
  have h:(n:ℝ)≠0:=by positivity
  unfold scale
  rw [← exp_sum]
  simp [dlog,Finset.sum_sub_distrib,mu,h,mul_div_cancel₀]
lemma dil_det (hn:0< n) (A:Mat n) (x:Euc n):(dil A x).det=A.det:=by
  rw [dil,det_mul,det_diagonal,dil_prod hn,one_mul]
lemma fact_cont (h:Rows n r):Continuous (fun x:Euc n => fact x h):=by
  unfold fact dlog mu; fun_prop
lemma scale_minor (A:Mat n) (x:Euc n) (U:Matrix (Fin n) (Fin r) ℝ)
    (h:Rows n r):
    minor (dil A x*U) h=fact x h*minor (A*U) h:=by
  unfold minor dil fact
  rw [Matrix.mul_assoc,exp_sum]
  have he:(diagonal (scale x)*(A*U)).submatrix h id =
      Matrix.of (fun i j => scale x (h i)*((A*U).submatrix h id) i j):=by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [he,Matrix.det_mul_column]; rfl
def normal (S:Finset (Fin n)):Euc n:=
  WithLp.toLp 2 (fun i => (S.card:ℝ)/n - if i∈S then 1 else 0)
def rows (h:Rows n r):=Finset.univ.image h
lemma rows_card {h:Rows n r} (hh:Function.Injective h):(rows h).card=r:=by
  rw [rows,Finset.card_image_of_injective _ hh,card_univ,Fintype.card_fin]
lemma fact_normal (x:Euc n) {h:Rows n r} (hh:Function.Injective h):
    fact x h=exp (-⟪x,normal (rows h)⟫):=by
  unfold fact
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [normal,WithLp.ofLp_toLp,dotProduct,Pi.star_apply,star_trivial,sub_mul,
    ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_mem,univ_inter,
    ←Finset.mul_sum,dlog,Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    rows_card hh,mu]
  rw [rows,Finset.sum_image hh.injOn]
  ring
lemma gram_cauchy (A:Mat n) (x:Euc n) (p:Pack n):
    gram (dil A x) p=(∑ h,(fact x h*(key A p).2 h)^2)/((key A p).1.factorial:ℝ):=by
  change vol (dil A x*p.X) =
    (∑ h,(fact x h * |minor (A*p.X) h|)^2)/(p.k.factorial:ℝ)
  have hp:(p.k.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero _
  rw [eq_div_iff hp,mul_comm]
  simpa [scale_minor,mul_pow] using gram_formula (dil A x*p.X)
lemma gram_cont (A:Mat n) (p:Pack n):Continuous (fun x:Euc n => gram (dil A x) p):=by
  simp_rw [gram_cauchy]
  exact (continuous_finsetSum _ fun h _ => ((fact_cont h).mul continuous_const).pow 2).div_const _
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
variable {A:Mat n}
lemma gram_small {B:Mat n} {p:Pack n} (h:gram B p<1)
    (u:Rows n p.k): |minor (B*p.X) u| ≤ (p.k.factorial:ℝ)+1:=by
  have ht:=minor_sq_le (B*p.X) u
  rw [Fintype.card_fin] at ht
  have hp:0≤(p.k.factorial:ℝ):=by positivity
  change vol (B*p.X)<1 at h
  nlinarith [mul_le_mul_of_nonneg_left h.le hp,sq_nonneg (|minor (B*p.X) u|-1),
    sq_abs (minor (B*p.X) u)]
lemma small_bound {x:Euc n} {p:Pack n} (h:gram (dil A x) p<1)
    (u:Rows n p.k):fact x u * |minor (A*p.X) u| ≤ (p.k.factorial:ℝ)+1:=by
  have hm:=gram_small h u
  rwa [scale_minor,abs_mul,abs_of_pos (show 0< fact x u from Real.exp_pos _)] at hm
lemma local_marks (ha:A.det≠0) (x:Euc n):
    ∃ F:Finset (Mark A),∀ᶠ y in 𝓝 x,
      ∀ v:Mark A,gram (dil A y) (rep v)<1→ v∈F:=by
  let D:=fun (r:ℕ) (h:Rows n r) => ((r.factorial:ℝ)+1)/(fact x h/2)
  let F:=finite_keys A ha D
  refine ⟨F.toFinset,?_⟩
  have he: ∀ᶠ y in 𝓝 x,∀ r∈Finset.range (n+1),∀ h:Rows n r,fact x h/2< fact y h:=by
    apply (Filter.eventually_all_finset _).mpr
    intro r _
    apply Filter.eventually_all.mpr
    intro h
    exact (fact_cont h).continuousAt.eventually (Ioi_mem_nhds
      (half_lt_self (show 0< fact x h from Real.exp_pos _)))
  filter_upwards [he] with y hy
  intro v hv
  rw [Set.Finite.mem_toFinset]
  intro h
  have hp:0< fact x h:=Real.exp_pos _
  unfold D
  rw [le_div_iff₀ (half_pos hp),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (hy (rep v).k (Finset.mem_range.mpr (Nat.lt_succ_of_le (rep v).le)) h).le
    (abs_nonneg _)).trans (small_bound hv h)
lemma minimal_rank {B:Mat n} (hB: |B.det| = 1) {p:Pack n} (h:gram B p<1):
    0< p.k∧p.k< n:=by
  obtain ⟨k,X,hz,hf⟩:=p
  change vol (B*X)<1 at h
  constructor
  · change 0< k
    by_contra! hh
    have:k=0:=by omega
    subst k
    simp [vol] at h
  · change k< n
    have hle:k≤ n:=by simpa using hf.size
    by_contra! hh
    have:k=n:=by omega
    subst k
    rw [vol_right,vol,Matrix.det_mul,Matrix.det_transpose,←sq,←sq_abs,hB,one_pow,one_mul] at h
    exact h.not_ge (hz.det_ge hf)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A:Mat n}
def Lower (A:Mat n):Prop:= ∀ p:Pack n,1≤ gram A p
lemma stable_lower (h:Stable A):Lower A:=by
  intro p
  by_contra! hh
  have hr:=minimal_rank h.1 hh
  exact hh.not_ge (h.2 p.k hr.1 hr.2 p.X p.z (gram_pos (det_abs_ne h.1) p).ne')
lemma stable_of_lower (ha: |A.det| = 1) (hl:Lower A):Stable A:=by
  refine ⟨ha,?_⟩
  intro r _ _ X hZ G hG
  have hX:Full X:=by
    apply Full.right (X:=A)
    rw [full_pos]
    exact lt_of_le_of_ne (vol_nn _) (Ne.symm hG)
  exact hl ⟨r,X,hZ,hX⟩
lemma Lower.short (h:Lower A) (hn:0< n):1≤ Mnk.short A:=by
  apply short_ge hn
  intro z hz hnz
  have hv:1≤ vol (A*vecCol z):=h ⟨1,vecCol z,fun i _ => hz i,col_full hnz⟩
  rwa [col_mul,col_vol] at hv
lemma Lower.rebase (h:Lower A) {U:Mat n} (hu:Uni U):Lower (A*U):=by
  intro p
  unfold gram
  rw [Matrix.mul_assoc]
  exact h ⟨p.k,U*p.X,hu.z.mul p.z,hu.full.mul p.full⟩
lemma det_vol_one (ha:A.det^2=1): |A.det| = 1:=by
  have hp:=abs_nonneg A.det
  nlinarith [sq_abs A.det]
lemma stable_rebase (h:Stable A) {U:Mat n} (hu:Uni U):Stable (A*U):=by
  apply stable_of_lower _ ((stable_lower h).rebase hu)
  rw [Matrix.det_mul,abs_mul,h.1,one_mul]
  exact det_vol_one ((vol_sq _).symm.trans hu.unit)
lemma Uni.transpose {U:Matrix I J ℝ} (hu:Uni U):Uni Uᵀ:=by
  refine ⟨hu.eq.symm,hu.z.trans,?_⟩
  have h₁:Frame.vol (Uᵀ*U)=1:=by
    rw [vol_sq]
    have:=hu.unit
    unfold Frame.vol at this
    rw [this,one_pow]
  rwa [hu.vol] at h₁
lemma Uni.dual {U:Mat n} (hu:Uni U):Uni (Mnk.dual U):=by
  rw [Mnk.dual,Matrix.inv_eq_left_inv hu.l]
  exact hu.backwards.transpose
lemma dual_mul (A U:Mat n):dual (A*U)=dual A*dual U:=by
  rw [dual,Matrix.mul_inv_rev,Matrix.transpose_mul];rfl
lemma Uni.short (hn:0< n) {U:Mat n} (hu:Uni U) (A:Mat n):
    Mnk.short A≤ Mnk.short (A*U):=by
  apply short_ge hn
  intro z hz hz'
  rw [←Matrix.mulVec_mulVec]
  exact short_le A (ZMat.act hu.z hz) (fun he => hz' (hu.full (he.trans (Matrix.mulVec_zero _).symm)))
lemma dual_short_rebase (hn:0< n) {U:Mat n} (hu:Uni U) (A:Mat n):
    short (dual A)≤ short (dual (A*U)):=by
  rw [dual_mul]
  exact hu.dual.short hn _
end Mnk.Frame
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
lemma ZVec.circle_zero {v:Vec n} (h:ZVec v):circle v=0:=by
  funext i
  obtain ⟨z,hz⟩:=h i
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,by simp [zsmul_eq_mul,hz]⟩
lemma lat_closed {A:Mat n} (hA:A.det≠0):IsClosed (lat A):=by
  have ha:=isUnit_iff_ne_zero.mpr hA
  let p:Euc n→ Tor n:=fun y => circle (A⁻¹ *ᵥ y.ofLp)
  have hp:Continuous p:=quotient_circle.continuous.comp
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _:Fin n => ℝ)))
  suffices h:lat A={y | p y=0} by rw [h]; exact isClosed_eq hp continuous_const
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    change circle (A⁻¹ *ᵥ A *ᵥ v)=0
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ha,one_mulVec]
    exact ZVec.circle_zero hv
  · intro h
    have hi:ZVec (A⁻¹ *ᵥ y.ofLp - 0):=
      circle_ker (show p y=circle 0 by rw [zzero.circle_zero]; exact h)
    rw [sub_zero] at hi
    refine ⟨_,hi,?_⟩
    rw [eImage,mulVec_mulVec,Matrix.mul_nonsing_inv _ ha,one_mulVec,WithLp.toLp_ofLp]
lemma nearest {A:Mat n} (hA:A.det≠0) (y:Tor n):
    ∃ x:Vec n,circle x=y∧Q A y=squared (A *ᵥ x):=by
  obtain ⟨x,rfl⟩:=quotient_circle.surjective y
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩:=(lat_closed hA).exists_infDist_eq_dist
    ⟨_,0,zzero,rfl⟩ (eImage A x)
  refine ⟨x-z,by rw [circle_sub,ZVec.circle_zero hz,sub_zero],?_⟩
  rw [Q_circle,q,he,sq_dist_iff]
lemma Q_le_sq (A:Mat n) (x:Vec n):Q A (circle x)≤ squared (A *ᵥ x):=by
  simpa [Q_circle] using q_le A x zzero
def shift (A:Mat n) (i:Fin n) (h:ℝ):Tor n:=
  circle (A⁻¹ *ᵥ (Pi.single i h:Vec n))
def slopeQ (A:Mat n) (i:Fin n) (h:ℝ) (y:Tor n):ℝ:=
  (Q A (y+shift A i h) - Q A y)/h
lemma cont_slopeQ (A:Mat n) (i:Fin n) (h:ℝ):Continuous (slopeQ A i h):=
  (((cont_Q A).comp (continuous_id.add continuous_const)).sub (cont_Q A)).div_const h
lemma squared_single (e:Vec n) (i:Fin n) (h:ℝ):
    squared (e+(Pi.single i h:Vec n))=squared e+2*e i*h+h^2:=by
  suffices ht:squared (e+(Pi.single i h:Vec n)) =
      ∑ j,(e j^2+if j=i then 2*e j*h+h^2 else 0) by
    rw [ht,squared,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_univ _),add_assoc]
  refine sum_congr rfl ?_
  intro j _
  simp only [Pi.add_apply,Pi.single_apply]
  split <;> ring
lemma Q_le_shift {A:Mat n} (hA:A.det≠0) (i:Fin n) (h:ℝ) (x:Vec n):
    Q A (circle x+shift A i h)≤ squared (A *ᵥ x)+2*(A *ᵥ x) i*h+h^2:=by
  unfold shift
  rw [← circle_add]
  refine (Q_le_sq _ _).trans ?_
  rw [mulVec_add,mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    one_mulVec,squared_single]
lemma shift_neg (A:Mat n) (i:Fin n) (h:ℝ):
    shift A i (-h) = -shift A i h:=by
  have hs:(Pi.single i (-h):Vec n)=0 - Pi.single i h:=by
    ext j; by_cases hj:j=i <;> simp [Pi.single_apply,hj]
  rw [shift,shift,hs,mulVec_sub,mulVec_zero,circle_sub,zzero.circle_zero,zero_sub]
end Mnk
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open MeasureTheory
variable {A:Mat n}
variable {U:Matrix (Fin n) (Fin r) ℝ}
lemma Z.act {v:Vec r} (h:Z U) (hv:ZVec v):ZVec (U *ᵥ v):=by
  intro i
  choose a ha using h i
  choose b hb using hv
  exact ⟨∑ j,a j*b j,by simp [Matrix.mulVec,dotProduct,ha,hb]⟩
def torMap (U:Matrix (Fin n) (Fin r) ℝ) (x:Tor r):Tor n:=
  circle (U *ᵥ (Classical.choose (quotient_circle.surjective x)))
lemma torMap_circle (hu:Z U) (x:Vec r):torMap U (circle x)=circle (U *ᵥ x):=by
  have hh:=Classical.choose_spec (quotient_circle.surjective (circle x))
  have h:=(hu.act (circle_ker hh)).circle_zero
  rw [Matrix.mulVec_sub,circle_sub,sub_eq_zero] at h
  exact h
lemma torMap_cont (hu:Z U):Continuous (torMap U):=by
  apply quotient_circle.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def,id_eq,torMap_circle hu] using
    (quotient_circle (n:=n)).continuous.comp
      ((continuous_const (y:=U)).matrix_mulVec (continuous_id (X:=Vec r)))
def torHom (hu:Z U):Tor r →+ Tor n where
  toFun:=torMap U
  map_zero':=by
    rw [← zzero.circle_zero,torMap_circle hu,Matrix.mulVec_zero,zzero.circle_zero]
  map_add':=by
    intro x y
    obtain ⟨x,rfl⟩:=quotient_circle.surjective x
    obtain ⟨y,rfl⟩:=quotient_circle.surjective y
    rw [←circle_add,torMap_circle hu,Matrix.mulVec_add,circle_add,torMap_circle hu,
      torMap_circle hu]
lemma Uni.preserves (h:Uni U):MeasurePreserving (torMap U) (μ r) (μ n):=by
  apply AddMonoidHom.measurePreserving (f:=torHom h.z) (torMap_cont h.z) _ (by simp)
  intro y
  obtain ⟨y,rfl⟩:=quotient_circle.surjective y
  refine ⟨circle (back U *ᵥ y),?_⟩
  change torMap U _= _
  rw [torMap_circle h.z,Matrix.mulVec_mulVec,h.rightInv,Matrix.one_mulVec]
lemma torMap_int (h:Uni U) {f:Tor n→ℝ} (hf:Continuous f):
    (∫ x,f (torMap U x) ∂μ r) = ∫ y,f y ∂μ n:=by
  have hi:=integral_map (μ:=μ r) h.preserves.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.preserves.map_eq] at hi
  exact hi.symm
lemma M_rebase (h:Uni U) (A:Mat n) (B:Mat r)
    (he:(A*U)ᵀ*(A*U)=Bᵀ*B):M A≤ M B:=by
  rw [M,M,←torMap_int h (cont_Q A)]
  refine integral_mono (tor_integrable ((cont_Q A).comp (torMap_cont h.z))) (Q_integrable B) ?_
  intro y
  obtain ⟨x,rfl⟩:=quotient_circle.surjective y
  change Q A (torMap U (circle x))≤ _
  rw [torMap_circle h.z,Q_circle,Q_circle]
  apply le_q
  intro z hz
  have hl:=q_le A (U *ᵥ x) (h.z.act hz)
  rw [←Matrix.mulVec_sub,Matrix.mulVec_mulVec,sq_gram,he,←sq_gram] at hl
  exact hl
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
lemma round_one {D:Mat 1} (hd:D.det≠0) (v:Vec 1):
    ∃ x:Vec 1,ZVec x∧squared (D *ᵥ x+v)≤ D.det^2/4:=by
  let y:=D⁻¹ *ᵥ v
  let x:Vec 1:=fun i => (-(round (y i)):ℤ)
  have he:D *ᵥ y=v:=by
    rw [show y=D⁻¹ *ᵥ v from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (IsUnit.mk0 _ hd),Matrix.one_mulVec]
  have hb: |(x+y) 0| ≤ 1/2:=by
    simpa only [Pi.add_apply,x,Int.cast_neg,neg_add_eq_sub] using abs_sub_round (y 0)
  refine ⟨x,fun i => ⟨-round (y i),rfl⟩,?_⟩
  have hh:(x+y) 0 ^2≤(1/2:ℝ)^2:=by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  rw [← he,← Matrix.mulVec_add,one_len]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg D.det)]
lemma Link.quotient {D:Mat 1} {V:Matrix (Fin 1) (Fin s) ℝ}
    (h:Link A D C V) (hs:0< s) (ha:A.det≠0):
    short A - D.det^2/4≤ short C:=by
  apply short_ge hs
  intro y hy hn
  obtain ⟨x,hx,hh⟩:=round_one (h.invert ha).1 (V *ᵥ y)
  linarith [h.length hx hy (Or.inr hn)]
lemma Uni.upper {T:Matrix I I ℝ} {V:Matrix J J ℝ}
    (ht:Uni T) (hv:Uni V) {Y:Matrix I J ℝ} (hy:Z Y):
    Uni (Frame.upper T V Y):=by
  refine ⟨rfl,?_,?_⟩
  · rintro (i|i) (j|j)
    · exact ht.z i j
    · exact hy i j
    · exact ⟨0,by simp [Frame.upper]⟩
    · exact hv.z i j
  · rw [vol_sq,Frame.upper,Matrix.det_fromBlocks_zero₂₁,mul_pow,←vol_sq,←vol_sq,
       ht.unit,hv.unit,one_mul]
def Width (A:Mat n) (M:ℝ):= ∀ i,squared (A.col i)≤ M
def Reduced (A:Mat n) (M:ℝ):= ∃ U:Mat n,Uni U∧Width (A*U) M
lemma Link.lift {D:Mat 1} {V:Matrix (Fin 1) (Fin s) ℝ}
    (h:Link A D C V) (ha:A.det≠0) {m:ℝ} (hm:0≤ m)
    (hc:Reduced C m):Reduced A (D.det^2+m):=by
  obtain ⟨N,hu,hb⟩:=hc
  choose f hf he using fun j => round_one (h.invert ha).1 (V *ᵥ N.col j)
  let Y:Matrix (Fin 1) (Fin s) ℝ:=Matrix.of fun i j => f j i
  let H:=upper (1:Mat 1) N Y
  have hH:Uni H:=Uni.one.upper hu (fun i j => hf j i)
  have hp:=h.uni.mul hH
  let e:=Fintype.equivOfCardEq hp.eq
  refine ⟨(h.U*H).submatrix id e,hp.cut e,?_⟩
  have hw: ∀ k,squared ((A*(h.U*H)).col k)≤ D.det^2+m:=by
    rintro (k|k)
    · have heq:H.col (Sum.inl k)=Sum.elim (fun _ => 1) 0:=by
        ext i; cases i with
        | inl i => simp [H,upper,Matrix.col,Subsingleton.elim i k]
        | inr i => rfl
      change squared (A *ᵥ h.U *ᵥ H.col (Sum.inl k))≤ _
      rw [heq,h.sq,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,one_len]
      simpa [squared] using hm
    · have heq:H.col (Sum.inr k)=Sum.elim (f k) (N.col k):=by
        ext i; cases i <;> rfl
      change squared (A *ᵥ h.U *ᵥ H.col (Sum.inr k))≤ _
      rw [heq,h.sq]
      have hk:squared (C *ᵥ N.col k)≤ m:=hb k
      linarith [sq_nonneg D.det,he k]
  intro i
  rw [show A*((h.U*H).submatrix id e)=(A*(h.U*H)).submatrix id e by
      rw [Matrix.submatrix_mul A _ id id e Function.bijective_id,Matrix.submatrix_id_id]]
  exact hw (e i)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
open MeasureTheory UnitAddTorus
def Link.left (h:Link A B C W):=h.U.submatrix id Sum.inl
def Link.right (h:Link A B C W):=h.U.submatrix id Sum.inr
lemma Link.partition (h:Link A B C W):h.left.fromCols h.right=h.U:=by
  ext i j; cases j <;> rfl
lemma Link.zl (h:Link A B C W):Z h.left:=h.uni.z.cut _ _
lemma Link.zr (h:Link A B C W):Z h.right:=h.uni.z.cut _ _
def Link.coord (h:Link A B C W):Tor r × Tor s →+ Tor n:=
  (torHom h.zl).comp (AddMonoidHom.fst _ _)+(torHom h.zr).comp (AddMonoidHom.snd _ _)
lemma Link.coord_apply (h:Link A B C W) (x:Tor r) (y:Tor s):
    h.coord (x,y)=torMap h.left x+torMap h.right y:=rfl
lemma Link.coord_lift (h:Link A B C W) (x:Vec r) (y:Vec s):
    h.coord (circle x,circle y)=circle (h.U *ᵥ Sum.elim x y):=by
  rw [h.coord_apply,torMap_circle h.zl,torMap_circle h.zr,←circle_add,
    ← Matrix.fromCols_mulVec_sumElim,h.partition]
lemma Link.coord_cont (h:Link A B C W):Continuous h.coord:=
  ((torMap_cont h.zl).comp continuous_fst).add ((torMap_cont h.zr).comp continuous_snd)
lemma Link.preserves (h:Link A B C W):
    MeasurePreserving h.coord ((μ r).prod (μ s)) (μ n):=by
  haveI:Measure.IsAddHaarMeasure ((μ r).prod (μ s)):=
    Measure.prod.instIsAddHaarMeasure (μ r) (μ s)
  apply AddMonoidHom.measurePreserving h.coord_cont _ (by simp)
  intro z
  obtain ⟨x,rfl⟩:=quotient_circle.surjective z
  let y:=back h.U *ᵥ x
  refine ⟨(circle (y ∘ Sum.inl),circle (y ∘ Sum.inr)),?_⟩
  rw [h.coord_lift,show Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)=y by
      ext i; cases i <;> rfl]
  unfold y
  rw [Matrix.mulVec_mulVec,h.uni.rightInv,Matrix.one_mulVec]
lemma Link.avg (h:Link A B C W) {f:Tor n→ℝ} (hf:Continuous f):
    (∫ z,f z ∂μ n) = ∫ y,∫ x,f (h.coord (x,y)) ∂μ r ∂μ s:=by
  have hm:=integral_map (μ:=(μ r).prod (μ s)) h.preserves.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [h.preserves.map_eq] at hm
  rw [hm]
  exact integral_prod_symm _ ((hf.comp h.coord_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
def Link.mean (h:Link A B C W) (y:Tor s):ℝ:=
  ∫ x,Q A (h.coord (x,y)) ∂μ r
lemma Link.M_avg (h:Link A B C W):M A = ∫ y,h.mean y ∂μ s:=h.avg (cont_Q _)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J K L:Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
lemma inv_gram {X:Matrix I J ℝ} {Y:Matrix J I ℝ}
    (h:X*Y=1) (h':Y*X=1):
    (Xᵀ*X)⁻¹=Y*Yᵀ:=by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Yᵀ,← Matrix.transpose_mul,h,
    Matrix.transpose_one,Matrix.one_mul,h']
lemma gram_perm {X:Matrix I J ℝ} (e:K ≃ J):
    (X.submatrix id e)ᵀ*(X.submatrix id e)=(Xᵀ*X).submatrix e e:=by
  rw [Matrix.transpose_submatrix,Matrix.submatrix_mul Xᵀ X e id e Function.bijective_id]
lemma gram_perm₂ {X:Matrix I J ℝ} (e:K ≃ J) (f:L ≃ I):
    (X.submatrix f e)ᵀ*(X.submatrix f e)=(Xᵀ*X).submatrix e e:=by
  rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv]
lemma upper_inv (hb:B.det≠0) (hc:C.det≠0) (W:Matrix (Fin r) (Fin s) ℝ):
    upper B⁻¹ C⁻¹ (-(B⁻¹*W*C⁻¹))*upper B C W=1:=by
  rw [upper,upper,Matrix.fromBlocks_multiply,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hb),
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hc),Matrix.mul_zero,Matrix.neg_mul,Matrix.mul_assoc (B⁻¹*W) _ C,
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hc)]
  simp
lemma swap_upper (B:Mat r) (C:Mat s) (W:Matrix (Fin r) (Fin s) ℝ):
    (upper B C W)ᵀ.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) =
      upper Cᵀ Bᵀ Wᵀ:=by
  ext i j; cases i <;> cases j <;> rfl
def Link.flip (h:Link A B C W) (ha:A.det≠0):
    Link (dual A) (dual C) (dual B) (-(B⁻¹*W*C⁻¹))ᵀ:=by
  let e:=Equiv.sumComm (Fin s) (Fin r)
  refine ⟨_,h.uni.backwards.transpose.cut e,?_⟩
  let N:=upper B⁻¹ C⁻¹ (-(B⁻¹*W*C⁻¹))
  have hn:N*upper B C W=1:=upper_inv (h.invert ha).1 (h.invert ha).2 _
  have hx:(A*h.U)*(back h.U*A⁻¹)=1:=by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc h.U,h.uni.rightInv,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ ha)]
  have hy:=(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.uni.eq)).mp hx
  have hh:(back h.U*A⁻¹)*(back h.U*A⁻¹)ᵀ=N*Nᵀ:=by
    rw [← inv_gram hx hy,h.gram]
    exact inv_gram ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mpr hn) hn
  have hd:dual A*((back h.U)ᵀ.submatrix id e) =
      (back h.U*A⁻¹)ᵀ.submatrix id e:=by
    rw [Matrix.transpose_mul,Matrix.submatrix_mul _ _ id id e Function.bijective_id,
       Matrix.submatrix_id_id]; rfl
  have hswap:upper (dual C) (dual B) (-(B⁻¹*W*C⁻¹))ᵀ=Nᵀ.submatrix e e:=
    (swap_upper B⁻¹ C⁻¹ _).symm
  rw [hd,hswap,gram_perm,gram_perm₂,Matrix.transpose_transpose,Matrix.transpose_transpose,hh]
lemma Link.min_le (h:Link A B C W) (hr:0< r):
    short A≤ short B:=by
  refine short_ge hr B ?_
  intro x hx hne
  have hh:=h.length hx zzero (Or.inl hne)
  rwa [Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,
    show squared (0:Vec s)=0 by simp [squared],add_zero] at hh
lemma Link.dual_min_le (h:Link A B C W) (ha:A.det≠0) (hs:0< s):
    short (dual A)≤ short (dual C):=(h.flip ha).min_le hs
lemma dual_ne (ha:A.det≠0):(dual A).det≠0:=by
  simp [dual,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,ha]
lemma dual_dual (ha:A.det≠0):dual (dual A)=A:=by
  rw [dual,dual,← Matrix.transpose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _
    (IsUnit.mk0 _ ha),Matrix.transpose_transpose]
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
lemma vol_tri (hb:B.det≠0) (D:Matrix I J ℝ) (T:Matrix (Fin r) J ℝ):
    vol (Matrix.fromBlocks B T 0 D)=B.det^2*vol D:=by
  let S:=upper (1:Mat r) (1:Matrix J J ℝ) (-(B⁻¹*T))
  have hs:S.det=1:=by simp [S,upper]
  have hm:Matrix.fromBlocks B T 0 D*S=Matrix.fromBlocks B 0 0 D:=by
    simp [S,upper,Matrix.fromBlocks_multiply,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (IsUnit.mk0 _ hb)]
  have h:=vol_right (Matrix.fromBlocks B T 0 D) S
  rw [hs,one_pow,mul_one,hm] at h
  rw [←h,←vol_sq]
  simp [vol,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]
lemma Link.metric (h:Link A B C W) (X:Matrix (Fin r ⊕ Fin s) J ℝ):
    (A*(h.U*X))ᵀ*(A*(h.U*X))=(upper B C W*X)ᵀ*(upper B C W*X):=by
  have ht {D:Type} [Fintype D] (P:Matrix D (Fin r ⊕ Fin s) ℝ):
      (P*X)ᵀ*(P*X)=Xᵀ*((Pᵀ*P)*X):=by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc Pᵀ]
  rw [← Matrix.mul_assoc A h.U X,ht,ht,h.gram]
lemma Link.vol_child (h:Link A B C W) (X:Matrix (Fin r ⊕ Fin s) J ℝ) (hz:Z X)
    (hp:0< vol (upper B C W*X)):
    ∃ p:Pack n,p.k=Fintype.card J∧Frame.gram A p=vol (upper B C W*X):=by
  have hh:vol (A*(h.U*X))=vol (upper B C W*X):=congrArg Matrix.det (h.metric X)
  obtain ⟨p,hp',he⟩:=convert_frame A (h.U*X) (h.uni.z.mul hz)
    ((full_pos _).mpr (hh.symm ▸ hp)).right
  exact ⟨p,hp',he.trans hh⟩
lemma Link.child_B (h:Link A B C W) (ha:A.det≠0) (p:Pack r):
    ∃ q:Pack n,q.k=p.k∧Frame.gram A q=Frame.gram B p:=by
  let X:=p.X.fromRows (0:Matrix (Fin s) (Fin p.k) ℝ)
  have hz:Z X:=by
    rintro (i|i) j
    · exact p.z i j
    · exact ⟨0,by simp [X]⟩
  have he:upper B C W*X=(B*p.X).fromRows (0:Matrix (Fin s) (Fin p.k) ℝ):=by
    have h0:upper B C W=Matrix.fromCols (B.fromRows (0:Matrix (Fin s) (Fin r) ℝ))
      (W.fromRows C):=by ext i j;cases i <;> cases j <;> rfl
    rw [h0,show X=p.X.fromRows (0:Matrix (Fin s) (Fin p.k) ℝ) from rfl,Matrix.fromCols_mul_fromRows,Matrix.fromRows_mul]
    simp
  have hv:vol (upper B C W*X)=Frame.gram B p:=by
    rw [he,vol,Matrix.transpose_fromRows,Matrix.fromCols_mul_fromRows]
    simp [Frame.gram,vol]
  have hp:0< vol (upper B C W*X):=hv.symm ▸ gram_pos (h.invert ha).1 p
  simpa only [hv,Fintype.card_fin] using h.vol_child X hz hp
lemma Link.child_C (h:Link A B C W) (ha:A.det≠0) (p:Pack s):
    ∃ q:Pack n,q.k=r+p.k∧Frame.gram A q=B.det^2*Frame.gram C p:=by
  let X:=Matrix.fromBlocks (1:Mat r) 0 0 p.X
  have hz:Z X:=by
    rintro (i|i) (j|j)
    · exact Z.one i j
    · exact ⟨0,by simp [X]⟩
    · exact ⟨0,by simp [X]⟩
    · exact p.z i j
  have he:upper B C W*X=Matrix.fromBlocks B (W*p.X) 0 (C*p.X):=by
    simp [X,upper,Matrix.fromBlocks_multiply]
  have hv:vol (upper B C W*X)=B.det^2*Frame.gram C p:=by
    rw [he,vol_tri (h.invert ha).1];rfl
  have hp:0< vol (upper B C W*X):=by
    rw [hv]
    exact mul_pos (sq_pos_of_ne_zero (h.invert ha).1) (gram_pos (h.invert ha).2 p)
  simpa only [hv,Fintype.card_sum,Fintype.card_fin] using h.vol_child X hz hp
def whole (n:ℕ):Pack n:=⟨n,1,Z.one,Uni.one.full⟩
@[simp] lemma gram_whole (A:Mat n):Frame.gram A (whole n)=A.det^2:=by
  change vol (A*(1:Mat n))= _
  rw [Matrix.mul_one,vol_sq]
lemma Link.lower_B (h:Link A B C W) (ha:A.det≠0) (hl:Lower A):Lower B:=by
  intro p
  obtain ⟨q,_,he⟩:=h.child_B ha p
  rw [←he];exact hl q
lemma Link.lower_C (h:Link A B C W) (ha:A.det≠0) (hl:Lower A) (hb:B.det^2=1):
    Lower C:=by
  intro p
  obtain ⟨q,_,he⟩:=h.child_C ha p
  rw [hb,one_mul] at he
  rw [←he];exact hl q
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
open MeasureTheory UnitAddTorus
lemma cont_integral_eq {f g:Tor n→ℝ}
    (hf:Continuous f) (hg:Continuous g) (hl: ∀ x,f x≤ g x)
    (hi:(∫ x,g x ∂μ n) ≤ ∫ x,f x ∂μ n) (x:Tor n):f x=g x:=by
  by_contra h
  have hp:0 < ∫ x,(g-f) x ∂μ n:=
    (hg.sub hf).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (sub_nonneg.mpr hl) (sub_ne_zero.mpr (Ne.symm h))
  rw [show (fun x => (g-f) x)=(fun x => g x - f x) from rfl,
    integral_sub (tor_integrable hg) (tor_integrable hf)] at hp
  linarith
lemma Q_nonnegative (A:Mat n) (x:Tor n):0≤ Q A x:=q_nonneg _ _
lemma Link.slice_cont (h:Link A B C W) (y:Tor s):
    Continuous (fun x => Q A (h.coord (x,y))):=
  (cont_Q A).comp (h.coord_cont.comp (continuous_id.prodMk continuous_const))
lemma Link.mean_cont (h:Link A B C W):Continuous h.mean:=by
  refine continuous_of_dominated (μ:=μ r) (F:=fun y x => Q A (h.coord (x,y)))
    (bound:=fun _ => 3*M A) (fun y => (h.slice_cont y).aestronglyMeasurable)
    (fun y => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (Q_nonnegative _ _)]
    exact Q_le_three_M A _
  · exact (cont_Q A).comp (h.coord_cont.comp (continuous_const.prodMk continuous_id))
def skew (B:Mat r) (W:Matrix (Fin r) (Fin s) ℝ):=B⁻¹*W
lemma Link.lift_bound (h:Link A B C W) (ha:A.det≠0) (x:Tor r) (y:Vec s):
    Q A (h.coord (x,circle y))≤ Q B (x+circle (skew B W *ᵥ y))+squared (C *ᵥ y):=by
  obtain ⟨z,hz,hv⟩:=nearest (h.invert ha).1 (x+circle (skew B W *ᵥ y))
  have hf:=Q_le_sq A (h.U *ᵥ Sum.elim (z - skew B W *ᵥ y) y)
  rw [← h.coord_lift,circle_sub,hz,add_sub_cancel_right,h.sq,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec _ B,skew,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (h.invert ha).1),Matrix.one_mul,sub_add_cancel] at hf
  rw [hv]
  exact hf
lemma skew_cont (B:Mat r) (v:Tor r) (b:ℝ):
    Continuous (fun x:Tor r => Q B (x+v)+b):=
  ((cont_Q B).comp (continuous_id.add continuous_const)).add continuous_const
lemma skew_mean (B:Mat r) (v:Tor r) (b:ℝ):
    (∫ x,Q B (x+v)+b ∂μ r)=M B+b:=by
  have hi:Integrable (fun x => Q B (x+v)) (μ r):=
    tor_integrable ((cont_Q B).comp (continuous_id.add continuous_const))
  rw [integral_add hi (integrable_const _),integral_add_right_eq_self,integral_const,
    probReal_univ,one_smul];rfl
lemma Link.mean_bound (h:Link A B C W) (ha:A.det≠0) (y:Tor s):
    h.mean y≤ M B+Q C y:=by
  obtain ⟨t,rfl,he⟩:=nearest (h.invert ha).2 y
  rw [he,← skew_mean B (circle (skew B W *ᵥ t)) _]
  exact integral_mono (tor_integrable (h.slice_cont _)) (tor_integrable (skew_cont _ _ _))
    (fun x => h.lift_bound ha x t)
lemma M_plus (B:Mat r) (C:Mat s):
    (∫ y,M B+Q C y ∂μ s)=M B+M C:=by
  rw [integral_add (integrable_const _) (Q_integrable C),integral_const,probReal_univ,one_smul]
  rfl
lemma Link.bound (h:Link A B C W) (ha:A.det≠0):M A≤ M B+M C:=by
  rw [h.M_avg,← M_plus]
  exact integral_mono (tor_integrable h.mean_cont)
    (tor_integrable (continuous_const.add (cont_Q C))) (h.mean_bound ha)
lemma Link.equal_slice (h:Link A B C W) (ha:A.det≠0) (he:M B+M C≤ M A)
    (x:Tor r) (y:Vec s) (hy:Q C (circle y)=squared (C *ᵥ y)):
    Q A (h.coord (x,circle y))=Q B (x+circle (skew B W *ᵥ y))+squared (C *ᵥ y):=by
  have ht:=cont_integral_eq h.mean_cont (continuous_const.add (cont_Q C)) (h.mean_bound ha)
    (by simp only [Pi.add_apply]; rw [M_plus,← h.M_avg];exact he) (circle y)
  refine cont_integral_eq (h.slice_cont _) (skew_cont B _ _) (fun x => h.lift_bound ha x y) ?_ x
  rw [skew_mean,←hy]
  exact ht.symm.le
end Mnk.Frame
end
end
section
open Real Set
namespace Mnk.Frame
lemma cost_log {x:ℝ} (hx:1≤ x):2*(x-1)≤(1+x)*log x:=by
  let f:=fun y => (1+y)*log y - 2*(y-1)
  have hd {y:ℝ} (hy:1≤ y):HasDerivAt f (log y -1+y⁻¹) y:=by
    have hy':y≠0:=(zero_lt_one.trans_le hy).ne'
    have hh:=(((hasDerivAt_id' y).const_add 1).mul (Real.hasDerivAt_log hy')).sub
      (((hasDerivAt_id' y).sub_const 1).const_mul 2)
    convert hh using 1 <;> first | rfl | (field_simp;ring)
  have hm:MonotoneOn f (Ici 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun y hy => (hd hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hh:1≤ y:=interior_subset hy
      rw [(hd hh).deriv]
      have he:=log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans_le hh))
      rw [log_inv] at he
      linarith
  have h:=hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  unfold f at h
  rw [log_one] at h
  linarith
lemma lever {r:ℕ} {x t:ℝ} (hx:1≤ x) (ht:x≤ t):
    (r:ℝ)*x≤ r+(1+t)*log (x^r)/2:=by
  rw [log_pow]
  have hl:=(cost_log hx).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ht (1:ℝ)) (log_nonneg hx))
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) r)]
lemma lever' {r:ℕ} {x:ℝ} (hx:1≤ x):(r:ℝ)*x≤ r-1+x^r:=by
  have h:=one_add_mul_le_pow (a:=x-1) (by linarith) r
  rw [add_sub_cancel] at h
  linarith
end Mnk.Frame
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
open MeasureTheory UnitAddTorus
lemma sq0:squared (0:Vec n)=0:=by simp [squared]
lemma sqNeg (x:Vec n):squared (-x)=squared x:=by simp [squared]
lemma sqScale (d:ℝ) (x:Vec n):squared (d•x)=d^2*squared x:=by
  simp [squared,Finset.mul_sum,mul_pow]
lemma sqZero {x:Vec n} (h:squared x=0):x=0:=by
  ext i
  have ha:=sq_coord x i
  rw [h,Real.sqrt_zero] at ha
  exact abs_nonpos_iff.mp ha
lemma q_zero (ha:A.det≠0) (x:Tor n):Q A x=0↔x=0:=by
  constructor
  · intro h
    obtain ⟨y,rfl,he⟩:=nearest ha x
    have hy:=(full_sq _).mpr ha
      ((sqZero (he.symm.trans h)).trans (Matrix.mulVec_zero _).symm)
    rw [hy,zzero.circle_zero]
  · rintro rfl
    exact le_antisymm (by
      have:=Q_le_sq A 0
      rwa [zzero.circle_zero,Matrix.mulVec_zero,sq0] at this) (Q_nonnegative _ _)
lemma nearest_half (h:1≤ short A) (x:Vec n) (hx:squared (A *ᵥ x)=1/4):
    Q A (circle x)=squared (A *ᵥ x):=by
  refine le_antisymm (Q_le_sq _ _) ?_
  rw [Q_circle]
  apply le_q
  intro z hz
  by_cases hn:z=0
  · rw [hn,sub_zero]
  have hh:=sq_par A (x-z) x
  rw [show x-z-x = -z by abel,Matrix.mulVec_neg,sqNeg] at hh
  linarith [h.trans (short_le A hz hn),sq_nonnegative (A *ᵥ (x-z+x))]
lemma circle_neg (x:Vec n):circle (-x) = -circle x:=by
  have h:=circle_sub (0:Vec n) x
  rwa [zero_sub,zzero.circle_zero,zero_sub] at h
lemma Link.skew_short (h:Link A B C W) (ha:A.det≠0) (he:M B+M C≤ M A)
    (hc:1≤ short C) {v:Vec s} (hv:ZVec v) (hv':squared (C *ᵥ v)=1):
    ZVec (skew B W *ᵥ v):=by
  let t:=(1/2:ℝ)•v
  have ht:t+t=v:=by ext i; simp [t];ring
  have ht':circle t=circle (-t):=by
    rw [circle_neg,eq_neg_iff_add_eq_zero,←circle_add,ht,hv.circle_zero]
  have hn:squared (C *ᵥ t)=1/4:=by
    unfold t;rw [Matrix.mulVec_smul,sqScale,hv'];norm_num
  let x:=circle (skew B W *ᵥ t)
  have hp:=h.equal_slice ha he x t (nearest_half hc _ hn)
  have hm:=h.equal_slice ha he x (-t) (nearest_half hc _
    (by rw [Matrix.mulVec_neg,sqNeg,hn]))
  rw [← ht',Matrix.mulVec_neg,circle_neg,←sub_eq_add_neg,show x - circle (skew B W *ᵥ t)=0 from sub_self _,Matrix.mulVec_neg,sqNeg] at hm
  have hh:Q B (x+x)=0:=by
    have h0:=(q_zero (h.invert ha).1 0).mpr rfl
    change _=Q B (x+x)+_ at hp
    linarith
  have hk:=(q_zero (h.invert ha).1 _).mp hh
  unfold x at hk
  rw [←circle_add,← Matrix.mulVec_add,ht] at hk
  simpa using circle_ker (hk.trans zzero.circle_zero.symm)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n}
open Real
lemma gram_key {p q:Pack n} (h:key A p=key A q):
    p.k=q.k∧gram A p=gram A q:=by
  refine ⟨congrArg Sigma.fst h,?_⟩
  have he:dil A 0=A:=by
    have h0:scale (0:Euc n)=(fun _ => 1):=by
      ext i
      simp [scale,dlog,mu]
    rw [dil,h0,Matrix.diagonal_one,Matrix.one_mul]
  calc
    gram A p=gram (dil A 0) p:=by rw [he]
    _=gram (dil A 0) q:=by rw [gram_cauchy,gram_cauchy,h]
    _=gram A q:=by rw [he]
lemma finite_grams (ha:A.det≠0) (x:ℝ):
    Set.Finite {z:ℕ × ℝ | ∃ p:Pack n,gram A p≤ x∧z=(p.k,gram A p)}:=by
  let d:=fun (r:ℕ) (_:Rows n r) => √((r.factorial:ℝ)*x)
  let f:=fun v:Mark A => ((rep v).k,gram A (rep v))
  refine ((finite_keys A ha d).image f).subset ?_
  rintro y ⟨p,hp,rfl⟩
  let v:=mark A p
  obtain ⟨he,hg⟩:=gram_key (show key A (rep v)=key A p from key_rep v)
  refine ⟨v,?_,Prod.ext he hg⟩
  intro h
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hh:=minor_sq_le (A*(rep v).X) h
  rw [Fintype.card_fin] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hg.trans_le hp) (Nat.cast_nonneg _))
def Above (A:Mat n) (a:ℝ):Prop:= ∀ p:Pack n,a^p.k≤ gram A p
def slope (z:ℕ × ℝ):ℝ:=z.2^((z.1:ℝ)⁻¹)
lemma slope_pow (ha:A.det≠0) (p:Pack n) (h:0< p.k):
    slope (p.k,gram A p)^p.k=gram A p:=
  Real.rpow_inv_natCast_pow (gram_pos ha p).le h.ne'
lemma slope_low (ha:A.det≠0) (p:Pack n) {a:ℝ}
    (hh:1≤ a) (hl:Above A a):1≤ gram A p:=
  (one_le_pow₀ hh).trans (hl p)
lemma slope_min (ha:A.det≠0) (hn:0< n) {a:ℝ}
    (ha':1≤ a) (hl:Above A a):
    ∃ (p:Pack n) (t:ℝ),0< p.k∧a≤ t∧gram A p=t^p.k∧Above A t:=by
  let D:=A.det^2
  let T:=slope (n,D)
  have hw:gram A (whole n)=D:=gram_whole A
  have hg:1≤ D:=hw ▸ slope_low ha (whole n) ha' hl
  have ht:1≤ T:=Real.one_le_rpow hg (by positivity)
  have ht':T^n=D:=Real.rpow_inv_natCast_pow (zero_le_one.trans hg) hn.ne'
  let S:={z:ℕ × ℝ | 0< z.1 ∧ ∃ p:Pack n,gram A p≤ D∧z=(p.k,gram A p)}
  have hs:S.Finite:=(finite_grams ha D).subset (fun _ h => h.2)
  have hs':(n,D)∈S:=⟨hn,whole n,hw.le,by rw [hw];rfl⟩
  obtain ⟨z,⟨hz,p,hp,rfl⟩,hmin⟩:=Set.exists_min_image S slope hs ⟨_,hs'⟩
  change 0< p.k at hz
  let t:=slope (p.k,gram A p)
  have ht₀:0≤ t:=Real.rpow_nonneg (gram_pos ha p).le _
  have hp':t^p.k=gram A p:=slope_pow ha p hz
  have hat:a≤ t:=by
    by_contra! ht
    have hh:=pow_lt_pow_left₀ ht ht₀ hz.ne'
    exact hh.not_ge ((hl p).trans hp'.ge)
  have hT:t≤ T:=hmin _ hs'
  refine ⟨p,t,hz,hat,hp'.symm,?_⟩
  intro q
  by_cases he:q.k=0
  · rw [he,pow_zero]; exact slope_low ha q ha' hl
  have hq:=Nat.pos_of_ne_zero he
  by_cases hc:gram A q≤ D
  · have hi:t≤ slope (q.k,gram A q):=hmin _ ⟨hq,q,hc,rfl⟩
    exact (pow_le_pow_left₀ ht₀ hi _).trans (slope_pow ha q hq).le
  · exact (pow_le_pow_left₀ ht₀ hT _).trans ((pow_le_pow_right₀ ht q.le).trans
      (ht'.trans_le (not_le.mp hc).le))
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
open MeasureTheory UnitAddTorus
open Real
lemma speed_gram (a:ℝ) (A:Mat n) (p:Pack n):
    gram (a•A) p=(a^2)^p.k*gram A p:=by
  unfold gram vol
  rw [Matrix.smul_mul,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ←_root_.sq,Matrix.det_smul,Fintype.card_fin]
lemma speed_M (ha:A.det≠0) (a:ℝ):M (a•A)≤ a^2*M A:=by
  rw [M,M,←integral_const_mul]
  apply integral_mono (Q_integrable _) ((Q_integrable _).const_mul _)
  intro x
  obtain ⟨y,rfl,he⟩:=nearest ha x
  have hh:=Q_le_sq (a•A) y
  rw [Matrix.smul_mulVec,sqScale,← he] at hh
  exact hh
lemma speed_dual (ha:A.det≠0) {a:ℝ} (h:a≠0):
    dual (a⁻¹•A)=a•dual A:=by
  have he:(a⁻¹•A)⁻¹=a•A⁻¹:=by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ h,
      one_smul,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha)]
  rw [dual,he,Matrix.transpose_smul,dual]
lemma speed_short (hn:0< n) (A:Mat n) (a:ℝ):
    a^2*short A≤ short (a•A):=by
  apply short_ge hn
  intro z hz hn'
  rw [Matrix.smul_mulVec,sqScale]
  exact mul_le_mul_of_nonneg_left (short_le A hz hn') (sq_nonneg _)
lemma normal_stable (ha:A.det≠0) (hn:0< n) {a:ℝ}
    (h:1≤ a) (hl:Above A a) (he:A.det^2=a^n):
    ∃ D:Mat n,Stable D∧M A≤ a*M D∧a*short (dual A)≤ short (dual D):=by
  have hp:=zero_lt_one.trans_le h
  let u:= √a
  have hu:u^2=a:=Real.sq_sqrt hp.le
  have hnz:u≠0:=(Real.sqrt_pos.mpr hp).ne'
  let D:=u⁻¹•A
  have hu':u•D=A:=smul_inv_smul₀ hnz _
  have hd:D.det^2=1:=by
    have hd':=congrArg (fun X:Mat n => X.det^2) hu'
    change (u•D).det^2=A.det^2 at hd'
    rw [Matrix.det_smul,Fintype.card_fin,mul_pow,←pow_mul,Nat.mul_comm n 2,pow_mul,hu,he] at hd'
    exact mul_left_cancel₀ (pow_ne_zero n hp.ne') (hd'.trans (mul_one _).symm)
  have hs:Stable D:=by
    apply stable_of_lower (det_vol_one hd)
    intro p
    have hq:a^p.k*gram D p=gram A p:=by rw [←hu,←speed_gram,hu']
    exact le_of_mul_le_mul_left ((mul_one _).trans_le ((hl p).trans hq.ge))
      (pow_pos hp p.k)
  have hm:=speed_M (det_abs_ne hs.1) u
  rw [hu',hu] at hm
  refine ⟨D,hs,hm,?_⟩
  unfold D
  rw [speed_dual ha hnz,← hu]
  exact speed_short hn _ _
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
lemma Reduced.mono {A:Mat n} {m M:ℝ} (h:Reduced A m) (hm:m≤ M):
    Reduced A M:=by
  obtain ⟨U,hU,hb⟩:=h
  exact ⟨U,hU,fun i => (hb i).trans hm⟩
lemma mahler (hn:0< n) {a D:ℝ} (ha:0< a) (hd:0< D):
    ∃ b M:ℝ,0< b∧0< M ∧
      ∀ A:Mat n,A.det≠0→ a≤ short A→ A.det^2≤ D→ b≤ A.det^2∧Reduced A M:=by
  induction n,hn using Nat.le_induction generalizing a D with
  | base =>
    refine ⟨a,D,ha,hd,?_⟩
    intro A _ h h'
    rw [one_eq] at h
    refine ⟨h,1,Uni.one,?_⟩
    rw [Matrix.mul_one]
    intro i
    fin_cases i
    simpa [squared,Matrix.col] using h'
  | succ s hs ih =>
    obtain ⟨b,M,hb,hM,hi⟩:=ih (a:=3*a/4) (D:=D/a) (by positivity) (by positivity)
    refine ⟨a*b,D/b+M,by positivity,by positivity,?_⟩
    intro A hA hh hu
    obtain ⟨B,C,V,h,hm⟩:=first_link hs (by omega) hA
    have hc:3*a/4≤ short C:=by linarith [h.quotient hs hA]
    have hc':C.det^2≤ D/a:=by
      rw [le_div_iff₀ ha,mul_comm]
      exact (mul_le_mul_of_nonneg_right (hh.trans hm.ge) (sq_nonneg _)).trans
        (h.det.symm.le.trans hu)
    obtain ⟨hc₀,hr⟩:=hi C (h.invert hA).2 hc hc'
    have hb':B.det^2≤ D/b:=by
      rw [le_div_iff₀ hb]
      exact (mul_le_mul_of_nonneg_left hc₀ (sq_nonneg _)).trans (h.det.symm.le.trans hu)
    exact ⟨(mul_le_mul (hh.trans hm.ge) hc₀ hb.le (sq_nonneg _)).trans h.det.symm.le,
      (h.lift hA hM.le hr).mono (by linarith)⟩
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open MeasureTheory
variable {A:Mat n}
def tilde (A:Mat n):Mat n:=A.det•A.adjugateᵀ
lemma tilde_dual (h: |A.det| = 1):tilde A=dual A:=by
  have hi:A.det⁻¹=A.det:=inv_eq_of_mul_eq_one_right
    (by rw [←sq,← sq_abs,h,one_pow])
  rw [dual,Matrix.inv_def,Ring.inverse_eq_inv,hi,Matrix.transpose_smul,tilde]
def Window (n:ℕ) (a:ℝ):={A:Mat n | Stable A∧a≤ short (dual A)}
def Boxed (n:ℕ) (m:ℝ):=
  {A:Mat n | ∀ i j,A i j∈Set.Icc (-Real.sqrt m) (Real.sqrt m)}
lemma boxed_compact (n:ℕ) (m:ℝ):IsCompact (Boxed n m):=by
  exact isCompact_pi_infinite (X:=fun _:Fin n => Fin n→ℝ)
    (s:=fun _ => {v | ∀ j,v j∈Set.Icc (-Real.sqrt m) (Real.sqrt m)})
    (fun _ => isCompact_pi_infinite (s:=fun _ => Set.Icc (-Real.sqrt m) (Real.sqrt m))
      (fun _ => isCompact_Icc))
lemma Width.boxed {m:ℝ} (h:Width A m):A∈Boxed n m:=by
  exact fun i j => abs_le.mp ((sq_coord (A.col j) i).trans (Real.sqrt_le_sqrt (h j)))
lemma cont_gram (p:Pack n):Continuous (fun A:Mat n => gram A p):=by
  have hu:Continuous (fun A:Mat n => A*p.X):=continuous_id.matrix_mul continuous_const
  exact (hu.matrix_transpose.matrix_mul hu).matrix_det
lemma cont_squared:Continuous (@squared n):=by unfold squared;fun_prop
lemma window_closed (hn:0< n) (a:ℝ):IsClosed (Window n a):=by
  let T:={z:Vec n // ZVec z∧z≠0}
  have he:Window n a={A:Mat n | |A.det| = 1} ∩
      {A:Mat n | ∀ p,1≤ gram A p} ∩
      {A:Mat n | ∀ z:T,a≤ squared (tilde A *ᵥ z.val)}:=by
    ext A
    constructor
    · rintro ⟨hA,hc⟩
      refine ⟨⟨hA.1,stable_lower hA⟩,fun z => ?_⟩
      rw [tilde_dual hA.1]
      exact hc.trans (short_le _ z.2.1 z.2.2)
    · rintro ⟨⟨ha,hl⟩,h⟩
      refine ⟨stable_of_lower ha hl,short_ge hn _ ?_⟩
      rw [← tilde_dual ha]
      exact fun z hz hne => h ⟨z,hz,hne⟩
  rw [he,Set.setOf_forall (fun p (A:Mat n) => 1≤ gram A p),
    Set.setOf_forall (fun z:T => fun A:Mat n => a≤ squared (tilde A *ᵥ z.val))]
  refine ((isClosed_eq continuous_id.matrix_det.abs continuous_const).inter
    (isClosed_iInter fun p => isClosed_le continuous_const (cont_gram p))).inter ?_
  refine isClosed_iInter fun z => isClosed_le continuous_const ?_
  have ht:Continuous (@tilde n):=
    continuous_id.matrix_det.smul continuous_id.matrix_adjugate.matrix_transpose
  exact cont_squared.comp (ht.matrix_mulVec continuous_const)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
def score (A:Mat n) (p:Pack n) (a:ℝ):=log (gram A p)+(p.k:ℝ)*a
def Short (A:Mat n) (p:Pack n) (a:ℝ):=
  ∀ q:Pack n,score A p a≤ score A q a ∧
    (p.k≠ q.k→ score A p a< score A q a)
lemma Short.of_eq {A:Mat n} {p q:Pack n} {a:ℝ} (h:Short A p a)
    (hk:q.k=p.k) (hg:score A q a=score A p a):Short A q a:=by
  intro u
  rw [hg,hk]
  exact h u
lemma short_nest_aux {A:Mat n} (ha:A.det≠0) {p q:Pack n} {a b:ℝ}
    (hp:Short A p a) (hq:Short A q b) (hab:b≤ a):Over q.X p.X:=by
  by_contra hn
  obtain ⟨u,v,hu,hv,hm⟩:=submod ha p q hn
  have h₁:=(hp u).2 hu.ne'
  have h₂:=(hq v).1
  have h₃:=Real.log_le_log (mul_pos (gram_pos ha u) (gram_pos ha v)) hm
  rw [Real.log_mul (gram_pos ha u).ne' (gram_pos ha v).ne',
      Real.log_mul (gram_pos ha p).ne' (gram_pos ha q).ne'] at h₃
  have hk:(u.k:ℝ)+v.k=p.k+ (q.k:ℝ):=by exact_mod_cast hv
  have ht:(u.k:ℝ)< p.k:=by exact_mod_cast hu
  unfold score at h₁ h₂
  linarith only [h₁,h₂,h₃,congrArg (fun x => x*b) hk,
    mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hab)]
lemma short_nest {A:Mat n} (ha:A.det≠0) {p q:Pack n} {a b:ℝ}
    (hp:Short A p a) (hq:Short A q b) (hk:p.k≤ q.k):Over q.X p.X:=by
  rcases hk.eq_or_lt with he|hlt
  · have hx:=(hp q).1
    have hy:=(hq p).1
    have hz:score A q a=score A p a:=by
      unfold score at hx hy ⊢
      rw [he] at hx hy ⊢
      linarith only [hx,hy]
    exact short_nest_aux ha hp (hp.of_eq he.symm hz) le_rfl
  · apply short_nest_aux ha hp hq
    by_contra! hlt'
    have hk':(p.k:ℝ)< q.k:=by exact_mod_cast hlt
    have hx:=(hp q).1
    have hy:=(hq p).1
    unfold score at hx hy
    linarith only [hx,hy,mul_pos (sub_pos.mpr hk') (sub_pos.mpr hlt')]
lemma equal_key {A:Mat n} {B:Mat n} (ha:A.det≠0) {p q:Pack n}
    (hk:p.k=q.k) (ho:Over q.X p.X) (h:gram A p=gram A q):key B p=key B q:=by
  obtain ⟨i,X,hx,hfx⟩:=p
  obtain ⟨j,Y,hy,hfy⟩:=q
  change i=j at hk
  subst j
  change Over Y X at ho
  obtain ⟨C,hC⟩:=ho
  change X=Y*C at hC
  subst X
  change vol (A*(Y*C))=vol (A*Y) at h
  rw [←Matrix.mul_assoc,vol_right] at h
  have hp:=(full_pos _).mp (((full_sq _).mpr ha).mul hfy)
  have he:C.det^2=1:=mul_left_cancel₀ hp.ne' (h.trans (mul_one _).symm)
  have hd: |C.det| = 1:=by nlinarith [sq_abs C.det,abs_nonneg C.det]
  exact congrArg (Sigma.mk (β:=fun r => Rows n r→ℝ) i)
    (show (fun f => |minor (B*(Y*C)) f|)=fun f => |minor (B*Y) f| from
      funext (fun f => by rw [← Matrix.mul_assoc,minor_right,abs_mul,hd,mul_one]))
lemma short_tie {A B:Mat n} (ha:A.det≠0) {p q:Pack n} {a:ℝ}
    (h:Short A p a) (he:score A q a=score A p a):key B p=key B q:=by
  have hk:p.k=q.k:=Classical.byContradiction (fun hn => ((h q).2 hn).ne he.symm)
  refine equal_key ha hk (short_nest ha h (h.of_eq hk.symm he) hk.le) ?_
  unfold score at he
  rw [hk] at he
  have hh:=congrArg exp (add_right_cancel he)
  rw [exp_log (gram_pos ha q),exp_log (gram_pos ha p)] at hh
  exact hh.symm
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
variable {A:Mat n}
lemma score_key {p q:Pack n} (h:key A p=key A q) (x:Euc n) (a:ℝ):
    score (dil A x) p a=score (dil A x) q a:=by
  have he:p.k=q.k:=congrArg Sigma.fst h
  rw [score,score,gram_cauchy,gram_cauchy,h,he]
@[simp] lemma score_rep (p:Pack n) (x:Euc n) (a:ℝ):
    score (dil A x) (rep (mark A p)) a=score (dil A x) p a:=
  score_key (key_rep (mark A p)) x a
lemma score_small {p:Pack n} {a:ℝ} (ha:0≤ a) (h:score A p a<0):
    gram A p<1:=by
  by_contra! hh
  exact h.not_ge (add_nonneg (log_nonneg hh) (mul_nonneg (Nat.cast_nonneg _) ha))
lemma score_cont (hn:0< n) (ha:A.det≠0) (p:Pack n) (a:ℝ):
    Continuous (fun x => score (dil A x) p a):=
  ((gram_cont A p).log (fun x => (gram_pos (by rw [dil_det hn]; exact ha) p).ne')).add
    continuous_const
def wins (v:Mark A) (x:Euc n) (a:ℝ):=
  0< a∧score (dil A x) (rep v) a<0 ∧
  ∀ w:Mark A,w≠ v→ score (dil A x) (rep v) a< score (dil A x) (rep w) a
def cut (v:Mark A):={x:Euc n | ∃ a,wins v x a}
lemma cut_small {v:Mark A} {x:Euc n} (h:x∈cut v):
    gram (dil A x) (rep v)<1:=by
  obtain ⟨a,ha,hv,_⟩:=h
  exact score_small ha.le hv
lemma cut_open (hn:0< n) (ha:A.det≠0) (v:Mark A):IsOpen (cut v):=by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  obtain ⟨a,ha',hv,hm⟩:=hx
  obtain ⟨F,hF⟩:=local_marks ha x
  have hn': ∀ᶠ y in 𝓝 x,score (dil A y) (rep v) a<0:=
    (score_cont hn ha (rep v) a).continuousAt.eventually (Iio_mem_nhds hv)
  have he: ∀ᶠ y in 𝓝 x,∀ w∈F,w≠ v →
      score (dil A y) (rep v) a< score (dil A y) (rep w) a:=by
    apply (eventually_all_finset F).mpr
    intro w _
    by_cases hw:w=v
    · simp [hw]
    · filter_upwards [isOpen_lt (score_cont hn ha (rep v) a)
        (score_cont hn ha (rep w) a) |>.mem_nhds (hm w hw)] with y hy
      exact fun _ => hy
  change ∀ᶠ y in 𝓝 x,y∈cut v
  filter_upwards [hF,hn',he] with y hy hy' hy''
  refine ⟨a,ha',hy',fun w hw => ?_⟩
  rcases lt_or_ge (score (dil A y) (rep w) a) 0 with hl|hl
  · exact hy'' _ (hy w (score_small ha'.le hl)) hw
  · exact hy'.trans_le hl
lemma wins_short {v:Mark A} {x:Euc n} {a:ℝ} (h:wins v x a):
    Short (dil A x) (rep v) a:=by
  intro q
  by_cases he:mark A q=v
  · subst v
    have hk:(rep (mark A q)).k=q.k:=congrArg Sigma.fst (key_rep (mark A q))
    simp [hk]
  · have hh:=h.2.2 _ he
    rw [score_rep] at hh
    exact ⟨hh.le,fun _ => hh⟩
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
variable {A:Mat n}
lemma cut_exists (hn:0< n) (ha:A.det≠0) (x:Euc n)
    (p:Pack n) (hp:gram (dil A x) p<1): ∃ v:Mark A,x∈cut v:=by
  let B:=dil A x
  have hd:B.det≠0:=by unfold B; rw [dil_det hn]; exact ha
  have hs:log (gram B p)<0:=(log_neg_iff (gram_pos hd p)).mpr hp
  obtain ⟨F,hF⟩:=local_marks ha x
  let slope:Mark A × Mark A→ℝ:=fun z =>
    (log (gram B (rep z.2)) - log (gram B (rep z.1))) /
    ((rep z.1).k - ((rep z.2).k:ℝ))
  have hr:0 < -log (gram B p)/((p.k:ℝ)+1):=
    div_pos (neg_pos.mpr hs) (by positivity)
  obtain ⟨a,⟨ha',ha''⟩,havo⟩:=(Set.Ioo_infinite hr).exists_notMem_finset
    ((F ×ˢ F).image slope)
  have hp':score B p a<0:=by
    have hh:=(lt_div_iff₀ (by positivity:(0:ℝ)<(p.k:ℝ)+1)).mp ha''
    unfold score
    linarith only [ha',hh]
  have hmark: ∀ q:Pack n,score B q a<0→ mark A q∈F:=by
    intro q hq
    apply hF.self_of_nhds
    apply score_small ha'.le
    rw [score_rep]
    exact hq
  obtain ⟨v,hv,hm⟩:=Finset.exists_min_image F (fun w => score B (rep w) a)
    ⟨_,hmark p hp'⟩
  have hv':score B (rep v) a<0:=
    ((hm _ (hmark p hp')).trans_eq (score_rep p x a)).trans_lt hp'
  have ht: ∀ q:Pack n,score B (rep v) a=score B q a→(rep v).k=q.k:=by
    intro q hq
    by_contra hne
    have hkr:(rep (mark A q)).k=q.k:=congrArg Sigma.fst (key_rep (mark A q))
    have hvq:(rep v).k≠(rep (mark A q)).k:=by rw [hkr]; exact hne
    have hneq:((rep v).k:ℝ) - (rep (mark A q)).k≠0:=
      sub_ne_zero.mpr (by exact_mod_cast hvq)
    apply havo
    refine Finset.mem_image.mpr ⟨(v,mark A q),
      Finset.mem_product.mpr ⟨hv,hmark q (hq ▸ hv')⟩,?_⟩
    have he:score B (rep v) a=score B (rep (mark A q)) a:=
      hq.trans (score_rep q x a).symm
    unfold score at he
    apply (div_eq_iff hneq).mpr
    linarith only [he]
  have hmin:Short B (rep v) a:=by
    intro q
    have hle:score B (rep v) a≤ score B q a:=by
      rcases lt_or_ge (score B q a) 0 with hq|hq
      · exact (hm _ (hmark q hq)).trans_eq (score_rep q x a)
      · exact hv'.le.trans hq
    exact ⟨hle,fun hne => hle.lt_of_ne (fun h => hne (ht _ h))⟩
  refine ⟨v,a,ha',hv',fun w hw => (hmin (rep w)).1.lt_of_ne (fun he => hw ?_)⟩
  apply Subtype.ext
  have hkey:key A (rep v)=key A (rep w):=short_tie hd hmin he.symm
  simpa using hkey.symm
lemma stable_of_no_cut (hn:0< n) (ha: |A.det| = 1) (x:Euc n)
    (h: ∀ v:Mark A,x∉cut v):Stable (dil A x):=by
  have hd:A.det≠0:=by intro h0; simp [h0] at ha
  refine ⟨by rw [dil_det hn,ha],fun k _ _ U hU hne => ?_⟩
  have hf:Full U:=Full.right (X:=dil A x) ((full_pos _).mpr
    ((vol_nn _).lt_of_ne (Ne.symm hne)))
  by_contra! hm
  obtain ⟨v,hv⟩:=cut_exists hn hd x ⟨k,U,hU,hf⟩ hm
  exact h v hv
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
variable {A:Mat n}
def okMinor (v:Mark A) (h:Rows n (rep v).k):Prop:=
    minor (A*(rep v).X) h≠0
def loss (v:Mark A) (h:Rows n (rep v).k):=
    log |minor (A*(rep v).X) h| - log (((rep v).k.factorial:ℝ)+1)
lemma normal_lb {v:Mark A} {h:Rows n (rep v).k} (hh:okMinor v h)
    (x:Euc n) (hx:x∈cut v):loss v h ≤ ⟪x,normal (rows h)⟫:=by
  have hm:=small_bound (cut_small hx) h
  rw [fact_normal x (minor_injective hh)] at hm
  unfold loss
  have hp:0< exp (-⟪x,normal (rows h)⟫) * |minor (A*(rep v).X) h|:=
    mul_pos (exp_pos _) (abs_pos.mpr hh)
  have hs:=Real.log_le_log hp hm
  rw [Real.log_mul (exp_pos _).ne' (abs_pos.mpr hh).ne',log_exp] at hs
  linarith only [hs]
lemma normal_loss {v:Mark A} {h:Rows n (rep v).k} (hh:okMinor v h)
    {T:ℝ} (ht:(((rep v).k.factorial:ℝ)+1)*exp T < |minor (A*(rep v).X) h|):
    T≤ loss v h:=by
  unfold loss
  have hs:=Real.log_le_log (by positivity) ht.le
  rw [Real.log_mul (by positivity) (exp_pos _).ne',log_exp] at hs
  linarith only [hs]
def normals (n:ℕ):Finset (Euc n):=(Finset.univ:Finset (Finset (Fin n))).image normal
lemma near_normals (ha:A.det≠0) (T:ℝ):
    ∃ s:Finset (Mark A),∀ v∉s,∃ p∈normals n,∀ x∈cut v,T ≤ ⟪x,p⟫:=by
  let F:=finite_keys A ha (fun r _ => ((r.factorial:ℝ)+1)*exp T)
  refine ⟨F.toFinset,fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset] at hv
  change ¬ ∀ h,|minor (A*(rep v).X) h| ≤ (((rep v).k.factorial:ℝ)+1)*exp T at hv
  push Not at hv
  obtain ⟨h,ht⟩:=hv
  have hh:okMinor v h:=abs_pos.mp ((by positivity:0 <
    (((rep v).k.factorial:ℝ)+1)*exp T).trans ht)
  exact ⟨normal (rows h),Finset.mem_image_of_mem normal (mem_univ _),
    fun x hx => (normal_loss hh ht).trans (normal_lb hh x hx)⟩
lemma rank_flag {x:Euc n} (hn:0< n) (ha: |A.det| = 1) {v:Mark A} (hv:x∈cut v):
    0<(rep v).k∧(rep v).k< n:=
  minimal_rank (by rw [dil_det hn,ha]) (cut_small hv)
lemma cmp_flag {x:Euc n} (hn:0< n) (ha:A.det≠0) {v w:Mark A}
    (hv:x∈cut v) (hw:x∈cut w) (hk:(rep w).k≤(rep v).k):
    Over (A*(rep v).X) (A*(rep w).X)∧((rep w).k=(rep v).k→ w=v):=by
  obtain ⟨a,hva⟩:=hv
  obtain ⟨b,hwb⟩:=hw
  have hd:(dil A x).det≠0:=by rw [dil_det hn]; exact ha
  refine ⟨(short_nest hd (wins_short hwb) (wins_short hva) hk).left A,fun he => ?_⟩
  by_contra hwv
  have hp:=hva.2.2 _ hwv
  have hq:=hwb.2.2 _ (Ne.symm hwv)
  unfold score at hp hq
  rw [he] at hp hq
  linarith only [hp,hq]
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
variable {A:Mat n}
def flat (F:Finset (Fin n)):Submodule ℝ (Euc n) where
  carrier:={x | ∀ i∉F,∀ j∉F,x i=x j}
  zero_mem':=by simp
  add_mem':=by
    intro x y hx hy i hi j hj
    simp [hx i hi j hj,hy i hi j hj]
  smul_mem':=by
    intro c x hx i hi j hj
    simp [hx i hi j hj]
lemma normal_flat (F:Finset (Fin n)):normal F∈flat F:=by
  intro i hi j hj
  simp [normal,hi,hj]
lemma flat_step {G F:Finset (Fin n)} (hs:G⊆F) (hc:G.card< F.card)
    (hf:F.card< n) {W:Submodule ℝ (Euc n)} (hn:normal F∈W):
    W ⊓ flat G< W ⊓ flat F:=by
  obtain ⟨i,hi,hg⟩:=Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,_,hj⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (show F.card<(Finset.univ:Finset (Fin n)).card by simpa using hf)
  refine lt_of_le_not_ge (inf_le_inf_left W (show flat G≤ flat F from
    fun x hx a ha b hb => hx a (mt (@hs a) ha) b (mt (@hs b) hb))) ?_
  intro hl
  have h:normal F∈flat G:=
    (show normal F∈W ⊓ flat G from hl ⟨hn,normal_flat _⟩).2
  have he:=h i hg j (mt (@hs j) hj)
  simp [normal,hi,hj] at he
lemma ranks_below (hn:0< n) (ha: |A.det| = 1) (x:Euc n) (s:Finset (Mark A))
    (hs: ∀ v∈s,x∈cut v) (W:Submodule ℝ (Euc n))
    (hw: ∀ v∈s,∀ h,okMinor v h→ normal (rows h)∈W) (F:Finset (Fin n))
    (hf: ∀ v∈s,∃ h,okMinor v h∧rows h⊆F):
    ∃ G⊆F,(G = ∅ ∨ ∃ v∈s,G.card=(rep v).k) ∧
      s.card≤ Module.finrank ℝ (W ⊓ flat G:Submodule ℝ (Euc n)):=by
  have hd:A.det≠0:=by intro he; simp [he] at ha
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    rcases Finset.eq_empty_or_nonempty s with he|hne
    · subst s
      exact ⟨∅,Finset.empty_subset _,Or.inl rfl,by simp⟩
    obtain ⟨v,hv,hmax⟩:=Finset.exists_max_image s (fun v => (rep v).k) hne
    obtain ⟨h,hh,hf'⟩:=hf v hv
    have hr:=rows_card (minor_injective hh)
    have hl:=rank_flag hn ha (hs v hv)
    have he:=ih (s.erase v) (Finset.erase_ssubset hv)
      (fun u hu => hs u (Finset.mem_of_mem_erase hu))
      (fun u hu => hw u (Finset.mem_of_mem_erase hu)) (rows h)
    have sup: ∀ u∈s.erase v,∃ g,okMinor u g∧rows g⊆rows h:=by
      intro u hu
      have hu':=Finset.mem_of_mem_erase hu
      have hc:=(cmp_flag hn hd (hs v hv) (hs u hu') (hmax u hu')).1
      obtain ⟨g,hg,hg'⟩:=hc.pull_minor (((full_sq _).mpr hd).mul (rep u).full) hh
      refine ⟨g,hg,?_⟩
      intro i hi
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
      obtain ⟨k,hk⟩:=hg' ⟨j,rfl⟩
      exact Finset.mem_image.mpr ⟨k,mem_univ _,hk⟩
    obtain ⟨G,hG,heG,hbound⟩:=he sup
    have hc:G.card<(rows h).card:=by
      rw [hr]
      rcases heG with hG0|⟨u,hu,hu'⟩
      · simp [hG0,hl.1]
      · obtain ⟨hne,hu''⟩:=Finset.mem_erase.mp hu
        rw [hu']
        exact (hmax u hu'').lt_of_ne (mt (cmp_flag hn hd (hs v hv)
          (hs u hu'') (hmax u hu'')).2 hne)
    have hlt:=Submodule.finrank_lt_finrank_of_lt
      (flat_step hG hc (hr.trans_lt hl.2) (hw v hv h hh))
    exact ⟨rows h,hf',.inr ⟨v,hv,hr⟩,by
      rw [← Finset.card_erase_add_one hv]
      exact Nat.succ_le_of_lt (hbound.trans_lt hlt)⟩
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real
variable {A:Mat n}
lemma blockerRank (hn:0< n) (ha: |A.det| = 1)
    (s:Finset (Mark A)) (hx: ∃ x,∀ i∈s,x∈cut i)
    (S:Finset (Euc n)) (hc:S.card< s.card):
    ∃ p,p∉Submodule.span ℝ (S:Set (Euc n)) ∧
      Flags.Tight {y | ∀ i∈s,y∈cut i} p:=by
  obtain ⟨x,hx⟩:=hx
  have hd:A.det≠0:=by intro h; simp [h] at ha
  let W:=Submodule.span ℝ (S:Set (Euc n))
  by_contra ht
  have hw: ∀ v∈s,∀ h,okMinor v h→ normal (rows h)∈W:=by
    intro v hv h hh
    by_contra he
    exact ht ⟨normal (rows h),he,-loss v h,fun y hy => by
      rw [neg_neg]; exact normal_lb hh y (hy v hv)⟩
  have hall: ∀ v∈s,∃ h,okMinor v h∧rows h⊆Finset.univ:=by
    intro v _
    obtain ⟨h,hh⟩:=(((full_sq _).mpr hd).mul (rep v).full).has_minor
    exact ⟨h,hh,Finset.subset_univ _⟩
  obtain ⟨G,_,_,hG⟩:=ranks_below hn ha x s hx W hw Finset.univ hall
  have hW:Module.finrank ℝ W≤ S.card:=finrank_span_finset_le_card S
  exact hc.not_ge ((hG.trans (Submodule.finrank_mono inf_le_left)).trans hW)
lemma blockerWidth (hn:0< n) (ha: |A.det| = 1)
    (s:Finset (Mark A)) (hx: ∃ x,∀ i∈s,x∈cut i):s.card≤ n:=by
  obtain ⟨x,hx⟩:=hx
  have hd:A.det≠0:=by intro h; simp [h] at ha
  refine le_trans ?_ (Finset.card_range n).le
  apply Finset.card_le_card_of_injOn (fun v:Mark A => (rep v).k)
  · exact fun v hv => Finset.mem_range.mpr (rank_flag hn ha (hx v hv)).2
  · exact fun v hv w hw he => (cmp_flag hn hd (hx w hw) (hx v hv) he.le).2 he
lemma stable_translate (hn:0< n) (ha: |A.det| = 1):
    ∃ d:Vec n,(∀ i,0< d i)∧(∏ i,d i)=1∧Stable (diagonal d*A):=by
  have hd:A.det≠0:=by intro h; simp [h] at ha
  let B:Flags.Blocker (Mark A) (Euc n) n:=
    ⟨cut,cut_open hn hd,normals n,near_normals hd,blockerRank hn ha,blockerWidth hn ha⟩
  obtain ⟨x,hx⟩:=Flags.gap B
  exact ⟨scale x,fun i => exp_pos _,dil_prod hn x,stable_of_no_cut hn ha x hx⟩
lemma orbit (hn:0< n):OrbitStability n:=by
  intro A ha
  obtain ⟨d,hpos,hprod,hst⟩:=stable_translate hn ha
  refine ⟨diagonal d*A,fun _ => d,fun _ => 1,hst,fun _ =>
    ⟨hpos,hprod,Z.one,by simp⟩,?_⟩
  intro i j
  simp only [Matrix.mul_one]
  exact tendsto_const_nhds
end Mnk.Frame
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
def upsq (x:ℝ):=max x 0^2
lemma upsq_mono:Monotone upsq:=
  fun _ _ h => (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr
    (max_le_max h le_rfl)
lemma upsq_pair (x:ℝ):upsq x+upsq (-x)=x^2:=by
  unfold upsq
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
lemma upsq_pair_bound (e h:ℝ) (hh:0< h):
    upsq (2*e+h)+upsq (-2*e+h)≤(4+2*h)*e^2+(2*h+2*h^2):=by
  have h0: ∀ t:ℝ,0≤ t →
      upsq (2*t+h)+upsq (-2*t+h)≤(4+2*h)*t^2+(2*h+2*h^2):=by
    intro t ht
    have hle:=upsq_mono (show -2*t+h≤ h by linarith)
    refine (add_le_add le_rfl hle).trans ?_
    unfold upsq
    rw [max_eq_left (by positivity:0≤2*t+h),max_eq_left hh.le]
    nlinarith only [mul_nonneg hh.le (sq_nonneg (t-1))]
  rcases le_total 0 e with he|he
  · apply h0 _ he
  · simpa only [mul_neg,neg_mul,neg_neg,neg_sq,add_comm] using h0 (-e) (neg_nonneg.mpr he)
def spair (A:Mat n) (i:Fin n) (h:ℝ) (y:Tor n):ℝ:=
  upsq (slopeQ A i h y)+upsq (-slopeQ A i h (y-shift A i h))
lemma cont_upsq:Continuous upsq:=(continuous_id.max continuous_const).pow 2
lemma cont_spair (A:Mat n) (i:Fin n) (h:ℝ):Continuous (spair A i h):=
  (cont_upsq.comp (cont_slopeQ A i h)).add
    (cont_upsq.comp ((cont_slopeQ A i h).comp (continuous_id.sub continuous_const)).neg)
lemma sum_spair {A:Mat n} (hA:A.det≠0) {h:ℝ} (hh:0< h) (y:Tor n):
    ∑ i,spair A i h y≤(4+2*h)*Q A y+n*(2*h+2*h^2):=by
  obtain ⟨x,rfl,hx⟩:=nearest hA y
  rw [hx,squared,Finset.mul_sum,show (n:ℝ)*(2*h+2*h^2) = ∑ _:Fin n,(2*h+2*h^2) from by simp [mul_add],← Finset.sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  have hp:slopeQ A i h (circle x)≤2*(A *ᵥ x) i+h:=by
    rw [slopeQ,div_le_iff₀ hh,hx]
    linarith [Q_le_shift hA i h x]
  have hm: -slopeQ A i h (circle x-shift A i h) ≤ -2*(A *ᵥ x) i+h:=by
    have hj:=Q_le_shift hA i (-h) x
    rw [shift_neg,← sub_eq_add_neg] at hj
    rw [slopeQ,sub_add_cancel,← neg_div,div_le_iff₀ hh,hx]
    linarith
  exact (add_le_add (upsq_mono hp) (upsq_mono hm)).trans (upsq_pair_bound _ _ hh)
lemma integral_spair (A:Mat n) (i:Fin n) (h:ℝ):
    (∫ y,spair A i h y ∂μ n) = ∫ y,slopeQ A i h y^2 ∂μ n:=by
  let g:=fun y => upsq (-slopeQ A i h y)
  have hg:Continuous g:=cont_upsq.comp (cont_slopeQ A i h).neg
  have hf:Integrable (fun y => upsq (slopeQ A i h y)) (μ n):=tor_integrable (cont_upsq.comp (cont_slopeQ A i h))
  have hi:Integrable (fun y => g (y-shift A i h)) (μ n):=
    tor_integrable (hg.comp (continuous_id.sub continuous_const))
  change (∫ y,upsq (slopeQ A i h y)+g (y-shift A i h) ∂μ n)= _
  rw [integral_add hf hi,
    integral_sub_right_eq_self g,← integral_add hf (tor_integrable hg)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => upsq_pair _)
lemma difference_energy {A:Mat n} (hA:A.det≠0) {h:ℝ} (hh:0< h):
    ∑ i,(∫ y,slopeQ A i h y^2 ∂μ n) ≤
    (4+2*h)*M A+n*(2*h+2*h^2):=by
  have hi: ∀ i∈(univ:Finset (Fin n)),Integrable (spair A i h) (μ n):=
    fun i _ => tor_integrable (cont_spair A i h)
  have hq:=(Q_integrable A).const_mul (4+2*h)
  simp_rw [← integral_spair]
  rw [← integral_finsetSum _ hi]
  have h':=integral_mono (integrable_finsetSum _ hi)
    (hq.add (integrable_const (n*(2*h+2*h^2)))) (sum_spair hA hh)
  simpa [integral_add hq (integrable_const _),integral_const_mul,M] using h'
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50FreqMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50FreqHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50FreqProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
abbrev Freq (n:ℕ):=Fin n→ℤ
def kz (k:Freq n):Vec n:=fun i => (k i:ℝ)
def freq (A:Mat n) (k:Freq n):Euc n:=eImage (dual A) (kz k)
def phase (z:ℝ): ℂ:=Complex.exp (z*Complex.I)
lemma mFourier_vec (k:Freq n) (x:Vec n):
    mFourier k (circle x)=phase (2*π*(kz k ⬝ᵥ x)):=by
  simp only [mFourier,circle,ContinuousMap.coe_mk,fourier_coe_apply,phase,dotProduct,
    Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]
  refine prod_congr rfl ?_
  intro i _
  simp only [kz,Complex.ofReal_intCast,Complex.ofReal_one,Complex.ofReal_ofNat,div_one]
  congr 1
  ring
lemma character_add (k:Freq n) (x y:Tor n):
    mFourier k (x+y)=mFourier k x*mFourier k y:=by
  obtain ⟨x,rfl⟩:=quotient_circle.surjective x
  obtain ⟨y,rfl⟩:=quotient_circle.surjective y
  rw [← circle_add,mFourier_vec,mFourier_vec,mFourier_vec,dotProduct_add,mul_add]
  simp [phase,add_mul,Complex.exp_add]
lemma character_zero (k:Freq n):mFourier k 0=1:=by
  simp [mFourier]
lemma character_shift (A:Mat n) (k:Freq n) (i:Fin n) (h:ℝ):
    mFourier k (shift A i h)=phase (2*π*(freq A k i)*h):=by
  rw [shift,mFourier_vec,dotProduct_mulVec,← mulVec_transpose,dotProduct_single,← mul_assoc]
  rfl
lemma character_physical (A:Mat n) (k:Freq n) (x:Vec n):
    mFourier k (circle (A⁻¹ *ᵥ x))=phase (2*π*⟪freq A k,WithLp.toLp 2 x⟫):=by
  rw [mFourier_vec,dotProduct_mulVec,← mulVec_transpose]
  simp only [PiLp.inner_apply,Real.inner_apply,freq,eImage,dual]
  simp [dotProduct,mul_comm]
lemma hm_integral {G:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f:Tor n→ G} (hf:Continuous f):Integrable f (μ n):=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma coeff_shift (f:Tor n → ℂ) (t:Tor n) (k:Freq n):
    mFourierCoeff (fun x => f (x+t)) k=mFourier k t*mFourierCoeff f k:=by
  change (∫ x,mFourier (-k) x*f (x+t) ∂μ n)=mFourier k t *
    ∫ x,mFourier (-k) x*f x ∂μ n
  rw [← integral_add_right_eq_self (μ:=μ n) (fun x=>mFourier (-k) x*f x) t,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [character_add,← mul_assoc,← mul_assoc,mul_comm (mFourier k t) (mFourier (-k) x),
    mul_assoc (mFourier (-k) x),← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply,
    mul_one]
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SpecEnergyMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50SpecEnergyHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SpecEnergyProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
def Qhat (A:Mat n):Freq n → ℂ:=mFourierCoeff (fun x => (Q A x:ℂ))
lemma cont_QC (A:Mat n):Continuous (fun x => (Q A x:ℂ)):=
  Complex.continuous_ofReal.comp (cont_Q A)
lemma Qhat_zero (A:Mat n):Qhat A 0=(M A:ℂ):=by
  unfold Qhat mFourierCoeff M μ
  simp [mFourier_zero,integral_complex_ofReal]
lemma parseval_le (f:Tor n→ℝ) (hf:Continuous f) (S:Finset (Freq n)):
    ∑ k∈S,‖mFourierCoeff (fun y => (f y:ℂ)) k‖^2 ≤ ∫ y,f y^2 ∂μ n:=by
  let g:C(Tor n,ℂ):=⟨_,Complex.continuous_ofReal.comp hf⟩
  have hp:=hasSum_sq_mFourierCoeff (g.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at hp
  refine (hp.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans ?_
  rw [hp.tsum_eq]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [g.coeFn_toLp (p:=2) (𝕜:=ℂ) (μ n)] with y hy
  unfold μ at hy
  rw [hy]
  change ‖(f y:ℂ)‖^2= _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
def wedge (x h:ℝ): ℂ:=(phase (x*h)-1)/(h:ℂ)
lemma slope_character (A:Mat n) (i:Fin n) (h:ℝ) (k:Freq n):
    mFourierCoeff (fun y => (slopeQ A i h y:ℂ)) k =
      wedge (2*π*freq A k i) h*Qhat A k:=by
  let t:=shift A i h
  let f:=fun y => (Q A y:ℂ)
  let g:=fun y => mFourier (-k) y*f y
  let b:=fun y => mFourier (-k) y*f (y+t)
  have hi:Integrable b (μ n):=hm_integral ((mFourier (-k)).continuous.mul
    ((cont_QC A).comp (continuous_id.add continuous_const)))
  have hj:Integrable g (μ n):=hm_integral ((mFourier (-k)).continuous.mul (cont_QC A))
  have he:(∫ y,b y ∂μ n)=phase (2*π*freq A k i*h)*Qhat A k:=by
    rw [← character_shift]
    exact coeff_shift f t k
  calc
    _ = ∫ y,(h:ℂ)⁻¹*(b y-g y) ∂μ n:=by
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      simp only [slopeQ,smul_eq_mul,b,g,f,t,Complex.ofReal_div,Complex.ofReal_sub]
      ring
    _= _:=by
      rw [integral_const_mul,integral_sub hi hj,he]
      change _*(_ - Qhat A k)= _
      unfold wedge
      ring
lemma slope_parseval {A:Mat n} (hA:A.det≠0) (S:Finset (Freq n)) {h:ℝ}
    (hh:0< h): ∑ k∈S,∑ i,‖wedge (2*π*freq A k i) h*Qhat A k‖^2 ≤
    (4+2*h)*M A+n*(2*h+2*h^2):=by
  rw [sum_comm]
  refine le_trans ?_ (difference_energy hA hh)
  refine sum_le_sum (fun i _ => ?_)
  simpa only [slope_character] using parseval_le _ (cont_slopeQ A i h) S
lemma wedge_limit (x:ℝ):Tendsto (wedge x) (𝓝[>] (0:ℝ)) (𝓝 ((x:ℂ)*Complex.I)):=by
  have hd:HasDerivAt (fun h:ℝ => phase (x*h)) ((x:ℂ)*Complex.I) 0:=by
    have hb:HasDerivAt (fun h:ℝ => (h:ℂ)) 1 0:=by
      simpa using! Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
    simpa [phase] using ((hb.const_mul (x:ℂ)).mul_const Complex.I).cexp
  have ht:=hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  unfold wedge
  simpa [phase,Complex.real_smul,div_eq_mul_inv,mul_comm] using! ht
lemma sobolev {A:Mat n} (hA:A.det≠0) (S:Finset (Freq n)):
    ∑ k∈S,π^2 * ‖freq A k‖^2 * ‖Qhat A k‖^2≤ M A:=by
  have hl:Tendsto (fun h => ∑ k∈S,∑ i,‖wedge (2*π*freq A k i) h*Qhat A k‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ k∈S,∑ i,(2*π*freq A k i)^2 * ‖Qhat A k‖^2)):=by
    refine tendsto_finsetSum _ (fun k _ => tendsto_finsetSum _ (fun i _ => ?_))
    have h:=((wedge_limit (2*π*freq A k i)).mul_const (Qhat A k)).norm.pow 2
    simpa only [norm_mul,mul_pow,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,sq_abs,
      mul_one,one_pow] using h
  have hr:Tendsto (fun h:ℝ => (4+2*h)*M A+n*(2*h+2*h^2)) (𝓝[>] 0) (𝓝 (4*M A)):=by
    simpa using (show Continuous (fun h:ℝ => (4+2*h)*M A+n*(2*h+2*h^2)) by fun_prop).continuousWithinAt
      (x:=(0:ℝ)) (s:=Set.Ioi 0) |>.tendsto
  have h:=le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact slope_parseval hA S hh)
  apply (mul_le_mul_iff_right₀ (by norm_num:(0:ℝ)<4)).mp
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)
end Mnk
end
end
section
open MeasureTheory Matrix Finset Real Metric Set Filter Topology
open scoped ENNReal
namespace Mnk
variable {n:ℕ}
lemma cap_integral1 (n:ℕ) (hn:0< n) (c R:ℝ) (hR:0≤ R)
    (h:c=2*R^2):
    (n:ℝ)* (∫ y in Ioi (0:ℝ),y^(n-1)*max (c-2*y^2) 0) =
       c*R^n/(n/2+1:ℝ):=by
  have he: ∫ y in Ioi (0:ℝ),y^(n-1)*max (c-2*y^2) 0 =
      ∫ y in (0:ℝ)..R,(c*y^(n-1) - 2*y^(n+1)):=by
    rw [intervalIntegral.integral_of_le hR,← Ioi_inter_Iic,← setIntegral_indicator measurableSet_Iic]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    have hy':0< y:=hy
    by_cases hr:y≤ R
    · rw [indicator_of_mem (Set.mem_Iic.mpr hr),max_eq_left (show 0≤ c-2*y^2 by nlinarith),show n+1=(n-1)+2 by omega,
        pow_add]
      ring
    · rw [indicator_of_notMem (mt Set.mem_Iic.mp hr),max_eq_right (show c-2*y^2≤0 by nlinarith),mul_zero]
  have hb:0<(n:ℝ):=by exact_mod_cast hn
  rw [he,intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow,zero_pow (by omega),zero_pow (by omega),Nat.sub_add_cancel hn,
    Nat.cast_sub hn,Nat.cast_one,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ,h,sub_add_cancel]
  field_simp
  ring
noncomputable def ballV (n:ℕ):ℝ:=(√π)^n/Gamma ((n:ℝ)/2+1)
lemma ballV_pos (n:ℕ):0< ballV n:=
  div_pos (pow_pos (sqrt_pos_of_pos pi_pos) _) (Gamma_pos_of_pos (by positivity))
lemma volume_unit {n:ℕ} (hn:0< n):
    volume.real (ball (0:Euc n) 1)=ballV n:=by
  have:NeZero n:=⟨hn.ne'⟩
  rw [measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.ofReal_one,
    one_pow,one_mul]
  exact ENNReal.toReal_ofReal (ballV_pos n).le
lemma cap_integral (hn:0< n) {c:ℝ} (hc:0≤ c):
    (∫ x:Euc n,max (c - 2*‖x‖^2) 0) =
      c*((√(c/2) * √π)^n/Gamma ((n:ℝ)/2+2)):=by
  have:NeZero n:=⟨hn.ne'⟩
  have h:=cap_integral1 n hn c (√(c/2)) (sqrt_nonneg _)
    (by rw [sq_sqrt (by positivity)]; ring)
  rw [integral_fun_norm_addHaar volume (fun r:ℝ => max (c - 2*r^2) 0),
      finrank_euclideanSpace,Fintype.card_fin,volume_unit hn,nsmul_eq_mul]
  simp only [smul_eq_mul]
  rw [mul_left_comm (n:ℝ),h,show (n:ℝ)/2+2=((n:ℝ)/2+1)+1 by ring,
      Gamma_add_one (by positivity)]
  unfold ballV
  rw [mul_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring
end Mnk
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
def stitch (x:ℝ) (y:Euc n):Euc (n+1):=
  WithLp.toLp 2 (Fin.cons x (WithLp.ofLp y):Vec (n+1))
@[simp] lemma stitch_zero (x:ℝ) (y:Euc n):stitch x y 0=x:=by simp [stitch]
@[simp] lemma stitch_succ (x:ℝ) (y:Euc n) (i:Fin n):stitch x y i.succ=y i:=by
  simp [stitch]
lemma stitch_norm (x:ℝ) (y:Euc n): ‖stitch x y‖^2=x^2 + ‖y‖^2:=by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp
lemma stitch_injective:Function.Injective (fun p:ℝ × Euc n => stitch p.1 p.2):=by
  intro p q h
  refine Prod.ext ?_ ?_
  · simpa using congrArg (fun y:Euc (n+1) => y 0) h
  · ext i
    simpa using congrArg (fun y:Euc (n+1) => y i.succ) h
lemma stitch_preserving:MeasurePreserving (fun p:ℝ × Euc n => stitch p.1 p.2)
    (volume.prod volume) volume:=by
  have h:=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1) => ℝ) 0).symm
  have h':=(PiLp.volume_preserving_toLp (Fin (n+1))).comp
    (h.comp ((MeasurePreserving.id (volume:Measure ℝ)).prod
      (PiLp.volume_preserving_ofLp (Fin n))))
  convert! h' using 1
  funext p
  simp only [Function.comp_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero',stitch]
  rfl
def latit (x:ℝ):ℝ:= √(1-x^2)
lemma latit_nn (x:ℝ):0≤ latit x:=sqrt_nonneg _
lemma stitch_ball (x:ℝ) (y:Euc n):
    stitch x y∈ball 0 1↔y∈ball 0 (latit x):=by
  rw [mem_ball,dist_zero_right,mem_ball,dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,stitch_norm,latit,lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> linarith
lemma volume_ballR (hn:0< n) {r:ℝ} (hr:0≤ r):
    volume.real (ball (0:Euc n) r)=r^n*ballV n:=by
  have:NeZero n:=⟨hn.ne'⟩
  rw [measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr]
  exact congrArg (r^n * ·) (ENNReal.toReal_ofReal (ballV_pos n).le)
lemma slice_inner (hn:0< n) (f:ℝ→ℝ) (x:ℝ):
    (∫ y:Euc n,(ball (0:Euc (n+1)) 1).indicator (fun z => f (z 0)) (stitch x y)) =
    ballV n*(Ioc (-1:ℝ) 1).indicator (fun t => f t*(latit t)^n) x:=by
  have he:(fun y:Euc n => (ball (0:Euc (n+1)) 1).indicator (fun z => f (z 0))
      (stitch x y))=(ball (0:Euc n) (latit x)).indicator (fun _ => f x):=by
    funext y
    by_cases hy:y∈ball 0 (latit x)
    · rw [indicator_of_mem ((stitch_ball x y).mpr hy),indicator_of_mem hy,stitch_zero]
    · rw [indicator_of_notMem (mt (stitch_ball x y).mp hy),indicator_of_notMem hy]
  rw [he,integral_indicator measurableSet_ball,setIntegral_const,volume_ballR hn (latit_nn x),
    smul_eq_mul]
  by_cases hx:x∈Ioc (-1:ℝ) 1
  · rw [indicator_of_mem hx]; ring
  · rw [indicator_of_notMem hx]
    have hs:latit x=0:=by
      simp only [mem_Ioc,not_and_or,not_lt,not_le] at hx
      apply Real.sqrt_eq_zero_of_nonpos
      rcases hx with hx|hx <;> nlinarith
    rw [hs,zero_pow hn.ne',zero_mul,zero_mul,mul_zero]
lemma ball_zero_slice (hn:0< n) {f:ℝ→ℝ} (hf:Continuous f):
    (∫ z in ball (0:Euc (n+1)) 1,f (z 0)) =
    ballV n * ∫ t in (-1:ℝ)..1,f t*(latit t)^n:=by
  let g:Euc (n+1)→ℝ:=(ball 0 1).indicator (fun z => f (z 0))
  have hg:Integrable g volume:=by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    apply IntegrableOn.mono_set _ Metric.ball_subset_closedBall
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  rw [← integral_indicator measurableSet_ball]
  have h:=stitch_preserving (n:=n)
  rw [← h.integral_comp (h.measurable.measurableEmbedding stitch_injective) g,
    integral_prod (fun p:ℝ × Euc n => g (stitch p.1 p.2)) ((h.integrable_comp hg.1).mpr hg)]
  change (∫ x,∫ y:Euc n,(ball (0:Euc (n+1)) 1).indicator (fun z => f (z 0)) (stitch x y))= _
  simp_rw [slice_inner hn f]
  rw [integral_const_mul,integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]
lemma ball_slice (hn:0< n) {v:Euc (n+1)} (hv: ‖v‖=1)
    {f:ℝ→ℝ} (hf:Continuous f):
    (∫ z in ball (0:Euc (n+1)) 1,f ⟪v,z⟫) =
    ballV n * ∫ t in (-1:ℝ)..1,f t*(latit t)^n:=by
  let e:Euc (n+1):=EuclideanSpace.single 0 1
  have he: ‖e‖ = ‖v‖:=by simp [e,hv]
  let U:=(ℝ ∙ (e-v))ᗮ.reflection
  have hu:U e=v:=Submodule.reflection_sub he
  have hball:U ⁻¹' ball (0:Euc (n+1)) 1=ball 0 1:=by
    ext z
    simp
  rw [← U.measurePreserving.setIntegral_preimage_emb
    (U.continuous.measurable.measurableEmbedding U.injective) _ _,hball,← ball_zero_slice hn hf]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  rw [← hu,U.inner_map_map]
  simp [e,EuclideanSpace.inner_single_left]
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
abbrev Sph (n:ℕ):=sphere (0:Euc n) 1
def area (n:ℕ):Measure (Sph n):=(volume:Measure (Euc n)).toSphere
instance finiteArea (n:ℕ):IsFiniteMeasure (area n):=by unfold area; infer_instance
lemma normS {n:ℕ} (y:Sph n): ‖(y:Euc n)‖=1:=mem_sphere_zero_iff_norm.mp y.property
lemma area_total (hn:0< n):(area n).real univ=(n:ℝ)*ballV n:=by
  rw [area,Measure.toSphere_real_apply_univ,finrank_euclideanSpace,Fintype.card_fin,volume_unit hn]
lemma integral_polar (hn:0< n) (F:Euc n→ℝ):
    (∫ x,F x) = ∫ p:Sph n × Ioi (0:ℝ),F ((p.2:ℝ)•(p.1:Euc n))
      ∂(area n).prod (Measure.volumeIoiPow (n-1)):=by
  have:NeZero n:=⟨hn.ne'⟩
  let μ:=(volume:Measure (Euc n))
  let e:=homeomorphUnitSphereProd (Euc n)
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace,Fintype.card_fin] at hp
  have h:=hp.integral_comp e.measurableEmbedding
    (fun p => F (e.symm p:Euc n))
  simp only [e,Homeomorph.symm_apply_apply] at h
  rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton] at h
  exact h
lemma monomial_weight (hn:0< n) (j:ℕ):
    (∫ r:Ioi (0:ℝ),(Iio (1:ℝ)).indicator (fun x => x^j) (r:ℝ)
      ∂Measure.volumeIoiPow (n-1))=1/((n:ℝ)+j):=by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi (fun x => Real.toNNReal (x^(n-1)) •
      (Iio (1:ℝ)).indicator (fun x => x^j) x)]
  calc
    _ = ∫ r in Ioi (0:ℝ),(Iio (1:ℝ)).indicator (fun x => x^(n-1+j)) r:=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [NNReal.smul_def,coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _),smul_eq_mul]
      simp only [Set.indicator,pow_add]
      split <;> simp
    _= _:=by
      rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,zero_pow (by omega),
        sub_zero,Nat.cast_add,Nat.cast_sub hn,Nat.cast_one]
      ring
lemma sph_mono (hn:0< n) (v:Euc n) (j:ℕ):
    (∫ y:Sph n,⟪v,(y:Euc n)⟫^j ∂area n) =
    ((n:ℝ)+j)*(∫ x in ball (0:Euc n) 1,⟪v,x⟫^j):=by
  rw [← integral_indicator measurableSet_ball,integral_polar hn]
  have h:(fun p:Sph n × Ioi (0:ℝ) => (ball (0:Euc n) 1).indicator
      (fun x => ⟪v,x⟫^j) ((p.2:ℝ)•(p.1:Euc n)))=(fun p =>
        ⟪v,(p.1:Euc n)⟫^j*(Iio (1:ℝ)).indicator (fun x => x^j) (p.2:ℝ)):=by
    funext p
    have hr:=mem_Ioi.mp p.2.property
    simp only [Set.indicator,mem_ball,dist_zero_right,norm_smul,normS,Real.norm_eq_abs,
      abs_of_pos hr,mul_one,mem_Iio,real_inner_smul_right,mul_pow]
    split <;> ring
  rw [h,integral_prod_mul (fun y:Sph n => ⟪v,(y:Euc n)⟫^j)
    (fun r:Ioi (0:ℝ) => (Iio (1:ℝ)).indicator (fun x => x^j) (r:ℝ)),monomial_weight hn]
  have hpos:0<(n:ℝ):=by exact_mod_cast hn
  field_simp
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
lemma latit_cont:Continuous latit:=by unfold latit; fun_prop
lemma latit_diff {x:ℝ} (h:x∈Ioo (-1:ℝ) 1):
    HasDerivAt latit (-x/latit x) x:=by
  obtain ⟨h1,h2⟩:=h
  have hp:0<1-x^2:=by nlinarith
  have he:=((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt hp.ne'
  convert! he using 1
  simp only [latit,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat]
  ring
lemma latit_mono_diff (n j:ℕ) {x:ℝ} (h:x∈Ioo (-1:ℝ) 1):
    HasDerivAt (fun y => y^(j+1)*latit y^(n+2))
      ((((n:ℝ)+3)+j)*(x^j*latit x^(n+2)) - ((n:ℝ)+2)*(x^j*latit x^n)) x:=by
  have h':=latit_diff h
  obtain ⟨h1,h2⟩:=h
  have hs:0<1-x^2:=by nlinarith
  have hp:0< latit x:=sqrt_pos_of_pos hs
  have hh:latit x^2=1 - x^2:=sq_sqrt hs.le
  convert! (((hasDerivAt_id' x).pow (j+1)).mul (h'.pow (n+2))) using 1
  simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [pow_add (latit x) n 2,hh,show n+2-1=n+1 by omega,pow_succ,pow_succ]
  field_simp
  ring
lemma latit_mono_integral (n j:ℕ):
    ((n:ℝ)+3+j)*(∫ x in (-1:ℝ)..1,x^j*latit x^(n+2)) =
    ((n:ℝ)+2)*(∫ x in (-1:ℝ)..1,x^j*latit x^n):=by
  have hc:=latit_cont
  rw [← sub_eq_zero,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f:=fun y => y^(j+1)*latit y^(n+2))
      (by norm_num) (by fun_prop) (fun x hx => latit_mono_diff n j hx)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [latit]
def band (n:ℕ):ℝ:=((n:ℝ)+2)*ballV (n+2)
lemma band_pos (n:ℕ):0< band n:=mul_pos (by positivity) (ballV_pos _)
lemma sphere_power {v:Euc (n+3)} (hv: ‖v‖=1) (j:ℕ):
    (∫ y:Sph (n+3),⟪v,(y:Euc (n+3))⟫^j ∂area (n+3)) =
    band n * ∫ x in (-1:ℝ)..1,x^j*latit x^n:=by
  rw [sph_mono (by omega) v j,ball_slice (n:=n+2) (f:=fun x => x^j) (by omega) hv (by fun_prop),
    Nat.cast_add,Nat.cast_ofNat,mul_left_comm,latit_mono_integral]
  unfold band
  ring
lemma area_integrable {f:Sph n→ℝ} (hf:Continuous f):
    Integrable f (area n):=by
  have:CompactSpace (Sph n):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)
lemma sphere_poly {v:Euc (n+3)} (hv: ‖v‖=1) (p:Polynomial ℝ):
    (∫ y:Sph (n+3),p.eval ⟪v,(y:Euc (n+3))⟫ ∂area (n+3)) =
    band n * ∫ x in (-1:ℝ)..1,p.eval x*latit x^n:=by
  have hc:=latit_cont
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add,add_mul]
    have hp:=p.continuous
    have hq:=q.continuous
    rw [integral_add (area_integrable (by fun_prop)) (area_integrable (by fun_prop)),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ihp,ihq,mul_add]
  | monomial j a =>
    simp only [Polynomial.eval_monomial,mul_assoc]
    rw [integral_const_mul,intervalIntegral.integral_const_mul,sphere_power hv]
    ring
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
lemma latit_le (x:ℝ):latit x≤1:=
  Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith⟩
lemma unit_dot {v:Euc n} (hv: ‖v‖=1) (y:Sph n):
    ⟪v,(y:Euc n)⟫∈Icc (-1:ℝ) 1:=by
  have h:=abs_real_inner_le_norm v (y:Euc n)
  rw [normS,hv,one_mul] at h
  exact abs_le.mp h
lemma sphere_slice {v:Euc (n+3)} (hv: ‖v‖=1) {f:ℝ→ℝ} (hf:Continuous f):
    (∫ y:Sph (n+3),f ⟪v,(y:Euc (n+3))⟫ ∂area (n+3)) =
    band n * ∫ x in (-1:ℝ)..1,f x*latit x^n:=by
  let X:=fun g:ℝ→ℝ => ∫ y:Sph (n+3),g ⟪v,(y:Euc (n+3))⟫ ∂area (n+3)
  let Y:=fun g:ℝ→ℝ => ∫ x in (-1:ℝ)..1,g x*latit x^n
  change X f=band n*Y f
  by_contra hne
  let a:=(area (n+3)).real univ
  have ha:0≤ a:=measureReal_nonneg
  have hb:=band_pos n
  let ε:= |X f - band n*Y f| / (1+a+2*band n)
  have hp:0< ε:=div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity)
  obtain ⟨p,hp'⟩:=exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε hp
  let g:=fun t => p.eval t
  have hg:Continuous g:=p.continuous
  have hc:=latit_cont
  have hx: |X g - X f| ≤ ε*a:=by
    unfold X
    rw [← integral_sub (area_integrable (by fun_prop)) (area_integrable (by fun_prop)),
        ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs]; exact (hp' _ (unit_dot hv y)).le)
  have hy: |Y g - Y f| ≤ 2* ε:=by
    unfold Y
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),← Real.norm_eq_abs]
    have h2:2* ε=ε * |(1:ℝ)-(-1)|:=by norm_num; ring
    rw [h2]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (latit_nn _) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (latit_nn _) (latit_le x))).trans
      (hp' x (Ioc_subset_Icc_self hx)).le
  have he:X g=band n*Y g:=sphere_poly hv p
  have hctrl: |X f - band n*Y f| ≤ ε*a+band n*(2* ε):=by
    rw [show X f - band n*Y f = -(X g-X f)+band n*(Y g - Y f) by rw [he]; ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul,abs_of_pos hb]
    exact add_le_add hx (mul_le_mul_of_nonneg_left hy hb.le)
  have heps:ε*(1+a+2*band n) = |X f - band n*Y f|:=div_mul_cancel₀ _ (by positivity)
  linarith
lemma gamma_half_step (x:ℝ) (hx:0< x):
    x*Gamma (x+1/2)^2≤ Gamma (x+1)^2:=by
  have h:=Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hx (show 0< x+1 by positivity) (by norm_num:(0:ℝ)<1/2)
      (by norm_num:(0:ℝ)<1/2) (by norm_num)
  rw [show (1:ℝ)/2*x+1/2*(x+1)=x+1/2 by ring,← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at h
  have hg:=Gamma_pos_of_pos hx
  have hg':0< Gamma (x+1):=Gamma_pos_of_pos (by positivity)
  have h2:=(sq_le_sq₀ (Gamma_pos_of_pos (by positivity)).le (by positivity)).mpr h
  rw [mul_pow,sq_sqrt hg.le,sq_sqrt hg'.le] at h2
  calc
    _≤ x*(Gamma x*Gamma (x+1)):=mul_le_mul_of_nonneg_left h2 hx.le
    _= _:=by rw [← mul_assoc,← Gamma_add_one hx.ne',pow_two]
lemma area_bound (n:ℕ):
    ((n:ℝ)+1)*ballV (n+1) ≤ √(2*π*((n:ℝ)+1))*ballV n:=by
  let d:=(n:ℝ)+1
  have hd:0< d:=by unfold d; positivity
  unfold ballV
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  change d*(√π^n*√π/Gamma (d/2+1)) ≤ √(2*π*d)*(√π^n/Gamma ((n:ℝ)/2+1))
  rw [show (n:ℝ)/2+1=d/2+1/2 by unfold d; ring]
  have g:0< Gamma (d/2+1):=Gamma_pos_of_pos (by positivity)
  have g':0< Gamma (d/2+1/2):=Gamma_pos_of_pos (by positivity)
  have h:=gamma_half_step (d/2) (by positivity)
  have h2:d*√π*Gamma (d/2+1/2) ≤ √(2*π*d)*Gamma (d/2+1):=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_sqrt pi_pos.le,mul_pow,sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤2*π*d by positivity)]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ g g']
  nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0≤(√π)^n by positivity)]
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
def iFun (m:ℕ) (x t:ℝ):=(1-t^2)^m*cos (x*t)
def jFun (m:ℕ) (x t:ℝ):=(1-t^2)^m*t*sin (x*t)
def wI (m:ℕ) (x:ℝ):= ∫ t in (-1:ℝ)..1,iFun m x t
def wJ (m:ℕ) (x:ℝ):= ∫ t in (-1:ℝ)..1,jFun m x t
lemma iFun_cont (m:ℕ) (x:ℝ):Continuous (iFun m x):=by
  unfold iFun
  fun_prop
lemma jFun_cont (m:ℕ) (x:ℝ):Continuous (jFun m x):=by
  unfold jFun
  fun_prop
lemma wI_base (x:ℝ):x*wI 0 x=2*sin x:=by
  have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t:ℝ => sin (x*t)) (f':=fun t => x*iFun 0 x t)
    (by
      intro t _
      simpa [iFun,mul_comm] using ((hasDerivAt_id' t).const_mul x).sin)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa [wI,two_mul] using hi
lemma wJ_base (x:ℝ):wI 0 x - x*wJ 0 x=2*cos x:=by
  have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t:ℝ => t*cos (x*t))
    (f':=fun t => iFun 0 x t-x*jFun 0 x t)
    (by
      intro t _
      convert! (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_mul x).cos using 1
      unfold iFun jFun
      ring)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (f:=fun t => iFun 0 x t) (g:=fun t => x*jFun 0 x t)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hi
  simpa [wI,wJ,two_mul] using hi
lemma wI_step (m:ℕ) (x:ℝ):
    x*wI (m+1) x=2*((m:ℝ)+1)*wJ m x:=by
  have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t:ℝ => (1-t^2)^(m+1)*sin (x*t))
    (f':=fun t => x*iFun (m+1) x t-2*((m:ℝ)+1)*jFun m x t)
    (by
      intro t _
      convert! ((((hasDerivAt_id' t).pow 2).const_sub 1).pow (m+1)).mul
        ((hasDerivAt_id' t).const_mul x).sin using 1
      simp only [iFun,jFun,Pi.pow_apply,Pi.mul_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (f:=fun t => x*iFun (m+1) x t) (g:=fun t => 2*((m:ℝ)+1)*jFun m x t)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  simpa [wI,wJ,sub_eq_zero] using hi
lemma wJ_step (m:ℕ) (x:ℝ):
    (2*(m:ℝ)+3)*wI (m+1) x - 2*((m:ℝ)+1)*wI m x=x*wJ (m+1) x:=by
  have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:= -1) (b:=1) (f:=fun t:ℝ => (1-t^2)^(m+1)*t*cos (x*t))
    (f':=fun t => (2*(m:ℝ)+3)*iFun (m+1) x t-2*((m:ℝ)+1)*iFun m x t-x*jFun (m+1) x t)
    (by
      intro t _
      convert! (((((hasDerivAt_id' t).pow 2).const_sub 1).pow (m+1)).mul
        (hasDerivAt_id' t)).mul ((hasDerivAt_id' t).const_mul x).cos using 1
      simp only [iFun,jFun,Pi.pow_apply,Pi.mul_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ _ m]
      ring)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (f:=fun t => (2*(m:ℝ)+3)*iFun (m+1) x t-2*((m:ℝ)+1)*iFun m x t) (g:=fun t => x*jFun (m+1) x t)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub
    (f:=fun t => (2*(m:ℝ)+3)*iFun (m+1) x t) (g:=fun t => 2*((m:ℝ)+1)*iFun m x t)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _)
    ((show Continuous _ by simp only [iFun,jFun] <;> fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  simpa only [wI,wJ,one_pow,neg_sq,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,
    sub_eq_zero] using hi
lemma wI_zero (m:ℕ):(2*(m:ℝ)+3)*wI (m+1) 0=2*((m:ℝ)+1)*wI m 0:=by
  simpa only [zero_mul,sub_eq_zero] using wJ_step m 0
lemma wI_pos (m:ℕ):0< wI m 0:=by
  induction m with
  | zero => simpa using (show 0< wI 0 0 - 0*wJ 0 0 by rw [wJ_base]; norm_num)
  | succ m ih =>
    apply pos_of_mul_pos_right _ (by positivity:0≤2*(m:ℝ)+3)
    rw [wI_zero]; positivity
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
def fball (m:ℕ) (x:ℝ):=wI m x/wI m 0
def wY (m:ℕ) (x:ℝ):=x^(m+1)*fball m x
def wV (m:ℕ) (x:ℝ):=x^m*(((m:ℝ)+1)*wI m x - x*wJ m x)/wI m 0
lemma wI_00:wI 0 0=2:=by simpa using wJ_base 0
lemma wY_base (x:ℝ):wY 0 x=sin x:=by
  rw [wY,fball,wI_00,zero_add,pow_one,← mul_div_assoc,wI_base]
  ring
lemma wV_base (x:ℝ):wV 0 x=cos x:=by
  rw [wV,wI_00,Nat.cast_zero,zero_add,one_mul,wJ_base,pow_zero]
  ring
lemma wY_step (m:ℕ) (hx:x≠0):
    wY (m+1) x=(2*m+3:ℝ)*(((m:ℝ)+1)/x*wY m x-wV m x):=by
  have h0:=(wI_pos m).ne'
  have h1:=(wI_pos (m+1)).ne'
  unfold wY wV fball
  rw [pow_succ _ (m+1),pow_succ _ m]
  field_simp
  linear_combination x*wI m 0*wI_step m x - x*wJ m x*wI_zero m
lemma wV_step (m:ℕ) (hx:x≠0):
    wV (m+1) x=(2*m+3:ℝ)*wY m x-((m:ℝ)+1)/x*wY (m+1) x:=by
  have h0:=(wI_pos m).ne'
  have h1:=(wI_pos (m+1)).ne'
  unfold wY wV fball
  rw [pow_succ _ (m+1)]
  push_cast
  field_simp
  linear_combination wI m 0*wJ_step m x - wI m x*wI_zero m
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SurfaceMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50SurfaceHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SurfaceProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
def surface (n:ℕ):Measure (Sph (n+3)):=
  (area (n+3) Set.univ)⁻¹•area (n+3)
lemma area_pos (n:ℕ):0<(area (n+3)).real Set.univ:=by
  rw [area_total (by omega)]
  exact mul_pos (by positivity) (ballV_pos _)
instance prob_surface (n:ℕ):IsProbabilityMeasure (surface n):=by
  constructor
  rw [surface,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
  intro h
  have hp:=area_pos n
  rw [measureReal_def,h,ENNReal.toReal_zero] at hp
  exact hp.false
lemma surface_formula {v:Euc (n+3)} (hv: ‖v‖=1)
    {f:ℝ→ℝ} (hf:Continuous f):
    (∫ y:Sph (n+3),f ⟪v,(y:Euc (n+3))⟫ ∂surface n) =
    ((area (n+3)).real Set.univ)⁻¹*(band n * ∫ t in (-1:ℝ)..1,f t*latit t^n):=by
  rw [surface,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    measureReal_def,sphere_slice hv hf]
lemma surface_sq (i:Fin (n+3)):
    (∫ y:Sph (n+3),((y:Euc (n+3)) i)^2 ∂surface n)=(((n+3:ℕ):ℝ))⁻¹:=by
  let I:=fun j:Fin (n+3) => ∫ y:Sph (n+3),((y:Euc (n+3)) j)^2 ∂surface n
  have he: ∀ j,I j=((area (n+3)).real Set.univ)⁻¹ *
      (band n * ∫ t in (-1:ℝ)..1,t^2*latit t^n):=by
    intro j
    have hp: ‖(EuclideanSpace.single j 1:Euc (n+3))‖=1:=by simp
    simpa only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul,I]
      using! surface_formula hp (show Continuous (fun t:ℝ => t^2) by fun_prop)
  have ht:(∑ j,I j)=1:=by
    have hi: ∀ j∈(univ:Finset (Fin (n+3))),
        Integrable (fun y:Sph (n+3) => ((y:Euc (n+3)) j)^2) (surface n):=
      fun j _ => (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold I
    rw [← integral_finsetSum _ hi]
    simp_rw [← EuclideanSpace.real_norm_sq_eq,normS]
    simp
  rw [show (∑ j,I j) = ∑ _:Fin (n+3),I i from
     sum_congr rfl (fun j _ => (he j).trans (he i).symm),sum_const,card_univ,
     Fintype.card_fin,nsmul_eq_mul] at ht
  change I i= _
  exact (eq_inv_of_mul_eq_one_right ht)
lemma latit_sq_inside {t:ℝ} (h:t∈Set.uIcc (-1:ℝ) 1):
    latit t^2=1-t^2:=by
  rw [Set.uIcc_of_le (by norm_num)] at h
  exact sq_sqrt (by nlinarith [h.1,h.2])
lemma surface_cos {v:Euc (2*n+3)} (hv: ‖v‖=1) (x:ℝ):
    (∫ y:Sph (2*n+3),cos (x*⟪v,(y:Euc (2*n+3))⟫) ∂surface (2*n))=fball n x:=by
  have hn:(area (2*n+3)).real Set.univ=band (2*n)*wI n 0:=by
    have h:=sphere_slice hv (continuous_const (y:=(1:ℝ)))
    rw [integral_const,smul_eq_mul,mul_one] at h
    rw [h,wI]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    simp [pow_mul,latit_sq_inside ht,iFun]
  rw [surface_formula hv (show Continuous (fun t => cos (x*t)) by fun_prop),hn,
    show (∫ t in (-1:ℝ)..1,cos (x*t)*latit t^(2*n))=wI n x from
      intervalIntegral.integral_congr fun t ht => by rw [pow_mul,latit_sq_inside ht,iFun,mul_comm]]
  have h:=band_pos (2*n)
  unfold fball
  have h0:=wI_pos n
  field_simp
lemma surface_sin {v:Euc (n+3)} (hv: ‖v‖=1) (x:ℝ):
    (∫ y:Sph (n+3),sin (x*⟪v,(y:Euc (n+3))⟫) ∂surface n)=0:=by
  rw [surface_formula hv (show Continuous (fun t => sin (x*t)) by fun_prop)]
  have h:=intervalIntegral.integral_comp_neg (a:=-1) (b:=1)
    (fun t:ℝ => sin (x*t)*latit t^n)
  simp only [mul_neg,sin_neg,latit,neg_sq,neg_mul,intervalIntegral.integral_neg,neg_neg] at h
  have he:(∫ t in (-1:ℝ)..1,sin (x*t)*latit t^n)=0:=by
    unfold latit
    linarith
  rw [he,mul_zero,mul_zero]
lemma surface_phase {v:Euc (2*n+3)} (hv: ‖v‖=1) (x:ℝ):
    (∫ y:Sph (2*n+3),phase (x*⟪v,(y:Euc (2*n+3))⟫) ∂surface (2*n)) =
      (fball n x: ℂ):=by
  have hi:Integrable (fun y:Sph (2*n+3) => phase (x*⟪v,(y:Euc (2*n+3))⟫)) (surface (2*n)):=
    (show Continuous _ by unfold phase; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [← RCLike.re_to_complex,← integral_re hi,Complex.ofReal_re]
    simpa only [phase,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using surface_cos hv x
  · rw [← RCLike.im_to_complex,← integral_im hi,Complex.ofReal_im]
    simpa only [phase,RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im] using surface_sin hv x
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
def wA (a x:ℝ):=1-a/x^2
lemma turn_cast (m:ℕ):(turn (m+1):ℝ)=((m:ℝ)+1)*m:=by
  simp [turn]
lemma w_deriv (m:ℕ) (hx:x≠0):
    HasDerivAt (wY m) (wV m x) x ∧
    HasDerivAt (wV m) (-wA (turn (m+1)) x*wY m x) x:=by
  induction m with
  | zero =>
    simp only [show wY 0=sin by funext q; exact wY_base q,
      show wV 0=cos by funext q; exact wV_base q,turn_cast,wA]
    simpa using And.intro (Real.hasDerivAt_sin x) (Real.hasDerivAt_cos x)
  | succ m ih =>
    have hu:=(hasDerivAt_const x ((m:ℝ)+1)).div (hasDerivAt_id' x) hx
    have ht:HasDerivAt (wY (m+1)) (wV (m+1) x) x:=by
      have hr:=(((hu.mul ih.1).sub ih.2).const_mul (2*(m:ℝ)+3)).congr_of_eventuallyEq
        (f₁:=wY (m+1)) (by
          filter_upwards [eventually_ne_nhds hx] with y hy
          exact wY_step _ hy)
      convert! hr using 1
      rw [wV_step m hx,wY_step m hx,turn_cast,wA,Pi.div_apply]
      field_simp
      ring
    refine ⟨ht,?_⟩
    have hr:=((ih.1.const_mul (2*(m:ℝ)+3)).sub (hu.mul ht)).congr_of_eventuallyEq
      (f₁:=wV (m+1)) (by
        filter_upwards [eventually_ne_nhds hx] with y hy
        exact wV_step _ hy)
    convert! hr using 1
    rw [wV_step m hx,wY_step m hx,turn_cast,wA,Pi.div_apply]
    push_cast
    field_simp
    ring
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
lemma quad_limit {u v A B C:ℝ→ℝ} {r:ℝ}
    (hs:Tendsto (fun x => u x^2+v x^2) atTop (𝓝 r))
    (ha:Tendsto A atTop (𝓝 0)) (hb:Tendsto B atTop (𝓝 0))
    (hc:Tendsto C atTop (𝓝 0)):
    Tendsto (fun x => u x^2+v x^2+A x*u x^2+B x*(u x*v x)+C x*v x^2)
      atTop (𝓝 r):=by
  have hu:Tendsto (fun x => A x*u x^2) atTop (𝓝 0):=by
    refine ha.zero_mul_isBoundedUnder_le (hs.isBoundedUnder_le.mono_le ?_)
    filter_upwards with x
    simp [Real.norm_eq_abs,sq_nonneg]
  have hv:Tendsto (fun x => C x*v x^2) atTop (𝓝 0):=by
    refine hc.zero_mul_isBoundedUnder_le (hs.isBoundedUnder_le.mono_le ?_)
    filter_upwards with x
    simp [Real.norm_eq_abs,sq_nonneg]
  have hw:Tendsto (fun x => B x*(u x*v x)) atTop (𝓝 0):=by
    refine hb.zero_mul_isBoundedUnder_le (hs.isBoundedUnder_le.mono_le ?_)
    filter_upwards with x
    simp only [Function.comp_apply,Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u x+v x),sq_nonneg (u x - v x)]
  simpa only [add_zero] using ((hs.add hu).add hw).add hv
lemma w_size (m:ℕ):
    Tendsto (fun x => wY m x^2+wV m x^2) atTop (𝓝 ((oddProd (m+1):ℝ)^2)):=by
  induction m with
  | zero =>
    simp only [wY_base,wV_base,sin_sq_add_cos_sq]
    norm_num [oddProd]
  | succ m ih =>
    let t:=fun x:ℝ => ((m:ℝ)+1)/x
    have ht:Tendsto t atTop (𝓝 0):=tendsto_id.const_div_atTop _
    have ha:Tendsto (fun x => t x^4 - t x^2) atTop (𝓝 0):=by
      simpa using (ht.pow 4).sub (ht.pow 2)
    have hb:Tendsto (fun x => -2*t x^3) atTop (𝓝 0):=by
      simpa using (ht.pow 3).const_mul (-2)
    have hc:Tendsto (fun x => t x^2) atTop (𝓝 0):=by simpa using ht.pow 2
    have h:=(quad_limit ih ha hb hc).const_mul ((2*(m:ℝ)+3)^2)
    rw [show (oddProd (m+1+1):ℝ)^2 =
      (2*(m:ℝ)+3)^2*(oddProd (m+1):ℝ)^2 by rw [oddProd]; push_cast; ring]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [wV_step m hx.ne',wY_step m hx.ne']
    unfold t
    ring
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
def gapW (a x:ℝ):=x^2-a
def ampW (a x:ℝ):= √(wA a x)
def bendW (a x:ℝ):=a/(2*x*gapW a x)
def speedW (a x:ℝ):=1+5*a^2/(4*gapW a x^3)+3*a/(2*gapW a x^2)
def slowW (a x:ℝ):=15*a^2*x/(2*gapW a x^4)+6*a*x/gapW a x^3
variable {a:ℝ}
lemma wA_pos (hx:0< x) (ha:a< x^2):0< wA a x:=by
  rw [wA,sub_pos,div_lt_iff₀ (by positivity),one_mul]
  exact ha
lemma ampW_pos (hx:0< x) (ha:a< x^2):0< ampW a x:=
  Real.sqrt_pos.mpr (wA_pos hx ha)
lemma ampW_sq (hx:0< x) (ha:a< x^2):ampW a x^2=wA a x:=
  sq_sqrt (wA_pos hx ha).le
lemma speedW_pos (h:0≤ a) (ha:a< x^2):0< speedW a x:=by
  have hg:0< gapW a x:=sub_pos.mpr ha
  unfold speedW
  positivity
lemma slowW_nn (hx:0< x) (h:0≤ a) (ha:a< x^2):0≤ slowW a x:=by
  have hg:0< gapW a x:=sub_pos.mpr ha
  unfold slowW
  positivity
lemma gapW_deriv (a x:ℝ):HasDerivAt (gapW a) (2*x) x:=by
  convert! (((hasDerivAt_id' x).pow 2).sub_const a) using 1
  norm_num
lemma ampW_deriv (hx:0< x) (ha:a< x^2):
    HasDerivAt (ampW a) (2*bendW a x*ampW a x) x:=by
  have hg:0< gapW a x:=sub_pos.mpr ha
  have hs:=ampW_pos hx ha
  have ht:=ampW_sq hx ha
  have hq:=((hasDerivAt_const x a).div ((hasDerivAt_id' x).pow 2)
      (show x^2≠0 from by positivity)).const_sub 1
  convert! hq.sqrt (wA_pos hx ha).ne' using 1
  change _= _/(2*ampW a x)
  rw [eq_div_iff (by positivity),mul_assoc,mul_left_comm (ampW a x) 2,
    ← pow_two,ht]
  unfold bendW wA gapW
  simp only [Pi.pow_apply]
  have hxx:=sub_pos.mpr ha
  field_simp
  ring
lemma speedW_deriv (ha:a< x^2):
    HasDerivAt (speedW a) (-slowW a x) x:=by
  have hg:0< gapW a x:=sub_pos.mpr ha
  have hq:=(hasDerivAt_const x (5*a^2)).div (((gapW_deriv a x).pow 3).const_mul 4)
    (show 4*gapW a x^3≠0 from by positivity)
  have hr:=(hasDerivAt_const x (3*a)).div (((gapW_deriv a x).pow 2).const_mul 2)
    (show 2*gapW a x^2≠0 from by positivity)
  convert! (hq.const_add 1).add hr using 1
  simp only [slowW,Pi.pow_apply]
  field_simp
  ring
lemma bendW_deriv (hx:0< x) (ha:a< x^2):
    HasDerivAt (bendW a) (bendW a x^2+wA a x*(1-speedW a x)) x:=by
  have hg:0< gapW a x:=sub_pos.mpr ha
  convert! (hasDerivAt_const x a).div (((hasDerivAt_id' x).const_mul 2).mul (gapW_deriv a x))
    (show 2*x*gapW a x≠0 from by positivity) using 1
  simp only [bendW,speedW,Pi.mul_apply]
  have hw:wA a x=gapW a x/x^2:=by
    unfold wA gapW
    field_simp
  rw [hw]
  field_simp
  unfold gapW
  ring
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
abbrev tauW (m:ℕ):=(turn (m+1):ℝ)
def wP (m:ℕ) (x:ℝ):=wV m x+bendW (tauW m) x*wY m x
def sonin (m:ℕ) (x:ℝ):=
  ampW (tauW m) x*wY m x^2+wP m x^2/(ampW (tauW m) x*speedW (tauW m) x)
lemma wP_deriv (hx:0< x) (ha:tauW m< x^2):
    HasDerivAt (wP m) (bendW (tauW m) x*wP m x -
      ampW (tauW m) x^2*speedW (tauW m) x*wY m x) x:=by
  obtain ⟨hy,hv⟩:=w_deriv m hx.ne'
  convert! hv.add ((bendW_deriv hx ha).mul hy) using 1
  rw [ampW_sq hx ha,wP]
  unfold tauW
  ring
def gainW (m:ℕ) (x:ℝ):=
  slowW (tauW m) x*wP m x^2/(ampW (tauW m) x*speedW (tauW m) x^2)
lemma sonin_deriv (hx:0< x) (ha:tauW m< x^2):
    HasDerivAt (sonin m) (gainW m x) x:=by
  have hc:=ampW_pos hx ha
  have hb:=speedW_pos (Nat.cast_nonneg _) ha
  have hi:=(w_deriv m hx.ne').1
  convert! ((ampW_deriv hx ha).mul (hi.pow 2)).add
    (((wP_deriv hx ha).pow 2).div ((ampW_deriv hx ha).mul (speedW_deriv ha))
      (mul_pos hc hb).ne') using 1
  simp only [gainW,Pi.pow_apply,Pi.mul_apply]
  field_simp
  rw [wP]
  ring
lemma sonin_mono (m:ℕ):MonotoneOn (sonin m) (Ioi (√(tauW m))):=by
  have hh: ∀ x∈Ioi (√(tauW m)),0< x∧tauW m< x^2:=by
    intro x hx
    have ht: √(tauW m)< x:=hx
    have h:=(sqrt_nonneg _).trans_lt ht
    exact ⟨h,(Real.sqrt_lt (Nat.cast_nonneg _) h.le).mp ht⟩
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (sonin_deriv (hh x hx).1 (hh x hx).2).continuousAt.continuousWithinAt)
    (f':=gainW m) ?_ ?_
  · intro x hx
    exact (sonin_deriv (hh x (interior_subset hx)).1
      (hh x (interior_subset hx)).2).hasDerivWithinAt
  · intro x hx
    obtain ⟨hg,hi⟩:=hh x (interior_subset hx)
    exact div_nonneg (mul_nonneg (slowW_nn hg (Nat.cast_nonneg _) hi) (sq_nonneg _))
      (mul_nonneg (ampW_pos hg hi).le (sq_nonneg _))
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
lemma ampW_atTop (a:ℝ):Tendsto (ampW a) atTop (𝓝 1):=by
  unfold ampW wA
  simpa using (((tendsto_pow_atTop (by decide:2≠0)).const_div_atTop a).const_sub 1).sqrt
lemma gapW_atTop (a:ℝ):Tendsto (gapW a) atTop atTop:=
  tendsto_atTop.2 (by
    intro b
    have hh:Tendsto (fun x:ℝ => x^2) atTop atTop:=tendsto_pow_atTop (by decide)
    filter_upwards [hh.eventually (eventually_ge_atTop (b+a))] with x hx
    exact le_sub_iff_add_le.mpr hx)
lemma bendW_atTop (a:ℝ):Tendsto (bendW a) atTop (𝓝 0):=by
  apply Tendsto.const_div_atTop
  exact (tendsto_id.const_mul_atTop (by norm_num:(0:ℝ)<2)).atTop_mul_atTop₀ (gapW_atTop a)
lemma speedW_atTop (a:ℝ):Tendsto (speedW a) atTop (𝓝 1):=by
  have hq:=((tendsto_pow_atTop (by decide:3≠0)).comp (gapW_atTop a)).const_mul_atTop
    (by norm_num:(0:ℝ)<4)
  have hr:=((tendsto_pow_atTop (by decide:2≠0)).comp (gapW_atTop a)).const_mul_atTop
    (by norm_num:(0:ℝ)<2)
  unfold speedW
  simpa [Function.comp_def] using ((hq.const_div_atTop (5*a^2)).const_add 1).add
    (hr.const_div_atTop (3*a))
lemma sonin_limit (m:ℕ):Tendsto (sonin m) atTop (𝓝 ((oddProd (m+1):ℝ)^2)):=by
  let a:=tauW m
  let w:=fun x => (ampW a x*speedW a x)⁻¹
  have hw:Tendsto w atTop (𝓝 1):=by
    simpa [w] using ((ampW_atTop a).mul (speedW_atTop a)).inv₀ (by norm_num)
  have ha:Tendsto (fun x => ampW a x+bendW a x^2*w x - 1) atTop (𝓝 0):=by
    simpa using ((ampW_atTop a).add (((bendW_atTop a).pow 2).mul hw)).sub_const 1
  have hb:Tendsto (fun x => 2*bendW a x*w x) atTop (𝓝 0):=by
    simpa using ((bendW_atTop a).const_mul 2).mul hw
  have hc:Tendsto (fun x => w x-1) atTop (𝓝 0):=by simpa using hw.sub_const 1
  refine (quad_limit (w_size m) ha hb hc).congr' (Eventually.of_forall fun x => ?_)
  unfold sonin wP w a
  ring
lemma sonin_le (hx:0< x) (ht:tauW m< x^2):
    ampW (tauW m) x*wY m x^2≤(oddProd (m+1):ℝ)^2:=by
  have h: √(tauW m)< x:=(Real.sqrt_lt (Nat.cast_nonneg _) hx.le).mpr ht
  have hc:=ampW_pos hx ht
  have hb:=speedW_pos (Nat.cast_nonneg _) ht
  refine le_trans (b:=sonin m x) (le_add_of_nonneg_right (by positivity)) ?_
  refine ge_of_tendsto (sonin_limit m) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact sonin_mono m (show x∈Ioi (√(tauW m)) from h) (h.trans_le hy) hy
lemma wave_estimate {m:ℕ} {x:ℝ} (hx:0< x) (ht:tauW m< x^2):
    wave (m+1) (x^2)*fball m x^4≤(oddProd (m+1):ℝ)^4:=by
  have h:=(sq_le_sq₀ (mul_nonneg (ampW_pos hx ht).le (sq_nonneg _))
    (sq_nonneg _)).mpr (sonin_le hx ht)
  rw [mul_pow,ampW_sq hx ht,wA,wY,mul_pow] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  unfold wave tauW
  rw [show 2*(m+1)-1=2*m+1 by omega]
  field_simp
  ring
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50ProjectMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50ProjectHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50ProjectProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
variable {d m:ℕ}
def pad (h:d≤ n) (v:Euc d):Euc n:=
  ∑ i,EuclideanSpace.single (Fin.castLE h i) (v i)
lemma pad_inner (h:d≤ n) (v:Euc d) (y:Euc n):
    ⟪pad h v,y⟫ = ∑ i,v i*y (Fin.castLE h i):=by
  simp [pad,sum_inner,EuclideanSpace.inner_single_left]
lemma pad_coord (h:d≤ n) (v:Euc d) (j:Fin d):
    pad h v (Fin.castLE h j)=v j:=by
  simp [pad,Pi.single_apply,(Fin.castLE_injective h).eq_iff]
lemma pad_norm (h:d≤ n) (v:Euc d): ‖pad h v‖ = ‖v‖:=by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq,pad_inner,EuclideanSpace.real_norm_sq_eq]
  simp [pad_coord,pow_two]
def projS (h:d≤ n+3) (R:ℝ) (y:Sph (n+3)):Vec d:=
  fun i => R*(y:Euc (n+3)) (Fin.castLE h i)
lemma cont_projS (h:d≤ n+3) (R:ℝ):Continuous (projS h R):=by
  unfold projS
  fun_prop
lemma projS_inner (h:d≤ n+3) (R:ℝ) (v:Euc d) (y:Sph (n+3)):
    ⟪v,WithLp.toLp 2 (projS h R y)⟫=R * ⟪pad h v,(y:Euc (n+3))⟫:=by
  rw [PiLp.inner_apply,pad_inner,Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Real.inner_apply]
  change v i*(R*(y:Euc (n+3)) (Fin.castLE h i))= _
  ring
lemma projS_moment (h:d≤ n+3) (R:ℝ):
    (∫ y:Sph (n+3),squared (projS h R y) ∂surface n)=d*R^2/((n+3:ℕ):ℝ):=by
  have hi: ∀ i∈(univ:Finset (Fin d)),
      Integrable (fun y:Sph (n+3) => projS h R y i^2) (surface n):=
    fun i _ => (show Continuous _ by unfold projS; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold squared
  rw [integral_finsetSum _ hi]
  simp only [projS,mul_pow,integral_const_mul,surface_sq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]
def soffset (A:Mat d) (h:d≤ n+3) (R:ℝ) (y:Sph (n+3)):Tor d:=
  circle (A⁻¹ *ᵥ projS h R y)
lemma cont_soffset (A:Mat d) (h:d≤ n+3) (R:ℝ):Continuous (soffset A h R):=
  quotient_circle.continuous.comp (continuous_const.matrix_mulVec (cont_projS h R))
lemma soffset_phase (A:Mat d) (h:d≤2*m+3) (R:ℝ) (k:Freq d)
    (hk:0 < ‖freq A k‖):
    (∫ y:Sph (2*m+3),mFourier k (soffset A h R y) ∂surface (2*m)) =
    (fball m (2*π*R*‖freq A k‖):ℂ):=by
  let v:=pad h (freq A k)
  have hv: ‖‖freq A k‖⁻¹•v‖=1:=by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),show ‖v‖ = ‖freq A k‖ from
      pad_norm h _,inv_mul_cancel₀ hk.ne']
  rw [← surface_phase hv]
  apply integral_congr_ae
  filter_upwards with y
  rw [soffset,character_physical,projS_inner,real_inner_smul_left]
  unfold v
  congr 1
  field_simp
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SmearMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50SmearHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SmearProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
variable {d m:ℕ}
def smear (A:Mat d) (h:d≤ n+3) (R:ℝ) (x:Tor d):=
  ∫ y,Q A (x+soffset A h R y) ∂surface n
lemma cont_smear (A:Mat d) (h:d≤ n+3) (R:ℝ):Continuous (smear A h R):=by
  have hf:Continuous (Function.uncurry (fun (x:Tor d) (y:Sph (n+3)) =>
      Q A (x+soffset A h R y))):=
    (cont_Q A).comp (continuous_fst.add ((cont_soffset _ _ _).comp continuous_snd))
  simpa [smear] using!
    continuous_parametric_integral_of_continuous (μ:=surface n) hf isCompact_univ
lemma sphere_integrable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:Sph (n+3)→ E} (hf:Continuous f):Integrable f (surface n):=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma smear_zero {A:Mat d} (hA:A.det≠0) (h:d≤ n+3) (R:ℝ):
    smear A h R 0≤ d*R^2/((n+3:ℕ):ℝ):=by
  have hi:Continuous (fun y => Q A (0+soffset A h R y)):=
    (cont_Q A).comp (continuous_const.add (cont_soffset _ _ _))
  have hj:Continuous (fun y => squared (projS h R y)):=by
    unfold squared projS
    fun_prop
  rw [← projS_moment h R,smear]
  refine integral_mono (sphere_integrable hi) (sphere_integrable hj) ?_
  intro y
  change Q A (0+soffset A h R y)≤ squared (projS h R y)
  rw [zero_add,soffset]
  exact (Q_le_sq _ _).trans (by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),one_mulVec])
def shat (A:Mat d) (h:d≤ n+3) (R:ℝ) (k:Freq d):=
  mFourierCoeff (fun x => (smear A h R x:ℂ)) k
lemma shat_character (A:Mat d) (h:d≤ n+3) (R:ℝ) (k:Freq d):
    shat A h R k=(∫ y,mFourier k (soffset A h R y) ∂surface n)*Qhat A k:=by
  let f:=fun (x:Tor d) (y:Sph (n+3)) =>
    mFourier (-k) x*(Q A (x+soffset A h R y):ℂ)
  have hf:Continuous (Function.uncurry f):=
    ((mFourier (-k)).continuous.comp continuous_fst).mul
      ((cont_QC A).comp (continuous_fst.add ((cont_soffset _ _ _).comp continuous_snd)))
  have hi:Integrable (Function.uncurry f) ((μ d).prod (surface n)):=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x,∫ y,f x y ∂surface n ∂μ d:=by
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul,smear,f,integral_const_mul,integral_complex_ofReal]
    _ = ∫ y,∫ x,f x y ∂μ d ∂surface n:=integral_integral_swap hi
    _= _:=by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y =>
        coeff_shift (fun u => (Q A u:ℂ)) (soffset A h R y) k)
lemma shat_zero (A:Mat d) (h:d≤ n+3) (R:ℝ):
    shat A h R 0=(M A:ℂ):=by
  rw [shat_character,Qhat_zero]
  simp [mFourier_zero]
lemma shat_eval (A:Mat d) (h:d≤2*m+3) (R:ℝ) (k:Freq d)
    (hk:0 < ‖freq A k‖):
    shat A h R k=(fball m (2*π*R*‖freq A k‖):ℂ)*Qhat A k:=by
  rw [shat_character,soffset_phase _ _ _ _ hk]
end Mnk
end
end
section
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Mnk
open Cert
variable {m:ℕ} {x:ℝ}
lemma wave_pos {X:ℝ} (h:(turn m:ℝ)< X):0< wave m X:=by
  have h0:=(Nat.cast_nonneg _).trans_lt h
  exact mul_pos (pow_pos h0 _) (sub_pos.mpr h)
lemma wave_scale {X x r:ℝ} (ht:tauW m< X) (hr:1≤ r) (he:x^2=X*r^2):
    wave (m+1) X*r^(4*m+4)≤ wave (m+1) (x^2):=by
  have h0:=(Nat.cast_nonneg _).trans_lt ht
  have hh:1≤ r^2:=one_le_pow₀ hr
  have hh':(X-tauW m)*r^2≤ X*r^2-tauW m:=by
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (turn (m+1))) (sub_nonneg.mpr hh)]
  rw [he,wave,wave,show 2*(m+1)-1=2*m+1 by omega,mul_pow]
  calc
    _=X^(2*m+1)*(r^2)^(2*m+1)*((X-tauW m)*r^2):=by
      rw [← pow_mul,show 4*m+4=2*(2*m+1)+2 by omega,pow_add]
      unfold tauW; ring
    _≤ _:=mul_le_mul_of_nonneg_left hh' (by positivity)
lemma wave_packet {X x r:ℝ} (hx:0< x) (ht:tauW m< X)
    (hr:1≤ r) (he:x^2=X*r^2):
    √(wave (m+1) X)*(|fball m x| / r)^2 ≤
    (oddProd (m+1):ℝ)^2*(r^energyPower (m+1))⁻¹:=by
  have hr':0< r:=by linarith
  have h0:=(Nat.cast_nonneg _).trans_lt ht
  have ht':tauW m< x^2:=ht.trans_le (by rw [he]; exact le_mul_of_one_le_right h0.le (one_le_pow₀ hr))
  have h:=(mul_le_mul_of_nonneg_right (wave_scale ht hr he)
    (by positivity:0≤ fball m x^4)).trans (wave_estimate hx ht')
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),div_pow,sq_abs]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (wave_pos ht).le,
    show energyPower (m+1)=2*m+4 by unfold energyPower; omega]
  rw [show 2*m+4=2*m+2+2 by omega,pow_add r (2*m+2) 2]
  field_simp
  convert! h using 1 <;> ring
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50EpFreqMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50EpFreqHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50EpFreqProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
variable {d m:ℕ}
def scaledFreq (A:Mat d) (c:ℝ) (k:Freq d):Euc d:=
  (√c)⁻¹•freq A k
lemma kz_inj:Function.Injective (@kz d):=by
  intro a b h
  ext i
  exact Int.cast_injective (congrFun h i:(a i:ℝ)=b i)
lemma freq_sub (A:Mat d) (k j:Freq d):
    freq A (k-j)=freq A k - freq A j:=by
  have h:kz (k-j)=kz k - kz j:=by ext i; simp [kz]
  rw [freq,h,eImage,mulVec_sub]
  rfl
lemma le_freq (A:Mat d) {k:Freq d} (hk:k≠0):
    short (dual A) ≤ ‖freq A k‖^2:=by
  have hi:ZVec (kz k):=fun i => ⟨k i,rfl⟩
  have hn:kz k≠0:=fun h => hk <| kz_inj <| h.trans (show 0=kz (0:Freq d) by
    ext; simp [kz])
  rw [EuclideanSpace.real_norm_sq_eq]
  exact short_le _ hi hn
lemma scaled_norm (A:Mat d) (c:ℝ) (k:Freq d):
    ‖scaledFreq A c k‖ = ‖freq A k‖ / √c:=by
  rw [scaledFreq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]
lemma scaled_le {A:Mat d} {c:ℝ} (hc:0< c) (ha:c=short (dual A))
    {k:Freq d} (hk:k≠0):1 ≤ ‖scaledFreq A c k‖:=by
  rw [scaled_norm,le_div_iff₀ (by positivity),one_mul,sqrt_le_iff]
  exact ⟨norm_nonneg _,ha.trans_le (le_freq _ hk)⟩
lemma scaled_sep {A:Mat d} {c:ℝ} (hc:0< c) (ha:c=short (dual A))
    {k l:Freq d} (hk:k≠ l):1≤ dist (scaledFreq A c k) (scaledFreq A c l):=by
  have hh:=scaled_le hc ha (sub_ne_zero.mpr hk)
  rwa [dist_eq_norm,scaledFreq,scaledFreq,← smul_sub,← freq_sub]
lemma epfreq_sum {A:Mat d} {c Z:ℝ} {s:ℕ} (hc:0< c)
    (ha:c=short (dual A)) (he:Cert.Epstein d s Z) (S:Finset (Freq d)) (h0:0∉S):
    ∑ k∈S,(‖scaledFreq A c k‖^s)⁻¹≤ Z:=by
  have hi:Function.Injective (scaledFreq A c):=by
    intro k l h
    by_contra hk
    have h1:=scaled_sep hc ha hk
    rw [h,dist_self] at h1
    norm_num at h1
  have hp:Cert.Separated (S.image (scaledFreq A c)):=by
    constructor
    · intro v hv
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hv
      refine scaled_le hc ha ?_
      rintro rfl
      exact h0 hk
    · intro v hv w hw hne
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hv
      obtain ⟨l,hl,rfl⟩:=mem_image.mp hw
      exact scaled_sep hc ha (fun h => hne (congrArg _ h))
  have ht:=he _ hp
  rwa [sum_image hi.injOn] at ht
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50WaveCSMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50WaveCSHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50WaveCSProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
variable {d m:ℕ}
open Cert
variable {A:Mat d} {z c Z R:ℝ}
def specGain (m:ℕ) (Z X:ℝ):=
  Z*(oddProd (m+1):ℝ)^2 / √(wave (m+1) X)
lemma specGain_nn {X:ℝ} (he:Epstein d (energyPower (m+1)) Z):
    0≤ specGain m Z X:=by
  have hZ:0≤ Z:=by
    simpa using he ∅ (by simp [Separated])
  unfold specGain
  positivity
lemma specGain_sq {X:ℝ} (ht:tauW m< X) (Z:ℝ):
    wave (m+1) X*specGain m Z X^2=(Z*(oddProd (m+1):ℝ)^2)^2:=by
  rw [specGain,div_pow,sq_sqrt (wave_pos ht).le,mul_div_cancel₀ _ (wave_pos ht).ne']
def specV (m:ℕ) (A:Mat d) (R c:ℝ) (k:Freq d):=
  |fball m (2*π*R*‖freq A k‖)| / ‖scaledFreq A c k‖
lemma norm_freq_pos (hc:0< c) (ha:c=short (dual A)) {k:Freq d} (hk:k≠0):
    0 < ‖freq A k‖:=by
  have hp:=hc.trans_le (ha.trans_le (le_freq A hk))
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hp; norm_num at hp)
lemma specV_est (hc:0< c) (ha:c=short (dual A)) (hr:0< R)
    (hr2:R^2=(2*((m+1:ℕ):ℝ)+1)*z) (ht:tauW m< ratio π (m+1) z c)
    (he:Epstein d (energyPower (m+1)) Z) (S:Finset (Freq d)) (h0:0∉S):
    ∑ k∈S,(specV m A R c k)^2≤ specGain m Z (ratio π (m+1) z c):=by
  let X:=ratio π (m+1) z c
  have hw:0 < √(wave (m+1) X):=Real.sqrt_pos.mpr (wave_pos ht)
  rw [specGain,le_div_iff₀ hw,mul_comm,mul_comm Z,Finset.mul_sum]
  refine le_trans (b:=∑ k∈S,(oddProd (m+1):ℝ)^2 *
        (‖scaledFreq A c k‖^energyPower (m+1))⁻¹) ?_ ?_
  · refine sum_le_sum (fun k hk => ?_)
    have hk':k≠0:=by rintro rfl; contradiction
    have hf:=norm_freq_pos hc ha hk'
    apply wave_packet (by positivity) ht (scaled_le hc ha hk')
    rw [scaled_norm,ratio,mul_pow,mul_pow,hr2,div_pow,sq_sqrt hc.le]
    field_simp
    ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (epfreq_sum hc ha he S h0) (sq_nonneg _)
def specU (A:Mat d) (k:Freq d):=π * ‖freq A k‖ * ‖Qhat A k‖
lemma specUV (hc:0< c) (ha:c=short (dual A)) (h:d≤2*m+3) (R:ℝ)
    {k:Freq d} (hk:k≠0):
    π * √c * ‖shat A h R k‖=specU A k*specV m A R c k:=by
  have hp:=norm_freq_pos hc ha hk
  rw [shat_eval _ _ _ _ hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,specU,specV,scaled_norm]
  field_simp
lemma spectral_cs (hA:A.det≠0) (h:d≤2*m+3) (hc:0< c)
    (ha:c=short (dual A)) (hr:0< R)
    (hr2:R^2=(2*((m+1:ℕ):ℝ)+1)*z) (ht:tauW m< ratio π (m+1) z c)
    (he:Epstein d (energyPower (m+1)) Z) (S:Finset (Freq d)) (h0:0∉S):
    π^2*c*(∑ k∈S,‖shat A h R k‖)^2≤ M A*specGain m Z (ratio π (m+1) z c):=by
  have hu: ∑ k∈S,(specU A k)^2≤ M A:=by simpa [specU,mul_pow] using sobolev hA S
  have hv:=specV_est hc ha hr hr2 ht he S h0
  rw [show π^2*c=(π*√c)^2 by rw [mul_pow,sq_sqrt hc.le],← mul_pow,Finset.mul_sum]
  have heq: ∑ k∈S,π*√c * ‖shat A h R k‖ =
      ∑ k∈S,specU A k*specV m A R c k:=
    sum_congr rfl fun k hk => specUV hc ha h R (by rintro rfl; contradiction)
  rw [heq]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hu hv (sum_nonneg (fun _ _ => sq_nonneg _))
      ((sum_nonneg (fun _ _ => sq_nonneg _)).trans hu))
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50FourierAtMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50FourierAtHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50FourierAtProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
lemma fourier_gap (f:Tor n→ℝ) (hf:Continuous f) (C:ℝ)
    (bound: ∀ S:Finset (Freq n),0∉S →
      ∑ k∈S,‖mFourierCoeff (fun x => (f x:ℂ)) k‖≤ C):
    ‖(f 0:ℂ) - mFourierCoeff (fun x => (f x:ℂ)) 0‖≤ C:=by
  let F:C(Tor n,ℂ):=⟨_,Complex.continuous_ofReal.comp hf⟩
  let b:=mFourierCoeff F
  let c:Freq n → ℂ:=fun k => if k=0 then b 0 else 0
  let g:=fun k => b k - c k
  have hc:HasSum c (b 0):=hasSum_ite_eq 0 _
  have hsum: ∀ S:Finset (Freq n),∑ k∈S,‖g k‖≤ C:=by
    intro S
    calc
      _ = ∑ k∈S.erase 0,‖g k‖:=by
        symm
        refine sum_subset (erase_subset _ _) ?_
        intro k hk hk'
        have h0:k=0:=by
          by_contra hne
          exact hk' (mem_erase.mpr ⟨hne,hk⟩)
        simp [g,c,h0]
      _ = ∑ k∈S.erase 0,‖b k‖:=by
        refine sum_congr rfl (fun k hk => ?_)
        simp [g,c,(mem_erase.mp hk).1]
      _≤ _:=bound _ (notMem_erase _ _)
  have hg:Summable (fun k => ‖g k‖):=
    summable_of_sum_le (fun k => norm_nonneg _) hsum
  have hb:Summable b:=by
    have he:b=fun k => g k+c k:=by ext k; simp [g]
    rw [he]
    exact hg.of_norm.add hc.summable
  have hf':HasSum b (f 0:ℂ):=by
    simpa only [character_zero,smul_eq_mul,mul_one] using!
      hasSum_mFourier_series_apply_of_summable (f:=F) hb 0
  have hx:HasSum g ((f 0:ℂ) - b 0):=hf'.sub hc
  refine (hx.norm_le_of_bounded hg.hasSum (fun _ => le_rfl)).trans ?_
  exact tsum_le_of_sum_le' (by simpa using hsum ∅) hsum
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
lemma latit_sq {x:ℝ} (h:x∈Icc (-1:ℝ) 1):latit x^2=1-x^2:=by
  apply Real.sq_sqrt
  rcases h with ⟨h1,h2⟩
  nlinarith
lemma latit_integral (n:ℕ) {a:ℝ} (ha:0< a) (ha':a<1):
    (∫ t in a..1,t*latit t^n)=latit a^(n+2)/((n:ℝ)+2):=by
  have hc:=latit_cont
  let F:=fun t => -latit t^(n+2)/((n:ℝ)+2)
  have hd: ∀ t∈Ioo a 1,HasDerivAt F (t*latit t^n) t:=by
    intro t ht
    have hp:t∈Ioo (-1:ℝ) 1:=⟨by linarith [ht.1],ht.2⟩
    have hpos:0< latit t:=by
      apply Real.sqrt_pos_of_pos
      nlinarith [ht.1,ht.2]
    convert! (((latit_diff hp).pow (n+2)).neg.div_const ((n:ℝ)+2)) using 1
    rw [show n+2-1=n+1 by omega,pow_succ,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha'.le
    (f:=F) (by unfold F; fun_prop) hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  have h1:latit 1=0:=by norm_num [latit]
  rw [h1,zero_pow (by omega),neg_zero,zero_div,zero_sub,neg_div,neg_neg]
lemma cap_tangent {a t:ℝ} (ha:0< a) (ht:a≤ t) (z:ℝ):
    t*(t^2-a^2)*(2*(1-z)-t^2)≤2*(1-z)^2*(t-a):=by
  have ht':=ha.trans_le ht
  apply (mul_le_mul_iff_right₀ ht').mp
  have hs:0≤ t^2-a^2:=by nlinarith
  nlinarith only [mul_nonneg (sq_nonneg (t-a)) (sq_nonneg (1-z)),
    mul_nonneg hs (sq_nonneg (t^2 - (1-z)))]
def betaR (n:ℕ):ℝ:=((n:ℝ)+2)/(n+6)
lemma betaR_nn (n:ℕ):0≤ betaR n:=by unfold betaR; positivity
lemma betaR_lt (n:ℕ):betaR n<1:=(div_lt_one (by positivity)).mpr (by linarith)
def tangentPoly (n:ℕ) (S z t:ℝ):=
  ((1-2*z)*S)*(t*latit t^n)+(S-(1-2*z))*(t*latit t^(n+2)) - t*latit t^(n+4)
lemma tangentPoly_le (n:ℕ) {a t:ℝ} (ha:0< a) (ht:t∈Icc a 1) (z:ℝ):
    tangentPoly n (latit a^2) z t≤2*(1-z)^2*((t-a)*latit t^n):=by
  have h1:t∈Icc (-1:ℝ) 1:=⟨by linarith [ht.1],ht.2⟩
  have h2:a∈Icc (-1:ℝ) 1:=⟨by linarith,ht.1.trans ht.2⟩
  have hp:=mul_le_mul_of_nonneg_right (cap_tangent ha ht.1 z) (pow_nonneg (latit_nn t) n)
  unfold tangentPoly
  rw [pow_add (latit t) n 2,pow_add (latit t) n 4,
    show latit t^4=(latit t^2)^2 by ring,latit_sq h1,latit_sq h2]
  linarith only [hp]
lemma continuous_tangentPoly (n:ℕ) (S z:ℝ):Continuous (tangentPoly n S z):=by
  have hc:=latit_cont
  unfold tangentPoly
  fun_prop
lemma tangentPoly_integral (n:ℕ) {a:ℝ} (ha:0< a) (ha':a<1):
    let z:=betaR n*latit a^2
    ∫ t in a..1,tangentPoly n (latit a^2) z t =
      2*(1-z)*latit a^(n+4)/(((n:ℝ)+2)*(n+4)):=by
  dsimp only
  have hc:=latit_cont
  unfold tangentPoly
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    latit_integral _ ha ha',latit_integral _ ha ha',latit_integral _ ha ha',
    pow_add (latit a) (n+2) 2,pow_add (latit a) (n+4) 2,
    show n+4=(n+2)+2 by omega,pow_add (latit a) (n+2) 2]
  unfold betaR
  push_cast
  field_simp
  ring
lemma cap_base (n:ℕ) {a:ℝ} (ha:0< a) (ha':a<1):
    latit a^(n+4)≤((n:ℝ)+2)*(n+4)*(1-betaR n*latit a^2) *
      (∫ x in (-1:ℝ)..1,max (x-a) 0*latit x^n):=by
  have hc:=latit_cont
  let z:=betaR n*latit a^2
  let f:=fun x => max (x-a) 0*latit x^n
  have hcf:Continuous f:=by unfold f; fun_prop
  have h2:z<1:=(mul_le_of_le_one_right (betaR_nn n)
    (pow_le_one₀ (latit_nn a) (latit_le a))).trans_lt (betaR_lt n)
  have hz:0<1-z:=sub_pos.mpr h2
  have h3:(∫ t in a..1,tangentPoly n (latit a^2) z t) ≤
      ∫ t in a..1,2*(1-z)^2*f t:=by
    apply intervalIntegral.integral_mono_on ha'.le
      ((continuous_tangentPoly _ _ _).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    unfold f
    rw [max_eq_left (sub_nonneg.mpr ht.1)]
    exact tangentPoly_le n ha ht z
  rw [intervalIntegral.integral_const_mul,tangentPoly_integral n ha ha'] at h3
  have h4:(∫ t in a..1,f t)≤(∫ t in (-1:ℝ)..1,f t):=by
    apply intervalIntegral.integral_mono_interval (by linarith) ha'.le le_rfl _
      (hcf.intervalIntegrable _ _)
    exact Eventually.of_forall (fun x => mul_nonneg (le_max_right _ _)
      (pow_nonneg (latit_nn x) _))
  have h5:=h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h6:=(div_le_iff₀ (by positivity)).mp h5
  apply (mul_le_mul_iff_right₀ (show 0<2*(1-z) by positivity)).mp
  change 2*(1-z)*latit a^(n+4)≤2*(1-z)*
    (((n:ℝ)+2)*(n+4)*(1-z)*(∫ x in (-1:ℝ)..1,f x))
  convert! h6 using 1
  ring
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
def alpha (r t:ℝ):=(r^2+t^2-1/2)/(2*r*t)
def frac (d:ℕ):ℝ:=((d-1:ℕ):ℝ)/((d:ℝ)+3)
def tariff (d:ℕ) (S:ℝ):=
  ((d:ℝ)+1)*√(2*π*d)*(1-frac d*S)
lemma frac_nn (d:ℕ):0≤ frac d:=by unfold frac; positivity
lemma frac_lt (d:ℕ):frac d<1:=by
  have h:((d-1:ℕ):ℝ)≤ d:=by exact_mod_cast Nat.sub_le d 1
  unfold frac
  exact (div_lt_one (by positivity)).mpr (by linarith)
lemma alpha_pos {r t:ℝ} (hr:1≤ r) (ht:0< t):0< alpha r t:=
  div_pos (by nlinarith) (by have:0< r:=(by linarith); positivity)
lemma coast_eq (r t:ℝ):coast r t=1 - (alpha r t)^2:=rfl
lemma coast_le {r t:ℝ} (hr:1≤ r) (ht:0< t):coast r t≤1/2:=by
  have hr':0< r:=by linarith
  unfold coast
  rw [div_pow]
  have hr2:0≤ r^2-1:=by nlinarith
  suffices 1/2≤(r^2+t^2-1/2)^2/(2*r*t)^2 by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (r^2-1/2-t^2),mul_nonneg hr2 (sq_nonneg t)]
lemma tariff_pos {d:ℕ} (hd:0< d) {S:ℝ} (h:S≤1):0< tariff d S:=
  mul_pos (by positivity) (sub_pos.mpr ((mul_le_of_le_one_right (frac_nn d) h).trans_lt (frac_lt d)))
lemma sphere_estimate {d:ℕ} (hd:3≤ d) {v:Euc d} (hv: ‖v‖=1)
    {a:ℝ} (ha:0< a) (ha':a<1):
    (area d).real univ * √(1-a^2)^(d+1)≤ tariff d (1-a^2) *
      (∫ y:Sph d,max (⟪v,(y:Euc d)⟫-a) 0 ∂area d):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le' hd
  rw [area_total (by omega),sphere_slice (f:=fun t => max (t-a) 0) hv (by fun_prop)]
  have h1:=area_bound (n+2)
  rw [show ((n+2:ℕ):ℝ)+1=((n+3:ℕ):ℝ) by push_cast; ring] at h1
  have h2:=cap_base n ha ha'
  have h3:=mul_le_mul_of_nonneg_left h2 (show 0 ≤ √(2*π*((n+3:ℕ):ℝ))*ballV (n+2)
    from mul_nonneg (sqrt_nonneg _) (ballV_pos _).le)
  have h4:=(mul_le_mul_of_nonneg_right h1
    (pow_nonneg (latit_nn a) (n+4))).trans h3
  have hβ:frac (n+3)=betaR n:=by
    unfold frac betaR
    rw [show n+3-1=n+2 by omega]
    push_cast
    ring
  unfold tariff band
  rw [hβ]
  rw [latit_sq (show a∈Icc (-1:ℝ) 1 from ⟨by linarith,ha'.le⟩)] at h4
  convert! h4 using 1
  push_cast
  ring
lemma tariff_sq (d:ℕ) (r t:ℝ):
    tariff d (coast r t)^2=price d r t π:=by
  unfold tariff price frac
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  ring
lemma supply_sq {r t:ℝ} (hs:0< coast r t) (d s:ℕ) (w:ℝ):
    (w*r^s*(4*r*t)*√(coast r t)^(d+1))^2=value d s r t w:=by
  unfold value
  rw [mul_pow,← pow_mul,Nat.mul_comm (d+1),pow_mul,sq_sqrt hs.le,pow_add r (2*s) 2,
    pow_mul r 2 s]
  ring
lemma edge_iff {d s:ℕ} {r t w:ℝ} (hd:0< d) (hr:1≤ r) (ht:0< t)
    (hw:0≤ w) (hs:0< coast r t):
    Edge d s r t w↔tariff d (coast r t)≤ w*r^s*(4*r*t)*√(coast r t)^(d+1):=by
  have hr':0< r:=by linarith
  have hp:=tariff_pos hd ((coast_le hr ht).trans (by norm_num:(1:ℝ)/2≤1))
  rw [Edge,and_iff_right hs,← tariff_sq,← supply_sq hs,sq_le_sq₀ hp.le (by positivity)]
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
def tariffLog (d:ℕ) (x:ℝ):=((d:ℝ)+1)*log x - 2*log (1-frac d*x)
lemma frac_good (d:ℕ) {x:ℝ} (hx:x≤1/2):0<1-frac d*x:=
  sub_pos.mpr ((mul_le_of_le_one_right (frac_nn d) (by linarith:x≤1)).trans_lt (frac_lt d))
lemma tariffLog_mon (d:ℕ) {x y:ℝ} (hx:0< x) (hy:y≤1/2) (hxy:x≤ y):
    tariffLog d x≤ tariffLog d y:=by
  have h1:=log_le_log hx hxy
  have h2:=log_le_log (frac_good d hy) (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy
    (frac_nn d)) (1:ℝ))
  unfold tariffLog
  exact sub_le_sub (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))
lemma tariffLog_deriv (d:ℕ) {x:ℝ} (hx:x∈Ioc (0:ℝ) (1/2)):
    HasDerivAt (tariffLog d) (((d:ℝ)-1)/x+2/(x*(1-frac d*x))) x:=by
  have he:=frac_good d hx.2
  have hp:=hx.1
  have h:=((((hasDerivAt_id' x).log hp.ne').const_mul ((d:ℝ)+1)).sub
    ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul (frac d))).log
      he.ne').const_mul (2:ℝ)))
  convert! h using 1
  dsimp only [Pi.sub_apply]
  have hz:1-x*frac d≠0:=by rw [mul_comm x]; exact he.ne'
  field_simp [hz,he.ne']
  ring
lemma tariffLog_concave {d:ℕ} (hd:1≤ d):
    ConcaveOn ℝ (Ioc (0:ℝ) (1/2)) (tariffLog d):=by
  have hh:DifferentiableOn ℝ (tariffLog d) (Ioc (0:ℝ) (1/2)):=
    fun _ hx => (tariffLog_deriv d hx).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _) hh.continuousOn
    (hh.mono interior_subset) ?_
  intro x hx y hy hxy
  have hx':=interior_subset hx
  have hy':=interior_subset hy
  rw [(tariffLog_deriv _ hx').deriv,(tariffLog_deriv _ hy').deriv]
  have hd':(1:ℝ)≤ d:=by exact_mod_cast hd
  have ht:frac d*(x+y)≤1:=(mul_le_of_le_one_right (frac_nn d)
    (by linarith [hx'.2,hy'.2])).trans (frac_lt d).le
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by linarith) hx'.1 hxy
  · apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hx'.1 (frac_good d hx'.2))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ht)]
lemma coast_log_id {r t:ℝ} (hr:0< r) (ht:0< t):
    4*t^2*(1-coast r t)=exp (2*log r)+2*(t^2-1/2)+(t^2-1/2)^2*exp (-(2*log r)):=by
  rw [exp_neg,two_mul (log r),Real.exp_add,exp_log hr]
  unfold coast
  field_simp
  ring
lemma coast_log_concave {r l h t a b:ℝ} (hr:0< r) (hl:0< l) (hh:0< h)
    (ht:0< t) (ha:0≤ a) (hb:0≤ b) (hab:a+b=1) (hlog:a*log l+b*log h=log r):
    a*coast l t+b*coast h t≤ coast r t:=by
  have he: ∀ s:ℝ,exp (s*log r)≤ a*exp (s*log l)+b*exp (s*log h):=by
    intro s
    rw [show s*log r=a*(s*log l)+b*(s*log h) by rw [← hlog]; ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have he':=he (-2)
  simp only [neg_mul] at he'
  apply (mul_le_mul_iff_right₀ (show 0<4*t^2 by positivity)).mp
  linarith only [he 2,mul_le_mul_of_nonneg_left he' (sq_nonneg (t^2-1/2)),
    coast_log_id hr ht,congrArg (fun x => a*x) (coast_log_id hl ht),
    congrArg (fun x => b*x) (coast_log_id hh ht),
    congrArg (fun x => x*(2*(t^2-1/2)-4*t^2)) hab]
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
def pressure {d:ℕ} (t:ℝ) (x:Euc d) (y:Sph d):ℝ:=
  max (1-2*dist x (t•(y:Euc d))^2) 0
lemma pressure_int {d:ℕ} (t:ℝ) (x:Euc d):Integrable (pressure t x) (area d):=
  area_integrable (by unfold pressure; fun_prop)
lemma pressure_decomp {d:ℕ} (x:Euc d) (y:Sph d) {t:ℝ} (ht:0< t) (hx:0 < ‖x‖):
    pressure t x y =
      4*‖x‖*t*max (⟪‖x‖⁻¹•x,(y:Euc d)⟫-alpha ‖x‖ t) 0:=by
  unfold pressure alpha
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,dist_eq_norm,norm_sub_sq_real,
    real_inner_smul_left,real_inner_smul_right,norm_smul,normS,Real.norm_eq_abs,abs_of_pos ht]
  congr 1
  field_simp
  ring
lemma pressure_bound {d s:ℕ} {t w:ℝ} (hd:3≤ d) (ht:0< t)
    (hw:0≤ w) {x:Euc d} (hx:1 ≤ ‖x‖) (he:Edge d s ‖x‖ t w):
    (‖x‖^s)⁻¹*(area d).real univ≤ w * ∫ y,pressure t x y ∂area d:=by
  have hx':0 < ‖x‖:=by linarith
  have hv: ‖‖x‖⁻¹•x‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos
    (inv_pos.mpr hx'),inv_mul_cancel₀ hx'.ne']
  have h0:=he.1
  have he':=(edge_iff (by omega:0< d) hx ht hw h0).mp he
  have ha:=alpha_pos hx ht
  have ha':alpha ‖x‖ t<1:=by rw [coast_eq] at h0; nlinarith
  have hs:=sphere_estimate hd hv ha ha'
  rw [← coast_eq] at hs
  have hi:0≤(∫ y:Sph d,max (⟪‖x‖⁻¹•x,(y:Euc d)⟫-alpha ‖x‖ t) 0 ∂area d):=
    integral_nonneg (fun _ => le_max_right _ _)
  have hle:=hs.trans (mul_le_mul_of_nonneg_right he' hi)
  simp_rw [pressure_decomp x _ ht hx']
  rw [integral_const_mul,inv_mul_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < √(coast ‖x‖ t)^(d+1) by positivity)).mp
  convert! hle using 1
  ring
lemma slab_uniform {ι:Type*} {d s:ℕ} {t w:ℝ} (hd:3≤ d) (ht:0< t)
    (hw:0≤ w) (V:Finset ι) (f:ι→ Euc d)
    (hsep: ∀ i∈V,∀ j∈V,i≠ j→1≤ dist (f i) (f j))
    (hn: ∀ x∈V,1 ≤ ‖f x‖)
    (hedge: ∀ x∈V,Edge d s ‖f x‖ t w):
    (∑ x∈V,(‖f x‖^s)⁻¹)≤ w:=by
  have hA:0<(area d).real univ:=by
    rw [area_total (by omega)]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (ballV_pos _)
  apply (mul_le_mul_iff_left₀ hA).mp
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x∈V,w * ∫ y,pressure t (f x) y ∂area d:=
      Finset.sum_le_sum (fun x hx => pressure_bound hd ht hw (hn x hx) (hedge x hx))
    _=w * ∫ y,(∑ x∈V,pressure t (f x) y) ∂area d:=by
      rw [← Finset.mul_sum,integral_finsetSum V (fun i _ => pressure_int t (f i))]
    _≤ w * ∫ _y:Sph d,(1:ℝ) ∂area d:=by
      apply mul_le_mul_of_nonneg_left _ hw
      apply integral_mono (integrable_finsetSum V (fun i _ => pressure_int t (f i))) (integrable_const _)
      intro y
      have h:=packing V f (t•(y:Euc d)) 1 one_pos (by
        intro i hi j hj hne
        have hh:=hsep i hi j hj hne
        nlinarith)
      simpa only [pressure,dist_comm (t•(y:Euc d))] using h
    _= _:=by rw [integral_const,smul_eq_mul,mul_one]
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
def fixedCost (d:ℕ) (t w:ℝ):=
  log (((d:ℝ)+1)^2*2*π*d) - log (w^2*16*t^2)
lemma log_edge {d s:ℕ} {r t w:ℝ} (hd:0< d) (hr:1≤ r) (ht:0< t)
    (hw:0< w) (h:0< coast r t):
    Edge d s r t w↔fixedCost d t w≤((2*s+2:ℕ):ℝ)*log r+tariffLog d (coast r t):=by
  have hp:=frac_good d (coast_le hr ht)
  have hr':0< r:=by linarith
  have hc:0<((d:ℝ)+1)^2*2*π*d:=by positivity
  have hc':0< w^2*16*t^2:=by positivity
  rw [Edge,and_iff_right h]
  unfold price value fixedCost tariffLog
  rw [show w^2*16*r^(2*s+2)*t^2*(coast r t)^(d+1) =
    w^2*16*t^2*(r^(2*s+2)*(coast r t)^(d+1)) by ring]
  change _*(1-frac d*coast r t)^2≤ _↔_
  rw [← log_le_log_iff (mul_pos hc (pow_pos hp _)) (mul_pos hc' (by positivity)),
    log_mul hc.ne' (by positivity),log_mul hc'.ne' (by positivity),
    log_mul (pow_ne_zero _ hr'.ne') (pow_ne_zero _ h.ne'),
    log_pow,log_pow,log_pow,Nat.cast_ofNat,Nat.cast_add d 1,Nat.cast_one]
  constructor <;> intro hx <;> linarith
lemma interpolate_edge {d s:ℕ} {l r h t w:ℝ} (hd:1≤ d) (hl:1≤ l) (ht:0< t)
    (hw:0< w) (he:Edge d s l t w) (he':Edge d s h t w)
    (hlr:l≤ r) (hrh:r≤ h):
    Edge d s r t w:=by
  have hr:=hl.trans hlr
  have hh:=hr.trans hrh
  have hl':0< l:=by linarith
  have hr':0< r:=by linarith
  have hh':0< h:=by linarith
  have hseg:log r∈segment ℝ (log l) (log h):=by
    rw [segment_eq_Icc (log_le_log hl' (hlr.trans hrh))]
    exact ⟨log_le_log hl' hlr,log_le_log hr' hrh⟩
  obtain ⟨a,b,ha,hb,hab,hlog⟩:=hseg
  simp only [smul_eq_mul] at hlog
  have hconc:=coast_log_concave hr' hl' hh' ht ha hb hab hlog
  have hpos:0< a*coast l t+b*coast h t:=by
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_mul,zero_add]
      have hb':b=1:=by linarith
      simpa [hb'] using he'.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha he.1) (mul_nonneg hb he'.1.le)
  have hc:=(tariffLog_concave hd).2
    (show coast l t∈Ioc (0:ℝ) (1/2) from ⟨he.1,coast_le hl ht⟩)
    (show coast h t∈Ioc (0:ℝ) (1/2) from ⟨he'.1,coast_le hh ht⟩)
    ha hb hab
  simp only [smul_eq_mul] at hc
  have htlog:=hc.trans (tariffLog_mon d hpos (coast_le hr ht) hconc)
  apply (log_edge hd hr ht hw (hpos.trans_le hconc)).mpr
  have hlb:=(log_edge hd hl ht hw he.1).mp he
  have hhb:=(log_edge hd hh ht hw he'.1).mp he'
  rw [← hlog]
  nlinarith only [mul_le_mul_of_nonneg_left hlb ha,mul_le_mul_of_nonneg_left hhb hb,
    congrArg (fun z => z*fixedCost d t w) hab,htlog]
lemma slab_all:SlabBound:=by
  intro d s hd _ l h t w hl _ ht ht2 hw he he' V hV hslab
  have ht':0< t:=by nlinarith
  have hd':0< d:=by omega
  have hw':0< w:=by
    have h:=(edge_iff hd' hl ht' hw he.1).mp he
    have hpos:=tariff_pos hd' ((coast_le hl ht').trans (by norm_num:(1:ℝ)/2≤1))
    rcases hw.eq_or_lt with hw | hw
    · rw [← hw,zero_mul,zero_mul,zero_mul] at h
      exact (not_le.mpr hpos h).elim
    · exact hw
  exact slab_uniform (by omega) ht' hw V id hV.2 hV.1 (fun x hx =>
    interpolate_edge hd' hl ht' hw' he he' (hslab x hx).1 (hslab x hx).2)
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
def liftPoint (r:ℝ) (x:Euc n):=stitch (√(r^2-‖x‖^2)) x
lemma lift_norm {x:Euc n} {r:ℝ} (h: ‖x‖≤ r): ‖liftPoint r x‖=r:=by
  have hn:=(norm_nonneg _).trans h
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [liftPoint,stitch_norm,sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hn).mpr h)),
    sub_add_cancel]
lemma lift_dist (r:ℝ) (x y:Euc n):dist x y≤ dist (liftPoint r x) (liftPoint r y):=by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h:liftPoint r x - liftPoint r y =
      stitch (√(r^2-‖x‖^2)-√(r^2-‖y‖^2)) (x-y):=by
    ext i
    cases i using Fin.cases <;> simp [liftPoint]
  rw [h,stitch_norm]
  exact le_add_of_nonneg_left (sq_nonneg _)
def capRadius (r:ℝ):= √(r^2-1/2)
def capCost (d:ℕ):=((d:ℝ)+1)*√(2*π*((d:ℝ)+1))*√2^d
lemma capCost_pos (d:ℕ):0< capCost d:=by unfold capCost; positivity
lemma capRadius_sq {r:ℝ} (hr:1≤ r):capRadius r ^2=r^2-1/2:=
  Real.sq_sqrt (by nlinarith)
lemma capRadius_pos {r:ℝ} (hr:1≤ r):0< capRadius r:=
  Real.sqrt_pos_of_pos (by nlinarith)
lemma capCoast {r:ℝ} (hr:1≤ r):coast r (capRadius r)=((√2*r)⁻¹)^2:=by
  have hp:=capRadius_pos hr
  have hr':0< r:=by linarith
  have he:alpha r (capRadius r)=capRadius r/r:=by
    unfold alpha
    rw [capRadius_sq hr]
    field_simp
    nlinarith [capRadius_sq hr]
  rw [coast_eq,he,div_pow,capRadius_sq hr,inv_pow,mul_pow,sq_sqrt (by norm_num)]
  field_simp
  ring
lemma cap_lower {r:ℝ} (hr:1≤ r) {d:ℝ} (hd:2≤ d):
    (d+2)*r≤(d+1)*2*capRadius r:=by
  have hr':0< r:=by linarith
  have hp:=capRadius_pos hr
  have hs:(4/3:ℝ)*r≤2*capRadius r:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [capRadius_sq hr]
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤ d+1 by linarith)]
lemma cap_edge {r:ℝ} {d:ℕ} (hr:1≤ r) (hd:2≤ d):
    Edge (d+1) 0 r (capRadius r) (capCost d*r^d):=by
  have hr':0< r:=by linarith
  have hp:=capRadius_pos hr
  have hpos:=capCost_pos d
  have hco:0< coast r (capRadius r):=by rw [capCoast hr]; positivity
  rw [edge_iff (by omega) hr hp (by positivity) hco,capCoast hr,
    Real.sqrt_sq (by positivity),pow_zero,mul_one]
  apply le_trans (b:=((d:ℝ)+2)*√(2*π*((d:ℝ)+1)))
  · unfold tariff
    push_cast
    rw [show (d:ℝ)+1+1=(d:ℝ)+2 by ring]
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (mul_nonneg (frac_nn _) (sq_nonneg _)))
  · unfold capCost
    rw [mul_assoc (_*_:ℝ) (√2^d) (r^d),← mul_pow,inv_pow,
      show d+1+1=d+2 by omega,pow_add (√2*r) d 2]
    have hc:=cap_lower hr (show (2:ℝ)≤ d by exact_mod_cast hd)
    have hconv:((d:ℝ)+1)*√(2*π*((d:ℝ)+1))*(√2*r)^d *
        (4*r*capRadius r)*((√2*r)^d*(√2*r)^2)⁻¹ =
        ((d:ℝ)+1)*2*capRadius r*√(2*π*((d:ℝ)+1))/r:=by
      rw [mul_pow (√2) r 2,sq_sqrt (by norm_num)]
      field_simp
      ring
    rw [hconv,le_div_iff₀ hr']
    nlinarith only [mul_le_mul_of_nonneg_right hc (sqrt_nonneg (2*π*((d:ℝ)+1)))]
lemma count_cap {d:ℕ} {r:ℝ} (hd:2≤ d) (hr:1≤ r) {V:Finset (Euc d)}
    (hV:Separated V) (hh: ∀ x∈V,‖x‖≤ r):
    (V.card:ℝ)≤ capCost d*r^d:=by
  have hpos:=capCost_pos d
  have hr':0< r:=by linarith
  have h:=slab_uniform (by omega:3≤ d+1) (capRadius_pos hr)
    (show 0≤ capCost d*r^d by positivity) V (liftPoint r)
    (fun x hx y hy hne => (hV.2 x hx y hy hne).trans (lift_dist _ _ _))
    (fun x hx => by rw [lift_norm (hh x hx)]; exact hr)
    (s:=0) (fun x hx => by rw [lift_norm (hh x hx)]; exact cap_edge hr hd)
  simpa using h
end Mnk
end
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
lemma power_drop_base (p:ℕ) {x:ℝ} (hx:0≤ x) (hy:x≤1):
    p*(1-x)*x^p≤1-x^p:=by
  induction p with
  | zero => simp
  | succ p ih =>
    have h:=mul_le_mul_of_nonneg_left (show x^(p+1)≤ x^p from pow_le_pow_of_le_one hx hy
      (by omega)) (mul_nonneg (Nat.cast_nonneg (p+1)) (sub_nonneg.mpr hy))
    rw [Nat.cast_add,Nat.cast_one] at h ⊢
    linarith only [h,ih,pow_succ x p]
lemma power_drop {p s:ℕ} (h:p≤ s) {x:ℝ} (hx:0≤ x) (hy:x≤1):
    p*(1-x^s)≤ s*(1-x^p):=by
  induction s,h using Nat.le_induction with
  | base => exact le_rfl
  | succ s h ih =>
    have hs:=mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hy h)
      (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hy))
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [ih,hs,power_drop_base p hx hy]
lemma power_diff {r t:ℝ} (hr:0< r) (ht:0< t) (s:ℕ):
    (r^s)⁻¹-(t^s)⁻¹=(1-(r/t)^s)*(r^s)⁻¹:=by
  rw [div_pow]
  field_simp
lemma power_remainder {p s d:ℕ} (hs:p+d=s) {r:ℝ} (hr:0< r):
    r^d*(r^s)⁻¹=(r^p)⁻¹:=by
  rw [← hs,pow_add]
  field_simp
lemma discount_step {p d s:ℕ} (hs:p+d=s) {K C r t:ℝ} (hc:0≤ C)
    (hr:0< r) (hrt:r≤ t) (hk:K≤ C*r^d):
    (p:ℝ)*K*((r^s)⁻¹-(t^s)⁻¹)≤ s*C*((r^p)⁻¹-(t^p)⁻¹):=by
  have ht:=hr.trans_le hrt
  have h0:0≤ r/t:=by positivity
  have h1:=(div_le_one ht).mpr hrt
  rw [power_diff hr ht s,power_diff hr ht p]
  calc
    _≤ p*(C*r^d)*((1-(r/t)^s)*(r^s)⁻¹):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
        (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (by positivity))
    _=p*(1-(r/t)^s)*(C*(r^d*(r^s)⁻¹)):=by ring
    _=p*(1-(r/t)^s)*(C*(r^p)⁻¹):=by rw [power_remainder hs hr]
    _≤ s*(1-(r/t)^p)*(C*(r^p)⁻¹):=mul_le_mul_of_nonneg_right
      (power_drop (by omega) h0 h1) (by positivity)
    _= _:=by ring
lemma discount_sum {ι:Type*} {p d s:ℕ} (hs:p+d=s) {C:ℝ} (hc:0≤ C)
    (f:ι→ℝ) (V:Finset ι) (K r:ℝ) (hr:0< r)
    (hf: ∀ x∈V,r≤ f x)
    (hk: ∀ t:ℝ,r≤ t→ K+((V.filter (fun x => f x≤ t)).card:ℝ)≤ C*t^d):
    p*(K*(r^s)⁻¹ + ∑ x∈V,(f x^s)⁻¹)≤ s*C*(r^p)⁻¹:=by
  classical
  induction V using Finset.strongInductionOn generalizing K r
  · rename_i V ih
    have hk0:K≤ C*r^d:=le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hk r le_rfl)
    by_cases hem:V.Nonempty
    · obtain ⟨x,hx,hmin⟩:=V.exists_min_image f hem
      have hnext: ∀ t:ℝ,f x≤ t →
          K+1+(((V.erase x).filter (fun y => f y≤ t)).card:ℝ)≤ C*t^d:=by
        intro t ht
        have hm:x∈V.filter (fun y => f y≤ t):=Finset.mem_filter.mpr ⟨hx,ht⟩
        have he:=congrArg (Nat.cast:ℕ→ℝ) (Finset.card_erase_add_one hm)
        rw [Finset.filter_erase,add_assoc,add_comm 1]
        rw [Nat.cast_add,Nat.cast_one] at he
        rw [he]
        exact hk t ((hf x hx).trans ht)
      have hi:=ih (V.erase x) (Finset.erase_ssubset hx) (K+1) (f x) (hr.trans_le (hf x hx))
        (fun y hy => hmin y (Finset.mem_of_mem_erase hy)) hnext
      have hstep:=discount_step hs hc hr (hf x hx) hk0
      rw [← V.add_sum_erase (fun y => (f y^s)⁻¹) hx]
      linarith only [hi,hstep]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.sum_empty,add_zero]
      calc
        _≤ p*(C*r^d*(r^s)⁻¹):=mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hk0 (by positivity)) (Nat.cast_nonneg _)
        _=p*C*(r^p)⁻¹:=by rw [mul_assoc C,power_remainder hs hr,mul_assoc]
        _≤ _:=by
          have hp:(p:ℝ)≤ s:=by exact_mod_cast (by omega:p≤ s)
          gcongr
end Mnk
end
end
section
open Matrix Real
namespace Mnk
lemma hermite_unimodular {n:ℕ} (hn:0< n) {A:Mat n} (hA: |A.det| = 1):
    Cert.HermiteBound n (short A):=by
  have hc:=short_nonneg A
  rcases hc.eq_or_lt with he|hp
  · unfold Cert.HermiteBound
    simp only [← he,zero_mul,zero_div,zero_pow hn.ne']
    exact sq_nonneg _
  have h:=lattice_pack hA hp
  rw [cap_integral hn hp.le] at h
  have hg:0< Gamma ((n:ℝ)/2+2):=Gamma_pos_of_pos (by positivity)
  have hb:=(div_le_one hg).mp ((mul_le_iff_le_one_right hp).mp h)
  have hs:=(sq_le_sq₀ (by positivity) hg.le).mpr hb
  rw [← pow_mul,Nat.mul_comm,pow_mul,mul_pow,sq_sqrt (by positivity),sq_sqrt pi_pos.le,
    show short A/2*π=short A*π/2 by ring] at hs
  exact hs
lemma dual_det {n:ℕ} {A:Mat n} (hA: |A.det| = 1): |(dual A).det| = 1:=by
  simp [dual,det_nonsing_inv,Ring.inverse_eq_inv,abs_inv,hA]
lemma hermite50:Cert.Hermite stableCases:=by
  rintro d hd _ c u e ⟨A,hA,rfl,_,_⟩
  exact hermite_unimodular (by omega) (dual_det hA.1)
end Mnk
end
section
open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Mnk
variable {n:ℕ}
open Cert
lemma capCost_sq (d s:ℕ):((s:ℝ)*capCost d)^2=tailCost d s π:=by
  unfold capCost tailCost
  rw [mul_pow,mul_pow,mul_pow,← pow_mul (√2),Nat.mul_comm d 2,pow_mul,
     sq_sqrt (show 0≤(2:ℝ) by norm_num),sq_sqrt (by positivity)]
  ring
lemma tail_all:TailBound:=by
  intro d s hd hs r w hr hw hcost V hv hh
  let p:=s-d
  have hp:0< p:=by unfold p; omega
  have hp':0<(p:ℝ):=by exact_mod_cast hp
  have hr':0< r:=by linarith
  have hc:=capCost_pos d
  have h1:(s:ℝ)*capCost d≤ w*p*r^p:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [capCost_sq,mul_pow,mul_pow,← pow_mul r p,Nat.mul_comm p 2]
    exact hcost
  have hk: ∀ t:ℝ,r≤ t→(0:ℝ) +
      ((V.filter (fun x => ‖x‖≤ t)).card:ℝ)≤ capCost d*t^d:=by
    intro t ht
    rw [zero_add]
    exact count_cap (by omega) (hr.trans ht) (hv.mono (Finset.filter_subset _ _))
      (fun x hx => (Finset.mem_filter.mp hx).2)
  have h:=discount_sum (p:=p) (s:=s) (d:=d) (by unfold p; omega) hc.le (fun x => ‖x‖) V
    0 r hr' hh hk
  rw [zero_mul,zero_add] at h
  apply (mul_le_mul_iff_right₀ hp').mp
  refine h.trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (p:ℝ) w]
  exact h1
lemma product50_of_three_inputs
    (ho: ∀ n,1≤ n→ n≤50→ OrbitStability n)
    (g:Geometry stableCases) (hf:Smooth stableCases):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_kernel_certificate ho g hermite50 hf slab_all tail_all
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SpecFinishMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50SpecFinishHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SpecFinishProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
variable {n:ℕ}
variable {d m:ℕ}
open Cert
variable {A:Mat d} {z c Z R:ℝ}
lemma spectral_loss (hA:A.det≠0) (h:d≤2*m+3) (hc:0< c)
    (ha:c=short (dual A)) (hr:0< R)
    (hr2:R^2=(2*((m+1:ℕ):ℝ)+1)*z) (ht:tauW m< ratio π (m+1) z c)
    (he:Epstein d (energyPower (m+1)) Z):
    π^2*c*(M A - smear A h R 0)^2≤ M A*specGain m Z (ratio π (m+1) z c):=by
  let v:=specGain m Z (ratio π (m+1) z c)
  have hp:=specGain_nn (X:=ratio π (m+1) z c) he
  have hm:0≤ M A:=integral_nonneg (fun x => q_nonneg A _)
  have hpc:0< π^2*c:=by positivity
  have hx:0≤ M A*v/(π^2*c):=div_nonneg (mul_nonneg hm hp) hpc.le
  have hgap: ‖(smear A h R 0:ℂ)-shat A h R 0‖ ≤ √(M A*v/(π^2*c)):=by
    refine fourier_gap _ (cont_smear A h R) _ ?_
    intro S h0
    rw [← sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (sqrt_nonneg _),
      sq_sqrt hx,le_div_iff₀ hpc,mul_comm]
    exact spectral_cs hA h hc ha hr hr2 ht he S h0
  rw [shat_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at hgap
  have hs:=(sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hgap
  rw [sq_abs,sq_sqrt hx,le_div_iff₀ hpc,mul_comm] at hs
  exact hs
lemma smooth_all:Smooth stableCases:=by
  rintro d hd _ c u e ⟨A,hA,ha,rfl,_⟩ m z Z hz hc hm ht he hm'
  unfold energyPower at hm
  cases m with
  | zero => omega
  | succ m =>
    have h:d≤2*m+3:=by omega
    let R:= √((2*((m+1:ℕ):ℝ)+1)*z)
    have hr:0< R:=by unfold R; positivity
    have hr2:R^2=(2*((m+1:ℕ):ℝ)+1)*z:=Real.sq_sqrt (by positivity)
    have hA':=det_abs_ne hA.1
    have hs:=spectral_loss hA' h hc ha hr hr2 ht he
    have hz':smear A h R 0≤ d*z:=by
      refine (smear_zero hA' h R).trans (le_of_eq ?_)
      rw [hr2]
      push_cast
      field_simp
      ring
    refine ⟨_,specGain_nn he,?_,(specGain_sq ht Z).le⟩
    have hm:0< M A - d*z:=by linarith
    have hh:=mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hm.le (by linarith:0≤ M A - smear A h R 0)).mpr (by linarith))
      (by positivity:0≤ π^2*c)
    rw [show (d:ℝ)-(d-12*M A)=12*M A by ring,
      show 12*M A-12*d*z=12*(M A-d*z) by ring]
    linarith only [hh.trans hs]
lemma product50_of_two_inputs
    (ho: ∀ n,1≤ n→ n≤50→ OrbitStability n)
    (g:Geometry stableCases):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_three_inputs ho g smooth_all
end Mnk
end
end
section
open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50BaseOneMeasure:MeasureSpace UnitAddCircle:=⟨AddCircle.haarAddCircle⟩
local instance m50BaseOneHaar:Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50BaseOneProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
open UnitAddTorus
namespace Mnk
open Cert
variable {n:ℕ}
lemma abs_sq_one {x:ℝ} (h: |x| = 1):x^2=1:=by
  rw [← sq_abs,h,one_pow]
lemma squared_one {A:Mat 1} (h: |A.det| = 1) (v:Vec 1):
    squared (A *ᵥ v)=v 0^2:=by
  rw [det_fin_one] at h
  simp [squared,mulVec,dotProduct,mul_pow,abs_sq_one h]
lemma cubic_one {A:Mat 1} (h: |A.det| = 1):Cubic A:=by
  rw [det_fin_one] at h
  refine ⟨1,?_,by simp,?_⟩
  · intro i j
    fin_cases i; fin_cases j
    exact ⟨1,by simp⟩
  · rw [Matrix.mul_one]
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.mul_apply,Fin.sum_univ_one,pow_two] using abs_sq_one h
lemma short_one {A:Mat 1} (h: |A.det| = 1):short A=1:=by
  have hv:ZVec (fun _:Fin 1 => 1):=fun _ => ⟨1,by simp⟩
  have hv':(fun _:Fin 1 => (1:ℝ))≠0:=by simp [funext_iff]
  refine le_antisymm (by simpa [squared_one h] using short_le A hv hv') ?_
  unfold short
  refine le_csInf ⟨_,_,hv,hv',rfl⟩ ?_
  rintro r ⟨v,hz,hne,rfl⟩
  obtain ⟨a,ha⟩:=hz 0
  have ha':a≠0:=by
    intro h0
    apply hne
    ext i; fin_cases i
    simpa [h0] using ha
  rw [squared_one h,ha]
  have he:(1:ℤ)≤ a^2:=by nlinarith [sq_pos_of_ne_zero ha']
  exact_mod_cast he
lemma M_one {A:Mat 1} (h: |A.det| = 1):M A≤1/12:=by
  let e:=MeasurableEquiv.funUnique (Fin 1) UnitAddCircle
  have hp:=(volume_preserving_funUnique (Fin 1) UnitAddCircle).symm e
  unfold M μ
  refine (hp.integral_comp e.symm.measurableEmbedding (Q A)).symm.trans_le ?_
  have he:=UnitAddCircle.intervalIntegral_preimage (-(1:ℝ)/2) (fun t => Q A (e.symm t))
  rw [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at he
  refine he.symm.trans_le ?_
  have hc:Continuous (fun t:ℝ => Q A (e.symm (t:UnitAddCircle))):=
    (cont_Q A).comp (quotient_circle.continuous.comp
      (show Continuous (fun t:ℝ => (fun _:Fin 1 => t)) by fun_prop))
  refine (intervalIntegral.integral_mono_on (by norm_num)
    (hc.intervalIntegrable _ _)
    ((show Continuous (fun t:ℝ => t^2) by fun_prop).intervalIntegrable _ _) ?_).trans ?_
  · intro t _
    simpa [squared_one h] using (show Q A (e.symm (t:UnitAddCircle)) ≤
      squared (A *ᵥ (fun _ => t)) from Q_le_sq A _)
  · rw [integral_pow]
    norm_num
lemma geometry_base: ∀ c m e,stableCases 1 c m e→ c=1∧0≤ m∧e:=by
  rintro _ _ e ⟨A,hA,rfl,rfl,he⟩
  refine ⟨short_one (dual_det hA.1),?_,he.mpr (cubic_one hA.1)⟩
  norm_num
  linarith [M_one hA.1]
end Mnk
end
end
section
namespace Mnk
open Cert
def CompactInput:Prop:= ∀ d,1< d→ d≤50→ Attains stableCases d
def StepInput:Prop:=
  ∀ d,1< d→ d≤50→(∀ i,0< i→ i< d→ Basic stableCases i) →
    ∀ a c m e,stableCases d c m e→ a≤ c→ Optimal stableCases d a m →
      Split stableCases d c m e∨Interior stableCases d c m
lemma product50_of_geometric_step (hc:CompactInput) (hs:StepInput):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_two_inputs (fun _ hn _ => Frame.orbit hn) ⟨geometry_base,hc,hs⟩
end Mnk
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open MeasureTheory
variable {A:Mat n}
def drift (F:Mat n):= ∑ i,∑ j,|(Fᵀ*F - 1) i j|
lemma drift_nonneg (F:Mat n):0≤ drift F:=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma drift_bound (F:Mat n) (x:Vec n):
    |squared (F *ᵥ x) - squared x| ≤ drift F*squared x:=by
  have he:squared (F *ᵥ x) - squared x=x ⬝ᵥ (Fᵀ*F - 1) *ᵥ x:=by
    rw [sq_gram,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
    simp only [squared,dotProduct,_root_.sq]
  rw [he,drift,dotProduct,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul (sq_coord x i) (sq_coord x j) (abs_nonneg _) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (sq_nonnegative x)).le) (abs_nonneg _)
lemma Q_drift {A:Mat n} (ha:A.det≠0) (F:Mat n) (x:Tor n):
    Q (F*A) x≤(1+drift F)*Q A x:=by
  obtain ⟨y,hy,hq⟩:=nearest ha x
  have h:=(abs_le.mp (drift_bound F (A *ᵥ y))).2
  rw [Matrix.mulVec_mulVec] at h
  rw [hq,← hy]
  exact (Q_le_sq _ y).trans (by linarith)
lemma M_drift (ha:A.det≠0) (F:Mat n):
    M (F*A)≤(1+drift F)*M A:=by
  rw [M,M,← integral_const_mul]
  exact integral_mono (Q_integrable _) ((Q_integrable _).const_mul _) (Q_drift ha F)
lemma drift_cont:Continuous (@drift n):=by
  unfold drift
  fun_prop
lemma M_upper (ha:A.det≠0):UpperSemicontinuousAt M A:=by
  intro b hb
  let f:=fun B:Mat n => (1+drift (B*A⁻¹))*M A
  have hc:Continuous f:=by
    unfold f
    exact (continuous_const.add (drift_cont.comp (continuous_id.matrix_mul continuous_const))).mul continuous_const
  have h₀:f A=M A:=by
    unfold f
    rw [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ ha)]
    simp [drift]
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds (h₀.trans_lt hb))] with B hB
  have h:=M_drift ha (B*A⁻¹)
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.mul_one] at h
  exact h.trans_lt hB
end Mnk.Frame
end
end
section
open MeasureTheory Matrix
namespace Mnk
namespace Frame
variable {n:ℕ}
lemma reduction (hn:0< n) (a:ℝ):
    ∃ b,∀ A∈Window n a,∃ B∈Boxed n b ∩ Window n a,M A≤ M B:=by
  obtain ⟨_,b,_,_,hh⟩:=mahler hn (a:=1) (D:=1) (by norm_num) (by norm_num)
  refine ⟨b,?_⟩
  rintro A ⟨ha,hc⟩
  obtain ⟨_,U,hu,hw⟩:=hh A (det_abs_ne ha.1) ((stable_lower ha).short hn)
    (by rw [←sq_abs,ha.1,one_pow])
  exact ⟨A*U,⟨hw.boxed,stable_rebase ha hu,hc.trans (dual_short_rebase hn hu A)⟩,
    M_rebase hu _ _ rfl⟩
lemma optimal_basis (hn:0< n) (a:ℝ) (he:(Window n a).Nonempty):
    ∃ B∈Window n a,∀ A∈Window n a,M A≤ M B:=by
  obtain ⟨b,hb⟩:=reduction hn a
  obtain ⟨A,hA⟩:=he
  obtain ⟨A',hA',_⟩:=hb A hA
  have hm:UpperSemicontinuousOn M (Boxed n b ∩ Window n a):=
    fun X hx => (M_upper (det_abs_ne hx.2.1.1)).upperSemicontinuousWithinAt _
  obtain ⟨B,hB,hmax⟩:=hm.exists_isMaxOn ⟨A',hA'⟩
    ((boxed_compact n b).inter_right (window_closed hn a))
  refine ⟨B,hB.2,?_⟩
  intro X hX
  obtain ⟨Y,hY,hle⟩:=hb X hX
  exact hle.trans (hmax hY)
lemma compact:CompactInput:=by
  rintro d hd _ c m e ⟨A,hA,rfl,_,_⟩
  obtain ⟨B,⟨hB,hc⟩,hmax⟩:=optimal_basis (show 0< d by omega) (short (dual A))
    ⟨A,hA,le_rfl⟩
  refine ⟨_,_,Cubic B,⟨B,hB,rfl,rfl,Iff.rfl⟩,hc,?_⟩
  rintro _ _ _ ⟨X,hX,rfl,rfl,_⟩ hx
  linarith [hmax X ⟨hX,hx⟩]
end Frame
lemma product50_of_step (h:StepInput):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_geometric_step Frame.compact h
end Mnk
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {J:Type*} [Fintype J] [DecidableEq J]
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
open MeasureTheory UnitAddTorus
lemma uni_sq {P:Mat n} (hp:ZMat P) (hu: |P.det| = 1):Uni P:=
  ⟨rfl,hp,by rw [vol_sq,←sq_abs,hu,one_pow]⟩
lemma cubic_rect {J:Type} [Fintype J] [DecidableEq J]
    {U:Matrix (Fin n) J ℝ} (hu:Uni U) (h:(A*U)ᵀ*(A*U)=1):Cubic A:=by
  let e:=Fintype.equivOfCardEq hu.eq
  have hs:=hu.cut e
  refine ⟨_,hs.z,det_vol_one ((vol_sq _).symm.trans hs.unit),?_⟩
  rw [show A*U.submatrix id e=(A*U).submatrix id e by
    rw [Matrix.submatrix_mul A U id id e Function.bijective_id,Matrix.submatrix_id_id],
    gram_perm,h,Matrix.submatrix_one_equiv]
lemma orthonormal_len {V:Mat s} (h:(C*V)ᵀ*(C*V)=1) (j:Fin s):
    squared (C *ᵥ V.col j)=1:=by
  have hv:=congrArg (fun M:Mat s => M j j) h
  change squared ((C*V).col j)=1
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,squared,Matrix.col,
    _root_.sq] using hv
lemma Link.cubic (h:Link A B C W) (ha:A.det≠0) (he:M B+M C≤ M A)
    (hs:1≤ short C) (hb:Cubic B) (hc:Cubic C):Cubic A:=by
  obtain ⟨U,hU,hu,hb⟩:=hb
  obtain ⟨V,hV,hv,hc⟩:=hc
  let Y:= -(skew B W*V)
  have hy:Z Y:=by
    intro i j
    have hz:ZVec (V.col j):=fun i => hV i j
    obtain ⟨z,hz'⟩:=h.skew_short ha he hs hz (orthonormal_len hc j) i
    exact ⟨-z,by rw [Int.cast_neg,← hz'];rfl⟩
  let T:=upper U V Y
  have ht:Uni T:=(uni_sq hU hu).upper (uni_sq hV hv) hy
  have ht':upper B C W*T=upper (B*U) (C*V) 0:=by
    have hm:B*Y = -(W*V):=by
      unfold Y skew
      rw [Matrix.mul_neg,← Matrix.mul_assoc,←Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (h.invert ha).1),Matrix.one_mul]
    simp [T,upper,Matrix.fromBlocks_multiply,hm]
  apply cubic_rect (h.uni.mul ht)
  rw [h.metric,ht',upper_gram,hb,hc]
  simp
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
open MeasureTheory UnitAddTorus
open Mnk.Cert
def Inside (A:Mat n):= ∀ p:Pack n,0< p.k→ p.k< n→1< gram A p
abbrev Induct (n:ℕ):= ∀ i,0< i→ i< n→ Basic stableCases i
lemma unimod_sq (h: |A.det| = 1):A.det^2=1:=by rw [←sq_abs,h,one_pow]
lemma Link.split (h:Link A B C W) (ha:Stable A) (hr:0< r) (hs:0< s)
    (hb:B.det^2≤1) (ih:Induct n):
    Split stableCases n (short (dual A)) (n-12*M A) (Cubic A):=by
  have hd:=det_abs_ne ha.1
  have hl:=h.lower_B hd (stable_lower ha)
  have hb':B.det^2=1:=le_antisymm hb (by simpa using hl (whole r))
  have hc':C.det^2=1:=by
    have he:=h.det
    rw [unimod_sq ha.1,hb',one_mul] at he
    exact he.symm
  have hb₀:=stable_of_lower (det_vol_one hb') hl
  have hl':=h.lower_C hd (stable_lower ha) hb'
  have hc₀:=stable_of_lower (det_vol_one hc') hl'
  have be:stableCases r (short (dual B)) (r-12*M B) (Cubic B):=⟨B,hb₀,rfl,rfl,Iff.rfl⟩
  have ce:stableCases s (short (dual C)) (s-12*M C) (Cubic C):=⟨C,hc₀,rfl,rfl,Iff.rfl⟩
  have hcard:=h.card
  have he:(r:ℝ)+s=n:=by exact_mod_cast hcard
  refine ⟨r,s,_,_,_,_,_,_,hr,by omega,hs,by omega,be,ce,h.dual_min_le hd hs,?_,?_⟩
  · linarith [h.bound hd]
  · intro hm hB hC
    refine h.cubic hd ?_ (hl'.short hs) hB hC
    have bi:=(ih r hr (by omega) _ _ _ be).1
    have ci:=(ih s hs (by omega) _ _ _ ce).1
    linarith
lemma boundary (ha:Stable A) (h: ¬ Inside A) (ih:Induct n):
    Split stableCases n (short (dual A)) (n-12*M A) (Cubic A):=by
  unfold Inside at h
  push Not at h
  obtain ⟨p,hp,hp',hm⟩:=h
  obtain ⟨B,C,W,h',_,hv⟩:=split_pack (det_abs_ne ha.1) p.z p.full hp'
    (Nat.add_sub_of_le hp'.le)
  exact h'.split ha hp (by omega) (hv.trans hm) ih
def InsideInput:Prop:= ∀ n,1< n→ n≤50→ Induct n → ∀ (A:Mat n),Stable A→ Inside A →
    ∀ a,a≤ short (dual A)→ Optimal stableCases n a (n-12*M A) →
      Interior stableCases n (short (dual A)) (n-12*M A)
lemma step_of_inside (hi:InsideInput):StepInput:=by
  rintro n hn hn' ih a _ _ e ⟨A,ha,rfl,rfl,he⟩ hl hm
  by_cases h:Inside A
  · exact Or.inr (hi n hn hn' ih A ha h a hl hm)
  · rw [propext he]
    exact Or.inl (boundary ha h ih)
end Mnk.Frame
end
namespace Mnk
lemma product50_of_inside (h:Frame.InsideInput):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_step (Frame.step_of_inside h)
end Mnk
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real Mnk.Cert
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
lemma Link.above_B (h:Link A B C W) (ha:A.det≠0) {a:ℝ} (hl:Above A a):
    Above B a:=by
  intro p
  obtain ⟨q,hq,he⟩:=h.child_B ha p
  rw [←he,←hq];exact hl q
lemma Link.above_C (h:Link A B C W) (ha:A.det≠0) {a:ℝ} (hh:1≤ a)
    (hl:Above A a) (hb:B.det^2=a^r):
    Above C a:=by
  intro p
  obtain ⟨q,hq,he⟩:=h.child_C ha p
  have ht:=hl q
  rw [he,hq,pow_add,hb] at ht
  exact le_of_mul_le_mul_left ht (pow_pos (zero_lt_one.trans_le hh) _)
lemma block_min {a:ℝ} (hl:Above A a) (h:Link A B C W) (ha:A.det≠0):
    a^r≤ B.det^2:=by
  have hi:=h.above_B ha hl (whole r)
  rw [gram_whole] at hi
  exact hi
lemma min_full (ha:A.det≠0) (p:Pack n) (hk:p.k=n):
    A.det^2≤ gram A p:=by
  obtain ⟨k,X,hz,hf⟩:=p
  change k=n at hk
  subst k
  change A.det^2≤ vol (A*X)
  rw [vol_right,vol_sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (hz.det_ge hf)
def AllBasic (n:ℕ):= ∀ i,0< i→ i≤ n→ Basic stableCases i
lemma AllBasic.to_lower (ih:AllBasic n) (hk:0< r) (hs:r≤ n) (hB:Stable B):
    12*M B≤ r:=by
  exact sub_nonneg.mp ((ih r hk hs _ _ (Cubic B)
    ⟨B,hB,rfl,rfl,Iff.rfl⟩).1)
lemma normal_bound (ha:A.det≠0) (hn:0< n) {u:ℝ}
    (hu:1≤ u) (hl:Above A u) (he:A.det^2=u^n) (ih:AllBasic n):
    12*M A≤ n*u:=by
  obtain ⟨D,hd,hm,_⟩:=normal_stable ha hn hu hl he
  linarith [mul_le_mul_of_nonneg_right (ih.to_lower hn le_rfl hd) (zero_le_one.trans hu)]
def ProfileBound (A:Mat n) (a:ℝ):=
  12*M A≤ n-1+A.det^2 ∧
  ∃ (r:ℕ) (D:Mat r) (t:ℝ),0< r∧r≤ n∧a≤ t∧A.det^2≤ t^n ∧
    t^r≤ A.det^2∧Stable D∧t*short (dual A)≤ short (dual D) ∧
    12*M A≤(n:ℝ)+(1+t)*log (A.det^2)/2 - t*(r-12*M D)
lemma profile_single (ha:A.det≠0) (hn:0< n) {a u:ℝ}
    (hu:1≤ u) (hle:a≤ u) (hl:Above A u) (he:A.det^2=u^n) (ih:AllBasic n):
    ProfileBound A a:=by
  obtain ⟨D,hd,hm,hs⟩:=normal_stable ha hn hu hl he
  refine ⟨?_,n,D,u,hn,le_rfl,hle,he.le,he.ge,hd,hs,?_⟩
  · rw [he]
    exact (normal_bound ha hn hu hl he ih).trans (lever' hu)
  · rw [he]
    linarith [lever (r:=n) hu le_rfl]
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real Mnk.Cert
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
lemma join_profile (h:Link A B C W) (ha:A.det≠0) (hs:0< s)
    {a u:ℝ} (hu:1≤ u) (hle:a≤ u) (he:B.det^2=u^r)
    (hb:12*M B≤ r*u) (hc:ProfileBound C u):
    ProfileBound A a:=by
  obtain ⟨hc₀,k,D,t,hk,hk',ht,ht',hd,hsD,hm,heq⟩:=hc
  have ht₁:=hu.trans ht
  have hh:(r:ℝ)+s=n:=by exact_mod_cast h.card
  have hA:A.det^2=u^r*C.det^2:=h.det.trans (by rw [he])
  have h₁:1≤ u^r:=one_le_pow₀ hu
  have h₂:1≤ C.det^2:=(one_le_pow₀ ht₁).trans hd
  have h₃:=h.bound ha
  refine ⟨?_,k,D,t,hk,(by have:=h.card;omega),hle.trans ht,?_,?_,hsD,?_,?_⟩
  · rw [hA]
    linarith [lever' (r:=r) hu,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  · rw [hA,←h.card,pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hu) ht _) ht' (sq_nonneg _)
      (zero_le_one.trans (one_le_pow₀ ht₁))
  · rw [hA]
    exact hd.trans (le_mul_of_one_le_left (sq_nonneg _) h₁)
  · exact (mul_le_mul_of_nonneg_left (h.dual_min_le ha hs) (zero_le_one.trans ht₁)).trans hm
  · rw [hA,Real.log_mul (zero_lt_one.trans_le h₁).ne' (zero_lt_one.trans_le h₂).ne']
    linarith [lever (r:=r) hu ht]
lemma profile (hn:0< n) (ha:A.det≠0) {a:ℝ} (hh:1≤ a)
    (hl:Above A a) (hb:AllBasic n):ProfileBound A a:=by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    obtain ⟨p,u,hp,hu,he,hfull⟩:=slope_min ha hn hh hl
    have hu₀:=hh.trans hu
    rcases p.le.eq_or_lt with hk|hk
    · have hA:A.det^2=u^n:=by
        have hh':=hfull (whole n)
        rw [gram_whole] at hh'
        rw [hk] at he
        exact le_antisymm ((min_full ha p hk).trans he.le) hh'
      exact profile_single ha hn hu₀ hu hfull hA hb
    · obtain ⟨B,C,W,h,_,hv⟩:=split_pack ha p.z p.full hk (Nat.add_sub_of_le hk.le)
      have hb':B.det^2=u^p.k:=le_antisymm (hv.trans he.le) (block_min hfull h ha)
      have hs:0< n-p.k:=by omega
      have hs':n-p.k< n:=by omega
      have hA:AllBasic p.k:=fun i hi hi' => hb i hi (hi'.trans hk.le)
      have hC:AllBasic (n-p.k):=fun i hi hi' => hb i hi (hi'.trans hs'.le)
      refine join_profile h ha hs hu₀ hu hb' ?_ ?_
      · exact normal_bound (h.invert ha).1 hp hu₀ (h.above_B ha hfull) hb' hA
      · exact ih _ hs' hs (h.invert ha).2 hu₀ (h.above_C ha hu₀ hfull hb') hC
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
open Real Mnk.Cert
variable {A:Mat n} {B:Mat r} {C:Mat s} {W:Matrix (Fin r) (Fin s) ℝ}
def Fiber (A:Mat n):=
    ∃ (r:ℕ) (B:Mat r) (C:Mat 1) (W:Matrix (Fin r) (Fin 1) ℝ) (_:Link A B C W),
        (dual C).det^2=short (dual A) ∧
        M A+M A/n≤ M B+C.det^2/6
lemma dual_det_sq (A:Mat n):(dual A).det^2=(A.det^2)⁻¹:=by
  rw [dual,Matrix.det_transpose,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_pow]
lemma Link.fiber_data {D:Mat 1} {V:Matrix (Fin r) (Fin 1) ℝ}
    (h:Link A B D V) (hn:1< n) (ha:Stable A) (hi:Inside A)
    (he:(dual D).det^2=short (dual A)):
    B.det^2=short (dual A)∧1< B.det^2∧D.det^2=(B.det^2)⁻¹ ∧
    3*B.det^2/4≤ short (dual B)∧Lower B:=by
  have hv:=det_abs_ne ha.1
  have hcard:=h.card
  have hd:D.det^2=(B.det^2)⁻¹:=
    (inv_eq_of_mul_eq_one_right (h.det.symm.trans (unimod_sq ha.1))).symm
  have hc:B.det^2=short (dual A):=by rwa [dual_det_sq,hd,inv_inv] at he
  obtain ⟨p,hp,hg⟩:=h.child_B hv (whole r)
  change p.k=r at hp
  rw [gram_whole] at hg
  have hB:1< B.det^2:=hg ▸ hi p (by omega) (by omega)
  have hq:=(h.flip hv).quotient (by omega) (dual_ne hv)
  exact ⟨hc,hB,hd,by rw [he] at hq;linarith,h.lower_B hv (stable_lower ha)⟩
lemma arithmetic_interior {x u c:ℝ} (hn:1< n) (hc:1< c)
    (h:x+x/n≤ u+c⁻¹/6) (hl:12*u≤((n:ℝ)-1)-1+c):
    c<2→0<(n:ℝ) - 12*x:=by
  intro hlt
  have hN:0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
  have hp:c+2*c⁻¹<3:=by
    have hc':0< c:=by linarith
    field_simp
    nlinarith
  by_contra! hh
  have hx:1≤12*(x/n):=by
    rw [←mul_div_assoc,le_div_iff₀ hN]
    linarith
  linarith
lemma arithmetic_profile {x u c t m:ℝ} (hn:1< n)
    (h:x+x/n≤ u+c⁻¹/6)
    (hl:12*u≤(n:ℝ)-1+(1+t)*log c/2 - t*m):
    ((n:ℝ)+1)*(n-12*x)≥ n*bound c t m:=by
  have hN:0<(n:ℝ):=by exact_mod_cast (show 0< n by omega)
  have hx:=mul_le_mul_of_nonneg_left h hN.le
  rw [mul_add,mul_div_cancel₀ _ hN.ne'] at hx
  unfold bound
  rw [div_eq_mul_inv 2 c]
  linarith [mul_le_mul_of_nonneg_left hl hN.le]
lemma interior_fiber (hn:1< n) (ha:Stable A) (hi:Inside A) (ih:Induct n)
    (hf:Fiber A):Interior stableCases n (short (dual A)) (n-12*M A):=by
  obtain ⟨r,B,D,V,h,he,hm⟩:=hf
  obtain ⟨hc,hB,hd,hs,hl⟩:=h.fiber_data hn ha hi he
  have hcard:=h.card
  have hr:0< r:=by omega
  have iB:AllBasic r:=fun j hj hj' => ih _ hj (by omega)
  have hab:Above B 1:=fun p => by rw [one_pow];exact hl p
  obtain ⟨hu,k,E,t,hk,hk',ht,hp,hp',hE,he',hx⟩:=profile hr
    (h.invert (det_abs_ne ha.1)).1 le_rfl hab iB
  have hnr:(r:ℝ)=n-1:=by
    have hh:(r:ℝ)+1=n:=by exact_mod_cast hcard
    linarith
  rw [hnr] at hu hx
  rw [hd] at hm
  rw [←hc]
  refine ⟨arithmetic_interior hn hB hm hu,k,t,_,_,Cubic E,hk,by omega,ht,
    by rw [show n-1=r by omega];exact hp,hp',?_,⟨E,hE,rfl,rfl,Iff.rfl⟩,
    arithmetic_profile hn hm hx⟩
  rw [show 3*B.det^2*t/4=t*(3*B.det^2/4) by ring]
  exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans ht)).trans he'
def FiberInput:Prop:= ∀ n,1< n→ n≤50 → ∀ (A:Mat n),Stable A→ Inside A →
    ∀ a,a≤ short (dual A)→ Optimal stableCases n a (n-12*M A)→ Fiber A
lemma inside_of_fiber (hf:FiberInput):InsideInput:=
  fun n hn hn' ih A ha hi a hl hm => interior_fiber hn ha hi ih (hf n hn hn' A ha hi a hl hm)
end Mnk.Frame
end
namespace Mnk
lemma product50_of_fiber (h:Frame.FiberInput):
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_inside (Frame.inside_of_fiber h)
end Mnk
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
def circleHom (n:ℕ):Vec n →+ Tor n:=AddMonoidHom.mk' circle circle_add
lemma circle_zsmul (j:ℤ) (x:Vec n):circle ((j:ℝ)•x)=j•circle x:=by
  rw [Int.cast_smul_eq_zsmul]
  exact map_zsmul (circleHom n) j x
def tilt (B:Mat r) (W:Matrix (Fin r) (Fin 1) ℝ):Vec r:=
  skew B W *ᵥ (fun _ => 1)
lemma tilt_shift (B:Mat r) (W:Matrix (Fin r) (Fin 1) ℝ) (t:ℝ):
    t•tilt B W=skew B W *ᵥ (fun _ => t):=by
  rw [tilt,←Matrix.mulVec_smul]
  congr 1
  ext i; simp
abbrev line1 (t:ℝ):Vec 1:=fun _ => t
def Link.twist (h:Link A B C W) (x:Tor r) (t:ℝ):=
  h.coord (x - circle (t•tilt B W),circle (line1 t))
lemma Link.cont_twist (h:Link A B C W):
    Continuous (fun y:Tor r × ℝ => h.twist y.1 y.2):=
  h.coord_cont.comp ((continuous_fst.sub (quotient_circle.continuous.comp
    (continuous_snd.smul continuous_const))).prodMk
      (quotient_circle.continuous.comp (continuous_pi fun _ => continuous_snd)))
lemma Link.twist_move (h:Link A B C W) (x:Tor r) (t:ℝ) (j:ℤ):
    h.twist (x - j•circle (tilt B W)) (t-j)=h.twist x t:=by
  have hz:ZVec (line1 j):=fun _ => ⟨j,rfl⟩
  unfold Link.twist
  rw [show line1 (t-j)=line1 t - line1 j from rfl,circle_sub,hz.circle_zero,sub_zero,
    sub_smul,circle_sub,circle_zsmul,sub_sub_sub_cancel_right]
lemma Link.twist_high (h:Link A B C W) (x:Tor r) (t:ℝ):
    h.twist (x - circle (tilt B W)) (t-1)=h.twist x t:=by
  simpa using h.twist_move x t 1
lemma Link.twist_low (h:Link A B C W) (x:Tor r) (t:ℝ):
    h.twist (x+circle (tilt B W)) (t+1)=h.twist x t:=by
  simpa using h.twist_move x t (-1)
lemma Link.twist_le (h:Link A B C W) (ha:A.det≠0) (x:Tor r) (t:ℝ):
    Q A (h.twist x t)≤ Q B x+C.det^2*t^2:=by
  unfold Link.twist
  have hu:=h.lift_bound ha (x - circle (t•tilt B W)) (line1 t)
  rw [tilt_shift,sub_add_cancel,one_len] at hu
  rw [tilt_shift]
  exact hu
def Link.weight (h:Link A B C W) (x:Tor r):ℝ:=
  ⨆ t:ℝ,Q A (h.twist x t) - C.det^2*t^2
lemma Link.weight_le (h:Link A B C W) (ha:A.det≠0) (x:Tor r):
    h.weight x≤ Q B x:=
  ciSup_le (fun t => sub_le_iff_le_add.mpr (h.twist_le ha x t))
lemma Link.weight_sup (h:Link A B C W) (x:Tor r) (t:ℝ):
    Q A (h.twist x t) - C.det^2*t^2≤ h.weight x:=
  le_ciSup (f:=fun t => Q A (h.twist x t) - C.det^2*t^2)
    ⟨3*M A,by rintro _ ⟨s,rfl⟩;exact (sub_le_self _ (by positivity)).trans (Q_le_three_M _ _)⟩ t
lemma Link.weight_nonneg (h:Link A B C W) (x:Tor r):0≤ h.weight x:=
  (Q_nonnegative A (h.twist x 0)).trans (by simpa using h.weight_sup x 0)
lemma Link.weight_cont (h:Link A B C W) (ha:A.det≠0):
    Continuous h.weight:=by
  let f (x:Tor r) (t:ℝ):=Q A (h.twist x t) - C.det^2*t^2
  have hf:Continuous (Function.uncurry f):=((cont_Q A).comp h.cont_twist).sub
    (continuous_const.mul (continuous_snd.pow 2))
  have hc:=sq_pos_of_ne_zero (h.invert ha).2
  let R:=Real.sqrt (3*M A/C.det^2)
  have hr:0≤ R:=Real.sqrt_nonneg _
  have he:h.weight=fun x => sSup (f x '' Set.Icc (-R) R):=by
    funext x
    refine le_antisymm (ciSup_le (f:=f x) fun t => ?_) ?_
    · have hb:BddAbove (f x '' Set.Icc (-R) R):=
        (isCompact_Icc.image (show Continuous (f x) from
          hf.comp (f:=fun t:ℝ => (x,t)) (continuous_const.prodMk continuous_id))).bddAbove
      by_cases ht:t∈Set.Icc (-R) R
      · exact le_csSup hb (Set.mem_image_of_mem _ ht)
      have hz:=le_csSup hb (Set.mem_image_of_mem (f x) (show (0:ℝ)∈Set.Icc (-R) R
        from ⟨neg_nonpos.mpr hr,hr⟩))
      have hlt:3*M A/C.det^2< t^2:=by
        have hr':R < |t|:=lt_of_not_ge (fun e => ht (abs_le.mp e))
        have hn:0≤3*M A:=(Q_nonnegative A 0).trans (Q_le_three_M _ _)
        have hh:R^2=3*M A/C.det^2:=Real.sq_sqrt (div_nonneg hn hc.le)
        nlinarith [sq_abs t]
      have hlt':=(div_lt_iff₀ hc).mp hlt
      apply le_trans _ hz
      simp only [f]
      linarith [Q_nonnegative A (h.twist x 0),Q_le_three_M A (h.twist x t)]
    · refine csSup_le ⟨_,Set.mem_image_of_mem _ (show (0:ℝ)∈Set.Icc (-R) R from
        ⟨neg_nonpos.mpr hr,hr⟩)⟩ ?_
      rintro _ ⟨t,_,rfl⟩
      exact h.weight_sup x t
  rw [he]
  exact isCompact_Icc.continuous_sSup (f:=f) hf
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
def Link.boundaryHi (h:Link A B C W) (x:Tor r):=
  1/2+(h.weight (x - circle (tilt B W)) - h.weight x)/(2*C.det^2)
def Link.boundaryLo (h:Link A B C W) (x:Tor r):=
  h.boundaryHi (x+circle (tilt B W)) - 1
lemma Link.low_formula (h:Link A B C W) (x:Tor r):
    h.boundaryLo x=1/2+(h.weight x - h.weight (x+circle (tilt B W))) /
      (2*C.det^2) - 1:=by rw [Link.boundaryLo,Link.boundaryHi,add_sub_cancel_right]
lemma Link.boundaryHi_cont (h:Link A B C W) (ha:A.det≠0):Continuous h.boundaryHi:=
  continuous_const.add (((h.weight_cont ha).comp (continuous_id.sub continuous_const)
    |>.sub (h.weight_cont ha)).div_const _)
lemma Link.boundaryLo_cont (h:Link A B C W) (ha:A.det≠0):Continuous h.boundaryLo:=
  ((h.boundaryHi_cont ha).comp (continuous_id.add continuous_const)).sub continuous_const
lemma Link.boundaries (h:Link A B C W) (ha:A.det≠0) (x:Tor r):
    h.boundaryLo x≤ h.boundaryHi x:=by
  have hn:=(h.invert ha).2
  have hc:=sq_pos_of_ne_zero hn
  have hmid:h.weight x ≤
      (h.weight (x-circle (tilt B W))+h.weight (x+circle (tilt B W)))/2+C.det^2:=by
    apply ciSup_le
    intro t
    have h₁:=h.weight_sup (x-circle (tilt B W)) (t-1)
    have h₂:=h.weight_sup (x+circle (tilt B W)) (t+1)
    rw [h.twist_high] at h₁
    rw [h.twist_low] at h₂
    linarith
  rw [h.low_formula,Link.boundaryHi]
  field_simp [hn]
  rw [div_le_div_iff_of_pos_right hc]
  linarith
lemma Link.at_boundary (h:Link A B C W) (ha:A.det≠0) (x:Tor r) (t:ℝ)
    (he:Q A (h.twist x t)=Q B x+C.det^2*t^2):
    h.weight x=Q B x∧t∈Set.Icc (h.boundaryLo x) (h.boundaryHi x):=by
  have hn:=(h.invert ha).2
  have hc:=sq_pos_of_ne_zero hn
  have hw:h.weight x=Q B x:=le_antisymm (h.weight_le ha x) (by
    have hh:=h.weight_sup x t
    rw [he,add_sub_cancel_right] at hh
    exact hh)
  refine ⟨hw,?_,?_⟩
  · have h₂:=h.weight_sup (x+circle (tilt B W)) (t+1)
    rw [h.twist_low,he] at h₂
    rw [h.low_formula,hw]
    field_simp [hn]
    rw [div_le_iff₀ hc]
    linarith
  · have h₁:=h.weight_sup (x-circle (tilt B W)) (t-1)
    rw [h.twist_high,he] at h₁
    rw [Link.boundaryHi,hw]
    field_simp [hn]
    rw [le_div_iff₀ hc]
    linarith
def Link.primitive (h:Link A B C W) (x:Tor r) (t:ℝ):=
  h.weight x*t+2*C.det^2*t^3/3
lemma Link.primitive_cont (h:Link A B C W) (ha:A.det≠0) {f:Tor r→ℝ}
    (hf:Continuous f):Continuous (fun x => h.primitive x (f x)):=
  ((h.weight_cont ha).mul hf).add ((continuous_const.mul (hf.pow 3)).div_const _)
lemma Link.endpoint_pair (h:Link A B C W) (ha:A.det≠0) (x:Tor r):
    h.primitive x (h.boundaryHi x) -
      h.primitive (x-circle (tilt B W)) (h.boundaryLo (x-circle (tilt B W))) =
      (h.weight x+h.weight (x-circle (tilt B W)))/2+C.det^2/6:=by
  have hc:=(h.invert ha).2
  rw [Link.boundaryLo,sub_add_cancel]
  unfold Link.primitive Link.boundaryHi
  field_simp
  ring
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def constCircle:UnitAddCircle →+ Tor 1:=
  AddMonoidHom.mk' (fun z _ => z) (fun _ _ => rfl)
lemma const_preserves:MeasurePreserving constCircle volume (μ 1):=by
  refine AddMonoidHom.measurePreserving (continuous_pi fun _ => continuous_id) ?_ (by simp)
  intro x
  refine ⟨x 0,?_⟩
  ext i
  exact congrArg x (Subsingleton.elim 0 i)
lemma line_preserves:
    MeasurePreserving (fun t:ℝ => circle (fun _:Fin 1 => t))
      (volume.restrict (Set.Ioc 0 (0+1))) (μ 1):=
  const_preserves.comp (UnitAddCircle.measurePreserving_mk 0)
lemma tile_line (f:ℝ→ℝ≥0∞):
    (∫⁻ t,f t) = ∑' j:ℤ,∫⁻ t in Set.Ioc (0:ℝ) (0+1),f (t-j):=by
  let e:ℤ ≃ AddSubgroup.zmultiples (1:ℝ):=
    Equiv.ofInjective _ (zsmul_left_strictMono (show (0:ℝ)<1 by exact one_pos)).injective
  refine ((isAddFundamentalDomain_Ioc (show (0:ℝ)<1 by exact one_pos) 0 volume).lintegral_eq_tsum' f).trans ?_
  rw [← e.tsum_eq]
  apply tsum_congr; intro j
  apply lintegral_congr; intro t
  change f (-(j•(1:ℝ))+t)= _
  simp [sub_eq_add_neg,add_comm]
lemma Link.avg_twist (h:Link A B C W) {f:Tor n→ℝ≥0∞} (hf:Measurable f):
    (∫⁻ z,f z ∂μ n) =
      ∫⁻ t in Set.Ioc 0 (0+1),∫⁻ x,f (h.coord (x -
        circle (t•(skew B W *ᵥ fun _ => 1)),circle (fun _ => t))) ∂μ r:=by
  have hm:Measurable (fun y => ∫⁻ x,f (h.coord (x,y)) ∂μ r):=
    (hf.comp h.preserves.measurable).lintegral_prod_left'
  rw [← h.preserves.lintegral_comp hf,
    lintegral_prod_symm' (fun y => f (h.coord y)) (hf.comp h.preserves.measurable)]
  refine Eq.trans ?_ (Eq.refl _)
  rw [← line_preserves.lintegral_comp hm]
  apply lintegral_congr; intro t
  exact (lintegral_sub_right_eq_self (μ:=μ r)
    (fun x => f (h.coord (x,circle (fun _ => t)))) _).symm
lemma tile_torus {D:Tor r→ℝ→ℝ≥0∞} (hd:Measurable (Function.uncurry D))
    (v:Tor r):
    (∫⁻ x,∫⁻ t,D x t ∂volume ∂μ r) =
      ∫⁻ t in Set.Ioc 0 (0+1),∫⁻ x,∑' j:ℤ,D (x-j•v) (t-j) ∂μ r:=by
  rw [lintegral_lintegral_swap hd.aemeasurable,tile_line]
  have hm:Measurable (fun t => ∫⁻ x,D x t ∂μ r):=hd.lintegral_prod_left'
  rw [← lintegral_tsum (f:=fun j:ℤ => fun t:ℝ => ∫⁻ x,D x (t-j) ∂μ r)
    (fun _ => (hm.comp (measurable_id.sub measurable_const)).aemeasurable)]
  apply lintegral_congr; intro t
  have hmeas (j:ℤ):Measurable (fun x => D (x-j•v) (t-j)):=
    hd.comp ((measurable_id.sub measurable_const).prodMk measurable_const)
  rw [lintegral_tsum (fun j => (hmeas j).aemeasurable)]
  apply tsum_congr; intro j
  exact (lintegral_sub_right_eq_self (μ:=μ r) (fun x => D x (t-j)) _).symm
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
structure Selector (A:Mat n) where
  v:Tor n→ Vec n
  meas:Measurable v
  repr: ∀ x,circle (v x)=x
  dist: ∀ x,Q A x=squared (A *ᵥ v x)
lemma selector_exists (ha:A.det≠0):Nonempty (Selector A):=by
  let e:=UnitAddTorus.measurableEquivPiIoc (0:Vec n)
  let a:Tor n→ Vec n:=fun x => (e x).1
  have hm:Measurable a:=measurable_subtype_coe.comp e.measurable
  have he (x:Tor n):circle (a x)=x:=e.symm_apply_apply x
  obtain ⟨b,hb⟩:=exists_surjective_nat (Fin n→ℤ)
  let d:ℕ→ Vec n:=fun j i => b j i
  let f:ℕ→ Tor n→ Vec n:=fun j x => a x+d j
  have hf (j):Measurable (f j):=hm.add measurable_const
  have hr (j) (x):circle (f j x)=x:=by
    have hz:ZVec (d j):=fun i => ⟨b j i,rfl⟩
    rw [show f j x=a x+d j from rfl,circle_add,he,hz.circle_zero,add_zero]
  let p:ℕ→ Tor n→ Prop:=fun j x => Q A x=squared (A *ᵥ f j x)
  have hp (x:Tor n): ∃ j,p j x:=by
    obtain ⟨u,hu,hv⟩:=nearest ha x
    choose m hm using circle_ker (hu.trans (he x).symm)
    obtain ⟨j,rfl⟩:=hb m
    have hj:f j x=u:=by
      have hd:u - a x=d j:=funext hm
      unfold f
      rw [← hd,add_sub_cancel]
    exact ⟨j,by unfold p; rw [hj,hv]⟩
  have hp' (j:ℕ):MeasurableSet {x | p j x}:=by
    have hc:Continuous (fun y:Vec n => squared (A *ᵥ y)):=by unfold squared; fun_prop
    exact measurableSet_eq_fun (cont_Q A).measurable (hc.measurable.comp (hf j))
  exact ⟨⟨fun x => f (Nat.find (hp x)) x,Measurable.find hf hp' hp,fun x => hr _ x,
    fun x => Nat.find_spec (hp x)⟩⟩
def Selector.physical (s:Selector A) (x:Tor n):=A *ᵥ s.v x
lemma Selector.meas_phys (s:Selector A):Measurable s.physical:=
  (continuous_const.matrix_mulVec continuous_id).measurable.comp s.meas
lemma Selector.bounded (s:Selector A) (x:Tor n) (i:Fin n):
    |s.physical x i| ≤ Real.sqrt (3*M A):=by
  refine (sq_coord _ _).trans (Real.sqrt_le_sqrt ?_)
  rw [Selector.physical,←s.dist]
  exact Q_le_three_M _ _
lemma Selector.pair (s:Selector A) (i j:Fin n):
    Integrable (fun x => s.physical x i*s.physical x j) (μ n):=by
  have h:=(measurable_pi_apply i).comp s.meas_phys
  have g:=(measurable_pi_apply j).comp s.meas_phys
  refine Integrable.mono' (integrable_const (Real.sqrt (3*M A)*Real.sqrt (3*M A)))
    (h.mul g).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (s.bounded x i) (s.bounded x j) (abs_nonneg _) (Real.sqrt_nonneg _)
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def Link.ribbon (h:Link A B C W) (x:Tor r):ℝ→ℝ≥0∞:=
  (Set.Icc (h.boundaryLo x) (h.boundaryHi x)).indicator
    (fun t => ENNReal.ofReal (h.weight x+2*C.det^2*t^2))
lemma Link.ribbon_meas (h:Link A B C W) (ha:A.det≠0):
    Measurable (Function.uncurry h.ribbon):=by
  let S:Set (Tor r × ℝ):={z | h.boundaryLo z.1≤ z.2} ∩ {z | z.2≤ h.boundaryHi z.1}
  have hS:MeasurableSet S:=(measurableSet_le ((h.boundaryLo_cont ha).measurable.comp
    measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((h.boundaryHi_cont ha).measurable.comp measurable_fst))
  have he:Function.uncurry h.ribbon=S.indicator
      (fun z => ENNReal.ofReal (h.weight z.1+2*C.det^2*z.2^2)):=by
    funext z
    by_cases hz:z.2∈Set.Icc (h.boundaryLo z.1) (h.boundaryHi z.1)
    · unfold Function.uncurry Link.ribbon
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z∈S from hz)]
    · unfold Function.uncurry Link.ribbon
      rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show z∉S from hz)]
  rw [he]
  refine Measurable.indicator ?_ hS
  have:=h.weight_cont ha
  fun_prop
def Link.stripArea (h:Link A B C W) (x:Tor r):=
  h.primitive x (h.boundaryHi x) - h.primitive x (h.boundaryLo x)
lemma Link.stripArea_cont (h:Link A B C W) (ha:A.det≠0):Continuous h.stripArea:=
  (h.primitive_cont ha (h.boundaryHi_cont ha)).sub (h.primitive_cont ha (h.boundaryLo_cont ha))
lemma Link.stripArea_eq (h:Link A B C W) (ha:A.det≠0) (x:Tor r):
    h.stripArea x = ∫ t in Set.Icc (h.boundaryLo x) (h.boundaryHi x),
      h.weight x+2*C.det^2*t^2:=by
  have h₁:Continuous (fun _:ℝ => h.weight x):=continuous_const
  have h₂:Continuous (fun t:ℝ => 2*C.det^2*t^2):=by fun_prop
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (h.boundaries ha x),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_pow]
  unfold Link.stripArea Link.primitive
  norm_num
  ring
lemma Link.stripArea_nonneg (h:Link A B C W) (ha:A.det≠0) (x:Tor r):
    0≤ h.stripArea x:=by
  rw [h.stripArea_eq ha]
  exact integral_nonneg fun _ => add_nonneg (h.weight_nonneg _) (by positivity)
lemma Link.ribbon_area (h:Link A B C W) (ha:A.det≠0) (x:Tor r):
    (∫⁻ t,h.ribbon x t)=ENNReal.ofReal (h.stripArea x):=by
  have hc:Continuous (fun t:ℝ => h.weight x+2*C.det^2*t^2):=by fun_prop
  rw [Link.ribbon,lintegral_indicator measurableSet_Icc,h.stripArea_eq ha,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
      (ae_of_all _ (fun t => add_nonneg (h.weight_nonneg x) (by positivity)))]
lemma Link.total_area (h:Link A B C W) (ha:A.det≠0):
    (∫ x,h.stripArea x ∂μ r)=(∫ x,h.weight x ∂μ r)+C.det^2/6:=by
  let v:=circle (tilt B W)
  let f:=fun x => h.primitive x (h.boundaryHi x)
  let g:=fun x => h.primitive x (h.boundaryLo x)
  have hf:Integrable f (μ r):=tor_integrable (h.primitive_cont ha (h.boundaryHi_cont ha))
  have hg:Integrable g (μ r):=tor_integrable (h.primitive_cont ha (h.boundaryLo_cont ha))
  have hg':Integrable (fun x => g (x - v)) (μ r):=tor_integrable
    ((h.primitive_cont ha (h.boundaryLo_cont ha)).comp (continuous_id.sub continuous_const))
  have hw:=tor_integrable (h.weight_cont ha)
  have hw':Integrable (fun x => h.weight (x-v)) (μ r):=
    tor_integrable ((h.weight_cont ha).comp (continuous_id.sub continuous_const))
  have he:=integral_congr_ae (ae_of_all (μ r) (fun x => h.endpoint_pair ha x))
  change (∫ x,f x - g (x-v) ∂μ r) =
    ∫ x,(h.weight x+h.weight (x-v))/2+C.det^2/6 ∂μ r at he
  have hi:Integrable (fun x => (h.weight x+h.weight (x-v))/2) (μ r):=(hw.add hw').div_const 2
  rw [integral_sub hf hg',integral_sub_right_eq_self,integral_add hi
    (integrable_const _),integral_div,integral_add hw hw',integral_sub_right_eq_self,
    integral_const,probReal_univ,one_smul] at he
  change (∫ x,f x - g x ∂μ r)= _
  rw [integral_sub hf hg,he]
  ring
lemma Link.ribbon_bound (h:Link A B C W) (ha:A.det≠0):
    (∫⁻ x,∫⁻ t,h.ribbon x t ∂volume ∂μ r)≤ ENNReal.ofReal (M B+C.det^2/6):=by
  simp_rw [h.ribbon_area ha]
  rw [← ofReal_integral_eq_lintegral_ofReal (tor_integrable (h.stripArea_cont ha))
    (ae_of_all _ (h.stripArea_nonneg ha)),h.total_area ha]
  exact ENNReal.ofReal_le_ofReal (add_le_add_left
    (integral_mono (tor_integrable (h.weight_cont ha)) (Q_integrable B) (h.weight_le ha)) _)
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def Link.Aligned (h:Link A B C W) (z:Vec n):Prop:=
  ∀ (u:Vec r) (y:Vec 1),(z ⬝ᵥ (h.U *ᵥ Sum.elim u y))^2=y 0^2
lemma Link.coord_inj (h:Link A B C W):Function.Injective h.coord:=by
  rintro ⟨x,y⟩ ⟨a,b⟩ he
  obtain ⟨u,rfl⟩:=quotient_circle.surjective x
  obtain ⟨v,rfl⟩:=quotient_circle.surjective y
  obtain ⟨c,rfl⟩:=quotient_circle.surjective a
  obtain ⟨d,rfl⟩:=quotient_circle.surjective b
  rw [h.coord_lift,h.coord_lift] at he
  have hz:=circle_ker he
  have hz': ∀ i,∃ m:ℤ,((Sum.elim u v - Sum.elim c d) i)=m:=by
    have hq:Sum.elim u v - Sum.elim c d =
        back h.U *ᵥ (h.U *ᵥ Sum.elim u v - h.U *ᵥ Sum.elim c d):=by
      rw [← Matrix.mulVec_sub,Matrix.mulVec_mulVec,h.uni.l,Matrix.one_mulVec]
    rw [hq]
    intro i
    choose a ha using h.uni.backwards.z i
    choose b hb using hz
    exact ⟨∑ j,a j*b j,by simp [Matrix.mulVec,dotProduct,ha,hb]⟩
  have hx:ZVec (u-c):=fun i => hz' (Sum.inl i)
  have hy:ZVec (v-d):=fun i => hz' (Sum.inr i)
  have hx':=hx.circle_zero
  have hy':=hy.circle_zero
  rw [circle_sub] at hx' hy'
  exact Prod.ext (sub_eq_zero.mp hx') (sub_eq_zero.mp hy')
lemma Link.twist_represent (h:Link A B C W) (x:Tor r) (t:ℝ) {v:Vec n}
    (hv:circle v=h.twist x t):
    ∃ (u:Vec r) (j:ℤ),v=h.U *ᵥ Sum.elim u (line1 (t-j)) ∧
      circle (u+(t-j)•tilt B W)=x - j•circle (tilt B W):=by
  let f:=back h.U *ᵥ v
  let u:=f ∘ Sum.inl
  let y:=f ∘ Sum.inr
  have he:v=h.U *ᵥ Sum.elim u y:=by
    rw [show Sum.elim u y=f by ext i; cases i <;> rfl]
    unfold f
    rw [Matrix.mulVec_mulVec,h.uni.rightInv,Matrix.one_mulVec]
  rw [he,←h.coord_lift,Link.twist] at hv
  have hh:=h.coord_inj hv
  have hy:circle y=circle (line1 t):=congrArg Prod.snd hh
  obtain ⟨j,hj⟩:=circle_ker hy.symm 0
  have he':y=line1 (t-j):=by
    ext i; fin_cases i
    change t - y 0=j at hj
    change y 0=t-j
    linarith
  rw [he'] at he
  refine ⟨u,j,he,?_⟩
  have hu:circle u=x - circle (t•tilt B W):=congrArg Prod.fst hh
  rw [circle_add,hu,sub_smul,circle_sub,circle_zsmul]
  abel
lemma Link.vertical (h:Link A B C W) (ha:A.det≠0) {z:Vec n}
    (hz:h.Aligned z) (x:Tor r) (t:ℝ) {v:Vec n}
    (hv:circle v=h.twist x t) (he:Q A (h.twist x t)=squared (A *ᵥ v)):
    ∃ j:ℤ,h.ribbon (x-j•circle (tilt B W)) (t-j) =
      ENNReal.ofReal (Q A (h.twist x t)+C.det^2*(z ⬝ᵥ v)^2):=by
  obtain ⟨u,j,rfl,hu⟩:=h.twist_represent x t hv
  let y:=x-j•circle (tilt B W)
  have hl:=Q_le_sq B (u+(t-j)•tilt B W)
  rw [hu,tilt_shift,Matrix.mulVec_add,Matrix.mulVec_mulVec _ B,skew,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (h.invert ha).1),Matrix.one_mul] at hl
  rw [h.sq,one_len] at he
  have hh:Q A (h.twist y (t-j))=Q B y+C.det^2*(t-j)^2:=by
    refine le_antisymm (h.twist_le ha _ _) ?_
    unfold y
    rw [h.twist_move,he]
    exact add_le_add_left hl _
  obtain ⟨hw,ht⟩:=h.at_boundary ha y (t-j) hh
  have hq:Q A (h.twist x t)=Q B y+C.det^2*(t-j)^2:=by
    rw [← hh];exact congrArg (Q A) (h.twist_move x t j).symm
  refine ⟨j,?_⟩
  rw [Link.ribbon,Set.indicator_of_mem ht,hw,hq,hz]
  simp only [line1]
  congr 1; ring
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def Selector.projected (s:Selector A) (z:Vec n) (x:Tor n):=(z ⬝ᵥ s.v x)^2
lemma Selector.proj_meas (s:Selector A) (z:Vec n):Measurable (s.projected z):=by
  have hf:Continuous (fun u:Vec n => (z ⬝ᵥ u)^2):=by unfold dotProduct; fun_prop
  exact hf.measurable.comp s.meas
lemma exact_dual (ha:A.det≠0) (z v:Vec n):
    (dual A *ᵥ z) ⬝ᵥ (A *ᵥ v)=z ⬝ᵥ v:=by
  rw [dual,dotProduct_comm,Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.one_mulVec]
lemma Selector.proj_int (s:Selector A) (ha:A.det≠0) (z:Vec n):
    Integrable (s.projected z) (μ n):=by
  let y:=dual A *ᵥ z
  have hi:Integrable (fun x => ∑ i,∑ j,
      (y i*y j)*(s.physical x i*s.physical x j)) (μ n):=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (s.pair i j).const_mul _))
  convert hi using 1
  funext x
  unfold Selector.projected
  rw [←exact_dual ha,_root_.sq]
  change (y ⬝ᵥ s.physical x)*(y ⬝ᵥ s.physical x)= _
  rw [dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring
lemma Link.layer_bound (h:Link A B C W) (ha:A.det≠0) {z:Vec n}
    (hz:h.Aligned z) (s:Selector A):
    M A+C.det^2*(∫ x,s.projected z x ∂μ n)≤ M B+C.det^2/6:=by
  let f:=fun x => Q A x+C.det^2*s.projected z x
  have hm:Measurable f:=(cont_Q A).measurable.add
    (measurable_const.mul (s.proj_meas z))
  have hi:Integrable f (μ n):=(Q_integrable A).add ((s.proj_int ha z).const_mul _)
  have hn: ∀ x,0≤ f x:=fun x => add_nonneg (Q_nonnegative A x)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have he:M A+C.det^2*(∫ x,s.projected z x ∂μ n) = ∫ x,f x ∂μ n:=by
    unfold f M
    rw [integral_add (Q_integrable _) ((s.proj_int ha z).const_mul _),integral_const_mul]
  have hp:0≤ M B+C.det^2/6:=add_nonneg (integral_nonneg (Q_nonnegative B)) (by positivity)
  rw [he,← ENNReal.ofReal_le_ofReal_iff hp,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  refine le_trans ?_ (h.ribbon_bound ha)
  rw [h.avg_twist hm.ennreal_ofReal,tile_torus (D:=h.ribbon) (h.ribbon_meas ha)
    (circle (tilt B W))]
  apply lintegral_mono; intro t
  apply lintegral_mono; intro x
  obtain ⟨j,hj⟩:=h.vertical ha hz x t (s.repr _) (s.dist _)
  exact le_trans hj.ge (ENNReal.le_tsum (f:=fun i:ℤ =>
    h.ribbon (x-i•circle (tilt B W)) (t-i)) j)
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
lemma Link.flip_pair {D:Mat 1} {V:Matrix (Fin 1) (Fin r) ℝ}
    (h:Link A D B V) (ha:A.det≠0) (x:Vec r) (y:Vec 1):
    (h.U *ᵥ Sum.elim (line1 1) 0) ⬝ᵥ ((h.flip ha).U *ᵥ Sum.elim x y)=y 0:=by
  let e:=Equiv.sumComm (Fin r) (Fin 1)
  change _ ⬝ᵥ ((back h.U)ᵀ.submatrix id e *ᵥ Sum.elim x y)= _
  rw [Matrix.submatrix_mulVec_equiv,Function.comp_id,
    show Sum.elim x y ∘ e.symm=Sum.elim y x by ext i; cases i <;> rfl,
    Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,h.uni.l,Matrix.one_mulVec]
  simp [dotProduct,Fintype.sum_sum_type,line1]
lemma Link.flip_aligned {D:Mat 1} {V:Matrix (Fin 1) (Fin r) ℝ}
    (h:Link A D B V) (ha:A.det≠0) {z:Vec n}
    (h₀:Over (vecCol z) (h.U.submatrix id Sum.inl))
    (he:D.det^2=squared (A *ᵥ z)):(h.flip ha).Aligned z:=by
  obtain ⟨P,hP⟩:=h₀
  have hp:h.U *ᵥ Sum.elim (line1 1) (0:Vec r)=(P 0 0)•z:=by
    ext i
    have ht:=congrArg (fun Q => Q i 0) hP
    simp only [Matrix.submatrix_apply,id,Matrix.mul_apply,Fintype.sum_unique,vecCol,Matrix.of_apply]
      at ht
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,line1,ht,mul_comm]
  have hd:=(h.invert ha).1
  have hlen:=h.sq (line1 1) 0
  rw [hp,Matrix.mulVec_smul,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,one_len,
    show squared ((P 0 0)•(A *ᵥ z))=(P 0 0)^2*squared (A *ᵥ z) by
      simp [squared,Finset.mul_sum,mul_pow],
    ←he] at hlen
  have hs:(P 0 0)^2=1:=by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    simpa [line1,show squared (0:Vec r)=0 by simp [squared]] using hlen
  intro x y
  have hdot:=h.flip_pair ha x y
  rw [hp,smul_dotProduct,smul_eq_mul] at hdot
  have hsq:=congrArg (fun a:ℝ => a^2) hdot
  simpa only [mul_pow,hs,one_mul] using hsq
lemma best_link (hn:1< n) (ha:A.det≠0) {z:Vec n}
    (hz:ZVec z) (hz':z≠0) (he:short (dual A)=squared (dual A *ᵥ z)):
    ∃ (r:ℕ) (B:Mat r) (D:Mat 1) (W:Matrix (Fin r) (Fin 1) ℝ) (h:Link A B D W),
      (dual D).det^2=short (dual A)∧h.Aligned z:=by
  obtain ⟨D,B,V,h,ho,hl⟩:=split_pack (dual_ne ha) (Y:=vecCol z) (fun i _ => hz i)
    (col_full hz') hn (show 1+(n-1)=n by omega)
  rw [col_mul,col_vol,← he] at hl
  have hd:D.det^2=short (dual A):=le_antisymm hl
    (by have hf:=h.min_le (by decide); rwa [one_eq] at hf)
  have hf:=h.flip_aligned (dual_ne ha) ho (hd.trans he)
  suffices ht: ∃ (g:Link (dual (dual A)) (dual B) (dual D) (-(D⁻¹*V*B⁻¹))ᵀ),
      g.Aligned z by
    rw [dual_dual ha] at ht
    obtain ⟨g,hg⟩:=ht
    exact ⟨_,_,_,_,g,by rwa [dual_dual (h.invert (dual_ne ha)).1],hg⟩
  exact ⟨_,hf⟩
def ProjectionInput:Prop:= ∀ n,1< n→ n≤50 → ∀ (A:Mat n),Stable A→ Inside A →
    ∀ a,a≤ short (dual A)→ Cert.Optimal stableCases n a (n-12*M A) →
    ∀ s:Selector A,∃ z,ZVec z∧z≠0∧short (dual A)=squared (dual A *ᵥ z) ∧
      short (dual A)*(M A/n) ≤ ∫ x,s.projected z x ∂μ n
lemma fiber_of_projection (hp:ProjectionInput):FiberInput:=by
  intro n hn hn' A hs hi a ha ho
  have hv:=det_abs_ne hs.1
  obtain ⟨s⟩:=selector_exists hv
  obtain ⟨z,hz,hz',he,hp'⟩:=hp _ hn hn' A hs hi a ha ho s
  obtain ⟨r,B,D,W,h,hc,hal⟩:=best_link hn hv hz hz' he
  refine ⟨r,B,D,W,h,hc,le_trans ?_ (h.layer_bound hv hal s)⟩
  have hi':=mul_le_mul_of_nonneg_left hp' (sq_nonneg D.det)
  rw [← hc,dual_det_sq,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (h.invert hv).2),
    one_mul] at hi'
  linarith
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def probe (A:Mat n) (z:Vec n):Vec n →ₗ[ℝ] ℝ where
  toFun v:=(A *ᵥ v) ⬝ᵥ (A *ᵥ z)
  map_add' _ _:=by rw [Matrix.mulVec_add,add_dotProduct]
  map_smul' _ _:=by rw [Matrix.mulVec_smul,smul_dotProduct];rfl
lemma probe_ne (ha:A.det≠0) {z:Vec n} (hz:z≠0):
    LinearMap.ker (probe A z) ≠ ⊤:=by
  intro h
  have hq:probe A z z=0:=LinearMap.mem_ker.mp (by rw [h];trivial)
  have hg:squared (A *ᵥ z)=0:=by
    simpa [probe,squared,dotProduct,sq] using hq
  have he:A *ᵥ z=0:=by
    ext i
    have hx:=sq_coord (A *ᵥ z) i
    rw [hg,Real.sqrt_zero] at hx
    exact abs_nonpos_iff.mp hx
  exact hz (((full_sq _).mpr ha) (he.trans (Matrix.mulVec_zero _).symm))
lemma two_costs (A:Mat n) (x u v:Vec n):
    squared (A *ᵥ (x+u)) - squared (A *ᵥ (x+v)) =
      2*probe A (u - v) (x+(1/2:ℝ)•(u+v)):=by
  change _=2*((A *ᵥ _) ⬝ᵥ (A *ᵥ (u-v)))
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,squared,dotProduct,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma cost_distinct (ha:A.det≠0) (u v:Vec n):
    ∀ᵐ x:Vec n,squared (A *ᵥ (x+u))=squared (A *ᵥ (x+v))→ u=v:=by
  by_cases he:u=v
  · exact ae_of_all _ (fun _ _ => he)
  let P:=LinearMap.ker (probe A (u-v))
  have hz:volume (P:Set (Vec n))=0:=
    Measure.addHaar_submodule _ P (probe_ne ha (sub_ne_zero.mpr he))
  have ht:volume {x:Vec n | x+(1/2:ℝ)•(u+v)∈P}=0:=
    (measure_preimage_add_right volume _ _).trans hz
  apply ae_iff.mpr
  apply measure_mono_null _ ht
  intro x hx
  have hh:squared (A *ᵥ (x+u))=squared (A *ᵥ (x+v)):=by
    by_contra h;exact hx (fun h' => (h h').elim)
  apply LinearMap.mem_ker.mpr
  linarith [two_costs A x u v]
lemma ae_circle_section {P:Vec n→ Prop} (hf: ∀ᵐ x,P x):
    ∀ᵐ x ∂μ n,P (UnitAddTorus.measurableEquivPiIoc (0:Vec n) x).1:=by
  let S:={x:Vec n | ∀ i,x i∈Set.Ioc ((0:Vec n) i) ((0:Vec n) i+1)}
  have hS:MeasurableSet S:=by
    unfold S
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
  have h:=(measurePreserving_subtype_coe (μa:=volume) hS).comp
    (UnitAddTorus.measurePreserving_equivPiIoc (0:Vec n))
  exact h.quasiMeasurePreserving.ae (ae_restrict_of_ae hf)
lemma ae_unique (ha:A.det≠0):
    ∀ᵐ x ∂μ n,∀ u v:Vec n,circle u=x→ circle v=x →
      squared (A *ᵥ u)=squared (A *ᵥ v)→ u=v:=by
  let b:(Fin n→ℤ)→ Vec n:=fun j i => j i
  let a:Tor n→ Vec n:=fun x => (UnitAddTorus.measurableEquivPiIoc (0:Vec n) x).1
  have he (x:Tor n):circle (a x)=x:=
    (UnitAddTorus.measurableEquivPiIoc (0:Vec n)).symm_apply_apply x
  have hl (x:Tor n) (u:Vec n) (hu:circle u=x): ∃ m,u=a x+b m:=by
    choose m hm using circle_ker (hu.trans (he x).symm)
    exact ⟨m,by rw [← show u - a x=b m from funext hm,add_sub_cancel]⟩
  have hh: ∀ᵐ y:Vec n,∀ i j,squared (A *ᵥ (y+b i)) =
      squared (A *ᵥ (y+b j))→ b i=b j:=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => cost_distinct ha _ _
  filter_upwards [ae_circle_section hh] with x hx
  intro u v hu hv huv
  obtain ⟨i,rfl⟩:=hl x u hu
  obtain ⟨j,rfl⟩:=hl x v hv
  rw [hx i j huv]
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
lemma len_cont (v:Vec n):Continuous (fun F:Mat n => squared (F *ᵥ v)):=by
  unfold squared
  fun_prop
lemma drift_bounds (F:Mat n) (hF:drift F≤1/2) (v:Vec n):
    squared v≤2*squared (F *ᵥ v)∧2*squared (F *ᵥ v)≤3*squared v:=by
  have h:=abs_le.mp (drift_bound F v)
  have hl:=mul_le_mul_of_nonneg_right hF (sq_nonnegative v)
  constructor <;> linarith
lemma Q_drift_bound (ha:A.det≠0) (F:Mat n) (hF:drift F≤1) (x:Tor n):
    |Q (F*A) x - Q A x| ≤ drift F*Q A x:=by
  refine abs_le.mpr ⟨?_,by linarith [Q_drift ha F x]⟩
  obtain ⟨u,rfl⟩:=quotient_circle.surjective x
  simp only [Q_circle]
  rw [le_sub_iff_add_le]
  apply le_q
  intro z hz
  have h:=(abs_le.mp (drift_bound F (A *ᵥ (u-z)))).1
  rw [Matrix.mulVec_mulVec] at h
  linarith [mul_le_mul_of_nonneg_left (q_le A u hz) (sub_nonneg.mpr hF)]
lemma stay_near (ha:A.det≠0) (s:Selector A):
    ∀ᵐ x ∂μ n,∀ᶠ F:Mat n in 𝓝 1,Q (F*A) x=squared (F *ᵥ (s.physical x)):=by
  filter_upwards [ae_unique ha] with x hx
  let u:=s.v x
  let S:={z:Vec n | ZVec z∧z≠0∧squared (A *ᵥ z)≤8*Q A x}
  have hi:S.Finite:=short_finite ha _
  have he: ∀ᶠ F:Mat n in 𝓝 1,∀ z∈S,
      squared (F *ᵥ (A *ᵥ u))< squared (F *ᵥ (A *ᵥ (u-z))):=by
    apply (eventually_all_finite hi).2
    intro z hz
    have hl:squared (A *ᵥ u)≤ squared (A *ᵥ (u-z)):=by
      rw [←show Q A x=squared (A *ᵥ u) from s.dist x,←show circle u=x from s.repr x,Q_circle]
      exact q_le A _ hz.1
    have hn:squared (A *ᵥ u)≠ squared (A *ᵥ (u-z)):=by
      intro e
      have hq:circle (u-z)=x:=by
        rw [circle_sub,hz.1.circle_zero,sub_zero]
        exact s.repr x
      have hu:=hx u _ (s.repr x) hq e
      exact hz.2.1 (by simpa using hu.symm)
    apply (isOpen_lt (len_cont _) (len_cont _)).eventually_mem
    change squared ((1:Mat n) *ᵥ (A *ᵥ u))< squared ((1:Mat n) *ᵥ (A *ᵥ (u-z)))
    simpa using lt_of_le_of_ne hl hn
  have hd: ∀ᶠ F:Mat n in 𝓝 1,drift F<1/2:=
    drift_cont.continuousAt.eventually (Iio_mem_nhds (by simp [drift]))
  filter_upwards [he,hd] with F hf hd'
  have hl:circle u=x:=s.repr x
  change Q (F*A) x=squared (F *ᵥ (A *ᵥ u))
  rw [←hl,Matrix.mulVec_mulVec]
  refine le_antisymm (Q_le_sq _ _) ?_
  rw [Q_circle]
  apply le_q
  intro z hz
  by_cases hh:z=0
  · simp [hh]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  by_contra! hbad
  have hz':squared (A *ᵥ z)≤8*Q A x:=by
    have hpar:=sq_par A u (u-z)
    rw [sub_sub_cancel] at hpar
    rw [show Q A x=squared (A *ᵥ u) from s.dist x]
    linarith [(drift_bounds F hd'.le (A *ᵥ u)).2,(drift_bounds F hd'.le (A *ᵥ (u-z))).1,
      sq_nonnegative (A *ᵥ (u+(u-z)))]
  exact (hf z ⟨hz,hh,hz'⟩).not_ge hbad.le
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def Selector.cov (s:Selector A):Mat n:=
  Matrix.of fun i j => ∫ x,s.physical x i*s.physical x j ∂μ n
def Selector.tensor (s:Selector A):Mat n:=
  s.cov - (M A/n)•(1:Mat n)
def form (H:Mat n) (y:Vec n):=y ⬝ᵥ H *ᵥ y
lemma form_sum (H:Mat n) (y:Vec n):
    form H y = ∑ i,∑ j,H i j*(y i*y j):=by
  simp only [form,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
lemma Selector.trace_cov (s:Selector A):s.cov.trace=M A:=by
  have hi: ∀ i∈Finset.univ,Integrable (fun x => s.physical x i*s.physical x i) (μ n):=
    fun i _ => s.pair i i
  change (∑ i,∫ x,s.physical x i*s.physical x i ∂μ n)= _
  rw [←integral_finsetSum _ hi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [s.dist x,squared,Selector.physical,sq]
lemma Selector.trace_tensor (s:Selector A) (hn:0< n):s.tensor.trace=0:=by
  rw [Selector.tensor,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,s.trace_cov]
  simp [Nat.ne_of_gt hn]
lemma Selector.integral_form (s:Selector A) (H:Mat n):
    (∫ x,form H (s.physical x) ∂μ n) = ∑ i,∑ j,H i j*s.cov i j:=by
  have hi (i:Fin n): ∀ j∈Finset.univ,Integrable
      (fun x => H i j*(s.physical x i*s.physical x j)) (μ n):=
    fun j _ => (s.pair i j).const_mul _
  simp_rw [form_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finsetSum _ (hi i)]
  apply Finset.sum_congr rfl;intro j _
  exact integral_const_mul _ _
lemma Selector.projection_form (s:Selector A) (ha:A.det≠0) (z:Vec n):
    (∫ x,s.projected z x ∂μ n)=form s.cov (dual A *ᵥ z):=by
  let y:=dual A *ᵥ z
  let P:Mat n:=Matrix.of fun i j => y i*y j
  have he (x:Tor n):s.projected z x=form P (s.physical x):=by
    unfold Selector.projected
    rw [←exact_dual ha,_root_.sq,form_sum]
    change (y ⬝ᵥ s.physical x)*(y ⬝ᵥ s.physical x)= _
    rw [dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    simp only [P,Matrix.of_apply];ring
  simp_rw [he]
  rw [s.integral_form P,form_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  exact mul_comm _ _
lemma Selector.tensor_projection (s:Selector A) (ha:A.det≠0) (z:Vec n):
    form s.tensor (dual A *ᵥ z) =
      (∫ x,s.projected z x ∂μ n) - squared (dual A *ᵥ z)*(M A/n):=by
  rw [s.projection_form ha]
  unfold Selector.tensor form
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,mul_comm (M A/n)]
  simp [squared,dotProduct,sq]
lemma Selector.tensor_norm (s:Selector A) (hn:0< n):
    (∫ x,form s.tensor (s.physical x) ∂μ n) = ∑ i,∑ j,(s.tensor i j)^2:=by
  rw [s.integral_form]
  apply sub_eq_zero.mp
  rw [←Finset.sum_sub_distrib]
  have he (i:Fin n):(∑ j,s.tensor i j*s.cov i j) - ∑ j,s.tensor i j^2 =
      s.tensor i i*(M A/n):=by
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp [Selector.tensor];ring
    · intro j _ hj
      simp [Selector.tensor,Matrix.one_apply,Ne.symm hj,sq]
    · simp
  simp_rw [he]
  rw [←Finset.sum_mul,show (∑ i,s.tensor i i)=0 from s.trace_tensor hn,zero_mul]
lemma Selector.tensor_pos (s:Selector A) (hn:0< n) (hne:s.tensor≠0):
    0<(∫ x,2*form s.tensor (s.physical x) ∂μ n):=by
  rw [integral_const_mul,s.tensor_norm hn]
  apply mul_pos (by norm_num)
  have he: ∃ i j,s.tensor i j≠0:=by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨i,j,hij⟩:=he
  exact sum_pos' (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    ⟨i,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hij⟩⟩
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def pulse (H:Mat n) (t:ℝ):Mat n:=1+t•H
@[simp] lemma pulse_zero (H:Mat n):pulse H 0=1:=by simp [pulse]
lemma pulse_ct (H:Mat n):Continuous (pulse H):=by unfold pulse;fun_prop
lemma pulse_limit (H:Mat n):Tendsto (pulse H) (𝓝 0) (𝓝 1):=by
  simpa using (pulse_ct H).continuousAt (x:=0) |>.tendsto
def amp (H:Mat n) (t:ℝ):=
  ∑ i,∑ j,|(Hᵀ+H+t•(Hᵀ*H)) i j|
lemma amp_ct (H:Mat n):Continuous (amp H):=by unfold amp;fun_prop
lemma pulse_drift (H:Mat n) (t:ℝ):drift (pulse H t) = |t| * amp H t:=by
  have he:(pulse H t)ᵀ*pulse H t - 1=t•(Hᵀ+H+t•(Hᵀ*H)):=by
    simp only [pulse,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_add]
    abel
  rw [drift,he]
  simp [amp,Finset.mul_sum,abs_mul]
lemma pulse_sq (H:Mat n) (v:Vec n):
    HasDerivAt (fun t => squared (pulse H t *ᵥ v)) (2*form H v) 0:=by
  simp only [pulse,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    squared,Pi.add_apply,Pi.smul_apply,smul_eq_mul,form,dotProduct,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' (0:ℝ)).mul_const ((H *ᵥ v) i)).const_add (v i)).pow 2 using 1 <;> try rfl
  norm_num
  ring
lemma pulse_entry (H:Mat n) (i j:Fin n):
    HasDerivAt (fun t => pulse H t i j) (H i j) 0:=by
  simpa [pulse] using ((hasDerivAt_id' (0:ℝ)).mul_const (H i j)).const_add ((1:Mat n) i j)
lemma pulse_prod (H:Mat n) (σ:Equiv.Perm (Fin n)):
    HasDerivAt (fun t => ∏ i,pulse H t (σ i) i) (if σ=1 then H.trace else 0) 0:=by
  have he: ∀ i∈Finset.univ,HasDerivAt (fun t => pulse H t (σ i) i) (H (σ i) i) 0:=
    fun i _ => pulse_entry H _ _
  convert HasDerivAt.fun_finsetProd he using 1 <;> try rfl
  rw [pulse_zero]
  by_cases hs:σ=1
  · subst σ; simp [Matrix.trace,Matrix.one_apply]
  rw [if_neg hs]
  symm
  apply Finset.sum_eq_zero; intro i _
  have hh: ∃ j,j≠ i∧σ j≠ j:=by
    by_contra! h
    refine hs (Equiv.ext fun j => ?_)
    change σ j=j
    by_cases he':j=i
    · subst j
      by_contra h'
      exact h' (σ.injective (h (σ i) h'))
    exact h j he'
  obtain ⟨j,hj,hj'⟩:=hh
  rw [Finset.prod_eq_zero (i:=j) (mem_erase.mpr ⟨hj,mem_univ _⟩) (by simp [Matrix.one_apply,hj']),
    zero_smul]
lemma pulse_det (H:Mat n):HasDerivAt (fun t => (pulse H t).det) H.trace 0:=by
  simp_rw [Matrix.det_apply']
  have he: ∀ σ∈(Finset.univ:Finset (Equiv.Perm (Fin n))),
      HasDerivAt (fun t => (((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ) * ∏ i,pulse H t (σ i) i)
        ((((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ)*if σ=1 then H.trace else 0) 0:=
    fun σ _ => (pulse_prod H σ).const_mul _
  convert HasDerivAt.fun_sum he using 1 <;> try rfl
  simp [mul_ite]
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
lemma pulse_slope (ha:A.det≠0) (H:Mat n):
    ∀ᶠ t:ℝ in 𝓝[≠] 0,∀ x:Tor n,
      ‖t⁻¹*(Q (pulse H t*A) x - Q A x)‖≤(amp H 0+1)*Q A x:=by
  have h1: ∀ᶠ t in 𝓝 (0:ℝ),drift (pulse H t)<1:=
    (drift_cont.continuousAt.tendsto.comp (pulse_limit H)).eventually (Iio_mem_nhds (by simp [drift]))
  have h2: ∀ᶠ t in 𝓝 (0:ℝ),amp H t< amp H 0+1:=
    (amp_ct H).continuousAt.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht' hne
  intro x
  have h:=Q_drift_bound ha (pulse H t) ht.le x
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
  have ht0:t≠0:=hne
  rw [pulse_drift,abs_inv,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ht0),one_mul]
  exact mul_le_mul_of_nonneg_right ht'.le (Q_nonnegative _ _)
lemma pulse_M (ha:A.det≠0) (H:Mat n) (s:Selector A):
    HasDerivAt (fun t => M (pulse H t*A))
      (∫ x,2*form H (s.physical x) ∂μ n) 0:=by
  let F:ℝ→ Tor n→ℝ:=fun t x => t⁻¹*(Q (pulse H t*A) x - Q A x)
  have hp: ∀ᵐ x ∂μ n,Tendsto (fun t => F t x) (𝓝[≠] 0) (𝓝 (2*form H (s.physical x))):=by
    filter_upwards [stay_near ha s] with x hx
    have hh:=hasDerivAt_iff_tendsto_slope_zero.mp (pulse_sq H (s.physical x))
    simp only [zero_add,pulse_zero,Matrix.one_mulVec,smul_eq_mul] at hh
    apply hh.congr'
    filter_upwards [((pulse_limit H).eventually hx).filter_mono nhdsWithin_le_nhds] with t ht
    simp only [F,ht,s.dist x,Selector.physical]
  have ht:=tendsto_integral_filter_of_dominated_convergence
    (fun x => (amp H 0+1)*Q A x)
    (.of_forall fun t => ((cont_Q _).sub (cont_Q _)).const_mul _ |>.aestronglyMeasurable)
    ((pulse_slope ha H).mono (fun _ h => ae_of_all _ h))
    ((Q_integrable A).const_mul _) hp
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply ht.congr'
  apply Eventually.of_forall;intro t
  simp only [F,M,Pi.sub_apply,integral_const_mul,integral_sub (Q_integrable _) (Q_integrable _),zero_add,
    pulse_zero,Matrix.one_mul,smul_eq_mul]
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def shrink (H:Mat n) (t:ℝ):=((pulse H t).det^(n:ℝ)⁻¹)⁻¹
def swing (H:Mat n) (t:ℝ):=shrink H t•pulse H t
@[simp] lemma shrink_zero (H:Mat n):shrink H 0=1:=by simp [shrink]
@[simp] lemma swing_zero (H:Mat n):swing H 0=1:=by simp [swing]
lemma shrink_deriv {H:Mat n} (h:H.trace=0):HasDerivAt (shrink H) 0 0:=by
  have hp:=(pulse_det H).rpow_const (p:=(n:ℝ)⁻¹) (Or.inl (by simp))
  simpa [h,shrink,Pi.inv_def] using! hp.inv (by simp)
lemma swing_limit {H:Mat n} (h:H.trace=0):Tendsto (swing H) (𝓝 0) (𝓝 1):=by
  have he:=(shrink_deriv h).continuousAt.tendsto.smul (pulse_limit H)
  simpa [shrink_zero,Pi.smul_def,swing] using! he
lemma pulse_det_pos (H:Mat n): ∀ᶠ t in 𝓝 0,0<(pulse H t).det:=
  (pulse_det H).continuousAt.eventually (Ioi_mem_nhds (by simp))
lemma swing_det (H:Mat n) (hn:0< n): ∀ᶠ t in 𝓝 0,(swing H t).det=1:=by
  filter_upwards [pulse_det_pos H] with t ht
  rw [swing,shrink,Matrix.det_smul,Fintype.card_fin,inv_pow,
    Real.rpow_inv_natCast_pow ht.le hn.ne',inv_mul_cancel₀ ht.ne']
lemma scalar_M (ha:A.det≠0) {a:ℝ} (hh:a≠0):M (a•A)=a^2*M A:=by
  have hd:(a•A).det≠0:=by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hh) ha
  have hi:=speed_M hd a⁻¹
  rw [inv_smul_smul₀ hh,inv_pow,← div_eq_inv_mul] at hi
  exact le_antisymm (speed_M ha a) (by rw [mul_comm];exact (le_div_iff₀ (sq_pos_of_ne_zero hh)).mp hi)
lemma shrink_preserve {H:Mat n} (h:H.trace=0) {f:ℝ→ℝ} {u:ℝ} (hf:HasDerivAt f u 0):
    HasDerivAt (fun t => shrink H t^2*f t) u 0:=by
  simpa using ((shrink_deriv h).fun_pow 2).fun_mul hf
lemma swing_M (ha:A.det≠0) {H:Mat n} (h:H.trace=0) (s:Selector A):
    HasDerivAt (fun t => M (swing H t*A))
      (∫ x,2*form H (s.physical x) ∂μ n) 0:=by
  apply (shrink_preserve h (pulse_M ha H s)).congr_of_eventuallyEq
  filter_upwards [pulse_det_pos H] with t ht
  simp only [swing,Matrix.smul_mul]
  exact scalar_M (by rw [Matrix.det_mul];exact mul_ne_zero ht.ne' ha)
    (by unfold shrink; positivity)
lemma swing_sq {H:Mat n} (h:H.trace=0) (v:Vec n):
    HasDerivAt (fun t => squared (swing H t *ᵥ v)) (2*form H v) 0:=by
  simp only [swing,Matrix.smul_mulVec,sqScale]
  exact shrink_preserve h (pulse_sq H v)
lemma positive_right {f:ℝ→ℝ} {u:ℝ} (hf:HasDerivAt f u 0) (hu:0< u):
    ∀ᶠ t in 𝓝[>] 0,f 0< f t:=by
  have he:=((hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (Ioi_mem_nhds hu)
  filter_upwards [self_mem_nhdsWithin,he] with t ht ht'
  change 0< t⁻¹•(f (0+t) - f 0) at ht'
  rw [smul_eq_mul,zero_add,mul_pos_iff_of_pos_left (inv_pos.mpr (show 0< t from ht)),
    sub_pos] at ht'
  exact ht'
lemma negative_right {f:ℝ→ℝ} {u:ℝ} (hf:HasDerivAt f u 0) (hu:u<0):
    ∀ᶠ t in 𝓝[>] 0,f t< f 0:=by
  simpa using positive_right hf.neg (neg_pos.mpr hu)
end Mnk.Frame
end
end
section
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
lemma dual_pair (ha:A.det≠0) (v:Vec n):
    2*squared v≤ squared (A *ᵥ v)+squared (dual A *ᵥ v):=by
  have he:(dual A *ᵥ v) ⬝ᵥ (A *ᵥ v)=squared v:=by
    rw [exact_dual ha];simp [dotProduct,squared,sq]
  rw [←he,squared,squared,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  nlinarith [sq_nonneg ((A *ᵥ v) i - (dual A *ᵥ v) i)]
lemma swing_short (hn:0< n) (ha:A.det≠0) {H:Mat n} (ht:H.trace=0)
    (hne: ∀ z,ZVec z→ z≠0→ short (dual A)=squared (dual A *ᵥ z) →
      form H (dual A *ᵥ z)<0):
    ∀ᶠ t in 𝓝[>] 0,short (dual A)≤ short (dual (swing H t*A)):=by
  let c:=short (dual A)
  let S:={z:Vec n | ZVec z∧z≠0∧squared (dual A *ᵥ z)≤2*c}
  have hf:S.Finite:=short_finite (dual_ne ha) _
  have hi: ∀ᶠ t in 𝓝[>] 0,∀ z∈S,
      squared (swing H t *ᵥ (dual A *ᵥ z))<2*squared (dual A *ᵥ z) - c:=by
    apply (eventually_all_finite hf).mpr
    intro z hz
    rcases lt_or_eq_of_le (short_le (dual A) hz.1 hz.2.1) with hl|he
    · have hl':squared (dual A *ᵥ z)<2*squared (dual A *ᵥ z) - c:=by
        unfold c;linarith
      have hs:=(swing_sq ht (dual A *ᵥ z)).continuousAt
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact hs.eventually (Iio_mem_nhds (by simpa using hl'))
    have hs:=negative_right (swing_sq ht (dual A *ᵥ z))
      (mul_neg_of_pos_of_neg (by norm_num) (hne z hz.1 hz.2.1 he))
    filter_upwards [hs] with t h
    simp only [swing_zero,Matrix.one_mulVec] at h
    unfold c;linarith
  have hd: ∀ᶠ t in 𝓝 0,drift (swing H t)<1/2:=
    (drift_cont.continuousAt.tendsto.comp (swing_limit ht)).eventually
      (Iio_mem_nhds (by simp [drift]))
  filter_upwards [hi,hd.filter_mono nhdsWithin_le_nhds,
    (swing_det H hn).filter_mono nhdsWithin_le_nhds] with t h hd' ht'
  rw [dual_mul]
  apply short_ge hn
  intro z hz hz'
  rw [←Matrix.mulVec_mulVec]
  have hh:=dual_pair (show (swing H t).det≠0 by rw [ht'];norm_num) (dual A *ᵥ z)
  by_cases hb:squared (dual A *ᵥ z)≤2*c
  · have hu:=h z ⟨hz,hz',hb⟩
    change c≤ _
    linarith
  change c≤ _
  linarith [(drift_bounds (swing H t) hd'.le (dual A *ᵥ z)).2]
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
def gramCost (v:Rows n r→ℝ) (B:Mat n):ℝ:=
  ∑ h:Rows n r,(∑ g:Rows n r,(∏ j,B (h j) (g j))*v g)^2
lemma gramCost_eq (X:Matrix (Fin n) (Fin r) ℝ) (B:Mat n):
    gramCost (minor X) B=(r.factorial:ℝ)*vol (B*X):=by
  simpa only [Fintype.card_fin,gramCost,minor_mul] using (gram_formula (B*X)).symm
def nearCap (h:Rows n r) (B:Mat n):ℝ:=
  ∑ g:Rows n r,|∏ j,B (h j) (g j)| * Real.sqrt (r.factorial:ℝ)
lemma nearCap_le {X:Matrix (Fin n) (Fin r) ℝ} (ha:A.det≠0)
    (he:vol (A*X)≤1) (h:Rows n r):
    |minor X h| ≤ nearCap h A⁻¹:=by
  have hx:minor X h = ∑ g:Rows n r,(∏ j,A⁻¹ (h j) (g j))*minor (A*X) g:=by
    rw [←minor_mul,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.one_mul]
  rw [hx]
  apply (abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro g _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply (minor_sq_le (A*X) g).trans
  rw [Fintype.card_fin]
  simpa using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) r.factorial)
lemma inverse_cont_at (ha:A.det≠0):ContinuousAt Inv.inv A:=by
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse:ℝ→ℝ)=Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ha
lemma near_lower (ha:A.det≠0) (r:ℕ):
    ∀ᶠ B in 𝓝 A,∀ X:Matrix (Fin n) (Fin r) ℝ,Z X→1< vol (A*X) →
      B.det≠0→1≤ vol (B*X):=by
  let S:Set (Rows n r→ℝ):=
    {v | ∀ h,(∃ z:ℤ,v h=z) ∧ |v h| ≤ nearCap h A⁻¹+1}
  have hf:S.Finite:=Set.Finite.pi' fun h => small_Z (nearCap h A⁻¹+1)
  have hcost: ∀ᶠ B in 𝓝 A,∀ v∈S,(r.factorial:ℝ)< gramCost v A →
      (r.factorial:ℝ)< gramCost v B:=by
    apply (eventually_all_finite hf).mpr;intro v _
    by_cases h:(r.factorial:ℝ)< gramCost v A
    · have hc:Continuous (gramCost v):=by unfold gramCost;fun_prop
      exact (hc.continuousAt.eventually (Ioi_mem_nhds h)).mono (fun _ hb _ => hb)
    exact .of_forall (fun _ hh => (h hh).elim)
  have hcap: ∀ᶠ B in 𝓝 A,∀ h:Rows n r,nearCap h B⁻¹< nearCap h A⁻¹+1:=by
    apply eventually_all.mpr;intro h
    have hc:Continuous (nearCap h):=by unfold nearCap;fun_prop
    exact (hc.continuousAt.tendsto.comp (inverse_cont_at ha)).eventually
      (Iio_mem_nhds (by simp))
  filter_upwards [hcost,hcap] with B hb hc
  intro X hz hx hn
  by_contra! h
  have hS:minor X∈S:=
    fun j => ⟨(hz.cut j id).det,(nearCap_le hn h.le j).trans (hc j).le⟩
  have he:=hb _ hS
  rw [gramCost_eq,gramCost_eq] at he
  have hpos:0<(r.factorial:ℝ):=by positivity
  exact (he (lt_mul_of_one_lt_right hpos hx)).not_ge
    (by simpa using mul_le_mul_of_nonneg_left h.le hpos.le)
lemma near_stable (ha:A.det≠0) (hi:Inside A):
    ∀ᶠ B in 𝓝 A,|B.det| = 1→ Stable B:=by
  have he: ∀ᶠ B in 𝓝 A,∀ r∈Set.Iic n,∀ X:Matrix (Fin n) (Fin r) ℝ,Z X →
      1< vol (A*X)→ B.det≠0→1≤ vol (B*X):=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun r _ => near_lower ha r
  filter_upwards [he] with B hb
  intro hd
  refine ⟨hd,?_⟩
  intro r hr hr' X hz G hG
  have hX:Full X:=by
    apply Full.right (X:=B)
    rw [full_pos]
    exact lt_of_le_of_ne (vol_nn _) (Ne.symm hG)
  exact hb r hr'.le X hz (hi ⟨r,X,hz,hX⟩ hr hr') (det_abs_ne hd)
end Mnk.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Mnk.Frame
open scoped Classical
variable {n r s t:ℕ}
variable {A:Mat n} {B:Mat r} {C:Mat 1} {W:Matrix (Fin r) (Fin 1) ℝ}
open MeasureTheory UnitAddTorus
open scoped ENNReal
lemma perturb_improves (hn:0< n) (hs:Stable A) (hi:Inside A) (s:Selector A)
    (hbad: ∀ z,ZVec z→ z≠0→ short (dual A)=squared (dual A *ᵥ z) →
      form s.tensor (dual A *ᵥ z)<0):
    ∃ B:Mat n,Stable B∧short (dual A)≤ short (dual B)∧M A< M B:=by
  have ha:=det_abs_ne hs.1
  have ht:=s.trace_tensor hn
  have hnz:s.tensor≠0:=by
    obtain ⟨z,hz,hz',he⟩:=shortest hn (dual_ne ha)
    have hf:=hbad z hz hz' he
    intro h
    simp [form,h] at hf
  have hm:=positive_right (swing_M ha ht s) (s.tensor_pos hn hnz)
  have he:Tendsto (fun t => swing s.tensor t*A) (𝓝 0) (𝓝 A):=by
    have hm':Continuous (fun P:Mat n => P*A):=continuous_id.matrix_mul continuous_const
    simpa [Function.comp_def] using hm'.continuousAt.tendsto.comp (swing_limit ht)
  have hb:=he.eventually (near_stable ha hi)
  have hg: ∀ᶠ t in 𝓝[>] 0,Stable (swing s.tensor t*A):=by
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds,
      (swing_det s.tensor hn).filter_mono nhdsWithin_le_nhds] with t hb' hd
    exact hb' (by rw [Matrix.det_mul,hd,one_mul,hs.1])
  obtain ⟨t,ht₁,ht₂,ht₃⟩:=(hg.and ((swing_short hn ha ht hbad).and hm)).exists
  exact ⟨_,ht₁,ht₂,by simpa using ht₃⟩
lemma projection:ProjectionInput:=by
  intro n hn _ A hs hi a ha ho s
  by_contra! hw
  have ht: ∀ z,ZVec z→ z≠0→ short (dual A)=squared (dual A *ᵥ z) →
      form s.tensor (dual A *ᵥ z)<0:=by
    intro z hz hz' he
    rw [s.tensor_projection (det_abs_ne hs.1),←he,sub_neg]
    exact hw z hz hz' he
  obtain ⟨B,hb,hd,hm⟩:=perturb_improves (by omega) hs hi s ht
  have h:=ho _ _ _ (show stableCases n (short (dual B)) (n-12*M B) (Cubic B) from
    ⟨B,hb,rfl,rfl,Iff.rfl⟩) (ha.trans hd)
  linarith
lemma fullFiber:FiberInput:=fiber_of_projection projection
end Mnk.Frame
end
namespace Mnk

-- Product bound for all nonsingular matrices, with an integer witness.
lemma product50:
    ∀ (n:ℕ),1≤ n→ n≤50 → ∀ (A:Matrix (Fin n) (Fin n) ℝ),A.det≠0 →
    ∀ c:Fin n→ℝ,∃ x:Fin n→ℤ,
      ∏ i,|(∑ j,A i j*(x j:ℝ)) - c i| ≤ |A.det| / 2^n:=
  product50_of_fiber Frame.fullFiber
end Mnk
end
theorem OMA.solution:OMA.R_minkowski_product_linear_forms_R1_H3_R1.H1:=by
  intro n hn hn' A ha c
  have hne:A.det≠0:=by rw [ha]; exact one_ne_zero
  simpa only [ha,abs_one] using Mnk.product50 n (by omega) (by omega) A hne c
