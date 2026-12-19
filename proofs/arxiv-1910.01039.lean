/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jarrettbranch (upstream commit 5f4e5ef496e95edafde95d21b609ede914ccc184).
Proof from @bufoproover (PR #195438, commit b66e8fe380cc1cfe9ff67661a6a32812d1a08f38).
Source: https://github.com/bufoproover/open-math-agents/blob/b66e8fe380cc1cfe9ff67661a6a32812d1a08f38/proofs/arxiv-1910.01039.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_1910_01039

open Polynomial Finset
namespace OMAHeight

noncomputable def gs (d l : ℕ) : Polynomial ℤ := ∑ i ∈ range l, X^(i*d)

lemma gs_mul (d l : ℕ) : gs d l * (1-X^d) = 1-X^(l*d) := by
  induction l with
  | zero => simp [gs]
  | succ l ih =>
    rw [gs, sum_range_succ, ← gs, add_mul, ih, Nat.succ_mul, pow_add]
    ring

lemma one_sub_X_pow_ne_zero {d : ℕ} (hd : 0 < d) : (1-X^d : Polynomial ℤ) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Polynomial ℤ => f.coeff d) h
  simp [coeff_one, hd.ne'] at hh

lemma prime_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    cyclotomic (p*q) ℤ * (1 - X^q) * (1 - X^p) = (1-X^(p*q)) * (1-X) := by
  have := Fact.mk hp
  have h := cyclotomic_expand_eq_cyclotomic_mul hq (Nat.not_dvd_of_pos_of_lt hp.pos hpq) ℤ
  have h₁ := cyclotomic_prime_mul_X_sub_one ℤ p
  have h₂ := congrArg (expand ℤ q) h₁
  simp only [map_mul, map_sub, map_pow, expand_X, map_one, ← pow_mul, mul_comm q p] at h₂
  rw [h] at h₂
  linear_combination (X - 1) * h₂ - cyclotomic (p*q) ℤ * (X^q-1) * h₁

lemma ternary_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    cyclotomic (p*q*r) ℤ * (1 - X^(p*q)) =
      expand ℤ r (cyclotomic (p*q) ℤ) * (1-X^q) * gs 1 p := by
  have hd : ¬ r ∣ p*q := fun h => (hr.dvd_mul.mp h).elim
    (Nat.not_dvd_of_pos_of_lt hp.pos (hpq.trans hqr)) (Nat.not_dvd_of_pos_of_lt hq.pos hqr)
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hd]
  apply mul_right_cancel₀ (one_sub_X_pow_ne_zero (d := 1) (by decide))
  have h := prime_identity hp hq hpq
  have hg := gs_mul 1 p
  simp only [pow_one, mul_one] at hg ⊢
  linear_combination -cyclotomic (p*q*r) ℤ * h - cyclotomic (p*q*r) ℤ * cyclotomic (p*q) ℤ * (1-X^q) * hg

lemma binary_identity {p q s K : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hs : s ≤ p) (hK : K ≤ q) (hsK : s*q = K*p+1) :
    cyclotomic (p*q) ℤ = gs q s * gs p (q-K) - X * gs q (p-s) * gs p K := by
  apply mul_right_cancel₀ (one_sub_X_pow_ne_zero hp.pos)
  apply mul_right_cancel₀ (one_sub_X_pow_ne_zero hq.pos)
  have h := prime_identity hp hq hpq
  have h₁ := gs_mul q s
  have h₂ := gs_mul p (q-K)
  have h₃ := gs_mul q (p-s)
  have h₄ := gs_mul p K
  have e₁ : s*q + (p-s)*q = p*q := by rw [← Nat.add_mul]; congr 1; omega
  have e₂ : K*p + (q-K)*p = p*q := by rw [← Nat.add_mul, mul_comm p q]; congr 1; omega
  have a : (X : Polynomial ℤ) ^ (s*q) = X^ (K*p) * X := by rw [hsK, pow_succ]
  have b : (X : Polynomial ℤ) ^ (p*q) = X^(K*p) * X^((q-K)*p) := by rw [← pow_add, e₂]
  have c : (X : Polynomial ℤ) * X^((p-s)*q) = X^((q-K)*p) := by
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  linear_combination h - (1-X^q) * gs q s * h₂ - (1-X^((q-K)*p)) * h₁ + X * (1-X^q) * gs q (p-s) * h₄ + X * (1-X^(K*p)) * h₃ + (1-X^((q-K)*p)) * a - (1-X) * b - (1-X^(K*p)) * c

lemma residue_small {m n : ℤ} (hm : 0 < m) (hn : |n| < m) (h : m ∣ n) : n = 0 := by
  rcases h with ⟨a, rfl⟩
  rw [abs_mul, abs_of_pos hm] at hn
  by_contra h
  have ha : (1:ℤ) ≤ |a| := by
    rw [le_abs]
    have : a ≠ 0 := by aesop
    omega
  nlinarith

lemma inv_mod {m r t x y : ℤ} (ht : r*t ≡ 1 [ZMOD m]) :
    (x ≡ r*y [ZMOD m]) ↔ (x*t ≡ y [ZMOD m]) := by
  constructor
  · intro h
    exact (h.mul_right t).trans (by simpa [mul_right_comm] using ht.mul_right y)
  · intro h
    exact (by simpa only [one_mul, mul_assoc, mul_comm t x] using (ht.mul_right x).symm : x ≡ r*(x*t) [ZMOD m]).trans (h.mul_left r)

def rem (m : ℕ) (x : ℤ) : ℕ := (x % m).toNat

def ix (m t : ℕ) (x : ℤ) (i : ℕ) : ℕ := rem m (x-(t:ℤ)*i)

lemma rem_cast {m : ℕ} (hm : 0 < m) (x : ℤ) : (rem m x : ℤ) = x % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

lemma rem_lt {m : ℕ} (hm : 0 < m) (x : ℤ) : rem m x < m := by
  exact_mod_cast (rem_cast hm x ▸ Int.emod_lt_of_pos x (by exact_mod_cast hm))

lemma rem_modEq {m : ℕ} (hm : 0 < m) (x : ℤ) : (rem m x : ℤ) ≡ x [ZMOD (m:ℤ)] := by
  rw [rem_cast hm]; exact Int.mod_modEq _ _

lemma rem_eq {m y : ℕ} (hy : y < m) {x : ℤ} (h : x ≡ (y:ℤ) [ZMOD (m:ℤ)]) : rem m x = y := by
  apply Int.ofNat_inj.mp
  rw [rem_cast (by omega), h.eq, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy)]

lemma ix_congr {m t : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (m:ℤ)]) (i : ℕ) : ix m t x i = ix m t y i := by
  unfold ix rem
  rw [(h.sub_right ((t:ℤ)*i)).eq]

lemma geom_coeff {m r t n i : ℕ} (hm : 0 < m) (hr : 0 < r) (hi : i < m)
    (ht : (r:ℤ)*t ≡ 1 [ZMOD (m:ℤ)]) (B : Polynomial ℤ) (hB : B.natDegree < m) :
    (expand ℤ r B * gs m (n+1) * X^i).coeff n =
      if r * ix m t ((n:ℤ)*t) i ≤ n then B.coeff (ix m t ((n:ℤ)*t) i) else 0 := by
  let d : ℕ := ix m t ((n:ℤ)*t) i
  have hddef : d = rem m (((n:ℤ)-i)*t) := by dsimp [d, ix]; congr 1; ring
  change _ = if r*d ≤ n then B.coeff d else 0
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hdmod : (n:ℤ)-i ≡ (r:ℤ)*d [ZMOD (m:ℤ)] := by
    apply (inv_mod ht).2
    rw [hddef]
    exact (rem_modEq hm _).symm
  rw [gs, Finset.mul_sum, Finset.sum_mul, finsetSum_coeff]
  have hf (j : ℕ) : (expand ℤ r B * X^(j*m) * X^i).coeff n =
      if n = i + r*d + j*m then B.coeff d else 0 := by
    rw [mul_assoc, ← pow_add, coeff_mul_X_pow']
    by_cases h : n = i + r*d + j*m
    · have hle : j*m+i ≤ n := by omega
      have e : n-(j*m+i) = r*d := by omega
      rw [if_pos h, if_pos hle, e, coeff_expand_mul' hr]
    · rw [if_neg h]
      split_ifs with hle
      · rw [coeff_expand hr]
        split_ifs with hdiv
        · let b := (n-(j*m+i))/r
          change B.coeff b = 0
          have e : r*b = n-(j*m+i) := Nat.mul_div_cancel' hdiv
          by_cases hb : b < m
          · exfalso
            have ee : (n:ℤ)-i = (r:ℤ)*b + j*m := by
              have en : n = i + r*b + j*m := by omega
              have ez : (n:ℤ) = i + (r:ℤ)*b + (j:ℤ)*m := by exact_mod_cast en
              linarith
            have hh : (n:ℤ)-i ≡ (r:ℤ)*b [ZMOD (m:ℤ)] := by
              rw [ee]
              exact Int.modEq_iff_dvd.mpr ⟨-(j:ℤ), by ring⟩
            have hbd : b = d := by rw [hddef]; exact (rem_eq hb ((inv_mod ht).1 hh)).symm
            rw [hbd] at e
            omega
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
        · rfl
      · rfl
  simp only [hf]
  by_cases hle : r*d ≤ n
  · rw [if_pos hle]
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hdmod.symm
    have hz' : (n:ℤ) = i+(r:ℤ)*d+z*m := by linarith
    have hz0 : 0 ≤ z := by
      have ha : (r:ℤ)*d ≤ n := by exact_mod_cast hle
      have hiz : (i:ℤ) < m := by exact_mod_cast hi
      by_contra! hh
      have hh' : z ≤ -1 := by omega
      nlinarith [mul_nonneg hmz.le (show 0 ≤ -1-z by omega)]
    have hnz : n = i+r*d+z.toNat*m := by exact_mod_cast (by simpa [Int.toNat_of_nonneg hz0] using hz' : (n:ℤ) = i+(r:ℤ)*d+(z.toNat:ℤ)*m)
    have hmem : z.toNat ∈ range (n+1) := by
      apply mem_range.mpr
      have := Nat.le_mul_of_pos_right z.toNat hm
      omega
    rw [sum_eq_single_of_mem z.toNat hmem]
    · simp [hnz]
    · intro j hj hjne
      split_ifs with hh
      · exfalso
        apply hjne
        exact Nat.eq_of_mul_eq_mul_right hm (by omega)
      · rfl
  · rw [if_neg hle]
    apply sum_eq_zero
    intro j hj
    rw [if_neg (by omega)]

noncomputable def part (B : Polynomial ℤ) (p q t L : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ range p, if ix (p*q) t x i ≤ L then B.coeff (ix (p*q) t x i) else 0

lemma kaplan {p q r t n : ℕ} (hpq : q+p < p*q) (hr : 0 < r)
    (ht : (r:ℤ)*t ≡ 1 [ZMOD ((p*q:ℕ):ℤ)]) (A B : Polynomial ℤ) (hB : B.natDegree < p*q)
    (h : A * (1-X^(p*q)) = expand ℤ r B * (1-X^q) * gs 1 p) :
    A.coeff n = part B p q t (n/r) ((n:ℤ)*t) - part B p q t (n/r) (((n:ℤ)-q)*t) := by
  have hm : 0 < p*q := by omega
  have he : A * (1-X^((n+1)*(p*q))) = expand ℤ r B * (1-X^q) * gs 1 p * gs (p*q) (n+1) := by
    rw [← gs_mul, ← mul_assoc, mul_right_comm A, h]
  have ec := congrArg (fun P : Polynomial ℤ => P.coeff n) he
  have hn := Nat.le_mul_of_pos_right (n+1) hm
  conv at ec => lhs; simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega : ¬ (n+1)*(p*q) ≤ n), sub_zero]
  rw [ec]
  have ee : expand ℤ r B * (1-X^q) * gs 1 p * gs (p*q) (n+1) =
      (∑ i ∈ range p, expand ℤ r B * gs (p*q) (n+1) * X^i) -
      (∑ i ∈ range p, expand ℤ r B * gs (p*q) (n+1) * X^(i+q)) := by
    simp only [gs, mul_one, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_sub, pow_add]
    ring
  rw [ee, coeff_sub, finsetSum_coeff, finsetSum_coeff, part, part]
  simp only [Nat.le_div_iff_mul_le hr, mul_comm _ r]
  congr 1
  · apply sum_congr rfl
    intro i hi
    exact geom_coeff hm hr (by have := mem_range.mp hi; omega) ht B hB
  · apply sum_congr rfl
    intro i hi
    rw [geom_coeff hm hr (by have := mem_range.mp hi; omega) ht B hB]
    have e : ix (p*q) t ((n:ℤ)*t) (i+q) = ix (p*q) t (((n:ℤ)-q)*t) i := by
      unfold ix
      congr 1
      push_cast
      ring
    rw [e]

structure Data (p q s k t : ℕ) : Prop where
  pp : 0 < p
  qq : q = p*k+t
  st : s*t = p+1
  kt : 0 < k
  tt : 0 < t
  sp : s < p
  big : p*t < q

variable {p q s k t : ℕ}

lemma Data.qpos (d : Data p q s k t) : 0 < q := by have := d.big; omega

lemma Data.sq (d : Data p q s k t) : s*q = (s*k+1)*p+1 := by
  calc
    s*q = s*(p*k+t) := by rw [d.qq]
    _ = (s*k)*p+s*t := by ring
    _ = _ := by rw [d.st]; ring

lemma Data.sk (d : Data p q s k t) : s*k+1 ≤ q := by
  have := d.sp
  have := d.kt
  have := d.tt
  rw [d.qq]
  nlinarith [Nat.mul_le_mul_right k (show s ≤ p by omega)]

lemma rectangle {a b w j : ℕ} (hp : 0 < p) (hc : p.Coprime q) (ha : a ≤ p) :
    ((X^w : Polynomial ℤ)*gs q a*gs p b).coeff j =
      if ∃ i < a, ∃ l < b, j = w+i*q+l*p then 1 else 0 := by
  classical
  have hlt {i i' l l' : ℕ} (hi' : i' < a) (hii : i < i')
      (h : w+i*q+l*p = w+i'*q+l'*p) : False := by
    have e : (i'-i)*q = (l-l')*p := by
      rw [Nat.sub_mul, Nat.sub_mul]
      omega
    have hd : p ∣ i'-i := hc.dvd_mul_right.mp (e ▸ dvd_mul_left p (l-l'))
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) hd
  have huniq {i i' l l' : ℕ} (hi : i < a) (hi' : i' < a)
      (h : w+i*q+l*p = w+i'*q+l'*p) : i = i' ∧ l = l' := by
    have e : i = i' := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h₁ | h₂
      · exact hlt hi' h₁ h
      · exact hlt hi h₂ h.symm
    subst i'
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp (by omega)⟩
  have hpoly : (X^w : Polynomial ℤ)*gs q a*gs p b =
      ∑ z ∈ (range a ×ˢ range b), X^(w+z.1*q+z.2*p) := by
    rw [sum_product]
    simp only [gs, pow_add, Finset.sum_mul, Finset.mul_sum]
    exact sum_comm
  rw [hpoly, finsetSum_coeff]
  simp only [coeff_X_pow]
  split_ifs with hh
  · rcases hh with ⟨i,hi,l,hl,he⟩
    rw [sum_eq_single_of_mem (i,l) (by simp [hi,hl])]
    · simp [he]
    · intro z hz hzne
      rw [if_neg]
      intro hh
      have hz' := mem_product.mp hz
      obtain ⟨u,v⟩ := huniq (mem_range.mp hz'.1) hi (hh.symm.trans he)
      exact hzne (Prod.ext u v)
  · apply sum_eq_zero
    intro z hz
    rw [if_neg]
    intro hh'
    have hz' := mem_product.mp hz
    exact hh ⟨z.1,mem_range.mp hz'.1,z.2,mem_range.mp hz'.2,hh'⟩

lemma Data.form (d : Data p q s k t) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hc : p.Coprime q) (j : ℕ) :
    (cyclotomic (p*q) ℤ).coeff j =
       (if ∃ a < s, ∃ b < q-(s*k+1), j = a*q+b*p then 1 else 0) -
       (if ∃ a < p-s, ∃ b < s*k+1, j = 1+a*q+b*p then 1 else 0) := by
  rw [binary_identity hp hq hpq d.sp.le d.sk d.sq, coeff_sub]
  have h₁ := rectangle (p:=p) (q:=q) (w:=0) (b:=q-(s*k+1)) (j:=j) d.pp hc d.sp.le
  have h₂ := rectangle (p:=p) (q:=q) (w:=1) (b:=s*k+1) (j:=j) d.pp hc (Nat.sub_le p s)
  simpa using congrArg₂ (· - ·) h₁ h₂

lemma ix_relate (d : Data p q s k t) (x : ℤ) (i j : ℕ) :
    (ix (p*q) t x i : ℤ) - ix (p*q) t x j ≡ (t:ℤ)*(j-i:ℤ) [ZMOD (p:ℤ)*(q:ℤ)] := by
  unfold ix
  rw [← Nat.cast_mul]
  convert (rem_modEq (Nat.mul_pos d.pp d.qpos) (x-(t:ℤ)*i)).sub
    (rem_modEq (Nat.mul_pos d.pp d.qpos) (x-(t:ℤ)*j)) using 1 ; ring

lemma Data.pos_inj (d : Data p q s k t) (x : ℤ) {i j a b c : ℕ}
    (hi : i < p) (hj : j < p) (h₁ : ix (p*q) t x i = a*q+b*p)
    (h₂ : ix (p*q) t x j = a*q+c*p) : i = j := by
  have h := (ix_relate d x i j).of_dvd (dvd_mul_right (p:ℤ) (q:ℤ))
  rw [h₁,h₂] at h
  push_cast at h
  obtain ⟨w,hw⟩ := h.dvd
  have ht : (s:ℤ)*t = p+1 := by exact_mod_cast d.st
  have hv : (p:ℤ) ∣ (j:ℤ)-i := ⟨(s:ℤ)*(w+b-c)-((j:ℤ)-i), by linear_combination (s:ℤ)*hw-((j:ℤ)-i)*ht⟩
  have hzero := residue_small (by exact_mod_cast d.pp) (show |(j:ℤ)-i| < (p:ℤ) by rw [abs_lt]; omega) hv
  omega

lemma Data.neg_spacing (d : Data p q s k t) (x : ℤ) {i j a b c e : ℕ}
    (hi : i < p) (hj : j < p) (hij : i ≠ j) (hb : b/k = e/k)
    (h₁ : ix (p*q) t x i = 1+a*q+b*p)
    (h₂ : ix (p*q) t x j = 1+c*q+e*p) : False := by
  have h := (ix_relate d x i j).of_dvd (dvd_mul_left (q:ℤ) (p:ℤ))
  rw [h₁,h₂] at h
  push_cast at h
  obtain ⟨w,hw⟩ := h.dvd
  have hq : (q:ℤ) = (p:ℤ)*k+t := by exact_mod_cast d.qq
  have hsp : (s:ℤ)*q = (s*k+1)*p+1 := by exact_mod_cast d.sq
  have hv : (q:ℤ) ∣ (b:ℤ)-e+(k:ℤ)*((j:ℤ)-i) := by
    refine ⟨(s:ℤ)*((b:ℤ)-e+(k:ℤ)*((j:ℤ)-i))-((s:ℤ)*k+1)*((j:ℤ)-i-a+c-w), ?_⟩
    linear_combination ((s:ℤ)*k+1)*(hw+((j:ℤ)-i)*hq)-((b:ℤ)-e+(k:ℤ)*((j:ℤ)-i))*hsp
  have hbdiv := Nat.mod_add_div b k
  have hediv := Nat.mod_add_div e k
  rw [hb] at hbdiv
  have hbmod := Nat.mod_lt b d.kt
  have hemod := Nat.mod_lt e d.kt
  have hdiff : -(k:ℤ) < (b:ℤ)-e ∧ (b:ℤ)-e < k := by omega
  have hkz : (0:ℤ)<k := by exact_mod_cast d.kt
  have htz : (0:ℤ)<t := by exact_mod_cast d.tt
  have hbounds : -(p:ℤ)+1 ≤ (j:ℤ)-i ∧ (j:ℤ)-i ≤ p-1 := by omega
  have habs : |(b:ℤ)-e+(k:ℤ)*((j:ℤ)-i)| < (q:ℤ) := by
    rw [abs_lt]
    constructor <;> nlinarith only [hq, htz, hdiff.1, hdiff.2,
      mul_nonneg hkz.le (sub_nonneg.mpr hbounds.1), mul_nonneg hkz.le (sub_nonneg.mpr hbounds.2)]
  have hz := residue_small (by exact_mod_cast d.qpos) habs hv
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h : (1:ℤ) ≤ (j:ℤ)-i := by omega
    nlinarith [mul_nonneg hkz.le (sub_nonneg.mpr h)]
  · have h : (j:ℤ)-i ≤ -1 := by omega
    nlinarith [mul_nonneg hkz.le (sub_nonneg.mpr h)]

lemma sum_filter_bound {l a b : ℕ} {f : ℕ → ℤ} {T : ℕ → Prop} [DecidablePred T]
    (hf : ∀ i < l, f i = 0 ∨ f i = 1 ∨ f i = -1)
    (ha : ((range l).filter (fun i => f i = 1)).card ≤ a)
    (hb : ((range l).filter (fun i => f i = -1)).card ≤ b) :
    -(b:ℤ) ≤ (∑ i ∈ (range l).filter T, f i) ∧ (∑ i ∈ (range l).filter T, f i) ≤ a := by
  have hc (S : Finset ℕ) : (S.card : ℤ) = ∑ i ∈ S, (1:ℤ) := by simp
  have hsplit : ∑ i ∈ (range l).filter T, f i =
      (((range l).filter T).filter (fun i => f i = 1)).card -
      ((((range l).filter T).filter (fun i => f i = -1)).card : ℤ) := by
    rw [hc, hc]
    simp only [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hh : T i
    · rcases hf i (mem_range.mp hi) with h|h|h <;> simp [hh,h]
    · simp [hh]
  have hcard (C : ℤ) : (((range l).filter T).filter (fun i => f i = C)).card ≤ ((range l).filter (fun i => f i = C)).card := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have h₁ := hcard 1
  have h₂ := hcard (-1)
  rw [hsplit]
  omega

lemma Data.trunc (d : Data p q s k t) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hc : p.Coprime q)
    (x : ℤ) (T : ℕ → Prop) [DecidablePred T] :
    |∑ i ∈ range p, if T i then (cyclotomic (p*q) ℤ).coeff (ix (p*q) t x i) else 0| ≤ (s:ℤ)+1 := by
  let f : ℕ → ℤ := fun i => (cyclotomic (p*q) ℤ).coeff (ix (p*q) t x i)
  have e (i : ℕ) := d.form hp hq hpq hc (ix (p*q) t x i)
  have hf (i : ℕ) (_hi : i < p) : f i = 0 ∨ f i = 1 ∨ f i = -1 := by
    dsimp [f]
    rw [e]
    split_ifs <;> norm_num
  let P := (range p).filter fun i => f i = 1
  let N := (range p).filter fun i => f i = -1
  have ppos (i : ℕ) (hi : i ∈ P) : ∃ a < s, ∃ b < q-(s*k+1), ix (p*q) t x i = a*q+b*p := by
    have hh := (mem_filter.mp hi).2
    change (cyclotomic (p*q) ℤ).coeff _ = 1 at hh
    rw [e] at hh
    split_ifs at hh with h h' h' <;> first | exact h | norm_num at hh
  have pneg (i : ℕ) (hi : i ∈ N) : ∃ b < s*k+1, ∃ a < p-s, ix (p*q) t x i = 1+a*q+b*p := by
    have hh := (mem_filter.mp hi).2
    change (cyclotomic (p*q) ℤ).coeff _ = -1 at hh
    rw [e] at hh
    split_ifs at hh with h h' h' <;> first | (obtain ⟨a,ha,b,hb,he⟩ := h'; exact ⟨b,hb,a,ha,he⟩) | norm_num at hh
  let ap (i : ℕ) : ℕ := if h : i ∈ P then (ppos i h).choose else 0
  let bn (i : ℕ) : ℕ := if h : i ∈ N then (pneg i h).choose / k else 0
  have hP : P.card ≤ s := by
    rw [← card_range s]
    apply card_le_card_of_injOn ap
    · intro i hi
      change i ∈ P at hi
      simpa [ap, hi] using (ppos i hi).choose_spec.1
    · intro i hi j hj h
      change i ∈ P at hi
      change j ∈ P at hj
      simp only [ap, dif_pos hi, dif_pos hj] at h
      obtain ⟨bi,hbi,ei⟩ := (ppos i hi).choose_spec.2
      obtain ⟨bj,hbj,ej⟩ := (ppos j hj).choose_spec.2
      rw [h] at ei
      exact d.pos_inj x (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) ei ej
  have hN : N.card ≤ s+1 := by
    rw [← card_range (s+1)]
    apply card_le_card_of_injOn bn
    · intro i hi
      change i ∈ N at hi
      simp only [coe_range, Set.mem_Iio, bn, dif_pos hi]
      apply (Nat.div_lt_iff_lt_mul d.kt).mpr
      have := (pneg i hi).choose_spec.1
      nlinarith [d.kt]
    · intro i hi j hj h
      change i ∈ N at hi
      change j ∈ N at hj
      simp only [bn, dif_pos hi, dif_pos hj] at h
      obtain ⟨ai,hai,ei⟩ := (pneg i hi).choose_spec.2
      obtain ⟨aj,haj,ej⟩ := (pneg j hj).choose_spec.2
      by_contra hh
      exact d.neg_spacing x (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hh h ei ej
  have hh := sum_filter_bound (T := T) hf hP hN
  change |∑ i ∈ range p, if T i then f i else 0| ≤ _
  rw [← sum_filter, abs_le]
  exact ⟨by simpa using hh.1, hh.2.trans (by omega)⟩

lemma separated {u : ℕ} (hp : 0 < p) (ht : p*t < q) (hu : 0 < u) (hup : u < p)
    (B : Polynomial ℤ) (hB : B.natDegree + q < p*q) (x : ℤ) :
    (∀ i < p, ∀ j < p, B.coeff (ix (p*q) t x i) ≠ 0 → B.coeff (ix (p*q) t (x-(u*q:ℕ)) j) ≠ 0 →
      ix (p*q) t x i < ix (p*q) t (x-(u*q:ℕ)) j) ∨
    (∀ i < p, ∀ j < p, B.coeff (ix (p*q) t x i) ≠ 0 → B.coeff (ix (p*q) t (x-(u*q:ℕ)) j) ≠ 0 →
      ix (p*q) t (x-(u*q:ℕ)) j < ix (p*q) t x i) := by
  have hq : 0 < q := by omega
  let m := p*q
  have hm : 0 < m := Nat.mul_pos hp hq
  let a := rem m x
  let b := rem m (x-(u*q:ℕ))
  have hcell (y : ℤ) (i : ℕ) (hi : i < p) (hnz : B.coeff (ix m t y i) ≠ 0) :
      (ix m t y i : ℤ) = (rem m y : ℤ)-(t:ℤ)*i := by
    have hiq : i*t < q := (Nat.mul_le_mul_right t hi.le).trans_lt ht
    have h := (rem_modEq hm (y-(t:ℤ)*i)).trans ((rem_modEq hm y).sub_right ((t:ℤ)*i)).symm
    have hle : ix m t y i ≤ B.natDegree := by
      by_contra! hh
      exact hnz (coeff_eq_zero_of_natDegree_lt hh)
    have hdiv := h.dvd
    have habs : |(rem m y:ℤ)-(t:ℤ)*i-(ix m t y i:ℤ)| < (m:ℤ) := by
      have ha := rem_lt hm y
      have hg : B.natDegree + i*t < m := by omega
      rw [abs_lt]
      constructor <;> nlinarith [show (0:ℤ) ≤ (t:ℤ)*i by positivity]
    have hh := residue_small (by exact_mod_cast hm) habs hdiv
    linarith
  have hAB : (a:ℤ)-(b:ℤ) ≡ (u:ℤ)*q [ZMOD (m:ℤ)] := by
    have h := (rem_modEq hm x).sub (rem_modEq hm (x-(u*q:ℕ)))
    convert h using 1 ; push_cast ; ring
  obtain ⟨z,hz⟩ := hAB.dvd
  have hltab : a + q ≤ b ∨ b + q ≤ a := by
    have h₁ : q ≤ u*q := by nlinarith
    have h₂ : u*q+q ≤ m := by dsimp [m]; nlinarith [Nat.mul_le_mul_right q (show u+1 ≤ p by omega)]
    have h₁z : (q:ℤ) ≤ (u:ℤ)*q := by exact_mod_cast h₁
    have h₂z : (u:ℤ)*q+q ≤ (m:ℤ) := by exact_mod_cast h₂
    by_cases hh : z ≤ 0
    · right
      have hh' := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ m by positivity) hh
      omega
    · left
      have hh' : (1:ℤ) ≤ z := by omega
      have hh'' := mul_le_mul_of_nonneg_left hh' (show (0:ℤ) ≤ m by positivity)
      rw [mul_one] at hh''
      omega
  rcases hltab with ha | hb
  · left
    intro i hi j hj h₁ h₂
    have e₁ : (ix m t x i : ℤ) = (a:ℤ)-(t:ℤ)*i := hcell x i hi h₁
    have e₂ : (ix m t (x-(u*q:ℕ)) j : ℤ) = (b:ℤ)-(t:ℤ)*j := hcell _ j hj h₂
    have hjq : j*t < q := (Nat.mul_le_mul_right t hj.le).trans_lt ht
    have hjz : (j:ℤ)*t < q := by exact_mod_cast hjq
    have haz : (a:ℤ)+q ≤ b := by exact_mod_cast ha
    apply Int.ofNat_lt.mp
    change (ix m t x i : ℤ) < (ix m t (x-(u*q:ℕ)) j : ℤ)
    rw [e₁,e₂]
    nlinarith only [hjz, haz, show (0:ℤ) ≤ (t:ℤ)*i by positivity]
  · right
    intro i hi j hj h₁ h₂
    have e₁ : (ix m t x i : ℤ) = (a:ℤ)-(t:ℤ)*i := hcell x i hi h₁
    have e₂ : (ix m t (x-(u*q:ℕ)) j : ℤ) = (b:ℤ)-(t:ℤ)*j := hcell _ j hj h₂
    have hiq : i*t < q := (Nat.mul_le_mul_right t hi.le).trans_lt ht
    have hiz : (i:ℤ)*t < q := by exact_mod_cast hiq
    have hbz : (b:ℤ)+q ≤ a := by exact_mod_cast hb
    apply Int.ofNat_lt.mp
    change (ix m t (x-(u*q:ℕ)) j : ℤ) < (ix m t x i : ℤ)
    rw [e₁,e₂]
    nlinarith only [hiz, hbz, show (0:ℤ) ≤ (t:ℤ)*j by positivity]

lemma ordered_bound {L : ℕ} {a b : ℕ → ℕ} {f g : ℕ → ℤ} {H : ℤ}
    (h : ∀ i < p, ∀ j < p, f i ≠ 0 → g j ≠ 0 → a i < b j)
    (hall : ∑ i ∈ range p, f i = ∑ i ∈ range p, g i)
    (hf : |∑ i ∈ range p, if a i ≤ L then f i else 0| ≤ H)
    (hg : |∑ i ∈ range p, if L < b i then g i else 0| ≤ H) :
    |(∑ i ∈ range p, if a i ≤ L then f i else 0) - (∑ i ∈ range p, if b i ≤ L then g i else 0)| ≤ H := by
  classical
  by_cases hex : ∃ i < p, f i ≠ 0 ∧ L < a i
  · obtain ⟨i,hi,hnz,hia⟩ := hex
    have hzero : ∑ j ∈ range p, (if b j ≤ L then g j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      split_ifs with hb
      · by_contra hjz
        have := h i hi j (mem_range.mp hj) hnz hjz
        omega
      · rfl
    rwa [hzero, sub_zero]
  · have hf' : ∑ i ∈ range p, (if a i ≤ L then f i else 0) = ∑ i ∈ range p, f i := by
      apply sum_congr rfl
      intro i hi
      split_ifs with ha
      · rfl
      · by_contra hh
        exact hex ⟨i,mem_range.mp hi,Ne.symm hh,by omega⟩
    rw [hf', hall, ← sum_sub_distrib]
    convert hg using 2
    apply sum_congr rfl
    intro i hi
    by_cases hle : b i ≤ L
    · simp [hle, not_lt_of_ge hle]
    · simp [hle, lt_of_not_ge hle]

lemma primes (s : ℕ) (hs : 0 < s) : ∃ p q r k t u v : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ p*q < r ∧ 2*s+2 < p ∧
    Data p q s k t ∧ 0<u ∧ s+u+1<p ∧ t=u+v*p ∧
    (r:ℤ)*t ≡ 1 [ZMOD ((p*q:ℕ):ℤ)] := by
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨p,hpbig,hp,hpr⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := s)
    (a := -1) (isUnit_one.neg) (4*s+10)
  have hpz : ((p+1:ℕ) : ZMod s) = 0 := by push_cast; rw [hpr]; simp
  have hdvd : s ∣ p+1 := (ZMod.natCast_eq_zero_iff _ _).mp hpz
  obtain ⟨t,ht⟩ := hdvd
  have htpos : 0 < t := by by_contra! h; simp [show t=0 by omega] at ht
  obtain ⟨u,v,hu,hub,huv⟩ : ∃ u v : ℕ, 0 < u ∧ s+u+1<p ∧ t=u+v*p := by
    by_cases h : s=1
    · refine ⟨1,1,by decide,by omega,?_⟩
      simp [h] at ht ⊢
      omega
    · refine ⟨t,0,htpos,?_,by simp⟩
      have hh := Nat.mul_le_mul_right t (show 2 ≤ s by omega)
      omega
  have hpt : p.Coprime t := by
    by_contra hn
    have h := hp.dvd_iff_not_coprime.mpr hn
    have hh : p ∣ u := by
      rw [huv] at h
      exact (Nat.dvd_add_iff_left (dvd_mul_left p v)).mpr h
    exact (Nat.not_dvd_of_pos_of_lt hu (by omega)) hh
  obtain ⟨q,hqb,hq,hqt⟩ := Nat.forall_exists_prime_gt_and_modEq (p*t+p+t)
    hp.ne_zero hpt.symm
  have hqz : (q:ℤ) ≡ (t:ℤ) [ZMOD (p:ℤ)] := Int.natCast_modEq_iff.mpr hqt
  obtain ⟨k,hk⟩ := hqz.symm.dvd
  have hkpos : 0 < k := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ p by positivity) hh]
  have he : q=p*k.toNat+t := by
    exact_mod_cast (show (q:ℤ) = (p:ℤ)*(k.toNat:ℤ)+t by rw [Int.toNat_of_nonneg hkpos.le]; linarith)
  have htq : t.Coprime q := by
    apply Nat.Coprime.symm
    by_contra hn
    exact Nat.not_dvd_of_pos_of_lt htpos (by omega) (hq.dvd_iff_not_coprime.mpr hn)
  have H : t.Coprime (p*q) := hpt.symm.mul_right htq
  let U : (ZMod (p*q))ˣ := ZMod.unitOfCoprime t H
  have : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨r,hrb,hr,hru⟩ := Nat.forall_exists_prime_gt_and_eq_mod (a := (↑U⁻¹ : ZMod (p*q))) (Units.isUnit _) (p*q)
  have hU : (U : ZMod (p*q)) = (t:ℕ) := rfl
  have hrt := (ZMod.intCast_eq_intCast_iff ((r:ℤ)*t) 1 (p*q)).mp (by
    push_cast
    rw [hru, ← hU]
    exact U.inv_mul)
  exact ⟨p,q,r,k.toNat,t,u,v,hp,hq,hr,by omega,hrb,by omega,
    ⟨hp.pos,he,ht.symm,by omega,htpos,by omega,by omega⟩,hu,hub,huv,hrt⟩

lemma part_congr {B : Polynomial ℤ} {L : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD ((p*q:ℕ):ℤ)]) :
    part B p q t L x = part B p q t L y := by
  unfold part
  apply sum_congr rfl
  intro i hi
  rw [ix_congr h i]

lemma part_all {B : Polynomial ℤ} {L : ℕ} {x : ℤ} (hm : 0 < p*q) (hL : p*q ≤ L) :
    part B p q t L x = ∑ i ∈ range p, B.coeff (ix (p*q) t x i) := by
  unfold part
  apply sum_congr rfl
  intro i hi
  exact if_pos ((rem_lt hm _).le.trans hL)

lemma total_eq {B A : Polynomial ℤ} {r u : ℕ} (hr : 0 < r) (hm : 0 < p*q)
    (hA : A.natDegree ≤ p*q*r)
    (form : ∀ n : ℕ, A.coeff n = part B p q t (n/r) ((n:ℤ)*t) - part B p q t (n/r) ((n:ℤ)*t-(u*q:ℕ)))
    (n : ℕ) :
    (∑ i ∈ range p, B.coeff (ix (p*q) t ((n:ℤ)*t) i)) =
    ∑ i ∈ range p, B.coeff (ix (p*q) t ((n:ℤ)*t-(u*q:ℕ)) i) := by
  let n' := n+2*(p*q*r)
  have hn' : p*q*r < n' := by dsimp [n']; nlinarith [Nat.mul_pos hm hr]
  have hlarge : p*q ≤ n'/r := (Nat.le_div_iff_mul_le hr).2 hn'.le
  have hz : A.coeff n' = 0 := coeff_eq_zero_of_natDegree_lt (hA.trans_lt hn')
  have he : (n':ℤ)*t ≡ (n:ℤ)*t [ZMOD ((p*q:ℕ):ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-2*(r:ℤ)*t, ?_⟩
    dsimp [n']; ring
  rw [form, part_congr he, part_congr (he.sub_right ((u*q:ℕ):ℤ)),
    part_all hm hlarge, part_all hm hlarge] at hz
  exact sub_eq_zero.mp hz

lemma rem_sub_nat {m a b : ℕ} (hle : b ≤ a) (ha : a < m) : rem m ((a:ℤ)-b) = a-b := by
  apply rem_eq (lt_of_le_of_lt (Nat.sub_le a b) ha)
  rw [Nat.cast_sub hle]

lemma witness {B : Polynomial ℤ} {r u : ℕ} (hr : p*q < r) (hp : 2*s+2 < p) (hs : 0 < s)
    (ht : 0 < t) (hbig : p*t < q) (hq : q = p*k+t) (hsq : s*q = (s*k+1)*p+1)
    (hu : 0 < u) (hub : s+u+1<p) (hrt : (r:ℤ)*t ≡ 1 [ZMOD ((p*q:ℕ):ℤ)])
    (hc : p.Coprime q)
    (bform : ∀ j : ℕ, B.coeff j = (if ∃ a < s, ∃ b < q-(s*k+1), j = a*q+b*p then 1 else 0) -
       (if ∃ a < p-s, ∃ b < s*k+1, j = 1+a*q+b*p then 1 else 0)) :
    ∃ n : ℕ, part B p q t (n/r) ((n:ℤ)*t) - part B p q t (n/r) ((n:ℤ)*t-(u*q:ℕ)) = (s:ℤ)+1 := by
  let m := p*q
  let L := s*q+1
  let w := p-s-1
  let y := L+w*t
  let x := y+u*q
  have hqpos : 0 < q := by omega
  have hm : 0 < m := Nat.mul_pos (by omega) hqpos
  have hrpos : 0 < r := by omega
  have hLq : q ≤ L := by dsimp [L]; nlinarith
  have huq : q ≤ u*q := by nlinarith
  have hwt : w*t < q := (Nat.mul_le_mul_right t (by dsimp [w]; omega)).trans_lt hbig
  have hx : x < m := by
    have hh := Nat.mul_lt_mul_of_pos_right hub hqpos
    dsimp [x,y,L,m]
    nlinarith
  let j := rem m ((r:ℤ)*((x:ℤ)-L))
  let n := r*L+j
  have hj := rem_lt hm ((r:ℤ)*((x:ℤ)-L))
  have hnL : n/r = L := by
    have hjr : j < r := hj.trans hr
    simp [n, Nat.mul_add_div hrpos, Nat.div_eq_of_lt hjr]
  have hnmod : (n:ℤ) ≡ (r:ℤ)*x [ZMOD (m:ℤ)] := by
    have hh := (rem_modEq hm ((r:ℤ)*((x:ℤ)-L))).add_left ((r:ℤ)*L)
    convert hh using 1 <;> push_cast [n] <;> ring
  have hnmod' := (inv_mod hrt).1 hnmod
  have eyi : (x:ℤ)-(u*q:ℕ) = (y:ℤ) := by simp [x]
  refine ⟨n,?_⟩
  rw [hnL, part_congr hnmod', part_congr (hnmod'.sub_right ((u*q:ℕ):ℤ)), eyi]
  have hpart₁ : part B p q t L x = 0 := by
    apply sum_eq_zero
    intro i hi
    have hit : t*i < q := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right t (mem_range.mp hi).le).trans_lt hbig
    have hle : t*i ≤ x := by dsimp [x]; omega
    have he : ix m t x i = x-t*i := by
      unfold ix
      exact rem_sub_nat hle hx
    rw [he, if_neg (by dsimp [x,y]; omega)]
  have hpart₂ : part B p q t L y = -((s:ℤ)+1) := by
    unfold part
    have hterm (i : ℕ) (hi : i ∈ range p) :
        (if ix m t y i ≤ L then B.coeff (ix m t y i) else 0) = if w ≤ i then (-1:ℤ) else 0 := by
      have hit : t*i < q := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right t (mem_range.mp hi).le).trans_lt hbig
      have hle : t*i ≤ y := by dsimp [y]; omega
      have hyx : y ≤ x := by dsimp [x]; omega
      have he : ix m t y i = y-t*i := by
        unfold ix
        exact rem_sub_nat hle (hyx.trans_lt hx)
      have hw : (y-t*i ≤ L) ↔ w ≤ i := by
        dsimp [y]; rw [Nat.sub_le_iff_le_add, Nat.add_le_add_iff_left, mul_comm t i]
        exact Nat.mul_le_mul_right_iff ht
      rw [he]
      simp only [hw]
      split_ifs with hwi <;> try rfl
      let a := s-(i-w)
      let b := (i-w)*k
      have hdiff : i-w ≤ s := by have := mem_range.mp hi; dsimp [w]; omega
      have ha : a < p-s := by dsimp [a]; omega
      have hb : b < s*k+1 := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hdiff)
      have hep : y-t*i = 1+a*q+b*p := by
        have e₁ : a+(i-w) = s := by dsimp [a]; omega
        have e₂ : w+(i-w) = i := by omega
        have ee : 1+a*q+b*p+t*i = y := by
          dsimp [y,L,b]
          nlinarith only [congrArg (· * q) e₁, congrArg (t * ·) e₂, congrArg ((i-w) * ·) hq]
        omega
      have hn : ¬ ∃ c < s, ∃ e < q-(s*k+1), y-t*i = c*q+e*p := by
        rintro ⟨c,hc',e,he',heq⟩
        have hdiv : p ∣ (s+a-c)*q := by
          have eq : (s+a-c)*q = (s*k+1+e-b)*p := by
            have ee : a*q+b*p+1 = c*q+e*p := by omega
            have ez : (a:ℤ)*q+b*(p:ℤ)+1 = (c:ℤ)*q+e*(p:ℤ) := by exact_mod_cast ee
            have hsz : (s:ℤ)*q = (s*k+1)*(p:ℤ)+1 := by exact_mod_cast hsq
            zify [show c ≤ s+a by omega, show b ≤ s*k+1+e by omega]
            nlinarith only [ez,hsz]
          rw [eq]; exact dvd_mul_left p _
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hc.dvd_mul_right.mp hdiv)
      rw [bform, if_neg hn, if_pos ⟨a,ha,b,hb,hep⟩]
      norm_num
    calc
      _ = ∑ i ∈ range p, if w ≤ i then (-1:ℤ) else 0 := sum_congr rfl hterm
      _ = _ := by
        rw [← sum_filter]
        have e : (range p).filter (fun i => w ≤ i) = Ico w p := by ext; simp [and_comm]
        rw [e]
        simp [Nat.card_Ico]
        dsimp [w]
        omega
  rw [hpart₁,hpart₂]
  ring

lemma construct (s : ℕ) (hs : 0 < s) : ∃ n : ℕ, 0 < n ∧ ∃ j : ℕ,
    (cyclotomic n ℤ).coeff j = (s:ℤ)+1 ∧ ∀ i : ℕ, |(cyclotomic n ℤ).coeff i| ≤ (s:ℤ)+1 := by
  obtain ⟨p,q,r,k,t,u,v,hp,hq,hr,hpq,hqr,hpb,d,hu,hub,huv,hrt⟩ := primes s hs
  have hm := Nat.mul_pos hp.pos hq.pos
  have hc : p.Coprime q := by
    apply Nat.Coprime.symm
    by_contra h
    exact Nat.not_dvd_of_pos_of_lt hp.pos hpq (hq.dvd_iff_not_coprime.mpr h)
  let B := cyclotomic (p*q) ℤ
  let A := cyclotomic (p*q*r) ℤ
  have hdeg : B.natDegree + q < p*q := by
    dsimp [B]
    rw [natDegree_cyclotomic, Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega]
    nlinarith
  have hsize : q+p < p*q := by
    have := Nat.mul_le_mul_right q (show 3 ≤ p by omega)
    omega
  have hqr' : q < r := (Nat.le_mul_of_pos_left q hp.pos).trans_lt hqr
  have form (n : ℕ) : A.coeff n = part B p q t (n/r) ((n:ℤ)*t) - part B p q t (n/r) ((n:ℤ)*t-(u*q:ℕ)) := by
    have e := kaplan (n:=n) hsize hr.pos hrt A B (by omega) (ternary_identity hp hq hr hpq hqr')
    have he : ((n:ℤ)-q)*t ≡ (n:ℤ)*t-(u*q:ℕ) [ZMOD ((p*q:ℕ):ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ⟨v,?_⟩
      push_cast
      have hz : (t:ℤ) = (u:ℤ)+(v:ℤ)*p := by exact_mod_cast huv
      linear_combination (q:ℤ)*hz
    rw [part_congr he] at e
    exact e
  obtain ⟨j,hj⟩ := witness (B:=B) hqr hpb hs d.tt d.big d.qq d.sq hu hub hrt hc (d.form hp hq hpq hc)
  refine ⟨p*q*r, Nat.mul_pos hm hr.pos,j,(form j).trans hj,?_⟩
  intro n
  change |A.coeff n| ≤ (s:ℤ)+1
  rw [form]
  let x : ℤ := (n:ℤ)*t
  let y : ℤ := x-(u*q:ℕ)
  let f := ix (p*q) t x
  let g := ix (p*q) t y
  have hb : A.natDegree ≤ p*q*r := natDegree_cyclotomic_le.trans (Nat.totient_le _)
  have eq := total_eq hr.pos hm hb form n
  have hb₁ := d.trunc hp hq hpq hc x (fun i => f i ≤ n/r)
  have hb₂ := d.trunc hp hq hpq hc y (fun i => g i ≤ n/r)
  have hb₃ := d.trunc hp hq hpq hc x (fun i => n/r < f i)
  have hb₄ := d.trunc hp hq hpq hc y (fun i => n/r < g i)
  rcases separated hp.pos d.big hu (by omega) B hdeg x with h | h
  · exact ordered_bound h eq hb₁ hb₄
  · rw [abs_sub_comm]
    exact ordered_bound (fun i hi j hj h₁ h₂ => h j hj i hi h₂ h₁) eq.symm hb₂ hb₃

end OMAHeight

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_01039.main := by
  have hh : ∀ h : ℕ, 0 < h → ∃ n : ℕ, 0 < n ∧ ∃ j : ℕ, (cyclotomic n ℤ).coeff j = (h:ℤ) ∧ ∀ i : ℕ, |(cyclotomic n ℤ).coeff i| ≤ (h:ℤ) := by
    intro m hm
    by_cases he : m = 1
    · subst m
      refine ⟨1,by decide,1,by simp [cyclotomic_one,coeff_one],?_⟩
      intro j
      rw [cyclotomic_one,coeff_sub,coeff_X,coeff_one]
      split_ifs <;> norm_num
    · obtain ⟨n,hn,j,hj,hb⟩ := OMAHeight.construct (m-1) (by omega)
      have ee : ((m-1:ℕ):ℤ)+1 = (m:ℤ) := by omega
      exact ⟨n,hn,j,hj.trans ee,fun i => ee ▸ hb i⟩
  have H (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, 0 < n ∧ OMA.S_arxiv_1910_01039.A n = m ∧ OMA.S_arxiv_1910_01039.B n = m := by
    obtain ⟨n, hn, j, hj, hb⟩ := hh m hm
    have hj' : j ∈ range ((cyclotomic n ℤ).natDegree + 1) := by
      apply mem_range.mpr
      by_contra! hh
      rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hj
      omega
    refine ⟨n, hn, ?_, ?_⟩
    · unfold OMA.S_arxiv_1910_01039.A
      apply le_antisymm (Finset.sup_le ?_) (le_trans ?_ (Finset.le_sup hj'))
      · intro i _
        have he := hb i
        rw [Int.abs_eq_natAbs] at he
        exact_mod_cast he
      · simp [hj]
    · unfold OMA.S_arxiv_1910_01039.B
      apply le_antisymm (Finset.sup_le ?_) (le_trans ?_ (Finset.le_sup hj'))
      · intro i _
        have he := (le_abs_self _).trans (hb i)
        omega
      · simp [hj]
  exact ⟨fun m hm => let ⟨n,hn,ha,_⟩ := H m hm; ⟨n,hn,ha⟩,
    fun m hm => let ⟨n,hn,_,hb⟩ := H m hm; ⟨n,hn,hb⟩⟩
