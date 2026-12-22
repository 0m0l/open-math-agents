import OMAStatements.S_oeis_a108068

-- Credit: @wzwzwz9394
/- A108068. The maximum number of ordered factorial-pair representations.
   The argument uses a 2-adic comparison of factorial products, inspired by
   Daniel M. Kane, On the number of ways of writing t as a product of factorials
   (https://cseweb.ucsd.edu/~dakane/Factorials.pdf).
   Four matched representations are constrained by a third divided difference
   and an integral determinant. All computations use the Lean kernel. -/

-- Count
section
/-! A108068. Exact counting reduction to two forbidden configurations. -/

namespace FactorialPairs

open Nat Finset OMA.S_oeis_a108068

def TriangleFree : Prop :=
  ∀ (a b d e c : ℕ), 2 ≤ a → a < d → d ≤ e → e < b → b < c →
    a ! * b ! = c ! → d ! * e ! = c ! → False

def QuadFree : Prop :=
  ∀ (a c p q r s d e : ℕ),
    2 ≤ a → a < p → p < r → r < d → d ≤ e → e < s → s < q → q < c →
    a ! * c ! = p ! * q ! → p ! * q ! = r ! * s ! → r ! * s ! = d ! * e ! → False

def solutions (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1) ×ˢ range (n+1)).filter (fun p ↦ p.1 ! * p.2 ! = n))

def sortedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (solutions n).filter (fun p ↦ p.1 ≤ p.2)

def firstIndices (n : ℕ) : Finset ℕ :=
  (sortedPairs n).image Prod.fst

theorem ordered_bound (n : ℕ) : a n ≤ 2 * (sortedPairs n).card := by
  have sub : solutions n ⊆ sortedPairs n ∪ (sortedPairs n).image Prod.swap := by
    rintro ⟨i,j⟩ h
    by_cases hij : i ≤ j
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hij⟩)
    · have hh : (j,i) ∈ solutions n := by
        simp only [solutions, mem_filter, mem_product] at h ⊢
        exact ⟨h.1.symm, (Nat.mul_comm _ _).trans h.2⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨(j,i), mem_filter.mpr ⟨hh, le_of_not_ge hij⟩, rfl⟩)
  change (solutions n).card ≤ _
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans (two_mul _).symm.le))

theorem right_big {n : ℕ} (hn : 1 < n) {p : ℕ × ℕ} (hp : p ∈ sortedPairs n) :
    1 < p.2 := by
  obtain ⟨hs,hij⟩ := mem_filter.mp hp
  have heq : p.1 ! * p.2 ! = n := (mem_filter.mp hs).2
  by_contra! h
  rw [factorial_eq_one.mpr h, factorial_eq_one.mpr (hij.trans h), one_mul] at heq
  omega

theorem card_first {n : ℕ} (hn : 1 < n) :
    (firstIndices n).card = (sortedPairs n).card := by
  unfold firstIndices
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  have e : x.1 ! * x.2 ! = n := (mem_filter.mp (mem_filter.mp hx).1).2
  have f : y.1 ! * y.2 ! = n := (mem_filter.mp (mem_filter.mp hy).1).2
  have h1 : x.1 = y.1 := h
  rw [← h1] at f
  exact Prod.ext h1 ((factorial_inj (right_big hn hx)).mp
    (Nat.mul_left_cancel (factorial_pos _) (e.trans f.symm)))

theorem from_first {n i : ℕ} (hn : 1 < n) (hi : i ∈ firstIndices n) :
    ∃ j, i ≤ j ∧ 1 < j ∧ i ! * j ! = n := by
  obtain ⟨⟨k,j⟩,h,rfl⟩ := mem_image.mp hi
  exact ⟨j,(mem_filter.mp h).2,right_big hn h,(mem_filter.mp (mem_filter.mp h).1).2⟩

theorem strict_right {i j x y n : ℕ} (hi : 0 < i) (h : i < x)
    (e : i ! * j ! = n) (f : x ! * y ! = n) : y < j := by
  by_contra! h'
  have A := Nat.mul_lt_mul_of_pos_right ((factorial_lt hi).mpr h) (factorial_pos j)
  have B := Nat.mul_le_mul_left (x !) (factorial_le h')
  exact (A.trans_le B).ne (e.trans f.symm)

theorem sorted_bound (ht : TriangleFree) (hq : QuadFree) {n : ℕ} (hn : 1 < n) :
    (sortedPairs n).card ≤ 3 := by
  rw [← card_first hn]
  by_contra! hc
  let t := firstIndices n
  let f : Fin t.card ↪o ℕ := t.orderEmbOfFin rfl
  let i : Fin t.card := ⟨0,by unfold t; omega⟩
  let j : Fin t.card := ⟨1,by unfold t; omega⟩
  let k : Fin t.card := ⟨2,by unfold t; omega⟩
  let l : Fin t.card := ⟨3,hc⟩
  have h₁ : f i < f j := f.strictMono (show i < j from by exact Nat.zero_lt_succ _)
  have h₂ : f j < f k := f.strictMono (show j < k from by exact Nat.lt_succ_self _)
  have h₃ : f k < f l := f.strictMono (show k < l from by exact Nat.lt_succ_self _)
  have mem (m : Fin t.card) : f m ∈ firstIndices n := t.orderEmbOfFin_mem rfl m
  obtain ⟨c,_,_,ec⟩ := from_first hn (mem i)
  obtain ⟨q,_,_,eq⟩ := from_first hn (mem j)
  obtain ⟨s,_,_,es⟩ := from_first hn (mem k)
  obtain ⟨e,hle,_,ee⟩ := from_first hn (mem l)
  have hes := strict_right (by omega) h₃ es ee
  have hsq := strict_right (by omega) h₂ eq es
  by_cases h : 2 ≤ f i
  · exact hq (f i) c (f j) q (f k) s (f l) e h h₁ h₂ h₃ hle hes hsq
      (strict_right (by omega) h₁ ec eq)
      (ec.trans eq.symm) (eq.trans es.symm) (es.trans ee.symm)
  · rw [factorial_eq_one.mpr (show f i ≤ 1 from by omega), one_mul] at ec
    have hsc : s < c := by
      by_contra! h'
      have hfac : 1 < (f k) ! := (factorial_lt (n := 1) (by decide)).mpr (by omega)
      have A := Nat.mul_lt_mul_of_pos_right hfac (factorial_pos s)
      rw [one_mul,es] at A
      exact A.not_ge (ec.symm.le.trans (factorial_le h'))
    exact ht (f k) s (f l) e c (by omega) h₃ hle hes hsc
      (es.trans ec.symm) (ee.trans ec.symm)

theorem six_lower : 6 ≤ a 720 := by
  let T : Finset (ℕ × ℕ) := {(0,6),(1,6),(6,0),(6,1),(3,5),(5,3)}
  have hc : T.card = 6 := by decide
  have hs : T ⊆ solutions 720 := by
    intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    simp only [solutions, mem_filter, mem_product, mem_range]
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact hc.ge.trans (card_le_card hs)

theorem reduction (ht : TriangleFree) (hq : QuadFree) :
    type_of% @OMA.S_oeis_a108068.main := by
  have all_le (n : ℕ) : a n ≤ 6 := by
    by_cases hn : 1 < n
    · exact (ordered_bound n).trans (Nat.mul_le_mul_left 2 (sorted_bound ht hq hn))
    · have hn' : n ≤ 1 := by omega
      interval_cases n <;> decide
  exact ⟨⟨720,le_antisymm (all_le _) six_lower⟩,by rintro _ ⟨n,rfl⟩; exact all_le n⟩

end FactorialPairs
end

-- Peaks
section
/-! A108068. Legendre's formula yields a large power of two in the right interval. -/

namespace FactorialPairs

open Nat Finset

def wt (n : ℕ) := padicValNat 2 (n !)

theorem wt_super {a d : ℕ} (ha : a ≤ d) : wt a + wt (d-a) ≤ wt d := by
  unfold wt
  rw [← padicValNat.mul (factorial_ne_zero _) (factorial_ne_zero _)]
  apply (padicValNat_dvd_iff_le (factorial_ne_zero d)).mp
  exact pow_padicValNat_dvd.trans (factorial_mul_factorial_dvd_factorial ha)

theorem dual_weights {a c d e : ℕ} (heq : a ! * c ! = d ! * e !) :
    wt a + wt c = wt d + wt e := by
  unfold wt
  rw [← padicValNat.mul (factorial_ne_zero _) (factorial_ne_zero _),
    ← padicValNat.mul (factorial_ne_zero _) (factorial_ne_zero _),heq]

theorem no_prime {a c d e : ℕ} (hde : d ≤ e) (heq : a ! * c ! = d ! * e !)
    {p : ℕ} (hp : p.Prime) (hl : e < p) (hr : p ≤ c) : False := by
  have h : p ∣ d ! * e ! := heq ▸ dvd_mul_of_dvd_right (hp.dvd_factorial.mpr hr) (a !)
  rcases hp.dvd_mul.mp h with h|h
  · exact (hde.trans_lt hl).not_ge (hp.dvd_factorial.mp h)
  · exact hl.not_ge (hp.dvd_factorial.mp h)

theorem div_bound {c e x : ℕ} (ht : e < c) (hx : 0 < x) :
    c/x ≤ e/x + (c-e-1)/x + 1 := by
  have h₁ := Nat.lt_mul_div_succ e hx
  have h₂ := Nat.lt_mul_div_succ (c-e-1) hx
  apply (Nat.div_le_iff_le_mul hx).mpr
  rw [Nat.mul_comm x] at h₁ h₂
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at *
  omega

theorem wt_upper {c e b : ℕ} (ht : e < c)
    (hn : ∀ x, e < x → x ≤ c → ¬ 2^b ∣ x) :
    wt c ≤ wt e + wt (c-e-1) + (b-1) := by
  let n := Nat.log 2 c + 1
  have h₁ : Nat.log 2 c < n := Nat.lt_succ_self _
  have h₂ : Nat.log 2 e < n := (Nat.log_mono_right ht.le).trans_lt h₁
  have h₃ : Nat.log 2 (c-e-1) < n := (Nat.log_mono_right (by omega)).trans_lt h₁
  unfold wt
  rw [padicValNat_factorial h₁,padicValNat_factorial h₂,padicValNat_factorial h₃]
  have h₄ : (∑ i ∈ Ico 1 n, if i < b then (1 : ℕ) else 0) ≤ b-1 := by
    rw [sum_boole, Nat.cast_id, ← Nat.card_Ico 1 b]
    apply card_le_card
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1,hb⟩
  refine le_trans ?_ (Nat.add_le_add_left h₄ _)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · exact div_bound ht (by positivity)
  · have h : b ≤ i := Nat.le_of_not_gt hi
    have hle : 2^i*(c/2^i) ≤ e := by
      by_contra! hlt
      exact hn _ hlt (Nat.mul_div_le _ _) (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _)
    have hdiv : c/2^i ≤ e/2^i := (Nat.le_div_iff_mul_le (by positivity)).mpr
      ((Nat.mul_comm _ _).le.trans hle)
    exact hdiv.trans (by simp)

theorem wt_witness {c e b : ℕ} (ht : e < c) (hb : wt e + wt (c-e-1) + b ≤ wt c) :
    ∃ x, e < x ∧ x ≤ c ∧ 2^b ∣ x := by
  by_cases h : b = 0
  · exact ⟨c,ht,le_rfl,by simp [h]⟩
  by_contra! hn
  have hm := wt_upper ht hn
  omega

theorem peak {a c d e : ℕ} (ha : a ≤ d) (ht : e < c)
    (heq : a ! * c ! = d ! * e !) :
    ∃ x, e < x ∧ x ≤ c ∧ 2^(wt (d-a) - wt (c-e-1)) ∣ x := by
  apply wt_witness ht
  have hf := dual_weights heq
  have h₁ := wt_super ha
  have h₂ : wt e + wt (c-e-1) ≤ wt c := by
    have hu := wt_super ht.le
    have hv := wt_super (show c-e-1 ≤ c-e by omega)
    omega
  omega

theorem gap_peak {a c d e : ℕ} (ha : a ≤ d) (ht : e < c)
    (hw : c-e ≤ d-a) (heq : a ! * c ! = d ! * e !) :
    ∃ x, e < x ∧ x ≤ c ∧ 2^wt (d-a-(c-e)+1) ∣ x := by
  apply wt_witness ht
  have hf := dual_weights heq
  have h₁ := wt_super ha
  have h₂ := wt_super (show c-e-1 ≤ d-a by omega)
  rw [show d-a-(c-e-1)=d-a-(c-e)+1 by omega] at h₂
  omega

theorem matched {a c d e : ℕ} (ha : a ≤ d) (ht : e ≤ c)
    (heq : a ! * c ! = d ! * e !) :
    d.descFactorial (d-a) = c.descFactorial (c-e) := by
  have h₁ := factorial_mul_descFactorial (show d-a ≤ d by omega)
  have h₂ := factorial_mul_descFactorial (show c-e ≤ c by omega)
  rw [show d-(d-a)=a by omega] at h₁
  rw [show c-(c-e)=e by omega] at h₂
  apply Nat.mul_left_cancel (Nat.mul_pos (factorial_pos a) (factorial_pos e))
  rw [← h₁,← h₂] at heq
  simpa only [mul_comm,mul_left_comm,mul_assoc] using heq.symm

theorem length_strict {a c d e : ℕ} (ha : a < d) (hde : d ≤ e) (ht : e < c)
    (heq : a ! * c ! = d ! * e !) :
    c-e < d-a := by
  have h₁ := Nat.pow_sub_le_descFactorial c (c-e)
  rw [show c+1-(c-e)=e+1 by omega, ← matched ha.le ht.le heq] at h₁
  have h₂ := h₁.trans (Nat.descFactorial_le_pow _ _)
  by_contra! h
  have hz : 0 < d := by omega
  have hx := Nat.pow_le_pow_right hz h
  have hy := Nat.pow_lt_pow_left (Nat.lt_succ_of_le hde) (show c-e ≠ 0 by omega)
  exact hy.not_ge (h₂.trans hx)

end FactorialPairs
end

-- Growth
section
/-! Growth and binary bounds for consecutive-factorial products. -/

namespace FactorialPairs

open Nat Finset

theorem wt_half (n : ℕ) : wt n = wt (n/2) + n/2 := by
  unfold wt
  exact (padicValNat_mul_div_factorial n).symm.trans (padicValNat_factorial_mul _)

theorem wt_lower (L n : ℕ) (h : n < 2^L) : n ≤ wt n + L := by
  induction L generalizing n with
  | zero => simp at h; omega
  | succ L ih =>
    rw [pow_succ] at h
    have hh := ih (n/2) (by omega)
    rw [wt_half]
    omega

theorem half_le_wt (n : ℕ) : n/2 ≤ wt n := by rw [wt_half]; omega

theorem wt_upper_nat (n : ℕ) : wt n ≤ n := padicValNat_factorial_le _ _

theorem factorial_mean (n : ℕ) : 4^n * (n !)^2 ≤ (n+1)^(2*n) := by
  have h (i : ℕ) (hi : i ∈ range n) : 4 * ((i+1)*(n-1-i+1)) ≤ (n+1)^2 := by
    have hr := mem_range.mp hi
    have he : (i+1)+(n-1-i+1) = n+1 := by omega
    rw [← he]
    generalize n-1-i+1 = j
    zify
    nlinarith [sq_nonneg ((i : ℤ)+1-j)]
  have hh := Finset.prod_le_prod' h
  rw [prod_mul_distrib, prod_mul_distrib, prod_range_reflect (fun j ↦ j+1) n,
    prod_const, prod_const, card_range, ← factorial_eq_prod_range_add_one, ← sq,
    ← pow_mul] at hh
  exact hh

theorem width_bound {d t L : ℕ} (h : (d+1)^t ≤ d !) (ht : t ≤ d) (hL : d < 2^L) :
    d ≤ L*(d-t) := by
  have h₁ := (Nat.mul_le_mul_left (4^d) (Nat.pow_le_pow_left h 2)).trans
    (factorial_mean d)
  rw [← pow_mul, Nat.mul_comm t 2,
    show 2*d=2*(d-t)+2*t by rw [← Nat.mul_add,Nat.sub_add_cancel ht], pow_add] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (by positivity)
  have h₃ := h₂.trans (Nat.pow_le_pow_left (show d+1 ≤ 2^L by omega) _)
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul] at h₃
  have hh := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp h₃
  nlinarith

theorem lower_power {a c d e : ℕ} (ha : a ≤ d) (ht : e ≤ c)
    (heq : a ! * c ! = d ! * e !) :
    (e+1)^(c-e) ≤ d^(d-a) := by
  have h := Nat.pow_sub_le_descFactorial c (c-e)
  rw [show c+1-(c-e)=e+1 by omega, ← matched ha ht heq] at h
  exact h.trans (descFactorial_le_pow _ _)

theorem upper_by_ratio {a c d e m : ℕ} (ha : a < d) (ht : e < c)
    (hr : d-a ≤ m*(c-e)) (heq : a ! * c ! = d ! * e !) : e < d^m := by
  have h := lower_power ha.le ht.le heq
  have h' := h.trans (Nat.pow_le_pow_right (by omega) hr)
  rw [pow_mul] at h'
  by_contra! hh
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_of_le hh) (show c-e ≠ 0 by omega)).not_ge h'

theorem high_peak {a c d e u : ℕ} (ha : a < d) (ht : e < c)
    (hr : (2+2*u)*(c-e) < d-a) (heq : a ! * c ! = d ! * e !) :
    ∃ x, e < x ∧ x ≤ c ∧ 2^(u+1) ∣ x := by
  obtain ⟨x,h₁,h₂,h₃⟩ := peak ha.le ht heq
  refine ⟨x,h₁,h₂,(pow_dvd_pow _ ?_).trans h₃⟩
  have h₄ := half_le_wt (d-a)
  have h₅ := wt_upper_nat (c-e-1)
  have h₆ := Nat.mul_le_mul_left (2*u) (show 1 ≤ c-e by omega)
  rw [Nat.add_mul] at hr
  omega

theorem two_segment_ratio {a b c d e p : ℕ} (ha : a < p) (hp : p < d)
    (he : e < b) (hb : b < c) (h₁ : a ! * c ! = p ! * b !)
    (h₂ : p ! * b ! = d ! * e !) :
    e < d^(2+2*Nat.log 2 (c-e-1)) := by
  let u := Nat.log 2 (c-e-1)
  by_cases r : p-a ≤ (2+2*u)*(c-b)
  · exact he.trans ((upper_by_ratio ha hb r h₁).trans_le (Nat.pow_le_pow_left hp.le _))
  by_cases s : d-p ≤ (2+2*u)*(b-e)
  · exact upper_by_ratio hp he s h₂
  obtain ⟨x,bx,xc,hx⟩ := high_peak ha hb (lt_of_not_ge r) h₁
  obtain ⟨y,ey,yb,hy⟩ := high_peak hp he (lt_of_not_ge s) h₂
  have h₃ := Nat.le_of_dvd (show 0 < x-y by omega) (Nat.dvd_sub hx hy)
  have h₄ : c-e-1 < 2^(u+1) := Nat.lt_pow_succ_log_self (by decide) _
  omega

theorem binary_width {a c d e L K : ℕ} (ha : a < d) (ht : e < c)
    (hL : d < 2^L) (hc : c < 2^(K+1)) (heq : a ! * c ! = d ! * e !) :
    d-a ≤ c-e + L + K := by
  obtain ⟨x,h₁,h₂,h₃⟩ := peak ha.le ht heq
  have h₄ := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp
    ((Nat.le_of_dvd (show 0 < x by omega) h₃).trans_lt (h₂.trans_lt hc))
  have h₅ := wt_lower L (d-a) (by omega)
  have h₆ := wt_upper_nat (c-e-1)
  omega

theorem dyadic_growth {L : ℕ} (h : 9 ≤ L) : 3*L^2 < 2^(L-1) := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ L h ih =>
    rw [show L+1-1=L-1+1 by omega, pow_succ 2]
    nlinarith

set_option maxHeartbeats 1000000 in
theorem length_bound {a b c d e : ℕ}
    (ha : 2 ≤ a) (had : a < d) (hde : d ≤ e) (heb : e < b) (hbc : b < c)
    (h₁ : a ! * b ! = c !) (h₂ : d ! * e ! = c !) : d < 256 := by
  let L := Nat.log 2 d + 1
  let t := c-e
  have hd : d < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  have h₀ : (0 : ℕ) ! * c ! = d ! * e ! := by simpa using h₂.symm
  have ht : t < d := by
    simpa [t] using length_strict (show 0 < d by omega) hde (heb.trans hbc) h₀
  have hpos : 0 < t := by unfold t; omega
  have hct : c=e+t := by unfold t; omega
  have hlam : (e+1)^t ≤ d ! := by
    have h := pow_sub_le_descFactorial c (c-e)
    rw [show c+1-(c-e)=e+1 by omega, ← matched (Nat.zero_le d) (heb.trans hbc).le h₀,
      Nat.sub_zero,descFactorial_self] at h
    exact h
  have W := width_bound ((Nat.pow_le_pow_left (Nat.succ_le_succ hde) t).trans hlam) ht.le hd
  by_contra! H
  have hL : 9 ≤ L := by
    have h₃ := Nat.le_log_of_pow_le (show 1 < 2 by decide) (show 2^8 ≤ d by omega)
    unfold L
    omega
  have g := (dyadic_growth hL).trans_le
    (show 2^(L-1) ≤ d from by simpa [L] using Nat.pow_log_le_self 2 (show d ≠ 0 by omega))
  by_cases hlarge : d ≤ 2*t
  · have he := upper_by_ratio (show 0 < d by omega) (heb.trans hbc)
      (show d-0 ≤ 2*(c-e) by simpa [t] using hlarge) h₀
    have ee := he.trans (Nat.pow_lt_pow_left hd (show 2 ≠ 0 by decide))
    have hc : c < 2^(L*2+1) := by
      rw [pow_succ,pow_mul]
      omega
    have bb := binary_width (show 0 < d by omega) (heb.trans hbc) hd hc h₀
    have hb : d-t ≤ 3*L := by omega
    have hh := W.trans (Nat.mul_le_mul_left L hb)
    nlinarith
  have htL : t < 3*L := by
    by_contra! htL
    have hg : 6*L+3 ≤ d := by nlinarith
    have helper : L*d ≤ (d/2-L)*t := by
      have haux : d ≤ (d/2-L)*3 := by omega
      calc
        _ ≤ L*((d/2-L)*3) := Nat.mul_le_mul_left _ haux
        _ = (d/2-L)*(3*L) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ htL
    have hbound : (e+1)^t ≤ (2^(d/2-L))^t := by
      rw [← pow_mul]
      apply (hlam.trans (factorial_le_pow d)).trans
      apply (Nat.pow_le_pow_left hd.le d).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) helper
    have hr : e < 2^(d/2-L) := by
      by_contra! he
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_of_le he) hpos.ne').not_ge hbound
    have hc' : c < 2^(d/2-L+1) := by rw [pow_succ]; omega
    have hh := binary_width (show 0 < d by omega) (heb.trans hbc) hd hc' h₀
    omega
  have hu : Nat.log 2 (c-e-1) < L := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have h₃ : (0 : ℕ) ! * c ! = a ! * b ! := by simpa using h₁.symm
  have hh := two_segment_ratio (show 0 < a by omega) had heb hbc h₃ (h₁.trans h₂.symm)
  have he := (hh.trans_le (Nat.pow_le_pow_right (show 0 < d by omega)
    (show 2+2*Nat.log 2 (c-e-1) ≤ 2*L by omega))).trans_le
    (Nat.pow_le_pow_left hd.le _)
  have hc : c < 2^(L*(2*L)+1) := by rw [pow_succ,pow_mul]; omega
  have bb := binary_width (show 0 < d by omega) (heb.trans hbc) hd hc h₀
  have hf : d ≤ t + L + L*(2*L) := by omega
  nlinarith

end FactorialPairs
end

-- Tiny
section
/-! Kernel-checked integer brackets for the small factorial case. -/

namespace FactorialPairs
open Nat

def smallWeight (n : ℕ) := n/2 + n/4 + n/8 + n/16 + n/32 + n/64 + n/128

theorem smallWeight_eq (n : ℕ) (hn : n < 256) : smallWeight n = wt n := by
  have h₀ : wt 0 = 0 := Nat.eq_zero_of_le_zero (wt_upper_nat 0)
  have h₁ := wt_half n
  have h₂ := wt_half (n/2)
  have h₃ := wt_half (n/4)
  have h₄ := wt_half (n/8)
  have h₅ := wt_half (n/16)
  have h₆ := wt_half (n/32)
  have h₇ := wt_half (n/64)
  have h₈ := wt_half (n/128)
  norm_num [Nat.div_div_eq_div_mul] at h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [show n/256 = 0 by omega] at h₈
  unfold smallWeight
  omega

def expCap (t : ℕ) := if t ≤ 2 then 2 else if t ≤ 4 then 4 else 6

def smallCandidate (d t : ℕ) : Prop :=
  2 ≤ t ∧ (d+1)^t ≤ d ! ∧
    (2^(smallWeight d-smallWeight (t-1))-t+1)^t ≤ d ! ∧
    (t ≤ 6 → d ! ≤ (d^expCap t+t)^t)

instance (d t : ℕ) : Decidable (smallCandidate d t) := by
  unfold smallCandidate
  infer_instance

def cut (d t : ℕ) : ℕ :=
  match d,t with
  | 5,2 => 10
  | 6,2 => 26
  | 6,3 => 7
  | 7,3 => 16
  | 7,4 => 7
  | 9,3 => 70
  | 9,5 => 11
  | 10,3 => 152
  | 11,3 => 340
  | 11,5 => 31
  | 11,7 => 11
  | 12,3 => 781
  | 13,3 => 1838
  | 14,3 => 4433
  | 14,9 => 14
  | 15,3 => 10934
  | 15,4 => 1067
  | 15,5 => 263
  | 15,9 => 18
  | 15,10 => 15
  | 16,3 => 27554
  | 17,3 => 70851
  | _,_ => 0

def block (e t : ℕ) := (e+t).descFactorial t

def goodCut (d t : ℕ) : Prop :=
  (cut d t ≤ d ∨ block (cut d t - 1) t < d !) ∧ d ! ≤ block (cut d t) t ∧
    (d ! = block (cut d t) t → d = 6 ∧ t = 3 ∧ cut d t = 7)

instance (d t : ℕ) : Decidable (goodCut d t) := by unfold goodCut; infer_instance

def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && scan p n

theorem scan_true {p : ℕ → Bool} {n : ℕ} (ok : scan p n = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at ok
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact ih ok.2 h
    · exact ok.1

def tinyCheck (d : ℕ) := scan (fun t ↦ decide (smallCandidate d t → goodCut d t)) d

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem checked : scan tinyCheck 256 = true := by decide +kernel

theorem finite_cover {d t : ℕ} (hd : d < 256) (ht : t < d)
    (ha : smallCandidate d t) : goodCut d t := by
  have h := scan_true checked hd
  unfold tinyCheck at h
  exact (of_decide_eq_true (scan_true h ht)) ha

end FactorialPairs
end

-- Triangle
section
/-! A108068. For every factorial target, the exact ordered count is at most six. -/

namespace FactorialPairs
open Nat Finset OMA.S_oeis_a108068

theorem block_succ (e t : ℕ) : block e (t+1) = (e+t+1)*block e t := by
  unfold block
  rw [← Nat.add_assoc]
  exact succ_descFactorial_succ _ _

theorem block_pos (e t : ℕ) : 0 < block e t := by
  induction t with
  | zero => simp [block]
  | succ t ih => rw [block_succ]; positivity

theorem block_mono {e f : ℕ} (h : e ≤ f) (t : ℕ) : block e t ≤ block f t := by
  induction t with
  | zero => simp [block]
  | succ t ih =>
    rw [block_succ,block_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem block_strict {e f t : ℕ} (h : e < f) (ht : 0 < t) : block e t < block f t := by
  cases t with
  | zero => omega
  | succ t =>
    rw [block_succ,block_succ]
    exact (Nat.mul_lt_mul_of_pos_right (show e+t+1 < f+t+1 by omega) (block_pos e t)).trans_le
      (Nat.mul_le_mul_left _ (block_mono h.le _))

theorem bracket_hit {d t e : ℕ} (hde : d ≤ e) (ht : 0 < t) (hb : block e t = d !)
    (h : goodCut d t) : d = 6 ∧ t = 3 ∧ e = 7 := by
  obtain ⟨hl,hu,hs⟩ := h
  have he : e = cut d t := by
    rcases lt_trichotomy e (cut d t) with h|h|h
    · rcases hl with hl|hl
      · omega
      · exact False.elim (hl.not_ge (hb.ge.trans (block_mono (by omega) _)))
    · exact h
    · exact False.elim ((block_strict h ht).not_ge (hb.le.trans hu))
  rw [he] at hb ⊢
  exact hs hb.symm

theorem expCap_ge {t : ℕ} (ht : 2 ≤ t) (hb : t ≤ 6) :
    2+2*Nat.log 2 (t-1) ≤ expCap t := by
  interval_cases t <;> decide

theorem triangle_free : TriangleFree := by
  intro a b d e c ha had hde heb hbc h₁ h₂
  have hd := length_bound ha had hde heb hbc h₁ h₂
  have h₀ : (0 : ℕ) ! * c ! = d ! * e ! := by simpa using h₂.symm
  have h₃ : (0 : ℕ) ! * c ! = a ! * b ! := by simpa using h₁.symm
  have ht : c-e < d := by
    simpa using length_strict (show 0 < d by omega) hde (heb.trans hbc) h₀
  have ht' : 2 ≤ c-e := by omega
  have heq : c.descFactorial (c-e) = d ! := by
    rw [← matched (Nat.zero_le _) (heb.trans hbc).le h₀, Nat.sub_zero,descFactorial_self]
  have hlow : (e+1)^(c-e) ≤ d ! := by
    have h := pow_sub_le_descFactorial c (c-e)
    rw [show c+1-(c-e) = e+1 by omega,heq] at h
    exact h
  have hcand : smallCandidate d (c-e) := by
    refine ⟨ht', (Nat.pow_le_pow_left (Nat.succ_le_succ hde) _).trans hlow, ?_, ?_⟩
    · obtain ⟨x,hx,hxc,hp⟩ := peak (Nat.zero_le _) (heb.trans hbc) h₀
      rw [Nat.sub_zero] at hp
      rw [smallWeight_eq _ hd,smallWeight_eq _ (by omega)]
      have hk := Nat.le_of_dvd (show 0 < x by omega) hp
      exact (Nat.pow_le_pow_left (show 2^(wt d-wt (c-e-1))-(c-e)+1 ≤ e+1 by omega) _).trans hlow
    · intro h
      have hu := two_segment_ratio (show 0 < a by omega) had heb hbc h₃ (h₁.trans h₂.symm)
      have hv := hu.trans_le (Nat.pow_le_pow_right (show 0 < d by omega) (expCap_ge ht' h))
      rw [← heq]
      exact (descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hblock : block e (c-e) = d ! := by
    unfold block
    rw [Nat.add_sub_of_le (heb.trans hbc).le, heq]
  obtain ⟨rfl,hgap,rfl⟩ := bracket_hit hde (by omega) hblock (finite_cover hd ht hcand)
  have hc : c = 10 := by omega
  subst c
  interval_cases a <;> interval_cases b <;> exact (by decide : ¬ _) h₁

theorem factorial_bound (c : ℕ) : a (c !) ≤ 6 := by
  by_cases hc : 1 < c
  · have hn : 1 < c ! := (factorial_lt (n := 1) (by decide)).mpr hc
    have hℓ : (firstIndices (c !)).card ≤ 3 := by
      by_contra! h
      let t := firstIndices (c !)
      let f : Fin t.card ↪o ℕ := t.orderEmbOfFin rfl
      let i : Fin t.card := ⟨2,by unfold t; omega⟩
      let j : Fin t.card := ⟨3,h⟩
      have h₁ : f i < f j := f.strictMono (show i < j from by exact Nat.lt_succ_self _)
      have ha : 2 ≤ f i := by
        have hp := f.strictMono (show (⟨0,by unfold t; omega⟩ : Fin t.card) <
          (⟨1,by unfold t; omega⟩ : Fin t.card) from by exact Nat.zero_lt_succ _)
        have hq := f.strictMono (show (⟨1,by unfold t; omega⟩ : Fin t.card) < i
          from by exact Nat.lt_succ_self _)
        omega
      obtain ⟨b,_,_,hb⟩ := from_first hn (show f i ∈ firstIndices (c !) from t.orderEmbOfFin_mem rfl i)
      obtain ⟨e,hde,_,he⟩ := from_first hn (show f j ∈ firstIndices (c !) from t.orderEmbOfFin_mem rfl j)
      have heb := strict_right (by omega) h₁ hb he
      have hbc := strict_right (i := 1) (j := c) (by decide) ha (by simp) hb
      exact triangle_free (f i) b (f j) e c ha h₁ hde heb hbc hb he
    rw [card_first hn] at hℓ
    exact (ordered_bound _).trans (Nat.mul_le_mul_left 2 hℓ)
  · rw [factorial_eq_one.mpr (by omega)]
    decide

theorem value720 : a 720 = 6 :=
  le_antisymm (show a 720 ≤ 6 from factorial_bound 6) six_lower

theorem reduction_quad (hq : QuadFree) : type_of% @OMA.S_oeis_a108068.main :=
  reduction triangle_free hq

end FactorialPairs
end

-- Differences
section
/-! A108068. Divided differences, the composition rule and the integral obstruction. -/

namespace FactorialPairs

noncomputable section

def fd (x y a b : ℝ) : ℝ := (b-a)/(y-x)

def sd (x y z a b c : ℝ) : ℝ :=
  (fd y z b c - fd x y a b)/(z-x)

def td (x y z w a b c d : ℝ) : ℝ :=
  (sd y z w b c d - sd x y z a b c)/(w-x)

variable {x y z w a b c d : ℝ}

theorem fd_chain (ha : a < b) (u v : ℝ) :
    fd x y u v = fd a b u v * fd x y a b := by
  have n := sub_ne_zero.mpr ha.ne'
  unfold fd
  rw [← mul_div_assoc, div_mul_cancel₀ _ n]

theorem sd_chain (hx : x < y) (hy : y < z) (ha : a < b) (hb : b < c)
    (u v r : ℝ) :
    sd x y z u v r = fd a c u r * sd x y z a b c +
      sd a b c u v r * fd x y a b * fd y z b c := by
  have n₁ := sub_ne_zero.mpr hx.ne'
  have n₂ := sub_ne_zero.mpr hy.ne'
  have n₃ := sub_ne_zero.mpr (hx.trans hy).ne'
  have n₄ := sub_ne_zero.mpr ha.ne'
  have n₅ := sub_ne_zero.mpr hb.ne'
  have n₆ := sub_ne_zero.mpr (ha.trans hb).ne'
  unfold sd fd
  field_simp
  ring

set_option maxHeartbeats 1800000 in
theorem td_chain (hx : x < y) (hy : y < z) (hz : z < w)
    (ha : a < b) (hb : b < c) (hc : c < d) (u v r s : ℝ) :
    td x y z w u v r s =
      fd a d u s * td x y z w a b c d +
      sd a b d u v s * fd x y a b * sd y z w b c d +
      sd a c d u r s * sd x y z a b c * fd z w c d +
      td a b c d u v r s * fd x y a b * fd y z b c * fd z w c d := by
  have n₁ := sub_ne_zero.mpr hx.ne'
  have n₂ := sub_ne_zero.mpr hy.ne'
  have n₃ := sub_ne_zero.mpr hz.ne'
  have n₄ := sub_ne_zero.mpr (hx.trans hy).ne'
  have n₅ := sub_ne_zero.mpr (hy.trans hz).ne'
  have n₆ := sub_ne_zero.mpr ((hx.trans hy).trans hz).ne'
  have m₁ := sub_ne_zero.mpr ha.ne'
  have m₂ := sub_ne_zero.mpr hb.ne'
  have m₃ := sub_ne_zero.mpr hc.ne'
  have m₄ := sub_ne_zero.mpr (ha.trans hb).ne'
  have m₅ := sub_ne_zero.mpr (hb.trans hc).ne'
  have m₆ := sub_ne_zero.mpr ((ha.trans hb).trans hc).ne'
  unfold td sd fd
  field_simp
  ring

def minor {R : Type} [CommRing R] (x y z : R) : R := (y-x)*(z-x)*(z-y)

def vand (x y z w : ℝ) : ℝ := minor x y z * ((w-x)*(w-y)*(w-z))

def det {R : Type} [CommRing R] (x y z w a b c d : R) : R :=
  minor x y z*d - minor x y w*c + minor x z w*b - minor y z w*a

theorem det_td (hx : x < y) (hy : y < z) (hz : z < w) (a b c d : ℝ) :
    vand x y z w * td x y z w a b c d = det x y z w a b c d := by
  have n₁ := sub_ne_zero.mpr hx.ne'
  have n₂ := sub_ne_zero.mpr hy.ne'
  have n₃ := sub_ne_zero.mpr hz.ne'
  have n₄ := sub_ne_zero.mpr (hx.trans hy).ne'
  have n₅ := sub_ne_zero.mpr (hy.trans hz).ne'
  have n₆ := sub_ne_zero.mpr ((hx.trans hy).trans hz).ne'
  unfold vand det minor td sd fd
  field_simp
  ring

theorem minor_two (x y z : ℤ) : 2 ∣ minor x y z := by
  unfold minor
  have h : 2 ∣ y-x ∨ 2 ∣ z-x ∨ 2 ∣ z-y := by omega
  rcases h with h|h|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right h _

theorem det_two (x y z w a b c d : ℤ) : 2 ∣ det x y z w a b c d := by
  unfold det
  exact dvd_sub (dvd_add (dvd_sub (dvd_mul_of_dvd_left (minor_two _ _ _) _)
    (dvd_mul_of_dvd_left (minor_two _ _ _) _)) (dvd_mul_of_dvd_left (minor_two _ _ _) _))
    (dvd_mul_of_dvd_left (minor_two _ _ _) _)

theorem integral_obstruction (x y z w a b c d : ℤ) (hx : x < y) (hy : y < z) (hz : z < w)
    (hn : td x y z w a b c d < 0) :
    2 ≤ vand x y z w * (-td x y z w a b c d) := by
  have hx' : (x : ℝ) < y := by exact_mod_cast hx
  have hy' : (y : ℝ) < z := by exact_mod_cast hy
  have hz' : (z : ℝ) < w := by exact_mod_cast hz
  have hv : 0 < vand x y z w := by
    unfold vand minor
    have h₁ := sub_pos.mpr hx'
    have h₂ := sub_pos.mpr hy'
    have h₃ := sub_pos.mpr hz'
    have h₄ := sub_pos.mpr (hx'.trans hy')
    have h₅ := sub_pos.mpr (hy'.trans hz')
    have h₆ := sub_pos.mpr ((hx'.trans hy').trans hz')
    positivity
  have he : vand x y z w * td x y z w a b c d = (det x y z w a b c d : ℤ) := by
    rw [det_td hx' hy' hz']
    simp [det,minor]
  rw [mul_neg,he]
  have hn' : (det x y z w a b c d : ℤ) < 0 := by
    have he' := he.symm.trans_lt (mul_neg_of_pos_of_neg hv hn)
    exact_mod_cast he'
  have hd := det_two x y z w a b c d
  have h : (2 : ℤ) ≤ -det x y z w a b c d := by omega
  exact_mod_cast h

end
end FactorialPairs
end

-- Obstruction
section
/-! A108068. Exact rational bounds and the dyadic obstruction of §4. -/

namespace FactorialPairs

noncomputable section

def polyP (u : ℝ) : ℝ := 1/6 + u/3 + u^2/4 + u^3/15

def polyA (u : ℝ) : ℝ := 1 + u + u^2/3

def polyD (u : ℝ) : ℝ := 1/2 + u/3

def polyN (u : ℝ) : ℝ := polyA u * polyD u / 2

theorem lower_poly {u : ℝ} (hu : 13 ≤ u) :
    0 < 0.966 * polyP u - 1.042 * 1.015 * polyN u - 0.000001 := by
  have h : 0 ≤ (u-13)^3 := pow_nonneg (sub_nonneg.mpr hu) 3
  unfold polyP polyN polyA polyD
  linarith only [hu,h,sq_nonneg (u-13)]

theorem upper_poly {u : ℝ} (hu : 13 ≤ u) :
    1.015^3 * polyP u - 0.977 * 0.979 * polyN u + 0.000001 < 0.989 * 0.020 * u^3 := by
  have h : 0 ≤ (u-13)^3 := pow_nonneg (sub_nonneg.mpr hu) 3
  unfold polyP polyN polyA polyD
  linarith only [hu,h,sq_nonneg (u-13)]

theorem cubic_control {u B S L : ℝ} (hu : 13 ≤ u) (hs : 0 < S) (hl : 0.989 ≤ L)
    (hlo : 0.966 * polyP u - 1.042 * 1.015 * polyN u - 0.000001 ≤ (-S * B)*L)
    (hhi : (-S * B)*L ≤ 1.015^3 * polyP u - 0.977 * 0.979 * polyN u + 0.000001) :
    B < 0 ∧ -B < 0.020 * u^3 / S := by
  have hl0 : 0 < L := by linarith
  have hn := (lower_poly hu).trans_le hlo
  have hq : 0 < -S*B := pos_of_mul_pos_left hn hl0.le
  have hb : B < 0 := by
    by_contra! h
    exact hq.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) h)
  refine ⟨hb,(lt_div_iff₀ hs).mpr ?_⟩
  have hp := (mul_le_mul_of_nonneg_left hl hq.le).trans_lt (hhi.trans_lt (upper_poly hu))
  linarith

theorem vand_upper_aux (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    48 * (a*b*c*(a+b)*(b+c)*(a+b+c)) ≤ (a+b+c)^6 := by
  let G := a+b+c
  have hG : 0 ≤ G := by unfold G; positivity
  have hm : 0 ≤ G-b := by unfold G; linarith
  have h₁ : a*c ≤ (G-b)^2/4 := by unfold G; nlinarith [sq_nonneg (a-c)]
  have h₂ : (a+b)*(b+c) ≤ (G+b)^2/4 := by unfold G; nlinarith [sq_nonneg (a-c)]
  have h₃ : b*(G-b) ≤ G^2/4 := by nlinarith [sq_nonneg (G-2*b)]
  have h₄ : (G-b)*(G+b)^2 ≤ 4*G^3/3 := by
    have h := mul_nonneg (sq_nonneg (3*b-G)) (show 0 ≤ 3*b+5*G by positivity)
    linarith only [h, show 0 ≤ G^3 by positivity]
  calc
    _ = 48 * (a*c) * ((a+b)*(b+c)) * (b*G) := by unfold G; ring
    _ ≤ 48 * ((G-b)^2/4) * ((G+b)^2/4) * (b*G) := by gcongr
    _ = 3 * (b*(G-b)) * ((G-b)*(G+b)^2) * G := by ring
    _ ≤ 3 * (G^2/4) * (4*G^3/3) * G := by gcongr
    _ = _ := by unfold G; ring

theorem vand_upper {x y z w : ℝ} (hx : x < y) (hy : y < z) (hz : z < w) :
    48 * vand x y z w ≤ (w-x)^6 := by
  have h := vand_upper_aux (y-x) (z-y) (w-z) (sub_nonneg.mpr hx.le)
    (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hz.le)
  unfold vand minor
  convert h using 1 <;> ring

theorem large_obstruction (x y z w a b c d : ℤ) (hx : x < y) (hy : y < z) (hz : z < w)
    {u D : ℝ} (hD : 0 < D)
    (hn : td x y z w a b c d < 0)
    (hb : -td x y z w a b c d < 0.024 * u^3 / D) :
    4000*D < ((w : ℝ)-x)^6*u^3 := by
  have hx' : (x : ℝ) < y := by exact_mod_cast hx
  have hy' : (y : ℝ) < z := by exact_mod_cast hy
  have hz' : (z : ℝ) < w := by exact_mod_cast hz
  have h₁ := integral_obstruction x y z w a b c d hx hy hz hn
  have h₂ := vand_upper hx' hy' hz'
  have hw : 0 < (w : ℝ) - x := sub_pos.mpr ((hx'.trans hy').trans hz')
  have h₃ := mul_le_mul_of_nonneg_right h₂ (neg_nonneg.mpr hn.le)
  have h₄ : (96 : ℝ) ≤ ((w : ℝ)-x)^6 * (-td x y z w a b c d) := by linarith
  have h₅ := h₄.trans_lt (mul_lt_mul_of_pos_left hb (pow_pos hw 6))
  rw [← mul_div_assoc] at h₅
  linarith only [(lt_div_iff₀ hD).mp h₅]

end
end FactorialPairs
end

-- LogDiff
section
/-! Bounds for real logarithm divided differences by repeated Rolle. -/

namespace FactorialPairs
noncomputable section

open Real Set

def lf (a b : ℝ) := fd a b (log a) (log b)
def ls (a b c : ℝ) := sd a b c (log a) (log b) (log c)
def lt3 (a b c d : ℝ) := td a b c d (log a) (log b) (log c) (log d)

private theorem step_rolle {f g : ℝ → ℝ}
    (hg : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (he : f a = f b) :
    ∃ x, a < x ∧ x < b ∧ g x = 0 := by
  obtain ⟨x,h,hx⟩ := exists_hasDerivAt_eq_zero (f' := g) hab
    (fun t ht ↦ (hg t (ha.trans_le ht.1)).continuousAt.continuousWithinAt) he
    (fun t ht ↦ hg t (ha.trans ht.1))
  exact ⟨x,h.1,h.2,hx⟩

variable {a b c d : ℝ}

theorem lf_point (ha : 0 < a) (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ lf a b = 1/x := by
  obtain ⟨x,h,hx⟩ := exists_hasDerivAt_eq_slope log (fun x ↦ x⁻¹) hab
    (fun t ht ↦ (Real.hasDerivAt_log (ha.trans_le ht.1).ne').continuousAt.continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_log (ha.trans ht.1).ne')
  exact ⟨x,h.1,h.2,by simpa [lf,fd] using hx.symm⟩

private def f0 (A B C t : ℝ) := log t - (A*t^3 + B*t^2 + C*t)
private def f1 (A B C t : ℝ) := t⁻¹ - (3*A*t^2 + 2*B*t + C)
private def f2 (A B t : ℝ) := -1/t^2 - (6*A*t + 2*B)
private def f3 (A t : ℝ) := 2/t^3 - 6*A

private theorem d0 (A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt (f0 A B C) (f1 A B C t) t := by
  have h := hasDerivAt_id' t
  refine ((Real.hasDerivAt_log ht.ne').sub
    ((((h.pow 3).const_mul A).add ((h.pow 2).const_mul B)).add (h.const_mul C))).congr_deriv ?_
  norm_num [f1]
  ring

private theorem d1 (A B C t : ℝ) (ht : 0 < t) :
    HasDerivAt (f1 A B C) (f2 A B t) t := by
  have h := hasDerivAt_id' t
  refine ((h.inv ht.ne').sub
    ((((h.pow 2).const_mul (3*A)).add (h.const_mul (2*B))).add_const C)).congr_deriv ?_
  norm_num [f2]
  ring

private theorem d2 (A B t : ℝ) (ht : 0 < t) :
    HasDerivAt (f2 A B) (f3 A t) t := by
  have h := hasDerivAt_id' t
  have e : f2 A B = fun x ↦ -(x^2)⁻¹ - (6*A*x+2*B) := by ext; simp [f2,div_eq_mul_inv]
  rw [e]
  refine ((((h.pow 2).inv (show t^2 ≠ 0 by positivity)).neg).sub
    ((h.const_mul (6*A)).add_const (2*B))).congr_deriv ?_
  norm_num [f3]
  field_simp

private theorem interp2 (hab : a < b) (hbc : b < c) (A : ℝ) :
    let B := ls a b c - A*(a+b+c)
    let C := lf a b - (a+b)*ls a b c + A*(a*b+b*c+c*a)
    f0 A B C a = f0 A B C b ∧ f0 A B C b = f0 A B C c := by
  have h₁ := sub_ne_zero.mpr hab.ne'
  have h₂ := sub_ne_zero.mpr hbc.ne'
  have h₃ := sub_ne_zero.mpr (hab.trans hbc).ne'
  dsimp [f0,lf,ls,sd,fd]
  constructor <;> field_simp <;> ring

private theorem interp3 (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let A := lt3 a b c d
    let B := ls a b c - A*(a+b+c)
    let C := lf a b - (a+b)*ls a b c + A*(a*b+b*c+c*a)
    f0 A B C c = f0 A B C d := by
  have h₁ := sub_ne_zero.mpr hab.ne'
  have h₂ := sub_ne_zero.mpr hbc.ne'
  have h₃ := sub_ne_zero.mpr hcd.ne'
  have h₄ := sub_ne_zero.mpr (hab.trans hbc).ne'
  have h₅ := sub_ne_zero.mpr (hbc.trans hcd).ne'
  have h₆ := sub_ne_zero.mpr ((hab.trans hbc).trans hcd).ne'
  dsimp [f0,lf,ls,lt3,td,sd,fd]
  field_simp
  ring

private theorem twice {A B C : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (he : f0 A B C a = f0 A B C b) (hf : f0 A B C b = f0 A B C c) :
    ∃ x, a < x ∧ x < c ∧ f2 A B x = 0 := by
  obtain ⟨x,hax,hxb,hx⟩ := step_rolle (d0 A B C) ha hab he
  obtain ⟨y,hby,hyc,hy⟩ := step_rolle (d0 A B C) (ha.trans hab) hbc hf
  obtain ⟨t,hxt,hty,ht⟩ := step_rolle (d1 A B C) (ha.trans hax) (hxb.trans hby)
    (hx.trans hy.symm)
  exact ⟨t,hax.trans hxt,hty.trans hyc,ht⟩

theorem ls_point (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ x, a < x ∧ x < c ∧ -ls a b c = 1/(2*x^2) := by
  obtain ⟨h₁,h₂⟩ := interp2 hab hbc 0
  obtain ⟨x,hax,hxc,hx⟩ := twice ha hab hbc h₁ h₂
  refine ⟨x,hax,hxc,?_⟩
  unfold f2 at hx
  have hp := ha.trans hax
  field_simp at hx ⊢
  linarith

theorem lt3_point (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ x, a < x ∧ x < d ∧ lt3 a b c d = 1/(3*x^3) := by
  let A := lt3 a b c d
  let B := ls a b c - A*(a+b+c)
  let C := lf a b - (a+b)*ls a b c + A*(a*b+b*c+c*a)
  obtain ⟨h₁,h₂⟩ := interp2 hab hbc A
  have h₃ := interp3 hab hbc hcd
  obtain ⟨x,hax,hxb,hx⟩ := step_rolle (d0 A B C) ha hab h₁
  obtain ⟨y,hby,hyc,hy⟩ := step_rolle (d0 A B C) (ha.trans hab) hbc h₂
  obtain ⟨z,hcz,hzd,hz⟩ := step_rolle (d0 A B C) ((ha.trans hab).trans hbc) hcd h₃
  obtain ⟨s,hxs,hsy,hs⟩ := step_rolle (d1 A B C) (ha.trans hax) (hxb.trans hby)
    (hx.trans hy.symm)
  obtain ⟨r,hyr,hrz,hr⟩ := step_rolle (d1 A B C) ((ha.trans hab).trans hby)
    (hyc.trans hcz) (hy.trans hz.symm)
  obtain ⟨t,hst,htr,ht⟩ := step_rolle (d2 A B) ((ha.trans hax).trans hxs)
    (hsy.trans hyr) (hs.trans hr.symm)
  refine ⟨t,(hax.trans hxs).trans hst,(htr.trans hrz).trans hzd,?_⟩
  change A = _
  have hp := ((ha.trans hax).trans hxs).trans hst
  unfold f3 at ht
  field_simp at ht ⊢
  linarith

end
end FactorialPairs
end

-- Harmonic
section
/-! A108068. Uniform finite harmonic estimates from the mean value theorem. -/
namespace FactorialPairs
noncomputable section

open Real Finset

private def ant (j : ℕ) (x : ℝ) :=
  if j=0 then log x else -(x^j)⁻¹ / j

private theorem ant_deriv (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (ant j) (1/x^(j+1)) x := by
  by_cases h : j = 0
  · subst j
    have he : ant 0 = log := by ext; simp [ant]
    rw [he]
    simpa using Real.hasDerivAt_log hx.ne'
  have he : ant j = fun y : ℝ ↦ -(y^j)⁻¹ / (j : ℝ) := by ext; simp [ant,h]
  rw [he]
  have hj : 0 < (j : ℝ) := by positivity
  refine ((((hasDerivAt_id' x).pow j).inv (show x^j ≠ 0 by positivity)).neg.div_const
    (j : ℝ)).congr_deriv ?_
  have hh : x^(j-1) = x^j / x := by
    rw [eq_div_iff hx.ne', ← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
  rw [hh,pow_succ]
  field_simp
  change x^j * x^(j+1) = x * (x^j)^2
  rw [pow_succ]
  ring

private theorem ant_step (j : ℕ) (x : ℝ) (hx : 0 < x) :
    1/(x+1)^(j+1) ≤ ant j (x+1)-ant j x ∧ ant j (x+1)-ant j x ≤ 1/x^(j+1) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (ant j) (fun t ↦ 1/t^(j+1))
    (show x < x+1 by linarith)
    (fun t ht ↦ (ant_deriv j t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ ant_deriv j t (hx.trans ht.1))
  have h₁ := hc.1.le
  have h₂ := hc.2.le
  have h₃ := hx.trans hc.1
  rw [show x+1-x=1 by ring,div_one] at he
  rw [← he]
  constructor <;> gcongr

def rad (S : ℝ) (i : ℕ) := S + i + 1

def harm (S : ℝ) (M j : ℕ) := ∑ i ∈ range M, (1 : ℝ)/(rad S i)^j

private theorem harm_telescope {S : ℝ} (hs : 0 < S) (M j : ℕ) :
    ant j (S+M+1)-ant j (S+1) ≤ harm S M (j+1) ∧
    harm S M (j+1) ≤ ant j (S+M)-ant j S := by
  induction M with
  | zero => simp [harm]
  | succ M ih =>
    have ha := (ant_step j (S+M) (by positivity)).1
    have hb := (ant_step j (S+M+1) (by positivity)).2
    unfold harm at *
    unfold rad at *
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    constructor <;> linarith

def wtR (S : ℝ) (i : ℕ) := S / rad S i

def avg (S : ℝ) (M : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range M, f i) / S

variable {S : ℝ} {M : ℕ}

theorem avg_add (S : ℝ) (M : ℕ) (f g : ℕ → ℝ) :
    avg S M (fun i ↦ f i + g i) = avg S M f + avg S M g := by
  simp [avg, Finset.sum_add_distrib,add_div]

theorem avg_mul (S : ℝ) (M : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    avg S M (fun i ↦ a * f i) = a * avg S M f := by
  simp [avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_mono (hs : 0 < S) {f g : ℕ → ℝ} (h : ∀ i : ℕ, f i ≤ g i) :
    avg S M f ≤ avg S M g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ ↦ h i)) hs.le

theorem avg_congr (S : ℝ) (M : ℕ) {f g : ℕ → ℝ} (h : ∀ i : ℕ, f i = g i) :
    avg S M f = avg S M g := by rw [funext h]

theorem avg_wt (hs : 0 < S) (M j : ℕ) :
    avg S M (fun i ↦ wtR S i ^ (j+1)) = S^j * harm S M (j+1) := by
  unfold avg harm wtR
  rw [Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [div_pow,pow_succ S]
  have hr : 0 < rad S i := by unfold rad; positivity
  field_simp

theorem harmonic_first (hs : 1000000 ≤ S) (hm : S^2 ≤ M) :
    |avg S M (wtR S) - (log M - log S)| ≤ 0.000001 := by
  have hp : 0 < S := by linarith
  have hpM : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hm
  have he := avg_wt hp M 0
  simp only [zero_add,pow_one,pow_zero,one_mul] at he
  rw [he,abs_le]
  have hh := harm_telescope hp M 0
  simp only [ant,if_true,Nat.zero_add] at hh
  have hu := Real.log_le_sub_one_of_pos (show 0 < (S+M)/M by positivity)
  rw [Real.log_div (by positivity) hpM.ne'] at hu
  have hv := Real.log_le_sub_one_of_pos (show 0 < (S+1)/S by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at hv
  have h₁ := Real.log_le_log hpM (show (M : ℝ) ≤ S+M+1 by linarith)
  have h₂ : (S+M)/M ≤ 1 + (0.000001 : ℝ) := by
    rw [div_le_iff₀ hpM]
    nlinarith
  have h₃ : (S+1)/S ≤ 1 + (0.000001 : ℝ) := by
    rw [div_le_iff₀ hp]
    linarith
  constructor <;> linarith

theorem harmonic_more (hs : 1000000 ≤ S) (hm : S^2 ≤ M) {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 5) :
    0.9998 / (j : ℝ) ≤ avg S M (fun i ↦ wtR S i ^ (j+1)) ∧
    avg S M (fun i ↦ wtR S i ^ (j+1)) ≤ 1 / (j : ℝ) := by
  have hp : 0 < S := by linarith
  have hjp : 0 < (j : ℝ) := by exact_mod_cast hj
  have hm0 : 0 < S+M := by positivity
  have hm1 : 0 < S+M+1 := by positivity
  have hs1 : 0 < S+1 := by positivity
  rw [avg_wt hp]
  have hh := harm_telescope hp M j
  simp only [ant, if_neg (show j ≠ 0 by omega)] at hh
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hh.1 (by positivity))
    have ha : (0.99999 : ℝ) ≤ S/(S+1) := by
      rw [le_div_iff₀ hs1]; linarith
    have hb : S/(S+M+1) ≤ (0.000001 : ℝ) := by
      rw [div_le_iff₀ hm1]; nlinarith
    have h₁ : (0.99999 : ℝ)^5 ≤ (S/(S+1))^j :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hu).trans (by gcongr)
    have h₂ : (S/(S+M+1))^j ≤ (0.000001 : ℝ) :=
      (pow_le_pow_of_le_one (by positivity) (show S/(S+M+1) ≤ 1 by linarith) hj).trans
        (by simpa using hb)
    have h₃ : (0.9998 : ℝ) ≤ (S/(S+1))^j - (S/(S+M+1))^j := by norm_num at h₁; linarith
    apply (div_le_div_of_nonneg_right h₃ hjp.le).trans
    rw [div_pow,div_pow]
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_left hh.2 (by positivity))
    rw [mul_sub]
    have h : S^j * (-(S^j)⁻¹ / j) = -(1 : ℝ)/j := by field_simp
    rw [h,show -(1:ℝ)/(j : ℝ) = -(1/(j : ℝ)) by ring]
    have h' : S^j * (-((S+M)^j)⁻¹ / j) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hjp.le)
    linarith

end
end FactorialPairs
end

-- Moments
section
/-! A108068. The three polynomial moments used in the logarithmic estimates. -/
namespace FactorialPairs
noncomputable section
open Real Finset

def lens (S u : ℝ) (i : ℕ) := 1 + u * wtR S i

structure Scale (S : ℝ) (M : ℕ) : Prop where
  large : 1000000 ≤ S
  scale : S^2 ≤ M
  biglog : 13 ≤ Real.log S

namespace Scale
variable {S : ℝ} {M : ℕ} (h : Scale S M)
include h

theorem pos : 0 < S := by linarith [h.large]
theorem log_pos : 0 < log S := by linarith [h.biglog]
theorem rad_pos (i : ℕ) : 0 < rad S i := by have := h.pos; unfold rad; positivity
theorem wt_pos (i : ℕ) : 0 < wtR S i := div_pos h.pos (h.rad_pos i)
theorem lens_pos (i : ℕ) : 0 < lens S (log S) i := by
  have := h.log_pos
  have := h.wt_pos i
  unfold lens
  positivity

theorem h2 : 0.9998 ≤ avg S M (fun i ↦ wtR S i ^ 2) ∧
    avg S M (fun i ↦ wtR S i ^ 2) ≤ 1 := by
  simpa using harmonic_more h.large h.scale (j := 1) (by decide) (by decide)

theorem h3 : 0.9998/2 ≤ avg S M (fun i ↦ wtR S i ^ 3) ∧
    avg S M (fun i ↦ wtR S i ^ 3) ≤ 1/2 := by
  simpa using harmonic_more h.large h.scale (j := 2) (by decide) (by decide)

theorem h4 : 0.9998/3 ≤ avg S M (fun i ↦ wtR S i ^ 4) ∧
    avg S M (fun i ↦ wtR S i ^ 4) ≤ 1/3 := by
  simpa using harmonic_more h.large h.scale (j := 3) (by decide) (by decide)

theorem h5 : 0.9998/4 ≤ avg S M (fun i ↦ wtR S i ^ 5) ∧
    avg S M (fun i ↦ wtR S i ^ 5) ≤ 1/4 := by
  simpa using harmonic_more h.large h.scale (j := 4) (by decide) (by decide)

theorem h6 : 0.9998/5 ≤ avg S M (fun i ↦ wtR S i ^ 6) ∧
    avg S M (fun i ↦ wtR S i ^ 6) ≤ 1/5 := by
  simpa using harmonic_more h.large h.scale (j := 5) (by decide) (by decide)

theorem momentA {u : ℝ} (hu : 0 ≤ u) :
    0.9998 * polyA u ≤ avg S M (fun i ↦ wtR S i ^ 2 * lens S u i ^ 2) ∧
    avg S M (fun i ↦ wtR S i ^ 2 * lens S u i ^ 2) ≤ polyA u := by
  have he (i : ℕ) : wtR S i ^ 2 * lens S u i ^ 2 =
      wtR S i ^ 2 + (2*u)*(wtR S i ^ 3) + u^2 * (wtR S i ^ 4) := by unfold lens; ring
  rw [avg_congr S M he]
  simp only [avg_add,avg_mul]
  have ha := mul_le_mul_of_nonneg_left h.h3.1 hu
  have hb := mul_le_mul_of_nonneg_left h.h3.2 hu
  have hc := mul_le_mul_of_nonneg_left h.h4.1 (sq_nonneg u)
  have hd := mul_le_mul_of_nonneg_left h.h4.2 (sq_nonneg u)
  unfold polyA
  constructor <;> linarith [h.h2]

theorem momentD {u : ℝ} (hu : 0 ≤ u) :
    0.9998 * polyD u ≤ avg S M (fun i ↦ wtR S i ^ 3 * lens S u i) ∧
    avg S M (fun i ↦ wtR S i ^ 3 * lens S u i) ≤ polyD u := by
  have he (i : ℕ) : wtR S i ^ 3 * lens S u i =
      wtR S i ^ 3 + u*(wtR S i ^ 4) := by unfold lens; ring
  rw [avg_congr S M he]
  simp only [avg_add,avg_mul]
  have ha := mul_le_mul_of_nonneg_left h.h4.1 hu
  have hb := mul_le_mul_of_nonneg_left h.h4.2 hu
  unfold polyD
  constructor <;> linarith [h.h3]

theorem momentP {u : ℝ} (hu : 0 ≤ u) :
    0.9998 * (3*polyP u) ≤ avg S M (fun i ↦ wtR S i ^ 3 * lens S u i ^ 3) ∧
    avg S M (fun i ↦ wtR S i ^ 3 * lens S u i ^ 3) ≤ 3*polyP u := by
  have he (i : ℕ) : wtR S i ^ 3 * lens S u i ^ 3 =
      wtR S i ^ 3 + (3*u)*(wtR S i ^ 4) + (3*u^2)*(wtR S i ^ 5) +
      u^3*(wtR S i ^ 6) := by unfold lens; ring
  rw [avg_congr S M he]
  simp only [avg_add,avg_mul]
  have ha := mul_le_mul_of_nonneg_left h.h4.1 hu
  have hb := mul_le_mul_of_nonneg_left h.h4.2 hu
  have hc := mul_le_mul_of_nonneg_left h.h5.1 (sq_nonneg u)
  have hd := mul_le_mul_of_nonneg_left h.h5.2 (sq_nonneg u)
  have he₁ := mul_le_mul_of_nonneg_left h.h6.1 (pow_nonneg hu 3)
  have he₂ := mul_le_mul_of_nonneg_left h.h6.2 (pow_nonneg hu 3)
  unfold polyP
  constructor <;> linarith [h.h3]

end Scale
end
end FactorialPairs
end

-- Nodes
section
/-! A108068. Four-point data, ordering, and pointwise kernel bounds. -/

namespace FactorialPairs
noncomputable section
open Real Finset

def expr (z B : ℝ) (i : ℕ) := ((i : ℝ)+1)^2 + ((i : ℝ)+1)*z + B

structure Node (S : ℝ) (M : ℕ) (K : ℝ) where
  z : ℝ
  B : ℝ
  err : ℝ
  zlo : 2*S ≤ z
  zhi : z ≤ 2*S + 0.037*S
  blo : S^2 ≤ B
  bhi : B ≤ S^2 + 0.0006*S^2
  error : |err| ≤ 0.0000001 / S^2
  identity : (∑ i ∈ range M, log (expr z B i)) = K + z * log M + err

variable {S K : ℝ} {M : ℕ}

namespace Node

def P (x : Node S M K) := expr x.z x.B
def f (x : Node S M K) (i : ℕ) := log (x.P i)

def q (x y : Node S M K) (i : ℕ) := (i : ℝ)+1+fd x.z y.z x.B y.B

def l1 (x y : Node S M K) (i : ℕ) := lf (x.P i) (y.P i)
def l2 (x y z : Node S M K) (i : ℕ) := -ls (x.P i) (y.P i) (z.P i)
def l3 (x y z w : Node S M K) (i : ℕ) := lt3 (x.P i) (y.P i) (z.P i) (w.P i)
def Q2 (x y z : Node S M K) := sd x.z y.z z.z x.B y.B z.B
def Q3 (x y z w : Node S M K) := td x.z y.z z.z w.z x.B y.B z.B w.B
def L (x y : Node S M K) := S * ∑ i ∈ range M, l1 x y i

structure Step (x y : Node S M K) : Prop where
  gap : x.z + 1 ≤ y.z
  inc : x.B < y.B

variable {x y z w : Node S M K}

theorem Step.trans (h : Step x y) (k : Step y z) : Step x z :=
  ⟨by linarith [h.gap,k.gap],h.inc.trans k.inc⟩

theorem Step.lt (h : Step x y) : x.z < y.z := by linarith [h.gap]

theorem Step.P_lt (h : Step x y) (i : ℕ) : x.P i < y.P i := by
  unfold P expr
  have hh := mul_lt_mul_of_pos_left h.lt (show 0 < (i:ℝ)+1 by positivity)
  linarith [h.inc]

theorem P_lower (x : Node S M K) (i : ℕ) : rad S i ^ 2 ≤ x.P i := by
  unfold P expr rad
  have h := mul_le_mul_of_nonneg_left x.zlo (show 0 ≤ (i:ℝ)+1 by positivity)
  linarith [x.blo]

theorem P_upper (_h : Scale S M) (x : Node S M K) (i : ℕ) :
    x.P i ≤ rad S i ^ 2 + 0.037*S*((i:ℝ)+1) + 0.0006*S^2 := by
  unfold P expr rad
  have h₁ := mul_le_mul_of_nonneg_left x.zhi (show 0 ≤ (i:ℝ)+1 by positivity)
  linarith [x.bhi]

theorem P_coarse (h : Scale S M) (x : Node S M K) (i : ℕ) :
    x.P i ≤ 1.01 * rad S i ^ 2 := by
  apply (P_upper h x i).trans
  have hs := h.pos
  unfold rad
  nlinarith [sq_nonneg (S-(i:ℝ)-1),show 0 ≤ S*((i:ℝ)+1) by positivity]

theorem P_pos (h : Scale S M) (x : Node S M K) (i : ℕ) : 0 < x.P i :=
  (sq_pos_of_pos (h.rad_pos i)).trans_le (x.P_lower i)

theorem Step.first (h : Step x y) (s : Scale S M) (i : ℕ) :
    1/1.01 ≤ rad S i ^ 2 * l1 x y i ∧ rad S i ^ 2 * l1 x y i ≤ 1 := by
  obtain ⟨t,ha,hb,ht⟩ := lf_point (x.P_pos s i) (h.P_lt i)
  have hp := (x.P_pos s i).trans ha
  have hu := hb.trans_le (y.P_coarse s i)
  have hl := (x.P_lower i).trans_lt ha
  unfold l1
  rw [ht]
  field_simp
  constructor <;> linarith

theorem Step.second (h : Step x y) (j : Step y z) (s : Scale S M) (i : ℕ) :
    1/(2*1.01^2) ≤ rad S i ^ 4 * l2 x y z i ∧ rad S i ^ 4 * l2 x y z i ≤ 1/2 := by
  obtain ⟨t,ha,hb,ht⟩ := ls_point (x.P_pos s i) (h.P_lt i) (j.P_lt i)
  have hp := (x.P_pos s i).trans ha
  have hu := pow_le_pow_left₀ hp.le (hb.trans_le (z.P_coarse s i)).le 2
  have hl := pow_le_pow_left₀ (sq_nonneg _) ((x.P_lower i).trans_lt ha).le 2
  unfold l2
  rw [ht]
  field_simp
  constructor <;> linarith

theorem Step.third (h : Step x y) (j : Step y z) (k : Step z w) (s : Scale S M) (i : ℕ) :
    1/(3*1.01^3) ≤ rad S i ^ 6 * l3 x y z w i ∧ rad S i ^ 6 * l3 x y z w i ≤ 1/3 := by
  obtain ⟨t,ha,hb,ht⟩ := lt3_point (x.P_pos s i) (h.P_lt i) (j.P_lt i) (k.P_lt i)
  have hp := (x.P_pos s i).trans ha
  have hu := pow_le_pow_left₀ hp.le (hb.trans_le (w.P_coarse s i)).le 3
  have hl := pow_le_pow_left₀ (sq_nonneg _) ((x.P_lower i).trans_lt ha).le 3
  unfold l3
  rw [ht]
  field_simp
  constructor <;> linarith

theorem Step.correction (h : Step x y) (s : Scale S M) (i : ℕ) :
    0 ≤ wtR S i - S * (rad S i * l1 x y i) ∧
    wtR S i - S * (rad S i * l1 x y i) ≤ 0.037 * wtR S i ^ 2 + 0.0006 * wtR S i ^ 3 := by
  obtain ⟨t,ha,hb,ht⟩ := lf_point (x.P_pos s i) (h.P_lt i)
  have hp := (x.P_pos s i).trans ha
  have hu := hb.trans_le (y.P_upper s i)
  have hl := (x.P_lower i).trans_lt ha
  have hr := s.rad_pos i
  have hs := s.pos
  unfold l1 wtR
  rw [ht, show S/rad S i - S*(rad S i*(1/t)) =
      (S/rad S i) * ((t-rad S i^2)/t) by field_simp]
  have hn := sub_nonneg.mpr hl.le
  constructor
  · positivity
  calc
    _ ≤ (S/rad S i) * ((0.037*S*(rad S i)+0.0006*S^2)/rad S i^2) := by
      have ht' : t-rad S i^2 ≤ 0.037*S*(rad S i)+0.0006*S^2 := by
        unfold rad at *
        nlinarith
      gcongr
    _ = _ := by field_simp

theorem Step.fd_q (h : Step x y) (i : ℕ) :
    fd x.z y.z (x.P i) (y.P i) = q x y i := by
  have hn := sub_ne_zero.mpr h.lt.ne'
  unfold P expr q fd
  field_simp
  ring

theorem Step.sd_Q (h : Step x y) (j : Step y z) (i : ℕ) :
    sd x.z y.z z.z (x.P i) (y.P i) (z.P i) = Q2 x y z := by
  unfold Q2 sd
  rw [h.fd_q,j.fd_q]
  unfold q
  ring

theorem Step.td_Q (h : Step x y) (j : Step y z) (k : Step z w) (i : ℕ) :
    td x.z y.z z.z w.z (x.P i) (y.P i) (z.P i) (w.P i) = Q3 x y z w := by
  unfold Q3 td
  rw [h.sd_Q j,j.sd_Q k]
  rfl

end Node
end
end FactorialPairs
end

-- ChainSum
section
/-! A108068. Exact summed composition rules and bounds for the endpoint remainders. -/
namespace FactorialPairs
noncomputable section
open Finset Real

theorem avg_sub (S : ℝ) (M : ℕ) (f g : ℕ → ℝ) :
    avg S M (fun i ↦ f i - g i) = avg S M f - avg S M g := by
  simp [avg, Finset.sum_sub_distrib,sub_div]

namespace Node
variable {S K : ℝ} {M : ℕ} {x y z w : Node S M K}

def base (x y : Node S M K) :=
  ∑ i ∈ range M, rad S i * l1 x y i

def A2 (x y z : Node S M K) :=
  S * ∑ i ∈ range M, l2 x y z i * q x y i * q y z i

def D2 (x y z u v : Node S M K) :=
  S^2 * ∑ i ∈ range M, l2 x y z i * q u v i

def P3 (x y z w : Node S M K) :=
  S^2 * ∑ i ∈ range M, l3 x y z w i * q x y i * q y z i * q z w i

theorem sum_f (x : Node S M K) :
    (∑ i ∈ range M, x.f i) = K + x.z * log M + x.err := x.identity

theorem Step.sum_fd (h : Step x y) :
    (∑ i ∈ range M, fd x.z y.z (x.f i) (y.f i)) = log M + fd x.z y.z x.err y.err := by
  unfold fd
  rw [← Finset.sum_div, Finset.sum_sub_distrib,sum_f,sum_f]
  have hn := sub_ne_zero.mpr h.lt.ne'
  field_simp
  ring

theorem Step.sum_sd (h : Step x y) (j : Step y z) :
    (∑ i ∈ range M, sd x.z y.z z.z (x.f i) (y.f i) (z.f i)) =
      sd x.z y.z z.z x.err y.err z.err := by
  unfold sd
  rw [← Finset.sum_div, Finset.sum_sub_distrib,h.sum_fd,j.sum_fd]
  ring

theorem Step.sum_td (h : Step x y) (j : Step y z) (k : Step z w) :
    (∑ i ∈ range M, td x.z y.z z.z w.z (x.f i) (y.f i) (z.f i) (w.f i)) =
      td x.z y.z z.z w.z x.err y.err z.err w.err := by
  unfold td
  rw [← Finset.sum_div, Finset.sum_sub_distrib,h.sum_sd j,j.sum_sd k]

theorem Step.first_sum (h : Step x y) (s : Scale S M) :
    ((fd x.z y.z x.B y.B - S) / S) * L x y + base x y =
      log M + fd x.z y.z x.err y.err := by
  have hs := s.pos
  rw [← h.sum_fd]
  unfold L base
  rw [← mul_assoc,div_mul_cancel₀ _ hs.ne',Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [fd_chain (h.P_lt i) (x.f i) (y.f i),h.fd_q]
  unfold l1 lf f q rad
  ring

theorem Step.second_sum (h : Step x y) (j : Step y z) :
    Q2 x y z * L x z - A2 x y z = S * sd x.z y.z z.z x.err y.err z.err := by
  rw [← h.sum_sd j]
  unfold L A2
  rw [mul_left_comm,← mul_sub]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sd_chain h.lt j.lt (h.P_lt i) (j.P_lt i), h.sd_Q j,h.fd_q,j.fd_q]
  unfold l1 l2 lf ls f
  ring

theorem Step.third_sum (h : Step x y) (j : Step y z) (k : Step z w) :
    S * Q3 x y z w * L x w - D2 x y w x y * Q2 y z w -
      D2 x z w z w * Q2 x y z + P3 x y z w =
    S^2 * td x.z y.z z.z w.z x.err y.err z.err w.err := by
  rw [← h.sum_td j k]
  unfold L D2 P3
  have ht (p q : ℝ) : S*p*(S*q) = S^2*(p*q) := by ring
  rw [ht, mul_assoc (S^2), mul_assoc (S^2), ← mul_sub, ← mul_sub, ← mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [td_chain h.lt j.lt k.lt (h.P_lt i) (j.P_lt i) (k.P_lt i), h.td_Q j k,
    h.sd_Q j,j.sd_Q k,h.fd_q,j.fd_q,k.fd_q]
  unfold l1 l2 l3 lf ls lt3 f
  ring

private theorem err_step {a b x y r : ℝ} (h : a+1 ≤ b) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |(y-x)/(b-a)| ≤ 2*r := by
  rw [abs_div,abs_of_pos (show 0 < b-a by linarith),div_le_iff₀ (show 0 < b-a by linarith)]
  have hr := (abs_nonneg x).trans hx
  have hz := mul_le_mul_of_nonneg_left (show 1 ≤ b-a by linarith) hr
  linarith [abs_sub y x]

theorem Step.error1 (h : Step x y) :
    |fd x.z y.z x.err y.err| ≤ 2 * (0.0000001/S^2) :=
  err_step h.gap x.error y.error

theorem Step.error2 (h : Step x y) (j : Step y z) :
    |sd x.z y.z z.z x.err y.err z.err| ≤ 2 * (2 * (0.0000001/S^2)) :=
  err_step (h.trans j).gap h.error1 j.error1

theorem Step.error3 (h : Step x y) (j : Step y z) (k : Step z w) :
    |td x.z y.z z.z w.z x.err y.err z.err w.err| ≤ 2 * (2 * (2 * (0.0000001/S^2))) :=
  err_step ((h.trans j).trans k).gap (h.error2 j) (j.error2 k)

theorem Step.first_err (h : Step x y) (s : Scale S M) :
    |fd x.z y.z x.err y.err| ≤ 0.000001 := by
  apply h.error1.trans
  have hs := s.pos
  field_simp
  nlinarith [s.large]

theorem Step.second_err (h : Step x y) (j : Step y z) (s : Scale S M) :
    |Q2 x y z * L x z - A2 x y z| ≤ 0.000001 := by
  rw [h.second_sum j,abs_mul,abs_of_pos s.pos]
  apply (mul_le_mul_of_nonneg_left (h.error2 j) s.pos.le).trans
  have hs := s.pos
  field_simp
  linarith [s.large]

theorem Step.third_err (h : Step x y) (j : Step y z) (k : Step z w) (s : Scale S M) :
    |S * Q3 x y z w * L x w - D2 x y w x y * Q2 y z w -
      D2 x z w z w * Q2 x y z + P3 x y z w| ≤ 0.000001 := by
  rw [h.third_sum j k,abs_mul,abs_of_nonneg (sq_nonneg S)]
  apply (mul_le_mul_of_nonneg_left (h.error3 j k) (sq_nonneg S)).trans
  have hs := s.pos
  field_simp
  norm_num

end Node
end
end FactorialPairs
end

-- First
section
/-! A108068. First logarithmic difference and the slope normalization. -/
namespace FactorialPairs
noncomputable section
open Finset Real

variable {S K : ℝ} {M : ℕ}

theorem avg_shift (s : Scale S M) (k : ℕ) (f : ℕ → ℝ) :
    avg S M (fun i ↦ S^(k+1) * f i) = S^k * ∑ i ∈ range M, f i := by
  have h := s.pos
  unfold avg
  rw [← Finset.mul_sum,pow_succ]
  field_simp

theorem avg_bounds (s : Scale S M) (k : ℕ) (f g : ℕ → ℝ) (a b : ℝ)
    (h : ∀ i, a * f i ≤ S^(k+1)*g i ∧ S^(k+1)*g i ≤ b * f i) :
    a * avg S M f ≤ S^k * ∑ i ∈ range M, g i ∧
    S^k * ∑ i ∈ range M, g i ≤ b * avg S M f := by
  rw [← avg_shift s,← avg_mul,← avg_mul S M b]
  exact ⟨avg_mono s.pos (fun i ↦ (h i).1),avg_mono s.pos (fun i ↦ (h i).2)⟩

namespace Node
variable {x y z w : Node S M K}

theorem Step.L_bounds (h : Step x y) (s : Scale S M) :
    0.989 ≤ L x y ∧ L x y ≤ 1 := by
  have hh := avg_bounds s 1 (fun i ↦ wtR S i ^ 2) (l1 x y) (1/1.01) 1 (by
    intro i
    have hr := s.rad_pos i
    have hp := s.wt_pos i
    have he : S^2*l1 x y i = wtR S i ^ 2 * (rad S i ^ 2*l1 x y i) := by
      unfold wtR; field_simp
    rw [show 1+1=2 from rfl,he,mul_comm (1/1.01),mul_comm 1]
    exact ⟨mul_le_mul_of_nonneg_left (h.first s i).1 (sq_nonneg _),
      mul_le_mul_of_nonneg_left (h.first s i).2 (sq_nonneg _)⟩)
  unfold L
  rw [pow_one] at hh
  constructor <;> linarith [s.h2]

theorem Step.base_bounds (h : Step x y) (s : Scale S M) :
    0 ≤ avg S M (wtR S) - base x y ∧ avg S M (wtR S) - base x y ≤ 0.0373 := by
  have hlo := avg_mono (M := M) s.pos (f := fun _ ↦ 0) (fun i ↦ (h.correction s i).1)
  have hhi := avg_mono (M := M) s.pos (fun i ↦ (h.correction s i).2)
  have hh : avg S M (fun i ↦ S*(rad S i *l1 x y i)) = base x y := by
    simpa [base] using avg_shift s 0 (fun i ↦ rad S i * l1 x y i)
  rw [avg_sub,hh] at hlo hhi
  rw [avg_add,avg_mul,avg_mul] at hhi
  rw [show avg S M (fun _ ↦ 0) = 0 by simp [avg]] at hlo
  exact ⟨hlo,by linarith [s.h2,s.h3]⟩

theorem Step.slope_bounds (h : Step x y) (s : Scale S M) :
    0.999 * log S ≤ (fd x.z y.z x.B y.B - S)/S ∧
    (fd x.z y.z x.B y.B - S)/S ≤ 1.015 * log S := by
  have hf := h.first_sum s
  have he := abs_le.mp (h.first_err s)
  have ha := abs_le.mp (harmonic_first s.large s.scale)
  have hb := h.base_bounds s
  have hl := h.L_bounds s
  have hu := s.biglog
  let r := (fd x.z y.z x.B y.B - S)/S
  have hm : log S - 0.000002 ≤ r * L x y ∧
      r * L x y ≤ log S + 0.0373 + 0.000002 := by
    unfold r
    constructor <;> linarith
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith [hm.1] : 0 ≤ r*L x y)
    (by linarith [hl.1])
  change 0.999 * log S ≤ r ∧ r ≤ _
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl.2 hr]
  · linarith [mul_le_mul_of_nonneg_left hl.1 hr]

theorem Step.q_bounds (h : Step x y) (s : Scale S M) (i : ℕ) :
    0.999 * lens S (log S) i ≤ q x y i / rad S i ∧
    q x y i / rad S i ≤ 1.015 * lens S (log S) i := by
  have hr := s.rad_pos i
  have hs := s.pos
  have hw := s.wt_pos i
  have he : q x y i / rad S i = 1 + ((fd x.z y.z x.B y.B - S)/S)*wtR S i := by
    unfold q wtR
    field_simp
    unfold rad
    ring
  rw [he]
  unfold lens
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (h.slope_bounds s).1 hw.le]
  · linarith only [mul_le_mul_of_nonneg_right (h.slope_bounds s).2 hw.le]

theorem Step.q_pos (h : Step x y) (s : Scale S M) (i : ℕ) :
    0 < q x y i / rad S i :=
  (mul_pos (by norm_num) (s.lens_pos i)).trans_le (h.q_bounds s i).1

end Node
end
end FactorialPairs
end

-- Higher
section
/-! A108068. The sign and size of the third divided difference. -/
namespace FactorialPairs
noncomputable section
open Finset Real

private theorem pack1 {a b t x y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (ht : a ≤ t ∧ t ≤ b) (hx : 0.999*y ≤ x ∧ x ≤ 1.015*y) :
    (a*0.999)*y ≤ t*x ∧ t*x ≤ (b*1.015)*y := by
  rw [mul_assoc a,mul_assoc b]
  exact ⟨mul_le_mul ht.1 hx.1 (by positivity) (ha.trans ht.1),
    mul_le_mul ht.2 hx.2 ((show 0 ≤ 0.999*y by positivity).trans hx.1)
      ((ha.trans ht.1).trans ht.2)⟩

private theorem pack2 {a b t x y v : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (ht : a ≤ t ∧ t ≤ b) (hx : 0.999*y ≤ x ∧ x ≤ 1.015*y)
    (hv : 0.999*y ≤ v ∧ v ≤ 1.015*y) :
    (a*0.999^2)*y^2 ≤ t*x*v ∧ t*x*v ≤ (b*1.015^2)*y^2 := by
  have hm := pack1 ha hy ht hx
  have hh := pack1 (show 0 ≤ a*0.999*y by positivity) hy hm hv
  constructor <;> linarith only [hh]

private theorem pack3 {a b t x y v w : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (ht : a ≤ t ∧ t ≤ b) (hx : 0.999*y ≤ x ∧ x ≤ 1.015*y)
    (hv : 0.999*y ≤ v ∧ v ≤ 1.015*y) (hw : 0.999*y ≤ w ∧ w ≤ 1.015*y) :
    (a*0.999^3)*y^3 ≤ t*x*v*w ∧ t*x*v*w ≤ (b*1.015^3)*y^3 := by
  have hm := pack2 ha hy ht hx hv
  have hh := pack1 (show 0 ≤ a*0.999^2*y^2 by positivity) hy hm hw
  constructor <;> linarith only [hh]

private theorem pack_wt {a b t x y : ℝ} (hy : 0 ≤ y)
    (h : a*x ≤ t ∧ t ≤ b*x) :
    a*(y*x) ≤ y*t ∧ y*t ≤ b*(y*x) := by
  rw [mul_left_comm a,mul_left_comm b]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hy,mul_le_mul_of_nonneg_left h.2 hy⟩

namespace Node
variable {S K : ℝ} {M : ℕ} {x y z w v u : Node S M K}

theorem Step.A2_bounds (h : Step x y) (j : Step y z) (s : Scale S M) :
    (0.9998 * 0.999^2 / 1.01^2) * (polyA (log S)/2) ≤ A2 x y z ∧
    A2 x y z ≤ 1.015^2 * (polyA (log S)/2) := by
  have hh := avg_bounds s 1 (fun i ↦ wtR S i ^ 2 * lens S (log S) i ^ 2)
    (fun i ↦ l2 x y z i * q x y i * q y z i)
    (1/(2*1.01^2)*0.999^2) (1/2*1.015^2) (by
      intro i
      have hr := s.rad_pos i
      have hm := pack2 (by norm_num) (s.lens_pos i).le (h.second j s i)
        (h.q_bounds s i) (j.q_bounds s i)
      rw [show S^(1+1)*(l2 x y z i * q x y i * q y z i) =
        wtR S i ^ 2 * (rad S i ^ 4 * l2 x y z i * (q x y i/rad S i) * (q y z i/rad S i))
        by unfold wtR; field_simp; ring]
      exact pack_wt (sq_nonneg _) hm)
  rw [pow_one] at hh
  unfold A2
  constructor <;> linarith only [hh,s.momentA s.log_pos.le]

theorem Step.Q2_bounds (h : Step x y) (j : Step y z) (s : Scale S M) :
    0.977 * polyA (log S)/2 ≤ Q2 x y z ∧ Q2 x y z ≤ 1.042 * polyA (log S)/2 := by
  have ha := h.A2_bounds j s
  have he := abs_le.mp (h.second_err j s)
  have hl := (h.trans j).L_bounds s
  have hp : 1 ≤ polyA (log S) := by unfold polyA; nlinarith [s.log_pos]
  have hq : 0 ≤ Q2 x y z :=
    nonneg_of_mul_nonneg_left (by linarith : 0 ≤ Q2 x y z * L x z) (by linarith)
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl.2 hq]
  · linarith [mul_le_mul_of_nonneg_left hl.1 hq]

theorem Step.D2_bounds (h : Step x y) (j : Step y z) (k : Step u v) (s : Scale S M) :
    0.979 * polyD (log S)/2 ≤ D2 x y z u v ∧ D2 x y z u v ≤ 1.015 * polyD (log S)/2 := by
  have hh := avg_bounds s 2 (fun i ↦ wtR S i ^ 3 * lens S (log S) i)
    (fun i ↦ l2 x y z i * q u v i)
    (1/(2*1.01^2)*0.999) (1/2*1.015) (by
      intro i
      have hr := s.rad_pos i
      have hm := pack1 (by norm_num) (s.lens_pos i).le (h.second j s i) (k.q_bounds s i)
      rw [show S^(2+1)*(l2 x y z i * q u v i) =
        wtR S i ^ 3 * (rad S i ^ 4 * l2 x y z i * (q u v i/rad S i))
        by unfold wtR; field_simp; ring]
      exact pack_wt (pow_nonneg (s.wt_pos _).le 3) hm)
  have hp : 0 ≤ polyD (log S) := by unfold polyD; linarith [s.log_pos]
  unfold D2
  constructor <;> linarith only [hh,hp,s.momentD s.log_pos.le]

theorem Step.P3_bounds (h : Step x y) (j : Step y z) (k : Step z w) (s : Scale S M) :
    0.966 * polyP (log S) ≤ P3 x y z w ∧ P3 x y z w ≤ 1.015^3 * polyP (log S) := by
  have hh := avg_bounds s 2 (fun i ↦ wtR S i ^ 3 * lens S (log S) i ^ 3)
    (fun i ↦ l3 x y z w i * q x y i * q y z i * q z w i)
    (1/(3*1.01^3)*0.999^3) (1/3*1.015^3) (by
      intro i
      have hr := s.rad_pos i
      have hm := pack3 (by norm_num) (s.lens_pos i).le (h.third j k s i)
        (h.q_bounds s i) (j.q_bounds s i) (k.q_bounds s i)
      rw [show S^(2+1)*(l3 x y z w i * q x y i * q y z i * q z w i) =
        wtR S i ^ 3 * (rad S i ^ 6 * l3 x y z w i * (q x y i/rad S i) *
          (q y z i/rad S i) * (q z w i/rad S i))
        by unfold wtR; field_simp; ring]
      exact pack_wt (pow_nonneg (s.wt_pos _).le 3) hm)
  have hp : 0 ≤ polyP (log S) := by have := s.log_pos; unfold polyP; positivity
  unfold P3
  constructor <;> linarith only [hh,hp,s.momentP s.log_pos.le]

private theorem DQ_bounds {a b u : ℝ} (hu : 0 < u)
    (ha : 0.979 * polyD u/2 ≤ a ∧ a ≤ 1.015 * polyD u/2)
    (hb : 0.977 * polyA u/2 ≤ b ∧ b ≤ 1.042 * polyA u/2) :
    0.977*0.979*polyN u/2 ≤ a*b ∧ a*b ≤ 1.042*1.015*polyN u/2 := by
  have h₁ : 0 < polyA u := by unfold polyA; positivity
  have h₂ : 0 < polyD u := by unfold polyD; positivity
  have h₃ : 0 ≤ a := by linarith
  have h₄ : 0 ≤ b := by linarith
  have hlo := mul_le_mul ha.1 hb.1 (by positivity) h₃
  have hhi := mul_le_mul ha.2 hb.2 h₄ (by positivity)
  unfold polyN
  constructor <;> linarith only [hlo,hhi]

theorem Step.Q3_bounds (h : Step x y) (j : Step y z) (k : Step z w) (s : Scale S M) :
    Q3 x y z w < 0 ∧ -Q3 x y z w < 0.020*(log S)^3/S := by
  have h₁ := DQ_bounds s.log_pos (h.D2_bounds (j.trans k) h s) (j.Q2_bounds k s)
  have h₂ := DQ_bounds s.log_pos ((h.trans j).D2_bounds k k s) (h.Q2_bounds j s)
  have h₃ := h.P3_bounds j k s
  have h₄ := abs_le.mp (h.third_err j k s)
  apply cubic_control s.biglog s.pos (((h.trans j).trans k).L_bounds s).1 <;>
    linarith only [h₁,h₂,h₃,h₄]

end Node
end
end FactorialPairs
end

-- FactorNodes
section
/-! A108068. Exact finite logarithmic sums for a factorial pair. -/
namespace FactorialPairs
noncomputable section
open Finset Real

def logFac (n : ℕ) := log (n.factorial : ℝ)

def logShort (a m : ℕ) := ∑ i ∈ range m, log (rad a i)

theorem logShort_eq (a m : ℕ) : logShort a m = logFac (a+m) - logFac a := by
  induction m with
  | zero => simp [logShort]
  | succ m ih =>
    have h₁ : (0:ℝ) < (a+m).factorial := by exact_mod_cast Nat.factorial_pos _
    unfold logShort at ih ⊢
    rw [sum_range_succ, ih]
    unfold logFac
    rw [← Nat.add_assoc,Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) h₁.ne']
    simp only [rad,Nat.cast_add,Nat.cast_one]
    ring

def tail (M a : ℕ) := logShort M a - a * log M

theorem logShort_swap (a M : ℕ) :
    logShort a M = logFac M - logFac a + a*log M + tail M a := by
  unfold tail
  rw [logShort_eq,logShort_eq,Nat.add_comm a M]
  ring

theorem tail_bound {M : ℕ} (hm : 0 < (M:ℝ)) (a : ℕ) :
    0 ≤ tail M a ∧ tail M a ≤ (a:ℝ)^2/M := by
  have he : tail M a = ∑ i ∈ range a, (log (rad M i)-log M) := by
    unfold tail logShort
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [he]
  constructor
  · apply sum_nonneg
    intro i _
    exact sub_nonneg.mpr (log_le_log hm (by unfold rad; linarith [Nat.cast_nonneg (α:=ℝ) i]))
  · calc
      _ ≤ ∑ _i ∈ range a, (a:ℝ)/M := by
        refine sum_le_sum (fun i hi ↦ ?_)
        have h₁ : (i:ℝ)+1 ≤ a := by exact_mod_cast (mem_range.mp hi)
        have hr : 0 < rad M i := by unfold rad; positivity
        have hh := log_le_sub_one_of_pos (div_pos hr hm)
        rw [Real.log_div hr.ne' hm.ne'] at hh
        apply hh.trans
        rw [sub_le_iff_le_add, ← div_self hm.ne', ← add_div]
        apply div_le_div_of_nonneg_right _ hm.le
        unfold rad
        linarith
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

def cutoff (c : ℕ) := 100000000 * c^4

theorem cutoff_eq (c : ℕ) : (cutoff c : ℝ) = 100000000*(c:ℝ)^4 := by
  simp [cutoff]

theorem cutoff_large {S : ℝ} {c : ℕ} (hs : 1000000 ≤ S) (hc : S ≤ c) :
    S^2 ≤ cutoff c := by
  rw [cutoff_eq]
  have h₁ : 1 ≤ S^2 := by nlinarith
  have h₂ : 1 ≤ (c:ℝ) := by linarith
  have h₃ := pow_le_pow_left₀ (show 0 ≤ S by linarith) hc 2
  have h₄ : (c:ℝ)^2 ≤ (c:ℝ)^4 := pow_le_pow_right₀ h₂ (by decide)
  linarith

theorem tail_small {S : ℝ} {c a b : ℕ} (hs : 0 < S) (hc : S ≤ c)
    (ha : a ≤ c) (hb : b ≤ c) :
    |tail (cutoff c) a + tail (cutoff c) b| ≤ 0.0000001/S^2 := by
  have hcp := hs.trans_le hc
  have hm : 0 < (cutoff c : ℝ) := by rw [cutoff_eq]; positivity
  have h₁ := tail_bound hm a
  have h₂ := tail_bound hm b
  rw [abs_of_nonneg (add_nonneg h₁.1 h₂.1)]
  apply (add_le_add h₁.2 h₂.2).trans
  rw [← add_div,cutoff_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  have ha' : (a:ℝ)^2 ≤ (c:ℝ)^2 := by gcongr
  have hb' : (b:ℝ)^2 ≤ (c:ℝ)^2 := by gcongr
  apply (mul_le_mul (add_le_add ha' hb') (pow_le_pow_left₀ hs.le hc 2)
    (sq_nonneg _) (by positivity)).trans
  nlinarith [show 0 ≤ (c:ℝ)^4 by positivity]

theorem log_expr (a b i : ℕ) :
    log (expr ((a : ℝ)+b) (a*b) i) = log (rad a i) + log (rad b i) := by
  rw [show expr ((a:ℝ)+b) (a*b) i = rad a i * rad b i by unfold expr rad; ring]
  exact Real.log_mul (by unfold rad; positivity) (by unfold rad; positivity)

theorem log_equation {a b n : ℕ} (M : ℕ) (heq : a.factorial*b.factorial = n) :
    (∑ i ∈ range M, log (expr ((a:ℝ)+b) (a*b) i)) =
      (2*logFac M - log n) + ((a:ℝ)+b)*log M + (tail M a + tail M b) := by
  simp only [log_expr,Finset.sum_add_distrib]
  change logShort a M + logShort b M = _
  have he : log n = logFac a + logFac b := by
    have h₁ : 0 < (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
    have h₂ : 0 < (b.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos b
    rw [← heq,Nat.cast_mul]
    exact Real.log_mul h₁.ne' h₂.ne'
  rw [logShort_swap a,logShort_swap b,he]
  ring

structure Fit (S : ℝ) (c a b : ℕ) : Prop where
  a_le : a ≤ c
  b_le : b ≤ c
  zlo : 2*S ≤ (a:ℝ)+b
  zhi : (a:ℝ)+b ≤ 2*S+0.037*S
  blo : S^2 ≤ (a:ℝ)*b
  bhi : (a:ℝ)*b ≤ S^2+0.0006*S^2

def fromPair {S : ℝ} {c a b n : ℕ} (hs : 0 < S) (hc : S ≤ c)
    (h : Fit S c a b) (heq : a.factorial*b.factorial = n) :
    Node S (cutoff c) (2*logFac (cutoff c)-log n) where
  z := (a:ℝ)+b
  B := (a:ℝ)*b
  err := tail (cutoff c) a + tail (cutoff c) b
  zlo := h.zlo
  zhi := h.zhi
  blo := h.blo
  bhi := h.bhi
  error := tail_small hs hc h.a_le h.b_le
  identity := log_equation _ heq

def Integral {S K : ℝ} {M : ℕ} (x : Node S M K) : Prop :=
  ∃ i j : ℤ, x.z = i ∧ x.B = j

theorem fromPair_int {S : ℝ} {c a b n : ℕ} (hs : 0 < S) (hc : S ≤ c)
    (h : Fit S c a b) (heq : a.factorial*b.factorial = n) :
    Integral (fromPair hs hc h heq) :=
  ⟨a+b,a*b,by simp [fromPair],by simp [fromPair]⟩

theorem fromPair_step {S : ℝ} {c a b d e n : ℕ} (hs : 0 < S) (hc : S ≤ c)
    (h : Fit S c a b) (j : Fit S c d e)
    (hx : a.factorial*b.factorial = n) (hy : d.factorial*e.factorial = n)
    (hz : a+b < d+e) (hb : a*b < d*e) :
    Node.Step (fromPair hs hc h hx) (fromPair hs hc j hy) := by
  constructor
  · change (a:ℝ)+b+1 ≤ (d:ℝ)+e
    exact_mod_cast hz
  · change (a:ℝ)*b < (d:ℝ)*e
    exact_mod_cast hb

theorem points_bound {S K D : ℝ} {M : ℕ} {x y z w : Node S M K}
    (s : Scale S M) (hd : 0 < D) (hS : 0.98*D ≤ S)
    (hlog : log S ≤ 1.04*log D)
    (hx : Integral x) (hy : Integral y) (hz : Integral z) (hw : Integral w)
    (h : x.Step y) (j : y.Step z) (k : z.Step w) :
    4000*D < (w.z-x.z)^6 * log D ^ 3 := by
  obtain ⟨i,a,hxi,hxa⟩ := hx
  obtain ⟨l,b,hyl,hyb⟩ := hy
  obtain ⟨m,c,hzm,hzc⟩ := hz
  obtain ⟨r,d,hwr,hwd⟩ := hw
  have hi : i < l := by have hh := h.lt; rw [hxi,hyl] at hh; exact_mod_cast hh
  have hj : l < m := by have hh := j.lt; rw [hyl,hzm] at hh; exact_mod_cast hh
  have hk : m < r := by have hh := k.lt; rw [hzm,hwr] at hh; exact_mod_cast hh
  have ht := h.Q3_bounds j k s
  unfold Node.Q3 at ht
  rw [hxi,hyl,hzm,hwr,hxa,hyb,hzc,hwd] at ht
  rw [hwr,hxi]
  apply large_obstruction i l m r a b c d hi hj hk hd ht.1
  apply ht.2.trans
  rw [div_lt_div_iff₀ s.pos hd]
  have hp : 0 < log D := by linarith [s.biglog]
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.log_pos.le hlog 3) hd.le
  have h₂ := mul_le_mul_of_nonneg_left hS (pow_nonneg hp.le 3)
  have h₃ : 0 < D * log D ^ 3 := by positivity
  linarith only [h₁,h₂,h₃]

end
end FactorialPairs
end

-- Quad
section
/-! The four matched representations and their two basic widths. -/
namespace FactorialPairs
noncomputable section
open Real Finset

structure Quad where
  a : ℕ
  c : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  d : ℕ
  e : ℕ
  ha : 2 ≤ a
  hap : a < p
  hpr : p < r
  hrd : r < d
  hde : d ≤ e
  hes : e < s
  hsq : s < q
  hqc : q < c
  eq1 : a.factorial*c.factorial = p.factorial*q.factorial
  eq2 : p.factorial*q.factorial = r.factorial*s.factorial
  eq3 : r.factorial*s.factorial = d.factorial*e.factorial

theorem pair_inc {a b d e : ℕ} (ha : a < d) (hd : d ≤ e) (he : e < b)
    (heq : a.factorial*b.factorial = d.factorial*e.factorial) :
    a+b < d+e ∧ a*b < d*e := by
  have h := length_strict ha hd he heq
  have hh : d=a+(d-a) := by omega
  have hb : b=e+(b-e) := by omega
  have hp : 0 < e := by omega
  constructor
  · omega
  · calc
      a*b = a*e + a*(b-e) := by rw [← Nat.mul_add,← hb]
      _ < a*e + e*(d-a) := Nat.add_lt_add_left
        ((Nat.mul_le_mul_right _ (ha.trans_le hd).le).trans_lt (Nat.mul_lt_mul_of_pos_left h hp)) _
      _ = d*e := by rw [Nat.mul_comm e,← Nat.add_mul,← hh]

namespace Quad

variable (X : Quad)

def h := X.d-X.a
def t := X.c-X.e
def G := X.h-X.t
def k := Nat.log 2 X.d
def L := X.k+1
def n := X.d.factorial * X.e.factorial

theorem h₁ : X.a+X.c < X.p+X.q ∧ X.a*X.c < X.p*X.q :=
  pair_inc X.hap (by have := X.hpr; have := X.hrd; have := X.hde; have := X.hes
                     have := X.hsq; omega) X.hqc X.eq1

theorem h₂ : X.p+X.q < X.r+X.s ∧ X.p*X.q < X.r*X.s :=
  pair_inc X.hpr (X.hrd.le.trans (X.hde.trans X.hes.le)) X.hsq X.eq2

theorem h₃ : X.r+X.s < X.d+X.e ∧ X.r*X.s < X.d*X.e :=
  pair_inc X.hrd X.hde X.hes X.eq3

theorem eq : X.a.factorial*X.c.factorial = X.d.factorial*X.e.factorial :=
  X.eq1.trans (X.eq2.trans X.eq3)

theorem had : X.a < X.d := (X.hap.trans X.hpr).trans X.hrd
theorem hec : X.e < X.c := (X.hes.trans X.hsq).trans X.hqc
theorem t_ge : 3 ≤ X.t := by
  unfold t; have := X.hes; have := X.hsq; have := X.hqc; omega

theorem Gh : X.t+X.G = X.h := by
  have := X.h₁.1; have := X.h₂.1; have := X.h₃.1
  unfold G h t; have := X.hec; omega

theorem G_ge : 3 ≤ X.G := by
  have := X.h₁.1; have := X.h₂.1; have := X.h₃.1
  unfold G h t; have := X.hec; omega

theorem ha2 : X.h+2 ≤ X.d := by unfold h; have := X.had; have := X.ha; omega
theorem d_ge : 8 ≤ X.d := by
  have := X.ha2; have := X.Gh; have := X.G_ge; have := X.t_ge; omega

theorem hpos : 0 < X.h := by have := X.Gh; have := X.G_ge; omega
theorem tpos : 0 < X.t := by have := X.t_ge; omega
theorem tlt : X.t < X.d := by have := X.ha2; have := X.Gh; omega
theorem dpos : 0 < X.d := by have := X.d_ge; omega
theorem Gpos : 0 < X.G := by have := X.G_ge; omega
theorem apos : 0 < X.a := by have := X.ha; omega
theorem epos : 0 < X.e := X.dpos.trans_le X.hde
theorem cpos : 0 < X.c := X.epos.trans X.hec
theorem ac : X.a < X.c := (X.had.trans_le X.hde).trans X.hec
theorem da : X.d = X.a + X.h := by unfold h; have := X.had; omega
theorem ce : X.c = X.e + X.t := by unfold t; have := X.hec; omega
theorem gap : X.d+X.e-(X.a+X.c) = X.G := by
  have := X.Gh; have := X.da; have := X.ce; omega

theorem dLower : 2^X.k ≤ X.d := Nat.pow_log_le_self 2 X.dpos.ne'
theorem dUpper : X.d < 2^X.L := Nat.lt_pow_succ_log_self (by decide) _
theorem k_ge : 3 ≤ X.k := Nat.le_log_of_pow_le (by decide) X.d_ge

theorem peakG : ∃ x, X.e < x ∧ x ≤ X.c ∧ 2^wt (X.G+1) ∣ x :=
  gap_peak X.had.le X.hec
    (show X.t ≤ X.h by have := X.Gh; omega) X.eq

theorem peakH : ∃ x, X.e < x ∧ x ≤ X.c ∧ 2^(wt X.h - wt (X.t-1)) ∣ x :=
  peak X.had.le X.hec X.eq

theorem wG_le (m : ℕ) (hc : X.c < 2^(m+1)) : wt (X.G+1) ≤ m := by
  obtain ⟨x,hx,hc',hp⟩ := X.peakG
  have hh := (Nat.le_of_dvd (show 0 < x by omega) hp).trans_lt (hc'.trans_lt hc)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh)

theorem noP (p : ℕ) (hp : p.Prime) (he : X.e < p) (hc : p ≤ X.c) : False :=
  no_prime X.hde X.eq hp he hc

theorem ratio : X.e < X.d^(2+2*Nat.log 2 (X.t-1)) :=
  two_segment_ratio X.hap (X.hpr.trans X.hrd) (X.hes.trans X.hsq) X.hqc X.eq1
    (X.eq2.trans X.eq3)

theorem c_lt {m : ℕ} (he : X.e < 2^m) : X.c < 2^(m+1) := by
  rw [pow_succ]
  have := X.ce; have := X.tlt; have := X.hde; omega

theorem e_up {m : ℕ} (hm : X.L*X.h ≤ m*X.t) : X.e < 2^m := by
  have hl : (X.e+1)^X.t ≤ X.d^X.h := lower_power X.had.le X.hec.le X.eq
  have h : X.d^X.h ≤ (2^m)^X.t := by
    apply (Nat.pow_le_pow_left X.dUpper.le _).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hm
  by_contra! h'
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h') X.tpos.ne').not_ge (hl.trans h)

theorem width (m : ℕ) (he : X.e < 2^m) : X.G ≤ X.L+m := by
  have hu : X.h ≤ X.t+X.L+m :=
    binary_width X.had X.hec X.dUpper (X.c_lt he) X.eq
  have := X.Gh
  omega

theorem width_mul : X.G*X.t ≤ X.L*X.t + X.L*X.h := by
  let m := (X.L*X.h + X.t-1)/X.t
  have hm : X.L*X.h ≤ m*X.t := by
    have hh := Nat.lt_mul_div_succ (X.L*X.h + X.t-1) X.tpos
    change X.L*X.h + X.t-1 < X.t*(m+1) at hh
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm X.t] at hh
    omega
  have ha := X.e_up hm
  obtain ⟨x,hx,hc',hp⟩ := X.peakG
  have hh := X.wG_le m (X.c_lt ha)
  have hg : X.G+1 < 2^X.L := by have := X.dUpper; have := X.ha2; have := X.Gh; omega
  have hw := wt_lower X.L (X.G+1) hg
  have hh' : X.G+1 ≤ X.L+m := by omega
  have ht := Nat.mul_le_mul_right X.t hh'
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at ht
  have hd : m*X.t ≤ X.L*X.h + X.t-1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  omega

end Quad
end
end FactorialPairs
end

-- Slopes
section
/-! A108068. The slope separation and quadratic spread inequalities. -/
namespace FactorialPairs
noncomputable section

open Real Finset

theorem log_diff_le {x y z : ℝ} (hx : 0 < x) (hy : x ≤ y) (hz : z ≤ x) :
    z*(log y - log x) ≤ y-x := by
  have hp := hx.trans_le hy
  have h := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne', ← div_self hx.ne', ← sub_div] at h
  apply (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (log_le_log hx hy))).trans
  rw [mul_comm]
  exact (le_div_iff₀ hx).mp h

theorem logShort_upper (a n : ℕ) {D : ℝ} (hd : 0 < D) :
    2*D*(logShort a n - n*log D) ≤ (n:ℝ)*(2*(a-D)+n+1) := by
  induction n with
  | zero => simp [logShort]
  | succ n ih =>
    have hp : 0 < rad a n := by unfold rad; positivity
    have hl := log_le_sub_one_of_pos (div_pos hp hd)
    rw [Real.log_div hp.ne' hd.ne'] at hl
    have hh : D*(log (rad a n)-log D) ≤ rad a n - D := by
      have he := mul_le_mul_of_nonneg_left hl hd.le
      rw [mul_sub D (rad a n / D),mul_div_cancel₀ _ hd.ne',mul_one] at he
      exact he
    unfold logShort at *
    rw [sum_range_succ,Nat.cast_succ]
    unfold rad at *
    linarith

theorem power_other {a c d e : ℕ} (ha : a ≤ d) (ht : e ≤ c)
    (heq : a.factorial*c.factorial = d.factorial*e.factorial) :
    (a+1)^(d-a) ≤ c^(c-e) := by
  have h := Nat.pow_sub_le_descFactorial d (d-a)
  rw [show d+1-(d-a)=a+1 by omega, matched ha ht heq] at h
  exact h.trans (Nat.descFactorial_le_pow _ _)

theorem gap_cross {p q i j k l : ℕ} (hi : 0 < i) (_hj : 0 < j) (hk : 0 < k)
    (h₁ : (q+1)^j ≤ p^i) (h₂ : (p+1)^k ≤ q^l) :
    j*k < l*i := by
  have h₃ := Nat.pow_le_pow_left h₁ k
  have h₄ := Nat.pow_le_pow_left h₂ i
  have h₅ := Nat.pow_lt_pow_left (Nat.lt_succ_self p) (Nat.mul_pos hi hk).ne'
  rw [← pow_mul,← pow_mul] at h₃ h₄
  rw [Nat.mul_comm k i] at h₄
  have h₆ := (h₃.trans_lt h₅).trans_le h₄
  have h₇ := h₆.trans_le (Nat.pow_le_pow_left (Nat.le_succ q) _)
  by_contra! h
  exact h₇.not_ge (Nat.pow_le_pow_right (by omega) h)

theorem slope_gap {i j k l : ℕ} (hi : 0 < i) (hk : 0 < k) (h : j*k < l*i) :
    1/((i:ℝ)*k) ≤ (l:ℝ)/k - (j:ℝ)/i := by
  have hh : (j:ℝ)*k+1 ≤ (l:ℝ)*i := by exact_mod_cast h
  have hp : 0 < (i:ℝ) := by positivity
  have hq : 0 < (k:ℝ) := by positivity
  field_simp
  linarith

theorem reciprocals {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    16/(x+y+z)^2 ≤ 1/(x*y) + 1/(y*z) := by
  have h₁ := mul_le_mul_of_nonneg_left (sq_nonneg (x+z-y)) (show 0 ≤ x+z by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (sq_nonneg (x-z)) hy.le
  field_simp
  linarith only [h₁,h₂]

theorem log_pow_mono {x y a b : ℕ} (hx : 0 < x) (h : x^a ≤ y^b) :
    (a:ℝ)*log x ≤ (b:ℝ)*log y := by
  rw [← Real.log_pow,← Real.log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

namespace Quad
variable (X : Quad)

theorem log_upper :
    (X.t:ℝ)*log ((X.e:ℝ)+1) ≤ (X.h:ℝ)*log X.d := by
  simpa [h,t] using log_pow_mono (Nat.succ_pos X.e) (lower_power X.had.le X.hec.le X.eq)

theorem log_lower :
    (X.h:ℝ)*log ((X.a:ℝ)+1) ≤ (X.t:ℝ)*log X.c := by
  simpa [h,t] using log_pow_mono (Nat.succ_pos X.a) (power_other X.had.le X.hec.le X.eq)

theorem rel : (X.e:ℝ) < X.d * exp ((X.G:ℝ)*log X.d/X.t) := by
  have he : 0 < (X.e:ℝ) := by exact_mod_cast X.epos
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have ht : 0 < (X.t:ℝ) := by exact_mod_cast X.tpos
  have hg : (X.t:ℝ)+X.G=X.h := by exact_mod_cast X.Gh
  have hh := (mul_lt_mul_of_pos_left (Real.log_lt_log he
    (show (X.e:ℝ) < X.e+1 by linarith)) ht).trans_le X.log_upper
  have hl : log X.e < log X.d + X.G*log X.d/X.t := by
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ ht]
    rw [← hg] at hh
    linarith
  simpa [Real.exp_add,Real.exp_log he,Real.exp_log hd] using Real.exp_lt_exp.mpr hl

theorem spread :
    (X.h:ℝ)*(X.h-1:ℝ) ≤ 2*X.d*X.G*log X.d := by
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have ha : 0 < (X.a:ℝ) := by exact_mod_cast X.apos
  have he : 0 < (X.e:ℝ) := by exact_mod_cast X.epos
  have ht : (X.t:ℝ)*log X.d ≤ logShort X.e X.t := by
    unfold logShort
    calc
      _ = ∑ _i ∈ range X.t, log (X.d:ℝ) := by rw [sum_const,card_range,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        apply log_le_log hd
        have hd' : (X.d:ℝ) ≤ X.e := by exact_mod_cast X.hde
        unfold rad
        linarith [Nat.cast_nonneg (α:=ℝ) i]
  have heq : logShort X.e X.t = logShort X.a X.h := by
    rw [logShort_eq,logShort_eq,← X.da,← X.ce]
    have h := congrArg (fun n : ℕ ↦ log n) X.eq
    have hp (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [Nat.cast_mul,Real.log_mul (hp _) (hp _)] at h
    unfold logFac
    linarith
  rw [heq] at ht
  have hu := logShort_upper X.a X.h hd
  have hg : (X.t:ℝ)+X.G=X.h := by exact_mod_cast X.Gh
  have hd' : (X.d:ℝ) = X.a+X.h := by exact_mod_cast X.da
  have hh := mul_le_mul_of_nonneg_left ht hd.le
  rw [hd'] at hu hh ⊢
  rw [← hg] at hu hh ⊢
  linarith only [hu,hh]

theorem slopes :
    (X.h:ℝ)^3 ≥ 8*((X.a:ℝ)+1)*log ((X.e:ℝ)+1) := by
  let i := X.p-X.a
  let j := X.c-X.q
  let k := X.r-X.p
  let l := X.q-X.s
  let m := X.d-X.r
  let n := X.s-X.e
  have hi : 0 < i := Nat.sub_pos_of_lt X.hap
  have hj : 0 < j := Nat.sub_pos_of_lt X.hqc
  have hk : 0 < k := Nat.sub_pos_of_lt X.hpr
  have hl : 0 < l := Nat.sub_pos_of_lt X.hsq
  have hm : 0 < m := Nat.sub_pos_of_lt X.hrd
  have hn : 0 < n := Nat.sub_pos_of_lt X.hes
  have hh : (X.h:ℝ) = (i:ℝ)+k+m := by
    have H : X.h=i+k+m := by
      unfold h i k m; have := X.hap; have := X.hpr; have := X.hrd; omega
    exact_mod_cast H
  have h₁ : j*k < l*i := gap_cross hi hj hk (lower_power X.hap.le X.hqc.le X.eq1)
    (power_other X.hpr.le X.hsq.le X.eq2)
  have h₂ : l*m < n*k := gap_cross hk hl hm (lower_power X.hpr.le X.hsq.le X.eq2)
    (power_other X.hrd.le X.hes.le X.eq3)
  have h₃ : (16:ℝ)/X.h^2 ≤ (n:ℝ)/m - (j:ℝ)/i := by
    rw [hh]
    apply (reciprocals (x := i) (y := k) (z := m) (by positivity)
      (by positivity) (by positivity)).trans
    linarith only [slope_gap hi hk h₁,slope_gap hk hm h₂]
  have h₄ : (j:ℝ)/i ≤ 1 := by
    have hj' : j < i := length_strict X.hap
      ((X.hpr.trans X.hrd).le.trans (X.hde.trans (X.hes.trans X.hsq).le)) X.hqc X.eq1
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hj'.le)
  have h₅ : log ((X.a:ℝ)+1) ≤ (j:ℝ)/i * log X.c := by
    have h : (i:ℝ)*log ((X.a:ℝ)+1) ≤ (j:ℝ)*log X.c := by
      simpa [i,j] using log_pow_mono (Nat.succ_pos X.a) (power_other X.hap.le X.hqc.le X.eq1)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  have h₆ : (n:ℝ)/m * log ((X.e:ℝ)+1) ≤ log X.d := by
    have h : (n:ℝ)*log ((X.e:ℝ)+1) ≤ (m:ℝ)*log X.d := by
      simpa [m,n] using log_pow_mono (Nat.succ_pos X.e) (lower_power X.hrd.le X.hes.le X.eq3)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hac : (X.a:ℝ)+1 ≤ X.d := by exact_mod_cast X.had
  have hec : (X.e:ℝ)+1 ≤ X.c := by exact_mod_cast X.hec
  have hae : (X.a:ℝ)+1 ≤ X.e+1 := by exact_mod_cast Nat.succ_le_succ (X.had.le.trans X.hde)
  have h₇ := mul_le_mul_of_nonneg_right h₄
    (sub_nonneg.mpr (Real.log_le_log (by positivity) hec))
  have h₈ := mul_le_mul_of_nonneg_right h₃
    (Real.log_nonneg (show (1:ℝ) ≤ X.e+1 by simp))
  have h₉ : (16:ℝ)/X.h^2 * log ((X.e:ℝ)+1) ≤
      (log X.d-log ((X.a:ℝ)+1)) + (log X.c-log ((X.e:ℝ)+1)) := by
    linarith only [h₅,h₆,h₇,h₈]
  have ha := log_diff_le (by positivity) hac le_rfl
  have hb := log_diff_le (by positivity) hec hae
  have hd : (X.d:ℝ) = X.a+X.h := by exact_mod_cast X.da
  have hc : (X.c:ℝ) = X.e+X.t := by exact_mod_cast X.ce
  have ht : (X.t:ℝ) ≤ X.h := by exact_mod_cast (show X.t ≤ X.h by have := X.Gh; omega)
  have h₁₀ := mul_le_mul_of_nonneg_left h₉ (show 0 ≤ (X.a:ℝ)+1 by positivity)
  have h₁₁ : ((X.a:ℝ)+1)*((16:ℝ)/X.h^2 * log ((X.e:ℝ)+1)) ≤ 2*X.h := by
    linarith only [h₁₀,ha,hb,hd,hc,ht]
  have hp : 0 < (X.h:ℝ) := by exact_mod_cast X.hpos
  field_simp at h₁₁
  linarith only [h₁₁]

end Quad
end
end FactorialPairs
end

-- Geometry
section
/-! A108068. Quantitative geometry near the diagonal. -/
namespace FactorialPairs
noncomputable section
open Real

theorem log_reverse {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(log x-log y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have he := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne',mul_one] at he
  linarith

theorem exp_small : exp 0.33 < 1.4 := by
  have h := log_reverse (x:=(1.005:ℝ)) (y:=1) (by norm_num) (by norm_num)
  rw [log_one] at h
  have h₁ := Real.log_le_log (show 0 < (1.005:ℝ)^67 by positivity)
    (show (1.005:ℝ)^67 ≤ 1.4 by norm_num)
  rw [log_pow] at h₁
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  norm_num at h₁
  linarith

theorem exp_medium : exp 1.05 < 3 := by
  have h := log_reverse (x:=(1.025:ℝ)) (y:=1) (by norm_num) (by norm_num)
  rw [log_one] at h
  have h₁ := Real.log_le_log (show 0 < (1.025:ℝ)^44 by positivity)
    (show (1.025:ℝ)^44 ≤ 3 by norm_num)
  rw [log_pow] at h₁
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  norm_num at h₁
  linarith

namespace Quad

variable (X : Quad)

theorem log_d_upper : log X.d ≤ 0.70 * X.L := by
  have h : (X.d:ℝ) ≤ 2^X.L := by exact_mod_cast X.dUpper.le
  have hp : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have hh := Real.log_le_log hp h
  rw [Real.log_pow] at hh
  nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α:=ℝ) X.L]

theorem log_d_lower : 0.69 * X.k ≤ log X.d := by
  have h : (2:ℝ)^X.k ≤ X.d := by exact_mod_cast X.dLower
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) X.k]

theorem log_rel : (X.t:ℝ)*(log X.e - log X.d) ≤ X.G * log X.d := by
  have he : 0 < (X.e:ℝ) := by exact_mod_cast X.epos
  have ht : 0 < (X.t:ℝ) := by exact_mod_cast X.tpos
  have hg : (X.t:ℝ)+X.G=X.h := by exact_mod_cast X.Gh
  have hh := (mul_lt_mul_of_pos_left (Real.log_lt_log he
    (show (X.e:ℝ) < X.e+1 by linarith)) ht).trans_le X.log_upper
  rw [← hg] at hh
  linarith

structure Near (X : Quad) : Prop where
  kbig : 20 ≤ X.k
  first : (X.G:ℝ)*log X.d ≤ 0.33*X.t
  second : (X.G:ℝ)*log X.d ≤ 0.00015*X.d

def S := Real.sqrt ((X.a:ℝ)*X.c)

theorem S_sq : X.S^2 = (X.a:ℝ)*X.c := Real.sq_sqrt (by positivity)
theorem S_pos : 0 < X.S := Real.sqrt_pos.mpr (mul_pos
  (by exact_mod_cast X.apos) (by exact_mod_cast X.cpos))
theorem S_low : (X.a:ℝ) ≤ X.S := by
  have h : (X.a:ℝ) ≤ X.c := by exact_mod_cast X.ac.le
  nlinarith [X.S_sq,X.S_pos,Nat.cast_nonneg (α:=ℝ) X.a]
theorem S_high : X.S ≤ X.c := by
  have h : (X.a:ℝ) ≤ X.c := by exact_mod_cast X.ac.le
  nlinarith [X.S_sq,X.S_pos,Nat.cast_nonneg (α:=ℝ) X.c]

namespace Near
variable {X : Quad} (h : Near X)
include h

theorem d_large : 1048576 ≤ (X.d:ℝ) := by
  have hi := (Nat.pow_le_pow_right (show 0 < 2 by decide) h.kbig).trans X.dLower
  exact_mod_cast hi

theorem log_d : 13.8 ≤ log X.d := by
  have hh : (20:ℝ) ≤ X.k := by exact_mod_cast h.kbig
  linarith [X.log_d_lower]

theorem e_small : (X.e:ℝ) ≤ 1.4*X.d := by
  have ht : 0 < (X.t:ℝ) := by exact_mod_cast X.tpos
  have hh := ((Real.exp_le_exp.mpr ((div_le_iff₀ ht).mpr h.first)).trans exp_small.le)
  rw [mul_comm]
  exact X.rel.le.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem h_small : (X.h:ℝ) ≤ 0.02*X.d := by
  have hs := mul_le_mul_of_nonneg_left h.second (show 0 ≤ (X.d:ℝ) by positivity)
  have hd := h.d_large
  have hh := X.spread
  by_contra! hn
  have hz : (0.02*X.d : ℝ)*(0.02*X.d-1) ≤ (X.h:ℝ)*(X.h-1:ℝ) :=
    mul_le_mul hn.le (by linarith) (by linarith) (by positivity)
  nlinarith

theorem a_large : 0.98*(X.d:ℝ) ≤ X.a := by
  have he : (X.d:ℝ) = X.a+X.h := by exact_mod_cast X.da
  linarith [h.h_small]

theorem c_small : (X.c:ℝ) ≤ 1.42*X.d := by
  have he : (X.c:ℝ) = X.e+X.t := by exact_mod_cast X.ce
  have ht : (X.t:ℝ) ≤ X.h := by exact_mod_cast (show X.t ≤ X.h by have := X.Gh; omega)
  linarith [h.e_small,h.h_small]

theorem s_large : 0.98*(X.d:ℝ) ≤ X.S := h.a_large.trans X.S_low

theorem scale : Scale X.S (cutoff X.c) := by
  have ha : 1000000 ≤ X.S := by linarith [h.d_large,h.s_large]
  have hb : (2:ℝ)^19 ≤ X.S := by norm_num; linarith
  have hc := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hc
  norm_num at hc
  exact ⟨ha,cutoff_large ha X.S_high, by linarith [Real.log_two_gt_d9]⟩

theorem log_S : log X.S ≤ 1.04*log X.d := by
  have hd : 0 < (X.d:ℝ) := by linarith [h.d_large]
  have hu := Real.log_le_sub_one_of_pos (div_pos X.S_pos hd)
  rw [Real.log_div X.S_pos.ne' hd.ne'] at hu
  have hl : X.S/X.d ≤ (1.42:ℝ) := (div_le_iff₀ hd).mpr (X.S_high.trans h.c_small)
  linarith [h.log_d]

theorem G_small : (X.G:ℝ) ≤ 0.000012*X.d := by
  have hl := mul_le_mul_of_nonneg_left h.log_d (show 0 ≤ (X.G:ℝ) by positivity)
  linarith [h.second,Nat.cast_nonneg (α:=ℝ) X.d]

theorem z_small : (X.d:ℝ)+X.e ≤ 2*X.S+0.037*X.S := by
  have h₁ : (X.c:ℝ)-X.a ≤ 0.45*X.a := by linarith [h.c_small,h.a_large,h.d_large]
  have h₂ : (X.c:ℝ)-X.a ≤ 0.311*X.c := by linarith [h.c_small,h.a_large,h.d_large]
  have h₃ : (X.a:ℝ) ≤ X.c := by exact_mod_cast X.ac.le
  have h₄ := mul_le_mul h₁ h₂ (sub_nonneg.mpr h₃) (by positivity)
  have h₅ : ((X.a:ℝ)+X.c)^2 ≤ (2.035*X.S)^2 := by
    nlinarith only [h₄,X.S_sq,sq_nonneg X.S]
  have h₆ : (X.a:ℝ)+X.c ≤ 2.035*X.S := by nlinarith [X.S_pos]
  have hg : (X.d:ℝ)+X.e = X.a+X.c+X.G := by
    exact_mod_cast (show X.d+X.e = X.a+X.c+X.G by
      have := X.da; have := X.ce; have := X.Gh; omega)
  linarith [h.G_small,h.s_large,h.d_large]

theorem z_large : 2*X.S ≤ (X.a:ℝ)+X.c := by
  nlinarith [X.S_sq,sq_nonneg ((X.a:ℝ)-X.c),X.S_pos,
    Nat.cast_nonneg (α:=ℝ) X.a,Nat.cast_nonneg (α:=ℝ) X.c]

theorem B_small : (X.d:ℝ)*X.e ≤ X.S^2+0.0006*X.S^2 := by
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have he : 0 < (X.e:ℝ) := by exact_mod_cast X.epos
  have ht : (X.t:ℝ) ≤ X.h := by exact_mod_cast (show X.t ≤ X.h by have := X.Gh; omega)
  have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ (X.h:ℝ) by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (log_reverse he hd) (show 0 ≤ (X.t:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (X.log_rel.trans h.second) he.le
  have h₃ := mul_le_mul_of_nonneg_left h.e_small hd.le
  have h₄ := mul_le_mul_of_nonneg_right h.G_small he.le
  have h₅ := mul_le_mul_of_nonneg_left h.second hd.le
  have h₆ := pow_le_pow_left₀ (by positivity) h.s_large 2
  have h₇ : 1048576*(X.d:ℝ) ≤ (X.d:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h.d_large hd.le]
  have id : (X.d:ℝ)*X.e - X.S^2 =
      (X.G:ℝ)*X.e + X.t*((X.e:ℝ)-X.d) + (X.t:ℝ)*X.h := by
    have hc : (X.c:ℝ) = X.e+X.t := by exact_mod_cast X.ce
    have hd' : (X.d:ℝ) = X.a+X.h := by exact_mod_cast X.da
    have hg : (X.h:ℝ) = X.t+X.G := by exact_mod_cast X.Gh.symm
    rw [X.S_sq,hc,hd',hg]
    ring
  linarith only [id,hh,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h.h_small,X.spread,hd]

end Near
end Quad
end
end FactorialPairs
end

-- Diagonal
section
/-! A108068. Connect the four actual factorial points to the determinant. -/
namespace FactorialPairs.Quad
noncomputable section
open Real

namespace Near
variable {X : Quad} (h : Near X)
include h

theorem fits {i j : ℕ} (hi : i ≤ X.c) (hj : j ≤ X.c)
    (lz : X.a+X.c ≤ i+j) (uz : i+j ≤ X.d+X.e)
    (lb : X.a*X.c ≤ i*j) (ub : i*j ≤ X.d*X.e) : Fit X.S X.c i j := by
  refine ⟨hi,hj,h.z_large.trans ?_,le_trans ?_ h.z_small,?_,le_trans ?_ h.B_small⟩
  · exact_mod_cast lz
  · exact_mod_cast uz
  · rw [X.S_sq]; exact_mod_cast lb
  · exact_mod_cast ub

theorem obstruction : 4000*(X.d:ℝ) < (X.G:ℝ)^6 * (log X.d)^3 := by
  have h₁ := X.h₁
  have h₂ := X.h₂
  have h₃ := X.h₃
  have ha := X.ac
  have hd := X.hde
  have hp := X.hpr
  have hr := X.hrd
  have he := X.hes
  have hs := X.hsq
  have hq := X.hqc
  have f₁ : Fit X.S X.c X.a X.c := h.fits ha.le le_rfl le_rfl (by omega) le_rfl (by omega)
  have f₂ : Fit X.S X.c X.p X.q := h.fits (by omega) hq.le h₁.1.le (by omega) h₁.2.le (by omega)
  have f₃ : Fit X.S X.c X.r X.s := h.fits (by omega) (by omega) (by omega) h₃.1.le (by omega) h₃.2.le
  have f₄ : Fit X.S X.c X.d X.e :=
    h.fits (by omega) X.hec.le (by omega) le_rfl (by omega) le_rfl
  have E₁ : X.a.factorial*X.c.factorial = X.n := X.eq
  have E₂ : X.p.factorial*X.q.factorial = X.n := X.eq2.trans X.eq3
  have E₃ : X.r.factorial*X.s.factorial = X.n := X.eq3
  have E₄ : X.d.factorial*X.e.factorial = X.n := rfl
  have u := X.S_pos
  have v := X.S_high
  have hpD : 0 < (X.d:ℝ) := by linarith [h.d_large]
  have result := points_bound h.scale hpD h.s_large h.log_S
    (fromPair_int u v f₁ E₁) (fromPair_int u v f₂ E₂) (fromPair_int u v f₃ E₃)
    (fromPair_int u v f₄ E₄)
    (fromPair_step u v f₁ f₂ E₁ E₂ h₁.1 h₁.2) (fromPair_step u v f₂ f₃ E₂ E₃ h₂.1 h₂.2)
    (fromPair_step u v f₃ f₄ E₃ E₄ h₃.1 h₃.2)
  have hz : (X.G:ℝ) = (X.d:ℝ)+X.e-(X.a+X.c : ℝ) := by
    rw [← X.gap,Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hz]
  exact result

theorem dyadic : 4000000*2^X.k < X.G^6*(7*X.k)^3 := by
  have hk : (20:ℝ) ≤ X.k := by exact_mod_cast h.kbig
  have ha : 0 < (2:ℝ)^X.k := by positivity
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have hl : (2:ℝ)^X.k ≤ X.d := by exact_mod_cast X.dLower
  -- Compare the logarithm at d to that at 2^k without differentiating.
  let r := (X.d:ℝ) / 2^X.k - 1
  have hr : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by simpa))
  have hs : r ≤ 1 := by
    have hu : (X.d:ℝ) < 2^(X.k+1) := by exact_mod_cast X.dUpper
    rw [pow_succ] at hu
    unfold r
    rw [sub_le_iff_le_add,div_le_iff₀ ha]
    linarith
  have he : (X.d:ℝ) = (2:ℝ)^X.k * (1+r) := by unfold r; field_simp; ring
  have hb : log X.d ≤ 0.70*X.k + r := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hd ha)
    rw [log_div hd.ne' ha.ne', log_pow] at hlog
    change log X.d - X.k * log 2 ≤ r at hlog
    nlinarith [Real.log_two_lt_d9]
  have hc : log X.d ≤ 0.70*X.k * (1 + r/14) := by nlinarith
  have hd' : (1 + r/14)^3 ≤ 1+r := by
    have h₁ : r^2 ≤ r := by nlinarith
    have h₂ : r^3 ≤ r := by
      nlinarith [mul_le_mul_of_nonneg_left h₁ hr]
    linarith
  have hh : (log X.d)^3 ≤ (0.70*X.k:ℝ)^3 * (1+r) := by
    apply (pow_le_pow_left₀ (by linarith [h.log_d]) hc 3).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)
  have ho := h.obstruction.trans_le (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [he,← mul_assoc,← mul_assoc] at ho
  have hres := lt_of_mul_lt_mul_right ho (show 0 ≤ 1+r by positivity)
  have hfinal : (4000000:ℝ)*2^X.k < (X.G:ℝ)^6*(7*X.k:ℝ)^3 := by linarith
  exact_mod_cast hfinal

end Near
end
end FactorialPairs.Quad
end

-- Dyadic
section
/-! A108068. Reduce the unbounded range to a short list of dyadic bands. -/
namespace FactorialPairs
noncomputable section

private theorem grow {a b p l : ℕ} (hl : 1 ≤ l) (base : a*l^p < b*2^(l-1))
    (rate : (l+1)^p ≤ 2*l^p) {n : ℕ} (hn : l ≤ n) :
    a*n^p < b*2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    have hs : (n+1)*l ≤ (l+1)*n := by nlinarith
    have he := Nat.pow_le_pow_left hs p
    rw [mul_pow,mul_pow] at he
    have ht : (n+1)^p ≤ 2*n^p := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < l^p by positivity)
      exact he.trans ((Nat.mul_le_mul_right _ rate).trans
        (by rw [Nat.mul_right_comm]))
    rw [show n+1-1=n-1+1 by omega,pow_succ 2]
    nlinarith [Nat.mul_le_mul_left a ht]

namespace Quad

open Real

variable (X : Quad)

theorem H_cube (hk : 20 ≤ X.k) : 483 * 2^X.k * X.k ≤ 100 * X.h^3 := by
  have hl : 21 ≤ X.L := by unfold L; omega
  by_cases hh : 8*X.h ≤ X.d
  · have ha : 7*(2:ℝ)^X.k ≤ 8*((X.a:ℝ)+1) := by
      exact_mod_cast (show 7*2^X.k ≤ 8*(X.a+1) by have := X.dLower; have := X.da; omega)
    have hd : (X.d:ℝ) ≤ (X.e:ℝ)+1 := by exact_mod_cast X.hde.trans (Nat.le_succ _)
    have hlog := X.log_d_lower.trans (Real.log_le_log
      (show 0 < (X.d:ℝ) by exact_mod_cast X.dpos) hd)
    have h₁ := mul_le_mul ha hlog (by positivity) (by positivity)
    have h₂ : (483:ℝ) * 2^X.k * X.k ≤ 100*(X.h:ℝ)^3 := by linarith only [h₁,X.slopes]
    exact_mod_cast h₂
  have hd : 2500*X.L < 2^X.k := by
    have h := grow (a:=2500) (b:=1) (p:=1) (l:=21) (by decide) (by decide) (by decide) hl
    simpa [L] using h
  have h₁ : 2500*X.k ≤ X.d^2 := by
    have hp := X.dpos
    have := X.dLower
    unfold L at hd
    nlinarith
  have h₂ := Nat.mul_le_mul X.dLower h₁
  have h₃ := Nat.pow_le_pow_left (show X.d ≤ 8*X.h by omega) 3
  nlinarith

theorem H_large (hk : 20 ≤ X.k) : X.L^2 < X.h := by
  have hl : 21 ≤ X.L := by unfold L; omega
  have h := grow (a:=100) (b:=9660) (p:=6) (l:=21) (by decide) (by decide) (by decide) hl
  have he : X.L-1=X.k := by unfold L; omega
  rw [he] at h
  have ht := Nat.mul_le_mul_left (483*2^X.k) hk
  by_contra! hh
  nlinarith only [h,ht,X.H_cube hk,Nat.pow_le_pow_left hh 3]

theorem H_huge (hk : 36 ≤ X.k) : 4*X.L^2 < X.h := by
  have hl : 37 ≤ X.L := by unfold L; omega
  have h := grow (a:=6400) (b:=17388) (p:=6) (l:=37) (by decide) (by decide) (by decide) hl
  have he : X.L-1=X.k := by unfold L; omega
  rw [he] at h
  have ht := Nat.mul_le_mul_left (483*2^X.k) hk
  by_contra! hh
  nlinarith only [h,ht,X.H_cube (by omega),Nat.pow_le_pow_left hh 3]

theorem t_large (hk : 20 ≤ X.k) : 2*X.L < X.t := by
  have hl : 21 ≤ X.L := by unfold L; omega
  by_contra! ht
  let u := Nat.log 2 (X.t-1)
  have hu : 4*u ≤ X.L+1 := by
    have hx : 2^u ≤ X.t-1 := Nat.pow_log_le_self _ (by have := X.t_ge; omega)
    have hh := grow (a:=16) (b:=4) (p:=4) (l:=21) (by decide) (by decide) (by decide) hl
    have hp : 4*2^(X.L-1) = 2^(X.L+1) := by
      rw [show X.L+1=X.L-1+2 by omega, pow_add]; ring
    rw [hp] at hh
    have ht' := Nat.pow_le_pow_left (hx.trans (show X.t-1 ≤ 2*X.L by omega)) 4
    rw [← pow_mul,mul_pow] at ht'
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.mul_comm 4]
    exact ht'.trans hh.le
  have he : X.e < 2^(X.L*(2+2*u)) := by
    rw [pow_mul]
    exact X.ratio.trans_le (Nat.pow_le_pow_left X.dUpper.le _)
  have hg := X.width _ he
  nlinarith only [X.H_large hk,ht,hg,X.Gh,Nat.mul_le_mul_left X.L hu,hl]

theorem G_large (hk : 20 ≤ X.k) : X.G < 4*X.L := by
  have ht := X.t_large hk
  have h := X.width_mul
  rw [← X.Gh] at h
  by_contra! hg
  have hp : 0 < X.L := by unfold L; omega
  nlinarith [Nat.mul_le_mul_right (X.t-X.L) hg,
    Nat.sub_add_cancel (show X.L ≤ X.t by omega),
    Nat.mul_sub X.G X.t X.L, Nat.mul_sub (4*X.L) X.t X.L]

theorem val_limit (hk : 20 ≤ X.k) : wt (X.G+1) ≤ X.k+6 := by
  have hl : 21 ≤ X.L := by unfold L; omega
  have hh := X.H_large hk
  have hg := X.G_large hk
  have hm : X.L*X.h ≤ (X.L+5)*X.t := by
    rw [← X.Gh]
    nlinarith [X.Gh]
  have he := X.e_up hm
  have h := X.wG_le _ (X.c_lt he)
  unfold L at h
  omega

theorem G_huge (hk : 36 ≤ X.k) : 3*X.G ≤ 4*X.L := by
  have hl : 37 ≤ X.L := by unfold L; omega
  have hh := grow (a:=1024) (b:=2) (p:=5) (l:=37) (by decide) (by decide) (by decide) hl
  rw [show 2*2^(X.L-1)=2^X.L by rw [← pow_succ',Nat.sub_add_cancel (show 1≤X.L by omega)]] at hh
  have he : 4*X.L < 2^((X.L+4)/5) := by
    by_contra! he
    have hx := Nat.pow_le_pow_left he 5
    rw [← pow_mul,mul_pow] at hx
    have hy := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show X.L ≤ (X.L+4)/5*5 by omega)
    exact hh.not_ge (hy.trans hx)
  have hG := X.G_large (by omega)
  have hw := X.val_limit (by omega)
  have h' := wt_lower ((X.L+4)/5) (X.G+1) (by omega)
  unfold L at *
  omega

theorem k_bound : X.k < 36 := by
  by_contra! hk
  have hl : 37 ≤ X.L := by unfold L; omega
  have hg := X.G_huge hk
  have hh := X.H_huge hk
  have h₁ := grow (a:=10000) (b:=1) (p:=2) (l:=37) (by decide) (by decide) (by decide) hl
  have h₂ := grow (a:=4^6*7^3) (b:=3^6*4000000) (p:=9) (l:=37)
    (by decide) (by decide) (by decide) hl
  have he : X.L-1=X.k := by unfold L; omega
  rw [he] at h₁ h₂
  have hd : 10000*X.L^2 ≤ X.d := by simpa using (h₁.le.trans (by simpa using X.dLower))
  have hf : X.G * (70*X.L) ≤ 33*X.t := by nlinarith [X.Gh]
  have hm : X.G * (70000*X.L) ≤ 15*X.d := by nlinarith
  have hn : Near X := by
    have hp := mul_le_mul_of_nonneg_left X.log_d_upper
      (show 0 ≤ (X.G:ℝ) by positivity)
    refine ⟨by omega,?_,?_⟩
    · have h : (X.G:ℝ)*(70*X.L) ≤ 33*X.t := by exact_mod_cast hf
      linarith
    · have h : (X.G:ℝ)*(70000*X.L) ≤ 15*X.d := by exact_mod_cast hm
      linarith
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hg 6)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 7 (show X.k ≤ X.L by omega)) 3)
  nlinarith only [ht,h₂,hn.dyadic]

end Quad
end
end FactorialPairs
end

-- PrimeCheck
section
/-! A108068. A binary product tree for exact batched primality tests. -/
namespace FactorialPairs

def treeProd (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => f s
  | k+1 => treeProd f s k * treeProd f (s+2^k) k

def treeAll (f : ℕ → Bool) (s : ℕ) : ℕ → Bool
  | 0 => f s
  | k+1 => treeAll f s k && treeAll f (s+2^k) k

theorem treeProd_dvd (f : ℕ → ℕ) {s k i : ℕ} (h₁ : s ≤ i) (h₂ : i < s+2^k) :
    f i ∣ treeProd f s k := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at h₂
    rw [show i=s by omega,treeProd]
  | succ k ih =>
    rw [treeProd]
    rw [pow_succ] at h₂
    by_cases h : i < s+2^k
    · exact dvd_mul_of_dvd_left (ih h₁ h) _
    · exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

theorem treeAll_valid {f : ℕ → Bool} {s k i : ℕ} (ok : treeAll f s k = true)
    (h₁ : s ≤ i) (h₂ : i < s+2^k) : f i = true := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero] at h₂
    rw [show i=s by omega]
    exact ok
  | succ k ih =>
    rw [treeAll,Bool.and_eq_true] at ok
    rw [pow_succ] at h₂
    by_cases h : i < s+2^k
    · exact ih ok.1 h₁ h
    · exact ih ok.2 (by omega) (by omega)

def factPow (k : ℕ) := treeProd (fun i ↦ i+1) 0 k

theorem factPow_dvd {k i : ℕ} (hi : 0 < i) (h : i ≤ 2^k) : i ∣ factPow k := by
  have hh := treeProd_dvd (fun i ↦ i+1) (s:=0) (k:=k) (i:=i-1) (by omega) (by omega)
  simpa [Nat.sub_add_cancel hi,factPow] using hh

theorem prime_gcd {k i : ℕ} (hi : 1 < i) (h : i ≤ (2^k)^2)
    (ok : Nat.gcd (factPow k) i = 1) : i.Prime := by
  by_contra hn
  have hsq := (Nat.minFac_sq_le_self (by omega) hn).trans h
  have hle : i.minFac ≤ 2^k := by
    by_contra! hh
    exact hsq.not_gt (Nat.pow_lt_pow_left hh (by decide))
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have hd := Nat.dvd_gcd (factPow_dvd hp.pos hle) (Nat.minFac_dvd i)
  rw [ok] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

def leftGood (B x : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => (Nat.gcd B x == 1) || leftGood B (x-2) r

def rightGood (B x : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => (Nat.gcd B x == 1) || rightGood B (x+2) r

theorem leftGood_valid {B x r : ℕ} (ok : leftGood B x r = true) :
    ∃ p, p ≤ x ∧ x < p+2*r ∧ Nat.gcd B p = 1 := by
  induction r generalizing x with
  | zero => simp [leftGood] at ok
  | succ r ih =>
    rw [leftGood,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with ok|ok
    · exact ⟨x,le_rfl,by omega,ok⟩
    · obtain ⟨p,hp,hq,hh⟩ := ih ok
      exact ⟨p,by omega,by omega,hh⟩

theorem rightGood_valid {B x r : ℕ} (ok : rightGood B x r = true) :
    ∃ p, x ≤ p ∧ p < x+2*r ∧ Nat.gcd B p = 1 := by
  induction r generalizing x with
  | zero => simp [rightGood] at ok
  | succ r ih =>
    rw [rightGood,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with ok|ok
    · exact ⟨x,le_rfl,by omega,ok⟩
    · obtain ⟨p,hp,hq,hh⟩ := ih ok
      exact ⟨p,by omega,by omega,hh⟩

def brackets (B x : ℕ) :=
  leftGood B (x-1) 80 && rightGood B (x+1) 80

def peakCheck (k b : ℕ) : Bool :=
  let B := factPow ((k+4)/2)
  treeAll (fun i ↦ let x := i*2^b
                   if x < 2^k then true else brackets B x) 0 (k+3-b)

theorem bracketed {k b x : ℕ} (hk : 20 ≤ k) (hb : 10 ≤ b)
    (ok : peakCheck k b = true) (hd : 2^b ∣ x)
    (lo : 2^k ≤ x) (hi : x < 2^(k+3)) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p < x ∧ x < q ∧ q-p ≤ 320 := by
  obtain ⟨i,he⟩ := hd
  have he' : x = i*2^b := he.trans (Nat.mul_comm _ _)
  have hx : 1048576 ≤ x := (show 2^20 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk).trans lo
  have hn : 0 < x := by omega
  have hk' : b ≤ k+3 := by
    have hh := (Nat.le_of_dvd hn (show 2^b ∣ x from ⟨i,he⟩)).trans_lt hi
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh).le
  have hpw : 2^(k+3) = 2^(k+3-b)*2^b := by rw [← pow_add,Nat.sub_add_cancel hk']
  have hu : i < 2^(k+3-b) := by
    rw [he',hpw] at hi
    exact Nat.lt_of_mul_lt_mul_right hi
  have htop : x+160 ≤ 2^(k+3) := by
    have ha := Nat.mul_le_mul_right (2^b) hu
    rw [Nat.succ_mul,← he',← hpw] at ha
    have hh : 1024 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    omega
  have hB : 2^(k+3) ≤ (2^((k+4)/2))^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold peakCheck at ok
  have hh := treeAll_valid ok (i:=i) (by omega) (by omega)
  simp only [← he',if_neg (Nat.not_lt.mpr lo),brackets,Bool.and_eq_true] at hh
  obtain ⟨p,hp,hl,hg⟩ := leftGood_valid hh.1
  obtain ⟨q,hq,hr,hf⟩ := rightGood_valid hh.2
  exact ⟨p,q,prime_gcd (by omega) (by omega) hg,prime_gcd (by omega) (by omega) hf,
    by omega,by omega,by omega⟩

end FactorialPairs
end

-- PeakTable
section
namespace FactorialPairs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable20 : peakCheck 20 10 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable21 : peakCheck 21 10 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable22 : peakCheck 22 11 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable23 : peakCheck 23 15 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable24 : peakCheck 24 15 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable25 : peakCheck 25 16 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable26 : peakCheck 26 18 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable27 : peakCheck 27 19 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable28 : peakCheck 28 22 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable29 : peakCheck 29 23 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable30 : peakCheck 30 25 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable31 : peakCheck 31 31 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable32 : peakCheck 32 32 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem primeTable33 : peakCheck 33 35 = true := by decide +kernel
end FactorialPairs
end

-- Bands
section
/-! A108068. Every hypothetical quadruple has d below 2^20. -/
namespace FactorialPairs
noncomputable section

def Band (k H B g b : ℕ) : Prop :=
  100*H^3 ≤ 483*2^k*k ∧ B+2 < 256 ∧ k+6 < smallWeight (B+2) ∧
  g+1 < 256 ∧ 10 ≤ b ∧ b ≤ smallWeight (g+1) ∧
  (g-1)^6*(7*k)^3 ≤ 4000000*2^k ∧
  70*(k+1)*(g-1) ≤ 33*(H-(g-1)) ∧
  70000*(k+1)*(g-1) ≤ 15*2^k ∧
  70*(k+1)*B ≤ 105*(H-B) ∧ B+320 < H

instance (k H B g b : ℕ) : Decidable (Band k H B g b) := by
  unfold Band
  infer_instance

theorem bands (k : ℕ) (hk : 20 ≤ k) (hu : k < 36) :
    ∃ H B g b, Band k H B g b ∧ (k+3 ≤ b ∨ peakCheck k b = true) := by
  interval_cases k
  · exact ⟨466,30,11,10,by decide,Or.inr primeTable20⟩
  · exact ⟨596,30,12,10,by decide,Or.inr primeTable21⟩
  · exact ⟨763,30,13,11,by decide,Or.inr primeTable22⟩
  · exact ⟨976,30,15,15,by decide,Or.inr primeTable23⟩
  · exact ⟨1248,30,16,15,by decide,Or.inr primeTable24⟩
  · exact ⟨1594,32,18,16,by decide,Or.inr primeTable25⟩
  · exact ⟨2035,34,19,18,by decide,Or.inr primeTable26⟩
  · exact ⟨2596,34,21,19,by decide,Or.inr primeTable27⟩
  · exact ⟨3311,36,23,22,by decide,Or.inr primeTable28⟩
  · exact ⟨4220,38,26,23,by decide,Or.inr primeTable29⟩
  · exact ⟨5378,38,28,25,by decide,Or.inr primeTable30⟩
  · exact ⟨6850,38,31,31,by decide,Or.inr primeTable31⟩
  · exact ⟨8723,40,34,32,by decide,Or.inr primeTable32⟩
  · exact ⟨11104,42,38,35,by decide,Or.inr primeTable33⟩
  · exact ⟨14130,42,42,39,by decide,Or.inl (by decide)⟩
  · exact ⟨17975,44,46,42,by decide,Or.inl (by decide)⟩

theorem wt_mono {a b : ℕ} (h : a ≤ b) : wt a ≤ wt b :=
  (Nat.le_add_right _ _).trans (wt_super h)

namespace Quad
variable (X : Quad)

theorem medium (h : 70*X.L*X.G ≤ 105*X.t) : X.c < 2^(X.k+3) := by
  have h₁ : (70:ℝ)*X.L*X.G ≤ 105*X.t := by exact_mod_cast h
  have hp := mul_le_mul_of_nonneg_left X.log_d_upper (show 0 ≤ (X.G:ℝ) by positivity)
  have ht : 0 < (X.t:ℝ) := by exact_mod_cast X.tpos
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have hh : (X.G:ℝ)*Real.log X.d/X.t ≤ 1.05 := (div_le_iff₀ ht).mpr (by linarith)
  have he := X.rel.trans (mul_lt_mul_of_pos_left
    ((Real.exp_le_exp.mpr hh).trans_lt exp_medium) hd)
  have hu : X.e < X.d * 3 := by exact_mod_cast he
  have hv : X.d < 2^(X.k+1) := X.dUpper
  have := X.ce
  have := X.tlt
  rw [show X.k+3=X.k+1+2 by omega,pow_add]
  omega

theorem k_small : X.k < 20 := by
  by_contra! hk
  obtain ⟨H,B,g,b,hband,cert⟩ := bands X.k hk X.k_bound
  obtain ⟨hH,hB,hw,hg,hb,hv,hd,hr,hs,hm,ht⟩ := hband
  rw [smallWeight_eq _ hB] at hw
  rw [smallWeight_eq _ hg] at hv
  have h₁ : H ≤ X.h := by
    by_contra! ht'
    have he := Nat.pow_lt_pow_left ht' (show 3 ≠ 0 by decide)
    linarith only [hH,X.H_cube hk,he]
  have h₂ : X.G ≤ B := by
    by_contra! hi
    exact hw.not_ge ((wt_mono (show B+2 ≤ X.G+1 by omega)).trans (X.val_limit hk))
  have h₃ : H-B ≤ X.t := by have := X.Gh; omega
  have h₄ : g ≤ X.G := by
    by_contra! hlt
    have ht' : H-(g-1) ≤ X.t := by have := X.Gh; omega
    have he : X.G ≤ g-1 := by omega
    have hp := mul_le_mul_of_nonneg_left X.log_d_upper (show 0 ≤ (X.G:ℝ) by positivity)
    have hn : Near X := by
      have h₅ : 70*X.L*X.G ≤ 33*X.t := (Nat.mul_le_mul_left (70*X.L) he).trans
        (hr.trans (Nat.mul_le_mul_left 33 ht'))
      have h₆ : 70000*X.L*X.G ≤ 15*X.d := (Nat.mul_le_mul_left (70000*X.L) he).trans
        (hs.trans (Nat.mul_le_mul_left 15 X.dLower))
      have hx : (70:ℝ)*X.L*X.G ≤ 33*X.t := by exact_mod_cast h₅
      have hy : (70000:ℝ)*X.L*X.G ≤ 15*X.d := by exact_mod_cast h₆
      exact ⟨hk,by linarith,by linarith⟩
    exact hn.dyadic.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 6)).trans hd)
  have hi := X.medium ((Nat.mul_le_mul_left (70*X.L) h₂).trans
    (hm.trans (Nat.mul_le_mul_left 105 h₃)))
  obtain ⟨x,hx,hxc,hp⟩ := X.peakG
  have hpow : 2^b ∣ x := (pow_dvd_pow _ (hv.trans (wt_mono (Nat.succ_le_succ h₄)))).trans hp
  have htop := hxc.trans_lt hi
  have hlo := X.dLower.trans (X.hde.trans hx.le)
  rcases cert with hc|hc
  · exact htop.not_ge ((Nat.pow_le_pow_right (by decide) hc).trans
      (Nat.le_of_dvd (by omega) hpow))
  obtain ⟨p,q,hp,hq,hpx,hxq,hl⟩ := bracketed hk hb hc hpow hlo htop
  have hh : p ≤ X.e := by
    by_contra! h'
    exact X.noP _ hp h' (hpx.le.trans hxc)
  have hh' : X.c < q := by
    by_contra! h'
    exact X.noP _ hq (hx.trans hxq) h'
  have := X.ce
  omega

end Quad
end
end FactorialPairs
end

-- Grid
section
/-! A108068. Cover short intervals by primes found using verified gcd tests. -/
namespace FactorialPairs

def someGood (B x : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => (Nat.gcd B (x+1) == 1) || someGood B (x+1) r

theorem someGood_valid {B x r : ℕ} (ok : someGood B x r = true) :
    ∃ p, x < p ∧ p ≤ x+r ∧ Nat.gcd B p = 1 := by
  induction r generalizing x with
  | zero => simp [someGood] at ok
  | succ r ih =>
    rw [someGood,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with ok|ok
    · exact ⟨x+1,by omega,by omega,ok⟩
    · obtain ⟨p,hp,hq,hg⟩ := ih ok
      exact ⟨p,by omega,by omega,hg⟩

def coverBlock (B T x : ℕ) : ℕ → Bool
  | 0 => someGood B x T
  | n+1 => someGood B (x+2^(n+1)-1) (T+1-2^(n+1)) ||
            (coverBlock B T x n && coverBlock B T (x+2^n) n)

theorem coverBlock_valid {B T x n e : ℕ} (ok : coverBlock B T x n = true)
    (lo : x ≤ e) (hi : e < x+2^n) :
    ∃ p, e < p ∧ p ≤ e+T ∧ Nat.gcd B p = 1 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hi
    have h := someGood_valid (show someGood B x T = true from ok)
    rwa [show e=x by omega]
  | succ n ih =>
    rw [coverBlock,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok|ok
    · obtain ⟨p,hp,hq,hg⟩ := someGood_valid ok
      exact ⟨p,by omega,by omega,hg⟩
    · rw [pow_succ] at hi
      by_cases h : e < x+2^n
      · exact ih ok.1 lo h
      · exact ih ok.2 (by omega) (by omega)

def gridCell (m u s T : ℕ) (i : ℕ) : Bool :=
  let x := i*2^s
  if x < 2^u then true else coverBlock (factPow ((m+2)/2)) T x s

def grid (m u s T : ℕ) := treeAll (gridCell m u s T) 0 (m-s)

theorem grid_valid {m u s T e : ℕ} (ok : grid m u s T = true)
    (hs : s ≤ u) (hu : u ≤ m) (hT : T ≤ 2^m)
    (lo : 2^u ≤ e) (hi : e < 2^m) :
    ∃ p : ℕ, p.Prime ∧ e < p ∧ p ≤ e+T := by
  let i := e/2^s
  have hh : i*2^s ≤ e := by unfold i; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  have hh' : e < i*2^s + 2^s := by
    have hf := Nat.lt_mul_div_succ e (show 0 < 2^s by positivity)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (2^s)] at hf
    exact hf
  have ih : i < 2^(m-s) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel (hs.trans hu)]
    exact hi
  have low : 2^u ≤ i*2^s := by
    have hl : 2^(u-s) ≤ i := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [← pow_add,Nat.sub_add_cancel hs]
      exact lo
    have h := Nat.mul_le_mul_right (2^s) hl
    rwa [← pow_add,Nat.sub_add_cancel hs] at h
  unfold grid at ok
  have he := treeAll_valid ok (i:=i) (Nat.zero_le _) (by simpa using ih)
  simp only [gridCell, if_neg (Nat.not_lt.mpr low)] at he
  obtain ⟨p,hp,hq,hg⟩ := coverBlock_valid he hh hh'
  have hpos : 0 < (2:ℕ)^u := by positivity
  have htop : p ≤ (2^((m+2)/2))^2 := by
    rw [← pow_mul]
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m+1 ≤ (m+2)/2*2 by omega))
    rw [pow_succ]
    omega
  exact ⟨p,prime_gcd (by omega) htop hg,hp,hq⟩

theorem treeAll_join {f : ℕ → Bool} {s k : ℕ}
    (h₁ : treeAll f s k = true) (h₂ : treeAll f (s+2^k) k = true) :
    treeAll f s (k+1) = true := by rw [treeAll,h₁,h₂]; rfl

end FactorialPairs
end

-- GridTable
section
namespace FactorialPairs
set_option maxHeartbeats 2500000 in
private theorem gridPart8at0 : treeAll (gridCell 8 5 3 14) 0 5 = true := by decide +kernel
theorem grid8 : grid 8 5 3 14 = true :=
  gridPart8at0
set_option maxHeartbeats 2500000 in
private theorem gridPart9at0 : treeAll (gridCell 9 8 4 20) 0 5 = true := by decide +kernel
theorem grid9 : grid 9 8 4 20 = true :=
  gridPart9at0
set_option maxHeartbeats 2500000 in
private theorem gridPart12at0 : treeAll (gridCell 12 9 5 34) 0 7 = true := by decide +kernel
theorem grid12 : grid 12 9 5 34 = true :=
  gridPart12at0
set_option maxHeartbeats 2500000 in
private theorem gridPart13at0 : treeAll (gridCell 13 12 5 44) 0 8 = true := by decide +kernel
theorem grid13 : grid 13 12 5 44 = true :=
  gridPart13at0
set_option maxHeartbeats 2500000 in
private theorem gridPart16at0 : treeAll (gridCell 16 13 6 72) 0 10 = true := by decide +kernel
theorem grid16 : grid 16 13 6 72 = true :=
  gridPart16at0
set_option maxHeartbeats 2500000 in
private theorem gridPart17at0 : treeAll (gridCell 17 16 6 86) 0 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart17at1024 : treeAll (gridCell 17 16 6 86) 1024 10 = true := by decide +kernel
theorem grid17 : grid 17 16 6 86 = true :=
  (treeAll_join gridPart17at0 gridPart17at1024)
set_option maxHeartbeats 2500000 in
private theorem gridPart19at0 : treeAll (gridCell 19 17 6 114) 0 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at1024 : treeAll (gridCell 19 17 6 114) 1024 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at2048 : treeAll (gridCell 19 17 6 114) 2048 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at3072 : treeAll (gridCell 19 17 6 114) 3072 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at4096 : treeAll (gridCell 19 17 6 114) 4096 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at5120 : treeAll (gridCell 19 17 6 114) 5120 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at6144 : treeAll (gridCell 19 17 6 114) 6144 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart19at7168 : treeAll (gridCell 19 17 6 114) 7168 10 = true := by decide +kernel
theorem grid19 : grid 19 17 6 114 = true :=
  (treeAll_join (treeAll_join (treeAll_join gridPart19at0 gridPart19at1024) (treeAll_join gridPart19at2048 gridPart19at3072)) (treeAll_join (treeAll_join gridPart19at4096 gridPart19at5120) (treeAll_join gridPart19at6144 gridPart19at7168)))
set_option maxHeartbeats 2500000 in
private theorem gridPart20at0 : treeAll (gridCell 20 19 7 165) 0 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at1024 : treeAll (gridCell 20 19 7 165) 1024 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at2048 : treeAll (gridCell 20 19 7 165) 2048 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at3072 : treeAll (gridCell 20 19 7 165) 3072 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at4096 : treeAll (gridCell 20 19 7 165) 4096 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at5120 : treeAll (gridCell 20 19 7 165) 5120 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at6144 : treeAll (gridCell 20 19 7 165) 6144 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart20at7168 : treeAll (gridCell 20 19 7 165) 7168 10 = true := by decide +kernel
theorem grid20 : grid 20 19 7 165 = true :=
  (treeAll_join (treeAll_join (treeAll_join gridPart20at0 gridPart20at1024) (treeAll_join gridPart20at2048 gridPart20at3072)) (treeAll_join (treeAll_join gridPart20at4096 gridPart20at5120) (treeAll_join gridPart20at6144 gridPart20at7168)))
set_option maxHeartbeats 2500000 in
private theorem gridPart22at0 : treeAll (gridCell 22 20 8 300) 0 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at1024 : treeAll (gridCell 22 20 8 300) 1024 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at2048 : treeAll (gridCell 22 20 8 300) 2048 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at3072 : treeAll (gridCell 22 20 8 300) 3072 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at4096 : treeAll (gridCell 22 20 8 300) 4096 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at5120 : treeAll (gridCell 22 20 8 300) 5120 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at6144 : treeAll (gridCell 22 20 8 300) 6144 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at7168 : treeAll (gridCell 22 20 8 300) 7168 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at8192 : treeAll (gridCell 22 20 8 300) 8192 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at9216 : treeAll (gridCell 22 20 8 300) 9216 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at10240 : treeAll (gridCell 22 20 8 300) 10240 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at11264 : treeAll (gridCell 22 20 8 300) 11264 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at12288 : treeAll (gridCell 22 20 8 300) 12288 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at13312 : treeAll (gridCell 22 20 8 300) 13312 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at14336 : treeAll (gridCell 22 20 8 300) 14336 10 = true := by decide +kernel
set_option maxHeartbeats 2500000 in
private theorem gridPart22at15360 : treeAll (gridCell 22 20 8 300) 15360 10 = true := by decide +kernel
theorem grid22 : grid 22 20 8 300 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join gridPart22at0 gridPart22at1024) (treeAll_join gridPart22at2048 gridPart22at3072)) (treeAll_join (treeAll_join gridPart22at4096 gridPart22at5120) (treeAll_join gridPart22at6144 gridPart22at7168))) (treeAll_join (treeAll_join (treeAll_join gridPart22at8192 gridPart22at9216) (treeAll_join gridPart22at10240 gridPart22at11264)) (treeAll_join (treeAll_join gridPart22at12288 gridPart22at13312) (treeAll_join gridPart22at14336 gridPart22at15360))))
end FactorialPairs
end

-- GridUse
section
/-! A108068. Restrict the smaller-index range to fewer than 300 factors on the right. -/
namespace FactorialPairs

def gapT (m : ℕ) : ℕ :=
  if m ≤ 8 then 14 else if m ≤ 9 then 20 else if m ≤ 12 then 34 else
  if m ≤ 13 then 44 else if m ≤ 16 then 72 else if m ≤ 17 then 86 else
  if m ≤ 19 then 114 else if m ≤ 20 then 165 else 300

namespace Quad
variable (X : Quad)

theorem via_grid {m u s T : ℕ} (ok : grid m u s T = true)
    (hs : s ≤ u) (hu : u ≤ m) (hT : T ≤ 2^m)
    (lo : 2^u ≤ X.e) (hi : X.e < 2^m) : X.t < T := by
  obtain ⟨p,hp,hl,hr⟩ := grid_valid ok hs hu hT lo hi
  by_contra! h
  exact X.noP _ hp hl (by have := X.ce; omega)

theorem grid0 (hi : X.e < 2^5) : X.t < 14 := by
  have := X.ce
  have := X.d_ge
  have := X.hde
  by_contra! h
  by_cases hl : X.e < 11
  · exact X.noP 11 (by decide) hl (by omega)
  by_cases hh : X.e < 23
  · exact X.noP 23 (by decide) hh (by omega)
  exact X.noP 37 (by decide) (by omega) (by omega)

set_option maxHeartbeats 900000 in
theorem local_gap {m : ℕ} (hm : m ≤ 22) (he : X.e < 2^m) : X.t < gapT m := by
  by_cases he5 : X.e < 2^5
  · have := X.grid0 he5
    unfold gapT
    split_ifs <;> omega
  by_cases he8 : X.e < 2^8
  · have h8 := X.via_grid grid8 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he5) he8
    have hlow : 5 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he5).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he9 : X.e < 2^9
  · have h9 := X.via_grid grid9 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he8) he9
    have hlow : 8 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he8).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he12 : X.e < 2^12
  · have h12 := X.via_grid grid12 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he9) he12
    have hlow : 9 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he9).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he13 : X.e < 2^13
  · have h13 := X.via_grid grid13 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he12) he13
    have hlow : 12 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he12).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he16 : X.e < 2^16
  · have h16 := X.via_grid grid16 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he13) he16
    have hlow : 13 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he13).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he17 : X.e < 2^17
  · have h17 := X.via_grid grid17 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he16) he17
    have hlow : 16 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he16).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he19 : X.e < 2^19
  · have h19 := X.via_grid grid19 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he17) he19
    have hlow : 17 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he17).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  by_cases he20 : X.e < 2^20
  · have h20 := X.via_grid grid20 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he19) he20
    have hlow : 19 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he19).trans_lt he)
    unfold gapT
    split_ifs <;> omega
  have he22 := he.trans_le (Nat.pow_le_pow_right (by decide) hm)
  have h22 := X.via_grid grid22 (by decide) (by decide) (by decide)
      (Nat.le_of_not_gt he20) he22
  have hlow : 20 < m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.le_of_not_gt he20).trans_lt he)
  unfold gapT
  split_ifs <;> omega

theorem t_small : X.t < 300 := by
  by_contra! ht
  have hl : X.L ≤ 20 := by unfold L; have := X.k_small; omega
  have hw := X.width_mul
  rw [← X.Gh] at hw
  have hg : X.G ≤ 42 := by
    by_contra! he
    have hm := Nat.mul_le_mul_right X.t hl
    have hn := Nat.mul_le_mul_right (X.t+X.G) hl
    have hp := Nat.mul_le_mul (show 43 ≤ X.G from he) (show 280 ≤ X.t-20 by omega)
    have hq : 43*(X.t-20) ≤ X.G*(X.t-20) := Nat.mul_le_mul_right _ he
    have hr := Nat.mul_le_mul_left (X.t-20) he
    have ht' : X.t = X.t-20+20 := by omega
    rw [ht'] at hw hm hn
    nlinarith
  have hu := X.e_up (m:=23) (by rw [← X.Gh]; nlinarith)
  have hb := X.wG_le _ (X.c_lt hu)
  have hg' : X.G ≤ 26 := by
    by_contra! hh
    have hd := wt_mono (show 28 ≤ X.G+1 by omega)
    rw [← smallWeight_eq 28 (by decide)] at hd
    have : 23 < smallWeight 28 := by decide
    omega
  have hu' := X.e_up (m:=22) (by rw [← X.Gh]; nlinarith)
  exact (X.local_gap (by decide) hu').not_ge ht

theorem gap_m {m : ℕ} (he : X.e < 2^m) : X.t < gapT m := by
  by_cases hm : m ≤ 22
  · exact X.local_gap hm he
  have := X.t_small
  unfold gapT
  split_ifs <;> omega

end Quad
end FactorialPairs
end

-- Average
section
/-! A108068. The gap between logarithmic averages of adjacent factorial intervals. -/
namespace FactorialPairs
noncomputable section
open Real Finset

theorem average_high {a n : ℕ} {D : ℝ} (ha : 0 < a) (hd : D ≤ a) :
    2*D*(logShort a n - n*log a) ≤ (n:ℝ)*(n+1) := by
  have h : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx := logShort_upper a n h
  have hy : (n:ℝ)*log a ≤ logShort a n := by
    unfold logShort
    rw [show (n:ℝ)*log a = ∑ _i ∈ range n, log a by rw [sum_const,card_range,nsmul_eq_mul]]
    apply sum_le_sum
    intro i _
    exact log_le_log h (by unfold rad; linarith [Nat.cast_nonneg (α:=ℝ) i])
  linarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hy)]

theorem average_low {a n : ℕ} {D : ℝ} (hd : D ≤ (a:ℝ)+1) :
    2*D*(n*log ((a:ℝ)+n) - logShort a n) ≤ (n:ℝ)*(n-1:ℝ) := by
  induction n with
  | zero => simp [logShort]
  | succ n ih =>
    have hsum : logShort a (n+1) = logShort a n + log (rad a n) := by
      unfold logShort; rw [sum_range_succ]
    rw [hsum,Nat.cast_succ,← add_assoc]
    have h : (a:ℝ)+n+1 = rad a n := rfl
    rw [h]
    by_cases hn : n = 0
    · simp [hn,logShort]
    have h₁ : 0 < (a:ℝ)+n := by positivity
    have h₂ : (a:ℝ)+n ≤ rad a n := by unfold rad; linarith
    have h₃ : D ≤ (a:ℝ)+n := by
      have hi : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    have hh := log_diff_le h₁ h₂ h₃
    have hi : rad a n - ((a:ℝ)+n) = 1 := by unfold rad; ring
    rw [hi] at hh
    linarith only [ih,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)]

theorem avg_gap {a p r R : ℕ} {D : ℝ} (hr : 0 < r) (hp : a+r=p)
    (hd : D ≤ (a:ℝ)+1) :
    2*D*(r*logShort p R - R*logShort a r) ≤ (r:ℝ)*R*(r+R:ℝ) := by
  have hp' : (a:ℝ)+r = p := by exact_mod_cast hp
  have ha : D ≤ p := hd.trans (by exact_mod_cast (show a+1 ≤ p by omega))
  have h₁ := average_high (n:=R) (by omega : 0 < p) ha
  have h₂ := average_low (n:=r) hd
  rw [hp'] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) r),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) R)]

theorem logShort_match {a c d e : ℕ} (ha : a ≤ d) (he : e ≤ c)
    (heq : a.factorial*c.factorial = d.factorial*e.factorial) :
    logShort a (d-a) = logShort e (c-e) := by
  rw [logShort_eq,logShort_eq,Nat.add_sub_of_le ha,Nat.add_sub_of_le he]
  have h := congrArg (fun n : ℕ ↦ log n) heq
  have hp (n : ℕ) : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [Nat.cast_mul,Real.log_mul (hp _) (hp _)] at h
  unfold logFac
  linarith

theorem prefix_arithmetic {r R s S D k T U : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hS : 0 < S) (hD : 0 ≤ D) (hc : 0 < r*S-R*s)
    (h₁ : 2*D*(r*U-R*T) ≤ r*R*(r+R))
    (h₂ : 2*D*(S*T-s*U) ≤ S*s*(S+s))
    (h₃ : 2*k*S ≤ 3*U) :
    4*k*(r*S-R*s)*D ≤ 3*(r*(r+R)+s*(S+s))*R := by
  have hx := mul_le_mul_of_nonneg_left h₁ hS.le
  have hy := mul_le_mul_of_nonneg_left h₂ hR
  have hz := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc.le hD)
  apply le_of_mul_le_mul_left _ hS
  linarith only [hx,hy,hz]

end
end FactorialPairs
end

-- SmallScan
section
/-! A108068. The small-band checker consists solely of natural number operations. -/
namespace FactorialPairs

def cutCap (t : ℕ) :=
  if t ≤ 8 then 2 else if t ≤ 16 then 4 else if t ≤ 128 then 6 else if t ≤ 256 then 8 else 10

def weight9 (n : ℕ) := smallWeight (n/2) + n/2

def splitGuess (t G s : ℕ) :=
  let g := G*s/t + 1
  if g ≤ cutCap t then g else max g (G-cutCap t)

def splitTest (k t G s : ℕ) : Bool :=
  let h := t+G
  let g := splitGuess t G s
  let r := s+g
  0 < s && g < G &&
    4*k*(g*t-G*s)*(2^k+1-h) ≤ 3*(r*h+s*t)*(h-r)

def cutCount (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if p n then 1 else 0) + cutCount p n

def ceilN (x y : ℕ) := (x+y-1)/y

def m0 (k t : ℕ) := (k+1)*(1+cutCap t)

def mBand (k t G : ℕ) := min (m0 k t) (ceilN ((k+1)*(t+G)) t)

def maxGap (k t : ℕ) := mBand k t (m0 k t+7)+7

def binaryTest (h V lo : ℕ) : ℕ → Bool
  | 0 => lo.descFactorial h != V
  | k+1 =>
    let m := lo+2^k
    if V < m.descFactorial h then binaryTest h V lo k else binaryTest h V m k

def rightTest (k t h e : ℕ) : Bool :=
  if e < 2^k || e < h+2 then true else
  let V := (e+t).descFactorial t
  if V % h.factorial != 0 then true else
  if k == 3 && t == 4 && h == 7 && e == 62 then true else
  binaryTest h V (2^k) k

def nearestL (B x : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => if 1 < x && Nat.gcd B x == 1 then x else nearestL B (x-2) r

def nearestR (B x : ℕ) : ℕ → ℕ
  | 0 => x
  | r+1 => if Nat.gcd B x == 1 then x else nearestR B (x+2) r

def localBits (z : ℕ) :=
  if z ≤ 256 then 4 else if z ≤ 4096 then 6 else if z ≤ 65536 then 8 else
  if z ≤ 1048576 then 10 else 11

def nearPeak (k t h _m x : ℕ) : Bool :=
  let b := localBits (x+1+2*t)
  let B := factPow b
  let low := max (2^k) (max (h+2) (x-t))
  if x+1+2*t ≤ (2^b)^2 then
    let p := max low (nearestL B (x-1) t)
    let q := min x (nearestR B (x+1) t-t)
    scan (fun i ↦ rightTest k t h (p+i)) (q-p)
  else scan (fun i ↦ rightTest k t h (low+i)) (x-low)

def checkMultiples (k t h m b : ℕ) : Bool :=
  let step := 2^b
  let lo := 2^k/step
  let hi := (2^m+t-1)/step
  scan (fun j ↦ nearPeak k t h m ((lo+j+1)*step)) (hi-lo)

def tinyRow (k t G : ℕ) : Bool :=
  let h := t+G
  let m := mBand k t G
  let b := weight9 h - weight9 (t-1)
  if h+2 ≥ 2^(k+1) || gapT m ≤ t || b > m ||
      3*h^3 < 16*(2^k+1-h)*k then true else
  if cutCount (splitTest k t G) t < 2 then true else checkMultiples k t h m b

def tinyT (k t : ℕ) : Bool :=
  if t < 3 || 300 ≤ t then true else scan (fun i ↦ tinyRow k t (i+3)) (maxGap k t - 2)

end FactorialPairs
end

-- Prefix
section
/-! A108068. Each internal cut places its two lengths in the finite search. -/

namespace FactorialPairs
open Real Finset

theorem capBounds (t : ℕ) (ht : t < 300) :
    cutCap t ≤ 10 ∧ t ≤ 2^wt (cutCap t + 2) := by
  have hl : cutCap t ≤ 10 := by unfold cutCap; split_ifs <;> omega
  refine ⟨hl,?_⟩
  rw [← smallWeight_eq _ (by omega)]
  unfold cutCap
  split_ifs <;> norm_num [smallWeight] <;> omega

structure Cut (X : Quad) where
  u : ℕ
  v : ℕ
  left : X.a < u
  right : u < X.d
  bottom : X.e < v
  top : v < X.c
  fst : X.a.factorial*X.c.factorial = u.factorial*v.factorial
  snd : u.factorial*v.factorial = X.d.factorial*X.e.factorial

namespace Quad

def cutA (X : Quad) : Cut X :=
  ⟨X.p,X.q,X.hap,X.hpr.trans X.hrd,X.hes.trans X.hsq,X.hqc,X.eq1,X.eq2.trans X.eq3⟩

def cutB (X : Quad) : Cut X :=
  ⟨X.r,X.s,X.hap.trans X.hpr,X.hrd,X.hes,X.hsq.trans X.hqc,X.eq1.trans X.eq2,X.eq3⟩

theorem short_min (X : Quad) (S : ℕ) :
    2*(X.k:ℝ)*S ≤ 3*logShort X.e S := by
  have h₁ : (X.d:ℝ) ≤ X.e := by exact_mod_cast X.hde
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have h₂ : (S:ℝ)*log X.d ≤ logShort X.e S := by
    unfold logShort
    rw [show (S:ℝ)*log X.d = ∑ _i ∈ range S, log X.d by rw [sum_const,card_range,nsmul_eq_mul]]
    exact sum_le_sum (fun i _ ↦ log_le_log hd
      (by unfold rad; linarith [Nat.cast_nonneg (α:=ℝ) i]))
  have h₃ : 2*(X.k:ℝ) ≤ 3*log X.d := by linarith [X.log_d_lower,Nat.cast_nonneg (α:=ℝ) X.k]
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) S)]

end Quad

namespace Cut
variable {X : Quad} (C : Cut X)

def r := C.u-X.a
def s := X.c-C.v
def R := X.d-C.u
def S := C.v-X.e
def g := C.r-C.s

theorem uv : C.u ≤ C.v := C.right.le.trans (X.hde.trans C.bottom.le)
theorem sr : C.s < C.r := length_strict C.left C.uv C.top C.fst
theorem SR : C.S < C.R := length_strict C.right X.hde C.bottom C.snd
theorem sl : 0 < C.s := Nat.sub_pos_of_lt C.top
theorem Sl : 0 < C.S := Nat.sub_pos_of_lt C.bottom
theorem hsum : C.r+C.R=X.h := by
  unfold r R Quad.h; have := C.left; have := C.right; omega
theorem tsum : C.s+C.S=X.t := by
  unfold s S Quad.t; have := C.bottom; have := C.top; omega
theorem gr : C.s+C.g=C.r := by unfold g; have := C.sr; omega
theorem gG : C.g+(C.R-C.S)=X.G := by
  have := C.gr; have := C.SR; have := C.hsum; have := C.tsum; have := X.Gh; omega
theorem gl : 0 < C.g := Nat.sub_pos_of_lt C.sr
theorem gu : C.g < X.G := by have := C.gG; have := C.SR; omega
theorem su : C.s < X.t := by have := C.tsum; have := C.Sl; omega
theorem cross : C.s*C.R < C.S*C.r :=
  gap_cross (C.sl.trans C.sr) C.sl (C.Sl.trans C.SR)
    (lower_power C.left.le C.top.le C.fst) (power_other C.right.le C.bottom.le C.snd)

theorem diff_sum : C.g*X.t + C.s*C.R = X.G*C.s + C.S*C.r := by
  have hr : X.G + C.s + C.S = C.r+C.R := by have := C.tsum; have := X.Gh; have := C.hsum; omega
  rw [← C.tsum]
  have h₁ := congrArg (fun n ↦ n*C.s) hr
  have h₂ := congrArg (fun n ↦ n*(C.s+C.S)) C.gr
  linarith

theorem delta : X.G*C.s < C.g*X.t := by have := C.cross; have := C.diff_sum; omega

theorem max_side : C.g ≤ cutCap X.t ∨ X.G-C.g ≤ cutCap X.t := by
  by_contra! h
  obtain ⟨x,hx,hc,hp⟩ := gap_peak C.left.le C.top C.sr.le C.fst
  obtain ⟨y,he,hy,hq⟩ := gap_peak C.right.le C.bottom C.SR.le C.snd
  change 2^wt (C.g+1) ∣ x at hp
  change 2^wt (C.R-C.S+1) ∣ y at hq
  have hx' : 2^wt (cutCap X.t+2) ∣ x :=
    (pow_dvd_pow 2 (wt_mono (by omega))).trans hp
  have hy' : 2^wt (cutCap X.t+2) ∣ y :=
    (pow_dvd_pow 2 (wt_mono (by have := C.gG; omega))).trans hq
  have h₁ := Nat.le_of_dvd (show 0 < x-y by omega) (Nat.dvd_sub hx' hy')
  have h₂ := (capBounds X.t X.t_small).2
  have := X.ce
  omega

include C in
theorem cap_e : X.e < 2^m0 X.k X.t := by
  have h := X.dUpper
  unfold m0
  rw [pow_mul]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left h.le _)
  rcases C.max_side with h|h
  · have hu : C.r ≤ (1+cutCap X.t)*C.s := by
      have := C.gr; have := C.sl; nlinarith
    exact C.bottom.trans ((upper_by_ratio C.left C.top hu C.fst).trans_le
      (Nat.pow_le_pow_left C.right.le _))
  · have hu : C.R ≤ (1+cutCap X.t)*C.S := by
      have := C.gG; have := C.Sl; have := C.SR
      have h₁ : C.R-C.S ≤ cutCap X.t := by omega
      have h₂ : C.R ≤ C.S+cutCap X.t := by omega
      nlinarith
    exact upper_by_ratio C.right C.bottom hu C.snd

theorem exact_width :
    4*X.k*(C.g*X.t-X.G*C.s)*(X.a+1) ≤ 3*(C.r*X.h+C.s*X.t)*C.R := by
  have hu : X.a+C.r=C.u := Nat.add_sub_of_le C.left.le
  have hv : X.e+C.S=C.v := Nat.add_sub_of_le C.bottom.le
  have h₁ := avg_gap (C.sl.trans C.sr) hu (R:=C.R) le_rfl
  have hvd : (X.a:ℝ)+1 ≤ X.e+1 := by
    exact_mod_cast Nat.succ_le_succ (X.had.le.trans X.hde)
  have h₂ := avg_gap C.Sl hv (R:=C.s) hvd
  have hleft : logShort X.a C.r = logShort C.v C.s :=
    logShort_match C.left.le C.top.le C.fst
  have hright : logShort C.u C.R = logShort X.e C.S :=
    logShort_match C.right.le C.bottom.le C.snd
  rw [hleft,hright] at h₁
  have hc : 0 < (C.r:ℝ)*C.S - C.R*C.s := sub_pos.mpr
    (by exact_mod_cast (show C.R*C.s < C.r*C.S by rw [Nat.mul_comm C.R,Nat.mul_comm C.r]; exact C.cross))
  have hh := prefix_arithmetic (by positivity) (by positivity)
    (by exact_mod_cast C.Sl) (by positivity) hc h₁ h₂ (X.short_min C.S)
  have h₃ : (C.r:ℝ)+C.R=X.h := by exact_mod_cast C.hsum
  have h₄ : (C.S:ℝ)+C.s=X.t := by rw [add_comm]; exact_mod_cast C.tsum
  have h₅ : (C.r:ℝ)*C.S - C.R*C.s = ((C.g*X.t-X.G*C.s : ℕ):ℝ) := by
    rw [Nat.cast_sub C.delta.le,Nat.cast_mul,Nat.cast_mul]
    have h : (C.g:ℝ)*X.t + C.s*C.R = X.G*C.s + (C.S:ℝ)*C.r := by exact_mod_cast C.diff_sum
    linarith
  rw [h₃,h₄,h₅] at hh
  exact_mod_cast hh

end Cut
end FactorialPairs
end

-- SplitCheck
section
/-! A108068. Soundness of the two-cut and binary-valuation filters. -/
namespace FactorialPairs

theorem relax_cut (g q G t k h s d D : ℕ) (hg : q ≤ g) (hp : G*s < q*t)
    (hd : D ≤ d)
    (hw : 4*k*(g*t-G*s)*d ≤ 3*((s+g)*h+s*t)*(h-(s+g))) :
    4*k*(q*t-G*s)*D ≤ 3*((s+q)*h+s*t)*(h-(s+q)) := by
  have h₁ := hp.trans_le (Nat.mul_le_mul_right t hg)
  have h₂ : ((s+g)*h+s*t)*(q*t-G*s) ≤ ((s+q)*h+s*t)*(g*t-G*s) := by
    have hh := Nat.mul_le_mul_right (s*h*t + s*t^2 + h*G*s) hg
    have hy := congrArg (fun i ↦ i*((s+g)*h+s*t)) (Nat.sub_add_cancel hp.le)
    have hz := congrArg (fun i ↦ i*((s+q)*h+s*t)) (Nat.sub_add_cancel h₁.le)
    linarith only [hh,hy,hz]
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt h₁)
  calc
    _ ≤ 4*k*(q*t-G*s)*d*(g*t-G*s) := by gcongr
    _ = 4*k*(g*t-G*s)*d*(q*t-G*s) := by ring
    _ ≤ 3*((s+g)*h+s*t)*(h-(s+g))*(q*t-G*s) := Nat.mul_le_mul_right _ hw
    _ = 3*(((s+g)*h+s*t)*(q*t-G*s))*(h-(s+g)) := by ring
    _ ≤ 3*(((s+q)*h+s*t)*(g*t-G*s))*(h-(s+q)) := by gcongr
    _ = _ := by ring

theorem Cut.guess {X : Quad} (C : Cut X) :
    splitGuess X.t X.G C.s ≤ C.g ∧ X.G*C.s < splitGuess X.t X.G C.s * X.t := by
  have h₁ : X.G*C.s/X.t < C.g := (Nat.div_lt_iff_lt_mul X.tpos).mpr C.delta
  have h₂ : X.G*C.s < (X.G*C.s/X.t+1)*X.t := (Nat.div_lt_iff_lt_mul X.tpos).mp
    (Nat.lt_succ_self _)
  simp only [splitGuess]
  split_ifs with h
  · exact ⟨h₁,h₂⟩
  · exact ⟨max_le h₁ (by have := C.max_side; omega),
      h₂.trans_le (Nat.mul_le_mul_right X.t (le_max_left _ _))⟩

theorem Cut.allowed {X : Quad} (C : Cut X) : splitTest X.k X.t X.G C.s = true := by
  have hw := C.exact_width
  have eq : X.h-C.r=C.R := by have := C.hsum; omega
  rw [← eq,← C.gr] at hw
  have hD : 2^X.k+1-X.h ≤ X.a+1 := by have := X.dLower; have := X.da; omega
  have hg := C.guess
  have hs := C.sl
  have hu := hg.1.trans_lt C.gu
  have hh := relax_cut _ _ _ _ _ _ _ _ _ hg.1 hg.2 hD hw
  simp [splitTest,← X.Gh] at *
  exact ⟨⟨hs,hu⟩,hh⟩

theorem cutCount_mono (p : ℕ → Bool) : Monotone (cutCount p) :=
  monotone_nat_of_le_succ (by intro n; rw [cutCount]; omega)

theorem cutCount_two {p : ℕ → Bool} {a b n : ℕ} (ha : p a = true) (hb : p b = true)
    (hl : a < b) (hu : b < n) : 2 ≤ cutCount p n := by
  have h₁ := cutCount_mono p (show a+1 ≤ b from hl)
  have h₂ := cutCount_mono p (show b+1 ≤ n from hu)
  rw [cutCount,ha] at h₁
  rw [cutCount,hb] at h₂
  simp only [if_true] at *
  omega

theorem ceilN_up {y : ℕ} (x : ℕ) (hy : 0 < y) : x ≤ ceilN x y * y := by
  have hh := Nat.lt_mul_div_succ (x+y-1) hy
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm y] at hh
  unfold ceilN
  omega

theorem weight9_eq {n : ℕ} (hn : n < 512) : weight9 n = wt n := by
  unfold weight9
  rw [smallWeight_eq _ (by omega), ← wt_half]

namespace Quad
variable (X : Quad)

theorem two_cuts : 2 ≤ cutCount (splitTest X.k X.t X.G) X.t := by
  refine cutCount_two X.cutA.allowed X.cutB.allowed ?_ X.cutB.su
  change X.c-X.q < X.c-X.s
  have := X.hsq; have := X.hqc; omega

theorem row_slope : 16*(2^X.k+1-X.h)*X.k ≤ 3*X.h^3 := by
  have ha : 2^X.k+1-X.h ≤ X.a+1 := by have := X.dLower; have := X.da; omega
  have hd : 0 < (X.d:ℝ) := by exact_mod_cast X.dpos
  have he : (X.d:ℝ) ≤ (X.e:ℝ)+1 := by exact_mod_cast X.hde.trans (Nat.le_succ _)
  have hr := X.log_d_lower.trans (Real.log_le_log hd he)
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ (X.a:ℝ)+1 by positivity)
  have hh : (16:ℝ)*((X.a:ℝ)+1)*X.k ≤ 3*(X.h:ℝ)^3 := by
    linarith only [hm,X.slopes,show 0 ≤ (X.h:ℝ)^3 by positivity]
  have ht : 16*(X.a+1)*X.k ≤ 3*X.h^3 := by exact_mod_cast hh
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)).trans ht

theorem m_bound {g : ℕ} (hg : X.G ≤ g) : X.e < 2^mBand X.k X.t g := by
  have h₁ := X.cutA.cap_e
  have h₂ : X.h ≤ X.t+g := by have := X.Gh; omega
  have h₃ := X.e_up ((Nat.mul_le_mul_left X.L h₂).trans (ceilN_up _ X.tpos))
  unfold mBand
  rcases le_total (m0 X.k X.t) (ceilN ((X.k+1)*(X.t+g)) X.t) with hl|hl
  · rwa [min_eq_left hl]
  · rw [min_eq_right hl]; exact h₃

theorem m0_le : m0 X.k X.t ≤ 220 :=
  (Nat.mul_le_mul (show X.k+1 ≤ 20 by have := X.k_small; omega)
    (show 1+cutCap X.t ≤ 11 by have := (capBounds X.t X.t_small).1; omega))

theorem g8 : X.G+1 < 256 := by
  have hm := X.wG_le _ (X.c_lt X.cutA.cap_e)
  by_contra! h
  have hw := (wt_mono h).trans (hm.trans X.m0_le)
  have ha := wt_lower 9 256 (by decide)
  omega

theorem g_small {m : ℕ} (he : X.e < 2^m) : X.G ≤ m+7 := by
  have hm := X.wG_le _ (X.c_lt he)
  have ha := wt_lower 8 (X.G+1) X.g8
  omega

theorem row_bound : X.G ≤ maxGap X.k X.t := X.g_small (X.m_bound (X.g_small X.cutA.cap_e))

theorem row_weight : weight9 X.h - weight9 (X.t-1) = wt X.h - wt (X.t-1) := by
  have ht := X.t_small
  have h₁ : X.h < 512 := by
    have hm := X.g_small X.cutA.cap_e
    have he := X.Gh
    by_cases hu : X.t ≤ 256
    · have := X.m0_le; omega
    · have hmax := X.width_mul
      have hl : X.L ≤ 20 := by unfold L; have := X.k_small; omega
      have ha : X.G ≤ 43 := by
        by_contra! h
        have h₂ : X.t = X.t-20 + 20 := by omega
        rw [← he,h₂] at hmax
        have h₃ := Nat.mul_le_mul_right (X.t-20) (show 44 ≤ X.G from h)
        have h₄ := Nat.mul_le_mul_left 44 (show 237 ≤ X.t-20 by omega)
        nlinarith [Nat.mul_le_mul_right (X.t-20+20) hl,
          Nat.mul_le_mul_right (X.t-20+20+X.G) hl]
      omega
  rw [weight9_eq h₁,weight9_eq (by omega)]

end Quad
end FactorialPairs
end

-- BinaryCheck
section
/-! A108068. Binary search, the sole exceptional endpoint, and local prime exclusions. -/

namespace FactorialPairs

theorem desc_mono {a b : ℕ} (h : a ≤ b) (t : ℕ) : a.descFactorial t ≤ b.descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h _) ih

theorem binaryTest_valid {h V lo k d : ℕ} (ok : binaryTest h V lo k = true)
    (hl : lo ≤ d) (hu : d < lo+2^k) (he : d.descFactorial h = V) : False := by
  induction k generalizing lo d with
  | zero =>
    rw [pow_zero] at hu
    simp [binaryTest, show lo=d by omega,he] at ok
  | succ k ih =>
    rw [pow_succ] at hu
    simp only [binaryTest] at ok
    split_ifs at ok with hlt
    · have hd : d < lo+2^k := by
        by_contra! hh
        exact hlt.not_ge ((desc_mono hh _).trans he.le)
      exact ih ok hl hd he
    · have hd : lo+2^k ≤ d := by
        by_contra! hh
        have he' := desc_mono hh.le h
        rw [he] at he'
        have hx := Nat.le_antisymm he' (Nat.le_of_not_gt hlt)
        exact ih ok le_rfl (Nat.lt_add_of_pos_right (by positivity)) hx.symm
      exact ih ok hd (by omega) he

namespace Quad

variable (X : Quad)

theorem equal_blocks : X.d.descFactorial X.h = (X.e+X.t).descFactorial X.t := by
  rw [← X.ce]
  exact matched X.had.le X.hec.le X.eq

private theorem internal_impossible (p q : ℕ) (ha : 7 < p) (hb : p < 14)
    (hc : 62 < q) (hd : q < 66) (he : p.descFactorial (p-7) = (66:ℕ).descFactorial (66-q)) :
    False := by
  interval_cases p <;> interval_cases q <;> exact (by decide : ¬ _) he

theorem exception (ht : X.t=4) (hh : X.h=7) (he : X.e=62) : False := by
  have h := X.equal_blocks
  rw [ht,hh,he] at h
  have hd : X.d = 14 := by
    rcases lt_trichotomy X.d 14 with h'|h'|h'
    · have hu := desc_mono (show X.d ≤ 13 by omega) 7
      rw [h] at hu
      exact False.elim ((by decide : ¬ _) hu)
    · exact h'
    · have hu := desc_mono (show 15 ≤ X.d by omega) 7
      rw [h] at hu
      exact False.elim ((by decide : ¬ _) hu)
  have ha : X.a=7 := by have := X.da; omega
  have hc : X.c=66 := by have := X.ce; omega
  have hm := matched X.hap.le X.hqc.le X.eq1
  rw [ha,hc] at hm
  have := X.hap
  have := X.hpr
  have := X.hrd
  have := X.hes
  have := X.hsq
  have := X.hqc
  exact internal_impossible X.p X.q (by omega) (by omega) (by omega) (by omega) hm

theorem rightTest_false (ok : rightTest X.k X.t X.h X.e = true) : False := by
  have hl := X.dLower
  have hd := X.hde
  have hh := X.ha2
  have hf : (X.e+X.t).descFactorial X.t % X.h.factorial = 0 := by
    rw [← X.equal_blocks]
    exact Nat.mod_eq_zero_of_dvd (Nat.factorial_dvd_descFactorial _ _)
  have hu : X.d < 2^X.k + 2^X.k := by
    have h : X.d < 2^(X.k+1) := X.dUpper
    rw [pow_succ] at h
    omega
  simp only [rightTest] at ok
  split_ifs at ok with h₁ h₂ h₃
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at h₁
    omega
  · simp [hf] at h₂
  · simp only [Bool.and_eq_true,beq_iff_eq] at h₃
    exact X.exception h₃.1.1.2 h₃.1.2 h₃.2
  · exact binaryTest_valid ok hl hu X.equal_blocks

theorem left_bound {x b : ℕ} (r : ℕ) (hc : x ≤ X.c) (hx : x ≤ (2^b)^2) :
    nearestL (factPow b) x r ≤ X.e := by
  induction r generalizing x with
  | zero => simp [nearestL]
  | succ r ih =>
    rw [nearestL]
    split_ifs with h
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      by_contra! hu
      exact X.noP x (prime_gcd h.1 hx h.2) hu hc
    · exact ih (by omega) (by omega)

theorem right_bound {x b : ℕ} (r : ℕ) (he : X.e < x)
    (hc : X.c < x+2*r) (hx : x+2*r ≤ (2^b)^2) :
    X.c < nearestR (factPow b) x r := by
  induction r generalizing x with
  | zero => simpa [nearestR] using hc
  | succ r ih =>
    rw [nearestR]
    split_ifs with h
    · rw [beq_iff_eq] at h
      have := X.epos
      by_contra! hu
      exact X.noP x (prime_gcd (by omega) (by omega) h) he hu
    · exact ih (by omega) (by omega) (by omega)

theorem nearPeak_false {m x : ℕ} (hx : X.e < x) (hc : x ≤ X.c)
    (ok : nearPeak X.k X.t X.h m x = true) : False := by
  let low := max (2^X.k) (max (X.h+2) (x-X.t))
  have hd := X.dLower.trans X.hde
  have ha := X.ha2.trans X.hde
  have he := X.ce
  have hl : low ≤ X.e := by unfold low; omega
  have useScan (p q : ℕ) (hp : p ≤ X.e) (hq : X.e < q)
      (hs : scan (fun i ↦ rightTest X.k X.t X.h (p+i)) (q-p) = true) : False := by
    have hh := scan_true hs (i:=X.e-p) (by omega)
    rw [Nat.add_sub_of_le hp] at hh
    exact X.rightTest_false hh
  simp only [nearPeak] at ok
  split_ifs at ok with hu
  · let b := localBits (x+1+2*X.t)
    have hr : x+1+2*X.t ≤ (2^b)^2 := hu
    have hp := X.left_bound (x:=x-1) (b:=b) X.t (by omega) (by omega)
    have hq := X.right_bound (x:=x+1) (b:=b) X.t (by omega) (by omega) hr
    exact useScan (max low (nearestL (factPow b) (x-1) X.t))
      (min x (nearestR (factPow b) (x+1) X.t-X.t)) (by omega) (by omega) ok
  · exact useScan low x hl hx ok

theorem checkMultiples_false {m b : ℕ} (he : X.e < 2^m)
    (hb : b = wt X.h-wt (X.t-1))
    (ok : checkMultiples X.k X.t X.h m b = true) : False := by
  obtain ⟨x,hx,hc,hp⟩ := X.peakH
  rw [← hb] at hp
  obtain ⟨j,hj⟩ := hp
  rw [Nat.mul_comm] at hj
  have hs : 0 < 2^b := by positivity
  have hl : 2^X.k/2^b < j :=
    (Nat.div_lt_iff_lt_mul hs).mpr ((X.dLower.trans X.hde).trans_lt (hx.trans_eq hj))
  have hu : j ≤ (2^m+X.t-1)/2^b :=
    (Nat.le_div_iff_mul_le hs).mpr (by have := X.ce; omega)
  simp only [checkMultiples] at ok
  have hh := scan_true ok (i:=j-2^X.k/2^b-1) (by omega)
  rw [show 2^X.k/2^b+(j-2^X.k/2^b-1)+1=j by omega,← hj] at hh
  exact X.nearPeak_false hx hc hh

theorem tinyRow_false (ok : tinyRow X.k X.t X.G = true) : False := by
  let m := mBand X.k X.t X.G
  have hh : X.h+2 < 2^(X.k+1) := X.ha2.trans_lt X.dUpper
  have he : X.e < 2^m := X.m_bound le_rfl
  have ht := X.gap_m he
  have hb : wt X.h - wt (X.t-1) ≤ m := by
    obtain ⟨x,hx,hc,hp⟩ := X.peakH
    have h := (Nat.le_of_dvd (show 0 < x by omega) hp).trans_lt (hc.trans_lt (X.c_lt he))
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)
  simp only [tinyRow,X.Gh] at ok
  split_ifs at ok with h₁ h₂
  · simp only [Bool.or_eq_true,decide_eq_true_eq,X.row_weight] at h₁
    have := X.row_slope
    unfold m at *
    omega
  · exact X.two_cuts.not_gt h₂
  · exact X.checkMultiples_false he X.row_weight ok

theorem tinyT_false (ok : tinyT X.k X.t = true) : False := by
  unfold tinyT at ok
  split_ifs at ok with h
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    have := X.t_ge; have := X.t_small; omega
  · have := X.G_ge
    have := X.row_bound
    have hh := scan_true ok (i:=X.G-3) (by omega)
    rw [show X.G-3+3=X.G by omega] at hh
    exact X.tinyRow_false hh

end Quad
end FactorialPairs
end

-- SmallTable
section
namespace FactorialPairs
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row3at0 : treeAll (tinyT 3) 0 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row3at16 : treeAll (tinyT 3) 16 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row3at32 : treeAll (tinyT 3) 32 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row3at64 : treeAll (tinyT 3) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row3at128 : treeAll (tinyT 3) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row3at256 : treeAll (tinyT 3) 256 8 = true := by decide +kernel
theorem table3 : treeAll (tinyT 3) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row3at0 row3at16) row3at32) row3at64) row3at128) row3at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at0 : treeAll (tinyT 4) 0 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at2 : treeAll (tinyT 4) 2 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at3 : treeAll (tinyT 4) 3 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at4 : treeAll (tinyT 4) 4 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at5 : treeAll (tinyT 4) 5 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at6 : treeAll (tinyT 4) 6 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at8 : treeAll (tinyT 4) 8 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at16 : treeAll (tinyT 4) 16 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at32 : treeAll (tinyT 4) 32 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at64 : treeAll (tinyT 4) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at128 : treeAll (tinyT 4) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row4at256 : treeAll (tinyT 4) 256 8 = true := by decide +kernel
theorem table4 : treeAll (tinyT 4) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row4at0 (treeAll_join row4at2 row4at3)) (treeAll_join (treeAll_join row4at4 row4at5) row4at6)) row4at8) row4at16) row4at32) row4at64) row4at128) row4at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at0 : treeAll (tinyT 5) 0 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at4 : treeAll (tinyT 5) 4 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at6 : treeAll (tinyT 5) 6 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at7 : treeAll (tinyT 5) 7 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at8 : treeAll (tinyT 5) 8 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at10 : treeAll (tinyT 5) 10 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at12 : treeAll (tinyT 5) 12 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at16 : treeAll (tinyT 5) 16 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at32 : treeAll (tinyT 5) 32 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at64 : treeAll (tinyT 5) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at128 : treeAll (tinyT 5) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row5at256 : treeAll (tinyT 5) 256 8 = true := by decide +kernel
theorem table5 : treeAll (tinyT 5) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row5at0 (treeAll_join row5at4 (treeAll_join row5at6 row5at7))) (treeAll_join (treeAll_join row5at8 row5at10) row5at12)) row5at16) row5at32) row5at64) row5at128) row5at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at0 : treeAll (tinyT 6) 0 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at8 : treeAll (tinyT 6) 8 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at9 : treeAll (tinyT 6) 9 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at10 : treeAll (tinyT 6) 10 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at11 : treeAll (tinyT 6) 11 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at12 : treeAll (tinyT 6) 12 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at16 : treeAll (tinyT 6) 16 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at18 : treeAll (tinyT 6) 18 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at20 : treeAll (tinyT 6) 20 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at24 : treeAll (tinyT 6) 24 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at32 : treeAll (tinyT 6) 32 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at64 : treeAll (tinyT 6) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at128 : treeAll (tinyT 6) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row6at256 : treeAll (tinyT 6) 256 8 = true := by decide +kernel
theorem table6 : treeAll (tinyT 6) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row6at0 (treeAll_join (treeAll_join (treeAll_join row6at8 row6at9) (treeAll_join row6at10 row6at11)) row6at12)) (treeAll_join (treeAll_join (treeAll_join row6at16 row6at18) row6at20) row6at24)) row6at32) row6at64) row6at128) row6at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at0 : treeAll (tinyT 7) 0 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at8 : treeAll (tinyT 7) 8 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at9 : treeAll (tinyT 7) 9 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at10 : treeAll (tinyT 7) 10 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at12 : treeAll (tinyT 7) 12 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at14 : treeAll (tinyT 7) 14 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at16 : treeAll (tinyT 7) 16 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at17 : treeAll (tinyT 7) 17 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at18 : treeAll (tinyT 7) 18 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at19 : treeAll (tinyT 7) 19 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at20 : treeAll (tinyT 7) 20 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at22 : treeAll (tinyT 7) 22 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at24 : treeAll (tinyT 7) 24 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at26 : treeAll (tinyT 7) 26 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at28 : treeAll (tinyT 7) 28 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at32 : treeAll (tinyT 7) 32 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at64 : treeAll (tinyT 7) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at128 : treeAll (tinyT 7) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row7at256 : treeAll (tinyT 7) 256 8 = true := by decide +kernel
theorem table7 : treeAll (tinyT 7) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row7at0 (treeAll_join (treeAll_join (treeAll_join row7at8 row7at9) row7at10) (treeAll_join row7at12 row7at14))) (treeAll_join (treeAll_join (treeAll_join (treeAll_join row7at16 row7at17) (treeAll_join row7at18 row7at19)) (treeAll_join row7at20 row7at22)) (treeAll_join (treeAll_join row7at24 row7at26) row7at28))) row7at32) row7at64) row7at128) row7at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at0 : treeAll (tinyT 8) 0 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at8 : treeAll (tinyT 8) 8 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at10 : treeAll (tinyT 8) 10 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at11 : treeAll (tinyT 8) 11 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at12 : treeAll (tinyT 8) 12 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at16 : treeAll (tinyT 8) 16 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at18 : treeAll (tinyT 8) 18 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at19 : treeAll (tinyT 8) 19 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at20 : treeAll (tinyT 8) 20 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at22 : treeAll (tinyT 8) 22 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at23 : treeAll (tinyT 8) 23 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at24 : treeAll (tinyT 8) 24 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at25 : treeAll (tinyT 8) 25 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at26 : treeAll (tinyT 8) 26 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at27 : treeAll (tinyT 8) 27 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at28 : treeAll (tinyT 8) 28 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at32 : treeAll (tinyT 8) 32 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at33 : treeAll (tinyT 8) 33 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at34 : treeAll (tinyT 8) 34 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at36 : treeAll (tinyT 8) 36 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at40 : treeAll (tinyT 8) 40 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at48 : treeAll (tinyT 8) 48 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at64 : treeAll (tinyT 8) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at128 : treeAll (tinyT 8) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row8at256 : treeAll (tinyT 8) 256 8 = true := by decide +kernel
theorem table8 : treeAll (tinyT 8) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row8at0 (treeAll_join (treeAll_join row8at8 (treeAll_join row8at10 row8at11)) row8at12)) (treeAll_join (treeAll_join (treeAll_join row8at16 (treeAll_join row8at18 row8at19)) (treeAll_join row8at20 (treeAll_join row8at22 row8at23))) (treeAll_join (treeAll_join (treeAll_join row8at24 row8at25) (treeAll_join row8at26 row8at27)) row8at28))) (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row8at32 row8at33) row8at34) row8at36) row8at40) row8at48)) row8at64) row8at128) row8at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at0 : treeAll (tinyT 9) 0 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at16 : treeAll (tinyT 9) 16 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at24 : treeAll (tinyT 9) 24 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at28 : treeAll (tinyT 9) 28 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at32 : treeAll (tinyT 9) 32 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at34 : treeAll (tinyT 9) 34 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at36 : treeAll (tinyT 9) 36 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at40 : treeAll (tinyT 9) 40 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at48 : treeAll (tinyT 9) 48 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at64 : treeAll (tinyT 9) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at128 : treeAll (tinyT 9) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row9at256 : treeAll (tinyT 9) 256 8 = true := by decide +kernel
theorem table9 : treeAll (tinyT 9) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row9at0 (treeAll_join row9at16 (treeAll_join row9at24 row9at28))) (treeAll_join (treeAll_join (treeAll_join (treeAll_join row9at32 row9at34) row9at36) row9at40) row9at48)) row9at64) row9at128) row9at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at0 : treeAll (tinyT 10) 0 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at32 : treeAll (tinyT 10) 32 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at36 : treeAll (tinyT 10) 36 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at38 : treeAll (tinyT 10) 38 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at40 : treeAll (tinyT 10) 40 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at41 : treeAll (tinyT 10) 41 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at42 : treeAll (tinyT 10) 42 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at43 : treeAll (tinyT 10) 43 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at44 : treeAll (tinyT 10) 44 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at48 : treeAll (tinyT 10) 48 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at64 : treeAll (tinyT 10) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at128 : treeAll (tinyT 10) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row10at256 : treeAll (tinyT 10) 256 8 = true := by decide +kernel
theorem table10 : treeAll (tinyT 10) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join row10at0 (treeAll_join (treeAll_join (treeAll_join row10at32 (treeAll_join row10at36 row10at38)) (treeAll_join (treeAll_join (treeAll_join row10at40 row10at41) (treeAll_join row10at42 row10at43)) row10at44)) row10at48)) row10at64) row10at128) row10at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at0 : treeAll (tinyT 11) 0 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at32 : treeAll (tinyT 11) 32 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at48 : treeAll (tinyT 11) 48 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at49 : treeAll (tinyT 11) 49 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at50 : treeAll (tinyT 11) 50 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at52 : treeAll (tinyT 11) 52 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at53 : treeAll (tinyT 11) 53 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at54 : treeAll (tinyT 11) 54 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at56 : treeAll (tinyT 11) 56 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at58 : treeAll (tinyT 11) 58 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at60 : treeAll (tinyT 11) 60 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at64 : treeAll (tinyT 11) 64 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at66 : treeAll (tinyT 11) 66 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at68 : treeAll (tinyT 11) 68 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at70 : treeAll (tinyT 11) 70 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at72 : treeAll (tinyT 11) 72 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at80 : treeAll (tinyT 11) 80 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at96 : treeAll (tinyT 11) 96 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at128 : treeAll (tinyT 11) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row11at256 : treeAll (tinyT 11) 256 8 = true := by decide +kernel
theorem table11 : treeAll (tinyT 11) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join (treeAll_join row11at0 (treeAll_join row11at32 (treeAll_join (treeAll_join (treeAll_join (treeAll_join row11at48 row11at49) row11at50) (treeAll_join (treeAll_join row11at52 row11at53) row11at54)) (treeAll_join (treeAll_join row11at56 row11at58) row11at60)))) (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row11at64 row11at66) (treeAll_join row11at68 row11at70)) row11at72) row11at80) row11at96)) row11at128) row11at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at0 : treeAll (tinyT 12) 0 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at64 : treeAll (tinyT 12) 64 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at65 : treeAll (tinyT 12) 65 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at66 : treeAll (tinyT 12) 66 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at67 : treeAll (tinyT 12) 67 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at68 : treeAll (tinyT 12) 68 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at69 : treeAll (tinyT 12) 69 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at70 : treeAll (tinyT 12) 70 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at71 : treeAll (tinyT 12) 71 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at72 : treeAll (tinyT 12) 72 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at80 : treeAll (tinyT 12) 80 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at96 : treeAll (tinyT 12) 96 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at128 : treeAll (tinyT 12) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row12at256 : treeAll (tinyT 12) 256 8 = true := by decide +kernel
theorem table12 : treeAll (tinyT 12) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join row12at0 (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join (treeAll_join row12at64 row12at65) (treeAll_join row12at66 row12at67)) (treeAll_join (treeAll_join row12at68 row12at69) (treeAll_join row12at70 row12at71))) row12at72) row12at80) row12at96)) row12at128) row12at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row13at0 : treeAll (tinyT 13) 0 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row13at64 : treeAll (tinyT 13) 64 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row13at128 : treeAll (tinyT 13) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row13at256 : treeAll (tinyT 13) 256 8 = true := by decide +kernel
theorem table13 : treeAll (tinyT 13) 0 9 = true :=
  (treeAll_join (treeAll_join (treeAll_join row13at0 row13at64) row13at128) row13at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row14at0 : treeAll (tinyT 14) 0 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row14at128 : treeAll (tinyT 14) 128 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row14at256 : treeAll (tinyT 14) 256 8 = true := by decide +kernel
theorem table14 : treeAll (tinyT 14) 0 9 = true :=
  (treeAll_join (treeAll_join row14at0 row14at128) row14at256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row15at0 : treeAll (tinyT 15) 0 9 = true := by decide +kernel
theorem table15 : treeAll (tinyT 15) 0 9 = true :=
  row15at0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row16at0 : treeAll (tinyT 16) 0 9 = true := by decide +kernel
theorem table16 : treeAll (tinyT 16) 0 9 = true :=
  row16at0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row17at0 : treeAll (tinyT 17) 0 9 = true := by decide +kernel
theorem table17 : treeAll (tinyT 17) 0 9 = true :=
  row17at0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at0 : treeAll (tinyT 18) 0 8 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at256 : treeAll (tinyT 18) 256 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at272 : treeAll (tinyT 18) 272 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at280 : treeAll (tinyT 18) 280 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at288 : treeAll (tinyT 18) 288 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at292 : treeAll (tinyT 18) 292 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at296 : treeAll (tinyT 18) 296 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at304 : treeAll (tinyT 18) 304 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at320 : treeAll (tinyT 18) 320 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row18at384 : treeAll (tinyT 18) 384 7 = true := by decide +kernel
theorem table18 : treeAll (tinyT 18) 0 9 = true :=
  (treeAll_join row18at0 (treeAll_join (treeAll_join (treeAll_join (treeAll_join row18at256 (treeAll_join row18at272 row18at280)) (treeAll_join (treeAll_join (treeAll_join row18at288 row18at292) row18at296) row18at304)) row18at320) row18at384))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
private theorem row19at0 : treeAll (tinyT 19) 0 9 = true := by decide +kernel
theorem table19 : treeAll (tinyT 19) 0 9 = true :=
  row19at0
end FactorialPairs
end

namespace FactorialPairs

theorem all_rows (k : ℕ) (hl : 3 ≤ k) (hu : k < 20) :
    treeAll (tinyT k) 0 9 = true := by
  interval_cases k
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
  · exact table9
  · exact table10
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table15
  · exact table16
  · exact table17
  · exact table18
  · exact table19

theorem quad_empty (X : Quad) : False := by
  have ok := all_rows X.k X.k_ge X.k_small
  exact X.tinyT_false (treeAll_valid ok (Nat.zero_le X.t) (by have := X.t_small; omega))

theorem quad_free : QuadFree := by
  intro a c p q r s d e ha hap hpr hrd hde hes hsq hqc eq1 eq2 eq3
  exact quad_empty ⟨a,c,p,q,r,s,d,e,ha,hap,hpr,hrd,hde,hes,hsq,hqc,eq1,eq2,eq3⟩

end FactorialPairs

theorem OMA.solution : type_of% @OMA.S_oeis_a108068.main := by
  exact FactorialPairs.reduction_quad FactorialPairs.quad_free
