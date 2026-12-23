import OMAReductions.R_erdos_1156_R2
-- Step H1 of reductions/erdos-1156.R2.lean: L18 and L19 of the compiled proof.
namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
def width (n : ℕ) := powN n (1/100) / 3
def cutoff : ℕ := (fun m : ℕ => 2 ^ m)^[5] 10000
def err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
def L (n : ℕ) : ℝ := Real.log n / Real.log 2
def g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
def Win (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
def Base (n k : ℕ) : Prop := Win n (k+1)
def Short (n k l : ℕ) : Prop :=
  Win n l ∧ k < l ∧ (l : ℝ) ≤ (k : ℝ) + 1 + powN n (1/100)
variable {n : ℕ}
def pr (n : ℕ) (A : Graph n → Prop) : ℝ :=
  ((Finset.univ.filter A).card : ℝ) / (Fintype.card (Graph n) : ℝ)
abbrev Score (n : ℕ) := Graph n → ℕ → ℝ
def Necessary (U : Score n) (t : ℝ) : Prop :=
  pr n (fun G => Win n (chi G) ∧ U G (chi G) < -t) ≤ err n
def Stable (U : Score n) (t : ℝ) : Prop :=
  ∀ k l, Base n k → Short n k l → ∀ G, U G l ≤ U G k + t
def Enough (V : Score n) (t : ℝ) : Prop :=
  ∀ k, Base n k → pr n (fun G => t ≤ V G k ∧ k < chi G) ≤ err n
def Rare (U V : Score n) (t : ℝ) : Prop :=
  ∀ k, Base n k → pr n (fun G => -2*t ≤ U G k ∧ V G k < t) ≤ err n
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  num s P / s.card
def av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
  (∑ a ∈ s, Z a) / s.card
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
def eps (n : ℕ) := err n / 100
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Block n)
abbrev Item (n : ℕ) := Fam n × Fam n
def indep (G : Graph n) (U : Block n) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
def proper (G : Graph n) (P : Fam n) := ∀ U ∈ P, indep G U
def family (a : ℕ) (G : Graph n) : Fam n :=
  Finset.univ.filter fun U => U.card = a ∧ indep G U
def Y (a : ℕ) (G : Graph n) : ℝ := (family a G).card
def unionV (P : Fam n) : Block n := P.biUnion id
def leftV (P : Fam n) : Block n := Finset.univ \ unionV P
def disj (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
def d (a : ℕ) : ℝ := Nat.choose a 2
def nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
def pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
def allG (n : ℕ) : Finset (Graph n) := Finset.univ
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Sparse (n A : ℕ) (x : ℝ) : Prop :=
  |(A : ℝ) - g n| ≤ 5 ∧ nu n A = powN n x ∧ 504/1000 ≤ x ∧ x ≤ 996/1000
def Dense (n b : ℕ) (y : ℝ) : Prop :=
  |(b : ℝ) - g n| ≤ 5 ∧ nu n b = powN n (1+y) ∧ -1/100 ≤ y ∧ y ≤ 51/100
def ratioWin (n k : ℕ) : Prop := Win n k ∨ Base n k
def bins (S : Block n) (k a : ℕ) : Finset (Fam n) :=
  Finset.univ.filter fun P =>
    disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
def countK (n k : ℕ) (G : Graph n) :=
  num (bins (Finset.univ : Block n) k n) (proper G)
def lowK (n : ℕ) := ⌊(n : ℝ) / (g n + 1 / (2 * Real.sqrt (L n)))⌋₊
def highK (n : ℕ) := ⌈(n : ℝ) / (g n - 1 / (2 * Real.sqrt (L n)))⌉₊
def muChi (n : ℕ) := av (allG n) fun G => (chi G : ℝ)
def bal (n k : ℕ) (G : Graph n) : ℝ :=
  num (bins (Finset.univ : Block n) k n) fun P =>
    proper G P ∧ ∀ U ∈ P, n/k ≤ U.card ∧ U.card ≤ n/k + 1
theorem L12_aux7 (hn : cutoff ≤ n) : 2^200 ≤ L n ∧ 1 < n := by
  let f (x : ℕ) := 2^x
  have H (m : ℕ) : 10000 ≤ f^[m] 10000 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self (n := _) |>.le)
  have hm : 200 ≤ f^[3] 10000 := le_trans (by norm_num : 200 ≤ (10000:ℕ)) (H 3)
  have he : 2^(2^200) ≤ n := by
    refine le_trans ?_ hn
    change f (f 200) ≤ f^[5] 10000
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have hn' : 1 < n := lt_of_lt_of_le (by norm_num : 1 < (10000:ℕ)) ((H 5).trans hn)
  refine ⟨?_, hn'⟩
  have hr : (2:ℝ)^(2^200 : ℕ) ≤ n := by exact_mod_cast he
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl
set_option maxHeartbeats 800000 in
theorem L13_aux1 (hn : cutoff ≤ n) :
    10^20 ≤ Real.sqrt (L n) ∧ 10^40 ≤ L n ∧
    0 ≤ Real.log (L n) ∧ (Real.log (L n) + 10)^2 ≤ 1000 * Real.sqrt (L n) ∧
    Real.log (L n) + 10 ≤ Real.sqrt (L n) / 10^6 ∧
    Real.log n = L n * Real.log 2 ∧ (L n)^12 ≤ (n:ℝ) ∧ L n ≤ g n ∧ g n ≤ 2*L n-2 := by
  have hl : 10^40 ≤ L n := le_trans (by norm_num) (L12_aux7 hn).1
  have h1 : (1:ℝ) < n := by exact_mod_cast (L12_aux7 hn).2
  clear hn
  have hp : 0 < L n := by linarith
  have hq := Real.sqrt_pos_of_pos hp
  have hs := Real.sq_sqrt hp.le
  have hr : 10^20 ≤ Real.sqrt (L n) := by nlinarith
  have hy := Real.log_nonneg (show 1 ≤ L n by linarith)
  have hs' := Real.log_sqrt hp.le
  have hb := Real.pow_div_factorial_le_exp (Real.log (Real.sqrt (L n)))
    (Real.log_nonneg (by linarith)) 2
  rw [Real.exp_log hq, hs'] at hb
  norm_num at hb
  have hy2 : (Real.log (L n) + 10)^2 ≤ 1000 * Real.sqrt (L n) := by
    nlinarith [sq_nonneg (Real.log (L n) - 10)]
  have hy' : Real.log (L n) + 10 ≤ Real.sqrt (L n) / 10^6 := by
    nlinarith [mul_le_mul_of_nonneg_right hr hq.le]
  have he : Real.log n = L n * Real.log 2 := by
    unfold L
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have ha := Real.log_two_gt_d9
  have h0 : 0 < Real.log 2 := by linarith
  have hh : Real.sqrt (L n) ≤ L n := by nlinarith
  refine ⟨hr, hl, hy, hy2, hy', he, ?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by linarith)).mp
    rw [Real.log_pow, he]
    norm_num
    nlinarith
  · unfold g
    have h : 2 * Real.log (L n) / Real.log 2 ≤ L n - 2 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith
  · unfold g
    linarith [div_nonneg (show 0 ≤ 2 * Real.log (L n) by positivity) h0.le]
theorem L14_aux5 (m : ℕ) : (m.choose 2 : ℝ) = (m:ℝ)*((m:ℝ)-1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring
theorem L14_aux8 (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ) * Real.log m - m ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (0:ℝ) < m := by exact_mod_cast hm
    have hp : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hc : (0:ℝ) < m+1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc h)
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hc h)
    rw [Real.log_div hc.ne' h.ne'] at h1 h2
    rw [inv_div] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 h.le
    have h4 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ h.ne'] at h3
    rw [mul_sub, mul_div_cancel₀ _ hc.ne'] at h4
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hc.ne' hp.ne']
    constructor <;> linarith
theorem L14_aux10 (hn : cutoff ≤ n) :
    (L n)^3 ≤ (n:ℝ) ∧ 100 ≤ Real.log n ∧ Real.log n ≤ L n ∧
      Real.exp (-(L n)) ≤ err n / 2 := by
  obtain ⟨_,hl,_,_,_,he,hN,_,_⟩ := L13_aux1 hn
  clear hn
  have hl' : 1 ≤ L n := by linarith
  have h1 : 100 ≤ Real.log n := by rw [he]; nlinarith [Real.log_two_gt_d9]
  have h2 : Real.log n ≤ L n := by rw [he]; nlinarith [Real.log_two_lt_d9]
  have h3 := Real.pow_div_factorial_le_exp (L n) (by linarith) 2
  norm_num at h3
  refine ⟨(pow_le_pow_right₀ hl' (by norm_num : 3 ≤ (12:ℕ))).trans hN, h1, h2, ?_⟩
  have hm := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) h1
  rw [err, min_eq_right hm, Real.exp_neg, ← one_div, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith
def alpha (n : ℕ) : ℝ :=
  g n + (2 / Real.log 2 - 1/2) * (Real.log (L n) / Real.log 2) / L n +
    1 + 2 / Real.log 2
def expAt (n a : ℕ) := Real.log (nu n a) / Real.log n
def Scale (n a : ℕ) : Prop :=
  1 < n ∧ 1 ≤ a ∧ (a : ℝ) ≤ alpha n ∧ alpha n < (a : ℝ) + 1 ∧ |(a : ℝ) - g n| ≤ 4 ∧
  |expAt n a - (alpha n - a)| ≤ 1/1000 ∧
  |expAt n (a-1) - expAt n a - 1| ≤ 1/1000 ∧
  0 < nu n a ∧ 0 < nu n (a-1)
set_option maxHeartbeats 600000 in
theorem L18_aux1 (n m : ℕ) (hm : 1 ≤ m) (h : (m:ℝ)^2 + m ≤ n) :
    0 < nu n m ∧
    let x := (m:ℝ)*(Real.log n - Real.log m + 1 - Real.log 2 * (m-1:ℝ)/2)
    x - (2 + Real.log m) ≤ Real.log (nu n m) ∧ Real.log (nu n m) ≤ x := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by nlinarith
  have hmn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by nlinarith)
  have hm' : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hc : 0 < (n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hmn
  have h1 : ((m.factorial:ℝ) * (n.choose m:ℝ)) ≤ (n:ℝ)^m := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m ▸
      Nat.descFactorial_le_pow n m : m.factorial * n.choose m ≤ n^m)
  have h2 : ((n:ℝ)+1-m)^m ≤ (m.factorial:ℝ) * (n.choose m:ℝ) := by
    have h2 := Nat.pow_sub_le_descFactorial n m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
    have h2' := Nat.cast_le (α := ℝ) |>.mpr h2
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_mul] at h2'
    exact h2'
  have h3 : 0 < (n:ℝ)+1-m := by nlinarith
  have h4 := Real.log_le_log (mul_pos hm' hc) h1
  have h5 := Real.log_le_log (pow_pos h3 _) h2
  rw [Real.log_mul hm'.ne' hc.ne', Real.log_pow] at h4 h5
  have h6 : (m:ℝ)*Real.log n - 1 ≤ m * Real.log ((n:ℝ)+1-m) := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hn0 h3)
    rw [Real.log_div hn0.ne' h3.ne', div_sub_one h3.ne'] at hx
    have hy : (m:ℝ)*(((n:ℝ) - (n+1-m))/(n+1-m)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ h3]
      nlinarith
    linarith only [hy,mul_le_mul_of_nonneg_left hx hm0.le]
  have hu : 0 < nu n m := by unfold nu; positivity
  refine ⟨hu, ?_⟩
  intro x
  rw [nu, Real.log_mul hc.ne' (by positivity), Real.log_rpow (by norm_num), d, L14_aux5]
  obtain ⟨hf,hf'⟩ := L14_aux8 m hm
  unfold x
  constructor <;> linarith only [h4,h5,h6,hf,hf']
theorem L18_aux2 (hn : cutoff ≤ n) {m : ℕ} (hm : |(m:ℝ)-g n| ≤ 6) :
    1 ≤ m ∧ (m:ℝ)^2 + m ≤ n ∧ m ≤ 2 * L n ∧
    2 * L n - (m:ℝ) ≤ 4 * Real.log (L n) + 8 := by
  obtain ⟨_,hl,hy,_,_,_,_,hg,_⟩ := L13_aux1 hn
  have hn3 := (L14_aux10 hn).1
  clear hn
  have hp : 0 < L n := by linarith
  have ha := Real.log_two_gt_d9
  have ha0 : 0 < Real.log 2 := by linarith
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
    (show (2:ℝ)^6 ≤ L n by linarith)
  rw [Real.log_pow] at h1
  norm_num at h1
  have h2 : 12 ≤ 2 * Real.log (L n) / Real.log 2 := (le_div_iff₀ ha0).mpr (by linarith)
  have h3 : 2 * Real.log (L n) / Real.log 2 ≤ 4 * Real.log (L n) :=
    (div_le_iff₀ ha0).mpr (by nlinarith)
  rw [abs_le] at hm
  have hm' : (1:ℝ) ≤ m := by linarith only [hm.1,hl,hg]
  have h4 : (m:ℝ) ≤ 2 * L n := by unfold g at hm; linarith
  refine ⟨by exact_mod_cast hm', ?_, h4, ?_⟩
  · have h5 := mul_le_mul_of_nonneg_right (show 6 ≤ L n by linarith) (sq_nonneg (L n))
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) h4 2
    nlinarith only [h5,h6,h4,hl,hn3]
  · unfold g at hm
    linarith only [hm.1,h3]
set_option maxHeartbeats 1000000 in
theorem L18_aux3 (hn : cutoff ≤ n) {m : ℕ} (hm : |(m:ℝ)-g n| ≤ 6) :
    0 < nu n m ∧ |expAt n m - (g n + 1 + 2/Real.log 2 - m)| ≤ 1/10000 := by
  obtain ⟨hm1,hm2,hm3,hm4⟩ := L18_aux2 hn hm
  obtain ⟨hu,hx,hx'⟩ := L18_aux1 n m hm1 hm2
  obtain ⟨hr,hl,hy,_,hy',he,_,_,_⟩ := L13_aux1 hn
  have hn0 := (L14_aux10 hn).2.1
  clear hn
  let a := Real.log 2
  let y := Real.log (L n)
  let R := g n + 1 + 2/a - m
  have hp : 0 < L n := by linarith
  have ha : 0.69 ≤ a := by unfold a; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.70 := by unfold a; linarith [Real.log_two_lt_d9]
  have ha0 : 0 < a := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have hN : L n * 0.69 ≤ Real.log n := by rw [he]; exact mul_le_mul_of_nonneg_left ha hp.le
  have hN0 : 0 < Real.log n := by linarith
  have hm' := Real.log_le_log hm0 hm3
  rw [Real.log_mul (by norm_num) hp.ne'] at hm'
  have hd := Real.log_le_sub_one_of_pos (show 0 < 2*L n/(m:ℝ) by positivity)
  rw [Real.log_div (by positivity) hm0.ne', Real.log_mul (by norm_num) hp.ne'] at hd
  have hd' := mul_le_mul_of_nonneg_left hd hm0.le
  rw [mul_sub _ (_ / _) _, mul_div_cancel₀ _ hm0.ne'] at hd'
  have hR : a*R = 2*Real.log n - 2*(a+y) + 2 - a*((m:ℝ)-1) := by
    change Real.log n = L n * a at he
    rw [he]
    change a*(2*L n-2*y/a-2+1+2/a-m) = _
    field_simp
    ring
  have hR' : -10 ≤ a*R ∧ a*R ≤ 10 := by
    rw [abs_le] at hm
    have h0 : a*R = a*(g n + 1 - m)+2 := by
      unfold R
      field_simp
      ring
    rw [h0]
    constructor <;> nlinarith only [ha,ha',hm.1,hm.2]
  have hbal : Real.log n * R - (m:ℝ)/2*(a*R) = (2*L n-m)/2*(a*R) := by
    rw [he]
    unfold a
    ring
  have hb : 0 ≤ 2*L n-(m:ℝ) := by linarith only [hm3]
  have hB1 := mul_le_mul_of_nonneg_left hR'.1 hb
  have hB2 := mul_le_mul_of_nonneg_left hR'.2 hb
  have herr : 30*(y+10) ≤ (1/10000)*Real.log n := by
    unfold y
    linarith only [hy',hs,hN,hl]
  refine ⟨hu, ?_⟩
  change |Real.log (nu n m)/Real.log n - R| ≤ _
  rw [abs_le]
  have ht := congrArg (fun z : ℝ => (m:ℝ)*z) hR
  have ht' := mul_le_mul_of_nonneg_left hm' hm0.le
  simp only [a,y] at ht hB1 hB2 hbal herr ha'
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hN0]
    linarith only [hx,ht,ht',hB2,hbal,herr,hm4,hy,hm',ha']
  · rw [sub_le_iff_le_add, div_le_iff₀ hN0]
    linarith only [hx',ht,hd',hB1,hbal,herr,hm4,hy]
theorem L18_aux4 (hn : cutoff ≤ n) :
    let r := g n + 1 + 2/Real.log 2
    r ≤ alpha n ∧ alpha n ≤ r + 1/10000 ∧
    g n + 1 ≤ alpha n ∧ alpha n ≤ g n + 4 := by
  intro r
  obtain ⟨hr,hl,hy,_,hy',_,_,_,_⟩ := L13_aux1 hn
  clear hn
  have hp : 0 < L n := by linarith
  have ha : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha' : Real.log 2 ≤ 0.70 := by linarith [Real.log_two_lt_d9]
  have ha0 : 0 < Real.log 2 := by linarith
  have hss := Real.sq_sqrt hp.le
  have hs : Real.sqrt (L n) ≤ L n := by nlinarith only [hr,hss]
  have h1 : 1 ≤ 2/Real.log 2 := (le_div_iff₀ ha0).mpr (by linarith)
  have h2 : 2/Real.log 2 ≤ 2.9 := (div_le_iff₀ ha0).mpr (by linarith)
  have h3 : Real.log (L n)/Real.log 2 ≤ 2*Real.log (L n) :=
    (div_le_iff₀ ha0).mpr (by nlinarith only [ha,hy])
  have h4 : 0 ≤ Real.log (L n)/Real.log 2 := by positivity
  let e := (2 / Real.log 2 - 1/2) * (Real.log (L n) / Real.log 2) / L n
  have he : alpha n = r + e := by unfold alpha r e; ring
  have hlo : 0 ≤ e := div_nonneg (mul_nonneg (by linarith) h4) hp.le
  have hhi : e ≤ 1/10000 := by
    unfold e
    apply (div_le_iff₀ hp).mpr
    have h := mul_le_mul_of_nonneg_right (show 2 / Real.log 2 - 1/2 ≤ 3 by linarith) h4
    linarith only [h, h3, hy', hs, hl]
  unfold r at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem L18 (hn : cutoff ≤ n) : Scale n ⌊alpha n⌋₊ := by
  let m := ⌊alpha n⌋₊
  have hn' := (L12_aux7 hn).2
  have hl := (L13_aux1 hn).2.1
  have hg := (L13_aux1 hn).2.2.2.2.2.2.2.1
  obtain ⟨hlow,hhigh,hl',hh'⟩ := L18_aux4 hn
  have ha : 1 ≤ alpha n := by linarith only [hl,hg,hl']
  have hm : 1 ≤ m := Nat.le_floor (by simpa using ha)
  have hlo : (m:ℝ) ≤ alpha n := Nat.floor_le (by linarith only [ha])
  have hhi : alpha n < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hmg : |(m:ℝ) - g n| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith only [hl',hh',hlo,hhi]
  obtain ⟨hu,hx⟩ := L18_aux3 hn (hmg.trans (by norm_num : (4:ℝ) ≤ 6))
  have hmg' : |((m-1 : ℕ):ℝ) - g n| ≤ 6 := by
    rw [Nat.cast_sub hm, Nat.cast_one, abs_le]
    rw [abs_le] at hmg
    constructor <;> linarith only [hmg.1, hmg.2]
  obtain ⟨hv,hy⟩ := L18_aux3 hn hmg'
  refine ⟨hn',hm,hlo,hhi,hmg,?_,?_,hu,hv⟩
  · rw [abs_le] at hx ⊢
    constructor <;> linarith only [hx.1,hx.2,hlow,hhigh]
  · rw [abs_le] at hx hy ⊢
    rw [Nat.cast_sub hm, Nat.cast_one] at hy
    change -(1/1000:ℝ) ≤ expAt n (m-1) - expAt n m - 1 ∧
      expAt n (m-1) - expAt n m - 1 ≤ 1/1000
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
theorem L19 {a : ℕ} (ha : Scale n a) :
    Sparse n a (expAt n a) ∨ Dense n a (expAt n a - 1) ∨
      Dense n (a-1) (expAt n (a-1) - 1) := by
  obtain ⟨hn,ha,hlo,hhi,hg,hx,hy,hu,hv⟩ := ha
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have e (i : ℕ) (h : 0 < nu n i) : nu n i = powN n (expAt n i) := by
    unfold powN expAt
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n), mul_div_cancel₀ _ (Real.log_pos hn').ne',
      Real.exp_log h]
  have he (i : ℕ) (h : 0 < nu n i) : nu n i = powN n (1+(expAt n i - 1)) := by
    rw [show 1+(expAt n i - 1) = expAt n i by ring]
    exact e i h
  rw [abs_le] at hg hx hy
  by_cases hc : expAt n a < 504/1000
  · right; right
    refine ⟨?_, he _ hv, by linarith, by linarith⟩
    rw [Nat.cast_sub ha, Nat.cast_one, abs_le]
    constructor <;> linarith
  by_cases hd : expAt n a ≤ 996/1000
  · exact Or.inl ⟨by rw [abs_le]; constructor <;> linarith, e _ hu, le_of_not_gt hc, hd⟩
  right; left
  exact ⟨by rw [abs_le]; constructor <;> linarith, he _ hu, by linarith, by linarith⟩
def VarianceBound (n a : ℕ) : Prop :=
  av (allG n) (Y a) = nu n a ∧
  av (allG n) (fun G => (Y a G - nu n a)^2) ≤
    1000 * ((L n)^4 / (n : ℝ)^2 * (nu n a)^2 + nu n a)
def wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
def Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
def distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
def Saddle (M K c : ℕ) (z : ℝ) : Prop :=
  0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
def zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
def S (M K c : ℕ) : ℝ :=
  let z := zeta M K c
  M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
def topCount (M K c : ℕ) : ℝ := K * distSize c (zeta M K c) c
def Dscore (n M K c : ℕ) := S M K c - (topCount M K c)^2 / (2*nu n c)
abbrev Profile := ℕ → ℕ
def shapes (R : Block n) (K c : ℕ) (r : Profile) : Finset (Fam n) :=
  (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
    (P.filter fun U => U.card = i).card = r i
def edgesIn (c : ℕ) (r : Profile) : ℝ :=
  ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
def multiplicity (M c : ℕ) (r : Profile) : ℝ :=
  M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
def Rounded (n M K c : ℕ) (r : Profile) : Prop :=
  (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
  (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
  (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
    r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
  (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
def Params (n M K c : ℕ) : Prop :=
  85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
  |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
def SubGaussian (M K c : ℕ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
    Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
def ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
  Rounded n M K c r ∧
  |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
def Catalog (n : ℕ) : Prop :=
  ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
    SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
structure Trial (n : ℕ) where
  C : Finset (Item n)
  term : Item n → Graph n → ℝ
  raw : Item n → ℝ
  norm : ℝ
  near : Item n → Item n → Prop
  farCost : Item n → Item n → ℝ
  nearCost : Item n → Item n → ℝ
  loss : ℝ
  cap : ℝ
def Trial.Z (T : Trial n) (G : Graph n) := ∑ i ∈ T.C, T.term i G
def Trial.Valid (T : Trial n) (s : Finset (Graph n)) (k : ℕ) : Prop :=
  ∀ G ∈ s, k < chi G → T.Z G = 0
def Trial.ScaleOK (T : Trial n) : Prop :=
  0 < T.norm ∧ 0 ≤ T.loss ∧ 0 ≤ T.cap ∧ T.loss * T.cap ≤ eps n * T.norm ∧
  (∀ i ∈ T.C, 0 ≤ T.raw i) ∧ (1-eps n)*T.norm ≤ ∑ i ∈ T.C, T.raw i ∧
  (∑ i ∈ T.C, T.raw i) ≤ T.norm
def Trial.First (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, (1-eps n)*T.raw i ≤ av s (T.term i)
def Trial.Far (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, ¬ T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤
      (1+eps n) * (T.raw i * T.raw j * T.farCost i j)
def Trial.Close (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤ T.raw i * T.loss * T.nearCost i j
def Trial.FarSum (T : Trial n) : Prop :=
  (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j, T.raw i * T.raw j * T.farCost i j)
    ≤ (1+eps n)*T.norm^2
def Trial.CloseSum (T : Trial n) : Prop :=
  ∀ i ∈ T.C, (∑ j ∈ T.C with T.near i j, T.nearCost i j) ≤ T.cap
section Avoidance
variable {ι : Type} [Fintype ι]
def allOn (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
def probBits (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
  ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
def avoids {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
  ∀ j, ¬ E j ⊆ R
def BitLoss : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (U : Finset α)
    (D : Finset (Fin m)), (∀ i ∈ D, ¬ Disjoint (E i) U) →
    let C := probBits p (avoids E)
    let change := allOn p U - probBits p (fun R => U ⊆ R ∧ avoids E R) / C
    let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
    let q := fun i => allOn p (E i \ U)
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ N \ D, q i
    let loss := ∑ i ∈ D, q i *
      (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
        allOn p (E j \ (U ∪ E i)))
    let cov := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
    0 ≤ change ∧ change ≤ allOn p U * (r+s) ∧
    |change-cov| ≤ 10*allOn p U*(s + r^2 + loss)
def NoHits : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (t : ℝ),
    0 ≤ t → t ≤ 1/4 →
    (∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t) →
    let J := (Finset.univ : Finset (Fin m × Fin m)).filter
      fun ij => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2)
    let cov := fun ij : Fin m × Fin m =>
      allOn p (E ij.1 ∪ E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
    let a := ∑ i, allOn p (E i)
    let sqs := ∑ i, (allOn p (E i))^2
    let L0 := Real.log (probBits p (avoids E))
    L0 ≤ -a + (∑ ij ∈ J, cov ij)/(1-2*t) ∧
    ∀ D ⊆ J,
      let corr := ∑ ij ∈ D,
        let U := E ij.1 ∪ E ij.2
        allOn p U * (∑ k ∈ Finset.univ with k ≠ ij.1 ∧ k ≠ ij.2 ∧ ¬ Disjoint (E k) U,
          allOn p (E k \ U))
      (-a) - 2*sqs + (∑ ij ∈ D, cov ij) - corr ≤ L0
end Avoidance
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
def absent (G : Graph n) (R : Block n) := (pairs R).filter (indep G)
def edgeCount (G : Graph n) : ℝ := (absent G Finset.univ).card
def component (H : Fam n) (U : Block n) : Fam n :=
  H.filter fun V => Relation.ReflTransGen
    (fun X Y => X ∈ H ∧ Y ∈ H ∧ ¬ Disjoint X Y) U V
def regular (n A : ℕ) (H : Fam n) : Prop :=
  (H.card : ℝ) ≤ 2*nu n A ∧
  (∀ U ∈ H, U.card = A ∧ (component H U).card ≤ 1100) ∧
  ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1
def typical (n A : ℕ) (H : Fam n) : Prop :=
  regular n A H ∧ num H (fun U => 1 < (component H U).card) ≤
    nu n A * powN n (-2/1000)
def matchings (H : Fam n) (j : ℕ) := H.powerset.filter fun P => P.card = j ∧ disj P
def maxSet (H : Fam n) : Finset ℕ :=
  (Finset.range (H.card + 1)).filter fun j => (matchings H j).Nonempty
def value (A k : ℕ) (H : Fam n) (j : ℕ) : ℝ :=
  Dscore n (n-A*j) (k-j) (A-1) + Real.log (matchings H j).card
def sparseD (A k : ℕ) (H : Fam n) : ℝ :=
  if h : (maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
def Uthin (n A : ℕ) : Score n := fun G k => sparseD A k (family A G)
def thinT (n : ℕ) := powN n (1/4)
def PoissonLaw (n A : ℕ) : Prop :=
  ∀ H : Fam n, regular n A H →
    let m := Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)
    |pr n (fun G => family A G = H) - m| ≤ eps n * m
def samples (n A : ℕ) := ⌊2*nu n A⌋₊
def seqSpace (n A : ℕ) :=
  (Finset.univ : Finset (Fin (samples n A) → Block n)).filter
    fun s => ∀ i, (s i).card = A
def pref {m : ℕ} (s : Fin m → Block n) (j : ℕ) :=
  (Finset.univ.filter fun i : Fin m => i.val < j).image s
def mix (n A : ℕ) (P : Fam n → Prop) : ℝ :=
  ∑ j ∈ Finset.range (samples n A + 1),
    (Real.exp (-nu n A) * (nu n A)^j / j.factorial) *
      mass (seqSpace n A) (fun s => P (pref s j))
def Approx (n A : ℕ) : Prop :=
  ∀ P : Fam n → Prop, pr n (fun G => P (family A G)) ≤ mix n A P + err n / 8
def SparseDiff (n A : ℕ) : Prop :=
  (∀ k l, Base n k → Short n k l → ∀ j ≤ samples n A,
    Dscore n (n-A*j) (l-j) (A-1) ≤ Dscore n (n-A*j) (k-j) (A-1) + thinT n) ∧
  (∀ k, ratioWin n k → ∀ j < samples n A,
    Dscore n (n-A*j) (k-j) (A-1) + Real.log n / 500 ≤
      Dscore n (n-A*(j+1)) (k-(j+1)) (A-1))
variable {A b k : ℕ} {x y : ℝ}
def thin (n A : ℕ) : Score n := fun G k =>
  if typical n A (family A G) then Uthin n A G k else 0
def Visits (n A k : ℕ) : Prop :=
  mass (seqSpace n A) (fun s =>
    powN n (251/1000) < num (Finset.range (samples n A + 1))
       (fun j => |sparseD A k (pref s j)| ≤ 2*thinT n)) ≤ err n/8
def PoisWeights (n A : ℕ) : Prop :=
  let π := fun j : ℕ => Real.exp (-nu n A) * (nu n A)^j / j.factorial
  let R := Finset.range (samples n A + 1)
  (seqSpace n A).Nonempty ∧ (∑ j ∈ R, π j) ≤ 1 ∧
    ∀ j ∈ R, 0 ≤ π j ∧ π j ≤ err n/4 / powN n (251/1000)
def admissS (H P : Fam n) : Prop :=
  ∀ U ∈ P, (U ∩ unionV H).card ≤ 1100 ∧
    ∀ V ∈ H, (U ∩ unionV (component H V)).card ≤ 1
def smallY (c : ℕ) (R : Block n) (G : Graph n) : ℝ :=
  num (family c G) (fun U => U ⊆ R)
def Ipair (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
def bigJ (c : ℕ) (P Q : Fam n) : ℝ :=
  num (P ×ˢ Q) fun UV => 3*c < 4*(UV.1 ∩ UV.2).card
def cores (P Q : Fam n) : ℝ :=
  ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
    then ((uv.1 ∩ uv.2).card : ℝ) else 0
def agreeCost (H P Q : Fam n) : ℝ :=
  1 / pwr (inside Q \ (inside P ∪ inside H)).card
def tokens (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) : Finset (Item n) :=
  Finset.univ.filter fun i =>
    i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
def sparseTrial (A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Trial n :=
  let B := A-1
  let M := n-A*j
  let D := matchings H j
  let R := leftV H
  let N := d n
  let V := nu R.card B
  let f := edgesIn B r
  let q := (r B : ℝ)/V
  let h := 2*(q*V*d B-f)/N
  let extn := (r B : ℝ)*n/pwr B
  let lam := (r B : ℝ)^2/nu M B
  let W := fun G : Graph n => Real.exp
    (-q*(smallY B R G + A*nu n A - V) + h*(edgeCount G - N/2))
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - lam/2 - extn)
  { C := tokens D (k-j) B r (admissS H)
    term := fun i G => if proper G i.2 ∧ W G ≤ Real.exp (powN n (249/1000)) then W G else 0
    raw := fun _ => a
    norm := D.card * multiplicity M B r * a
    near := fun i u => (1-Real.exp (-1000000))*M < cores i.2 u.2
    farCost := fun i u =>
      let I := Ipair i.2 u.2
      let J := bigJ B i.2 u.2
      Real.exp (I*Real.log 2 - f^2/N - lam + 2*f*I/N + 2*q*J + 2*J*n/pwr B)
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (249/1000))
    cap := Real.exp (powN n (1/10)) }
structure ThinSetup (n A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Prop where
  hk : Base n k
  ht : typical n A H
  he : (fibers A H).Nonempty
  hj : j ∈ maxSet H
  high : thinT n ≤ value A k H j
  best : value A k H j = sparseD A k H
  unused : ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750)
  profile : ProfileOK n (n-A*j) (k-j) (A-1) r
variable {H : Fam n} {j : ℕ} {r : Profile}
def forcePhi (A : ℕ) (H P : Fam n) (R : Block n) (q h : ℝ) : ℝ :=
  av ((allG n).filter (fun G => proper G (H ∪ P))) fun G =>
    if family A G = H then Real.exp (-q*smallY (A-1) R G + h*(edgeCount G - d n/2)) else 0
def PlantedPhi (A : ℕ) (x : ℝ) (H : Fam n) (k j : ℕ) (r : Profile) : Prop :=
  ∀ q h : ℝ, 0 ≤ q → q ≤ (L n)^10 * powN n (-x) → |h| ≤ (L n)^10/n →
    let C := (sparseTrial A k H j r).C
    ∀ i ∈ C, ∀ Q : Fam n, (Q = ∅ ∨ ∃ u ∈ C, u.2 = Q) →
    let P := i.2
    let B := A-1
    let R := leftV H
    let V := nu R.card B
    let xi := h/2-q*V*d B/d n
    let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
    let safe := num P (fun U => U.card = B) + num Q (fun U => U.card = B) - 2*bigJ B P Q
    let f := ((inside (H ∪ (P ∪ Q))).card : ℝ)
    let a := -nu n A + q*(A*nu n A-V) + xi*f + d n*xi^2/2 + q^2*V/2 -
      q*cnt - safe*n/pwr B
    let v := forcePhi A H (P ∪ Q) R q h
    v ≤ Real.exp (a + eps n/100) ∧ (Q = ∅ → Real.exp (a - eps n/100) ≤ v)
def UnrestrictedPhi (A : ℕ) (H : Fam n) : Prop :=
  ∀ j ∈ maxSet H, ∀ D ∈ matchings H j, ∀ k, Win n k →
    ∀ P ∈ bins (leftV D) (k-j) (A-1),
    let B := A-1
    let V := nu n B
    let q := topCount (n-A*j) (k-j) B / V
    forcePhi A H P Finset.univ q 0 ≤ Real.exp
      (-nu n A - q*V + q^2*V/2 - q * num P (fun U => U.card = B) + powN n (1/10))
def fewB (n A : ℕ) (x : ℝ) (G : Graph n) :=
  Y (A-1) G ≤ nu n (A-1) + powN n ((1+x)/2 + 1/1000)
def FirstCost (n A : ℕ) (x : ℝ) (H : Fam n) : Prop :=
  ∀ k, Win n k → ∀ j ∈ maxSet H,
    av (fibers A H) (fun G => if fewB n A x G then
      ∑ P ∈ matchings H j, num (bins (leftV P) (k-j) (A-1)) (proper G)
      else 0) ≤ Real.exp (value A k H j + thinT n / 2)
def NoBoost (n A : ℕ) (H : Fam n) : Prop :=
  ∀ j ∈ maxSet H, ∀ P ∈ matchings H j, ∀ k, Win n k → ∀ r : Profile,
    av (shapes (leftV P) (k-j) (A-1) r) (fun Q => (2 : ℝ)^Ipair H Q)
      ≤ Real.exp (powN n (1/10))
structure Row where
  rho : ℕ
  lam : ℕ
  u : ℕ
  off : ℕ
def row (y : ℝ) : Row :=
  if y ≤ 75/1000 then ⟨54,167,0,0⟩ else
  if y ≤ 16/100 then ⟨77,238,4300,2724⟩ else
  if y ≤ 25/100 then ⟨89,276,4000,2634⟩ else
  if y ≤ 33/100 then ⟨102,317,3730,2554⟩ else
  if y ≤ 40/100 then ⟨118,369,3540,2484⟩ else
  if y ≤ 46/100 then ⟨128,402,3350,2424⟩ else ⟨140,442,3200,2374⟩
def rho (y : ℝ) := ((row y).rho : ℝ)/1000
def lam (y : ℝ) := ((row y).lam : ℝ)/1000
def pad (y : ℝ) := rho y + 2/1000
def margin (y : ℝ) : Prop :=
  0 < rho y ∧ pad y ≤ 142/1000 ∧
  -2*Real.log (1-pad y)/Real.log 2 < lam y ∧ lam y - y ≤ 177/1000 ∧
  235/1000 ≤ (1+y)/2-1/100-max y (lam y)
def entropyRow (y : ℝ) : Prop :=
  let p := rho y - 1/1000
  let u := ((row y).u : ℝ)/1000
  let off := ((row y).off : ℝ)/1000
  let w := fun i : ℕ => u^i * (2 : ℝ)^(-d i)
  let R := ∑ i ∈ Finset.Icc (1 : ℕ) 10, w i
  let h := p*off / (3/2*(1-p))
  off < 2/Real.log 2 - y ∧
  (∑ i ∈ Finset.Icc (1 : ℕ) 10, ((i : ℝ)-off)*w i) + 2*(11-off)*w 11 < 0 ∧
  1 < p*R ∧
  p*Real.log (1/(p*R)) - (1-p)*Real.log (1-p) - p*h*off + (1-p)*3/4*h^2 < -3/1000
def available (b : ℕ) (H : Fam n) := H ∪
  (Finset.univ.filter fun U : Block n => U.card = b+1 ∧ U.powersetCard b ⊆ H)
def packs (b : ℕ) (H : Fam n) (p : ℝ) :=
  (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
def logWt (b k : ℕ) (P : Fam n) := S (leftV P).card (k-P.card) (b-1)
def ZZ (b k : ℕ) (H : Fam n) (p : ℝ) :=
  ∑ P ∈ packs b H p, Real.exp (logWt b k P)
def Zscore (n b : ℕ) (p : ℝ) : Score n := fun G k => Real.log (ZZ b k (family b G) p)
def bigT (n : ℕ) := powN n (21/100)
def scarce (b : ℕ) (G : Graph n) : Prop :=
  family (b+2) G = ∅ ∧ Y (b+1) G ≤ powN n (53/100) ∧
  ((available b (family b G) \ family b G).card : ℝ) ≤ powN n (53/100)
def Can (b k : ℕ) (p : ℝ) (G : Graph n) := ∃ P ∈ packs b (family b G) p,
  ∃ Q ∈ bins (leftV P) (k-P.card) (b-1), proper G Q
def FitOpt (n b : ℕ) (y : ℝ) : Prop :=
  pr n (fun G => Win n (chi G) ∧ ¬ Can b (chi G) (rho y) G) ≤ err n/2
def kCross (n b : ℕ) (k : ℕ) : Prop :=
  Win n k ∧ powN n (4/5) ≤ S n k (b-1) ∧ S n k (b-1) ≤ powN n (4/5) + (L n)^3
def ManyBig (b k : ℕ) (y : ℝ) (G : Graph n) : Prop :=
  ∃ P ∈ bins (Finset.univ : Block n) k (b+1), proper G P ∧
    num P (fun U => U.card = b+1) ≤ powN n (53/100) ∧
    (rho y - 1/1000)*k ≤ num P (fun U => U.card = b)
def ratioCount (b k : ℕ) (p : ℝ) (G : Graph n) : ℝ :=
  (∑ P ∈ packs b (family b G) p, num (bins (leftV P) (k-P.card) (b-1)) (proper G))
    / ZZ b k (family b G) p
def steps (n : ℕ) (y : ℝ) := ⌊powN n ((1+y)/2-1/100)⌋₊
def lag (n : ℕ) (y : ℝ) := ⌈(steps n y : ℝ)/(L n)^2⌉₊
def paths (n b : ℕ) (y : ℝ) :=
  (Finset.univ : Finset (Graph n)) ×ˢ
    ((Finset.univ : Finset (Fin (steps n y) → Block n)).filter fun s => ∀ i, (s i).card = b)
def planted {m : ℕ} (w : Graph n × (Fin m → Block n)) (i : ℕ) : Graph n where
  Adj u v := w.1.Adj u v ∧ ∀ j : Fin m, j.val < i → ¬ (u ∈ w.2 j ∧ v ∈ w.2 j)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, fun j hj ha => h.2 j hj ha.symm⟩
  loopless := by
    constructor
    exact fun u h => w.1.loopless.irrefl u h.1
def Marginals (n b : ℕ) (y : ℝ) : Prop :=
  ∀ i ≤ steps n y, ∀ P : Graph n → Prop,
    |pr n P - mass (paths n b y) (fun w => P (planted w i))| ≤ err n/8
def plantRatio (b k : ℕ) (P : Fam n) :=
  Real.exp (S ((leftV P).card-b) (k-P.card-1) (b-1) - logWt b k P)
def GrowthRates (n b : ℕ) (y : ℝ) (k : ℕ) : Prop :=
  ∀ G : Graph n, ∀ P ∈ packs b (family b G) (rho y + 1/1000),
    let D := nu (leftV P).card b / nu n b
    powN n (-lam y) ≤ D ∧ powN n (-y) / (L n)^2 ≤ D*plantRatio b k P ∧
    plantRatio b k P ≤ powN n (lam y-y)
def Growth (n b : ℕ) (y : ℝ) (k : ℕ) : Prop :=
  mass (paths n b y) (fun w => ∃ i, i + lag n y ≤ steps n y ∧
    Zscore n b (pad y) (planted w (i+lag n y)) k <
    Zscore n b (rho y) (planted w i) k + powN n (22/100)) ≤ err n/8
def tests (b : ℕ) (H : Fam n) := (Finset.univ : Block n).powersetCard b \ H
def free (H : Fam n) (U : Block n) := pairs U \ inside H
def exceptional (b : ℕ) (H : Fam n) :=
  (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
def ordinary (b : ℕ) (H : Fam n) := tests b H \ exceptional b H
def fair (F : Fam n) := 1 / pwr F.card
def RegularB (b : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  (∀ v : Fin n, num (inside H) (fun e => v ∈ e) ≤ powN n (max 0 y + 1/10000)) ∧
  (H.card : ℝ) ≤ powN n (1+y+1/10000) ∧
  (∑ U ∈ exceptional b H, fair (free H U)) ≤ powN n (56/100)
def bias (b : ℕ) (H : Fam n) (e : Block n) :=
  2*mass (fibers b H) (fun G => indep G e) - 1
def theta (n b : ℕ) := nu n b * d b / d n
def localTheta (b : ℕ) (H : Fam n) (e : Block n) :=
  ∑ U ∈ ordinary b H with e ∈ free H U, fair (free H U)
def penalty (b : ℕ) (H : Fam n) (e : Block n) :=
  localTheta b H e * (1-(d b-1)*theta n b) + (theta n b)^2/2
def bitTilt (b : ℕ) (H : Fam n) : Prop :=
  let D := free H Finset.univ
  (∑ e ∈ D, |bias b H e + theta n b|) ≤ powN n (105/100) ∧
  ∀ h : Block n → ℝ, (∀ e ∈ D, |h e| ≤ (L n)^6/n) →
    |Real.log (av (fibers b H) (fun G =>
        Real.exp (∑ e ∈ D, if indep G e then h e else 0))) -
      (∑ e ∈ D, (h e*(1+bias b H e)/2 + (h e)^2/8))| ≤ eps n/100
def capOK (H P : Fam n) : Prop := ∀ U ∈ P, (pairs U ∩ inside H).card ≤ 4
def partWeight (b : ℕ) (H P : Fam n) : ℝ :=
  if capOK H P then
    ∏ e ∈ inside P, if e ∈ inside H then (2 : ℝ) else Real.exp (-penalty b H e)
  else 0
def normalizer (b : ℕ) (H : Fam n) (K : ℕ) (r : Profile) (R : Block n) :=
  av (shapes R K (b-1) r) (partWeight b H)
def star (U : Block n) (v : Fin n) := pairs (insert v U) \ pairs U
def stars (c : ℕ) (H P : Fam n) :=
  (P ×ˢ (Finset.univ : Block n)).filter fun uv =>
    uv.1.card = c ∧ uv.2 ∉ uv.1 ∧ Disjoint (pairs (insert uv.2 uv.1)) (inside H)
def admB (b : ℕ) (H P : Fam n) : Prop :=
  let W := inside P \ inside H
  let E := exceptional b H
  capOK H P ∧ Ipair H P ≤ powN n (55/100) ∧
  (∑ U ∈ E with ¬ Disjoint (free H U) W, fair (free H U \ W)) ≤ powN n (-1/10) ∧
  (∑ uv ∈ stars (b-1) H P,
     ∑ U ∈ E with ¬ Disjoint (free H U) (star uv.1 uv.2),
       fair (free H U ∪ star uv.1 uv.2)) ≤ powN n (-1/10)
def goodPack (b : ℕ) (H P : Fam n) : Prop :=
  (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
  num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
def chosen (b _k : ℕ) (y : ℝ) (H : Fam n) :=
  (packs b H (pad y)).filter (goodPack b H)
def HalfGood (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  ZZ b k H (pad y)/2 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P)
def Good (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  RegularB b y H ∧ ((available b H \ H).card : ℝ) ≤ powN n (53/100) ∧ HalfGood b k y H
def retained (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) :=
  (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
structure Batch (n b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop where
  hk : Base n k
  he : (fibers b H).Nonempty
  hg : Good b k y H
  ne : (retained b k y H M K).Nonempty
  params : Params n M K (b-1)
  score : bigT n - 4*Real.log n ≤ Real.log (retained b k y H M K).card + S M K (b-1)
  prof : ProfileOK n M K (b-1) r
variable {M K : ℕ}
def Normal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    let a := normalizer b H K r R
    0 < a ∧ edgesIn (b-1) r / d M * (∑ e ∈ pairs R, bias b H e) - powN n (7/100)
      ≤ Real.log a
def Admitted (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M →
    av (shapes R K (b-1) r) (fun P => if admB b H P then partWeight b H P else 0)
      ≥ (1-eps n)*normalizer b H K r R
def PointBound (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ R : Block n, R.card = M → ∀ U : Block n, U.card = b →
    av (shapes R K (b-1) r) (fun P =>
      partWeight b H P * (pwr (pairs U ∩ inside P).card - 1)) ≤
        powN n (-82/100) * normalizer b H K r R
def clean (c : ℕ) (H : Fam n) (R : Block n) :=
  (R.powersetCard c).filter fun U => Disjoint (pairs U) (inside H)
def centerB (b : ℕ) (H : Fam n) (R : Block n) :=
  ∑ V ∈ clean (b-1) H R, ∑ U ∈ ordinary b H,
    (fair (pairs V ∪ free H U) - fair (pairs V) * fair (free H U))
def domainTilt (b : ℕ) (H : Fam n) (R : Block n) (q h : ℝ) (G : Graph n) :=
  let a := (clean (b-1) H R).card / pwr (Nat.choose (b-1) 2)
  let l := h * (∑ e ∈ free H R, (1+bias b H e)/2) - q*a + q*centerB b H R
  Real.exp (h * num (free H R) (indep G) - q * num (clean (b-1) H R) (indep G) - l)
def countIn (c : ℕ) (P : Fam n) (R : Block n) :=
  num P (fun U => U.card = c ∧ U ⊆ R)
def denseTrial (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Trial n :=
  let c := b-1
  let D := retained b k y H M K
  let N := d M
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/N
  let xi := -f/N
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - (r c : ℝ)^2/(2*V) - r c*n/pwr c)
  let normal := fun i : Item n => normalizer b H K r (leftV i.1)
  { C := tokens D K c r (admB b H)
    term := fun i G => if proper G i.2 then
      min (domainTilt b H (leftV i.1) q h G) (Real.exp (powN n (1/5))) / normal i else 0
    raw := fun i => a * partWeight b H i.2 / normal i
    norm := D.card * multiplicity M c r * a
    near := fun i u => 98/100*(M : ℝ) < cores i.2 u.2
    farCost := fun i u =>
      let R := leftV i.1
      let T := leftV u.1
      let l := (R ∩ T).card
      let I := Ipair i.2 u.2
      Real.exp (I*(Real.log 2 + powN n (-45/100)) +
        xi^2*d l + q^2*nu l c +
        xi*(((inside i.2 ∩ pairs T).card : ℝ) + (inside u.2 ∩ pairs R).card) -
        q*(countIn c i.2 T + countIn c u.2 R))
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (1/5))
    cap := Real.exp (powN n (1/10)) }
def likelihood (p : Block n → ℝ) (G : Graph n) :=
  ∏ e ∈ pairs (Finset.univ : Block n), if indep G e then p e else 1-p e
def avoidMass (b : ℕ) (H W : Fam n) (p : Block n → ℝ) :=
  ∑ G ∈ allG n with (∀ U ∈ tests b H, ¬ free H U ⊆ (absent G Finset.univ ∪ W)),
    likelihood p G
def ratioAvoid (b : ℕ) (H W : Fam n) (p : Block n → ℝ) :=
  avoidMass b H W p / avoidMass b H ∅ p
def Legal (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) (P : Fam n) : Prop :=
  admB b H P ∧ ∃ R : Block n, R.card = M ∧ P ∈ shapes R K (b-1) r
def Forcing (b : ℕ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  ∀ p : Block n → ℝ, (∀ e, |p e - 1/2| ≤ (L n)^6/n) →
  ∀ P, Legal b H M K r P →
    let W := inside P \ inside H
    let e := (r (b-1) : ℝ)*n / pwr (b-1)
    let z := -(∑ a ∈ W, penalty b H a) - e
    Real.exp (z - eps n/100) ≤ ratioAvoid b H W p ∧
    ratioAvoid b H W p ≤ Real.exp (z + eps n/100) ∧
    ∀ Q, Legal b H M K r Q →
      let U := W ∪ (inside Q \ inside H)
      ratioAvoid b H U p ≤ Real.exp (-(∑ a ∈ U, penalty b H a) - 2*e +
        bigJ (b-1) P Q * powN n (-9/10) + eps n/100)
def plainTerm (b : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile)
    (i : Item n) (G : Graph n) (l : ℕ) :=
  let c := b-1
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/d M
  if proper G i.2 then
    (domainTilt b H (leftV i.1) q h G)^l / normalizer b H K r (leftV i.1) else 0
def Singles (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop :=
  let T := denseTrial b k y H M K r
  ∀ i ∈ T.C,
    |av (fibers b H) (fun G => plainTerm b y H M K r i G 1) - T.raw i| ≤
      eps n/2 * T.raw i ∧
    av (fibers b H) (fun G => plainTerm b y H M K r i G 2) ≤
      Real.exp (powN n (19/100))*T.raw i
end
end OMA.S_erdos_1156
theorem OMA.solution : OMA.R_erdos_1156_R2.H1 := by
  intro n hn
  rcases OMA.S_erdos_1156.L19 (OMA.S_erdos_1156.L18 hn) with h | h | h
  · exact Or.inl ⟨_, _, h⟩
  · exact Or.inr ⟨_, _, h⟩
  · exact Or.inr ⟨_, _, h⟩
