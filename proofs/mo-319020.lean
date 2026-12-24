import OMAStatements.S_mo_319020

/-!
Source: https://mathoverflow.net/questions/319020
Credit: @Cameron-Lyons (Codex)

The cutoff argument compares the surviving monomials at two stages.
For the example the seed outside J has numerator x^5 y z^24 over the
product of the thirty T coordinates. Its differential has coefficients
in J. Restrict a possible boundary to the face containing w and all T.
Cancellation modulo the T powers and the substitution x=w^5, y=z^5
would kill the monomial w^25 z^29 with every T exponent just below the
cutoff. This is impossible. The alternating-face cancellation uses the
same argument as our coordinate Čech calculation for MO 476264.
-/

namespace OMA.S_mo_319020
open MvPolynomial
noncomputable section
variable {k : Type} [Field k]

variable {q : ℕ}

section uniform
variable {m e a : ℕ}

lemma truncated (p : Pol k m) (e : ℕ) :
    p ∈ trunc k m e ↔ ∀ u ∈ p.support, ∃ i, e ≤ u i := by
  rw [trunc,mem_ideal_span_monomial_image]
  constructor
  · intro h u hu
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := h u hu
    exact ⟨i,Finsupp.single_le_iff.mp hi⟩
  intro h u hu
  obtain ⟨i,hi⟩ := h u hu
  exact ⟨_,⟨i,rfl⟩,Finsupp.single_le_iff.mpr hi⟩

def delta (m r : ℕ) : Fin m →₀ ℕ := Finsupp.indicator Finset.univ (fun _ _ => r)
lemma delta_val (r : ℕ) (i : Fin m) : delta m r i = r :=
  Finsupp.indicator_of_mem (Finset.mem_univ _) _

lemma diag_mono (k : Type) [Field k] (m r : ℕ) :
    diag k m r = monomial (delta m r) 1 := by
  unfold diag
  rw [← Finset.prod_pow]
  exact prod_X_pow (fun _ => r) _

/-- The diagonal monomial shifts the truncation box without identifying distinct classes. -/
lemma diag_inj (p : Pol k m) (e r : ℕ) :
    diag k m r * p ∈ trunc k m (e+r) ↔ p ∈ trunc k m e := by
  rw [truncated,truncated,diag_mono]
  constructor
  · intro h u hu
    have h' : delta m r + u ∈ (monomial (delta m r) (1 : k) * p).support := by
      rw [mem_support_iff,coeff_monomial_mul,one_mul]
      exact mem_support_iff.mp hu
    obtain ⟨i,hi⟩ := h _ h'
    rw [Finsupp.add_apply,delta_val] at hi
    exact ⟨i,by omega⟩
  · intro h u hu
    rw [mem_support_iff,coeff_monomial_mul',one_mul] at hu
    split at hu
    next hx =>
      obtain ⟨i,hi⟩ := h _ (mem_support_iff.mpr hu)
      have hj := hx i
      rw [Finsupp.tsub_apply,delta_val] at hi
      rw [delta_val] at hj
      exact ⟨i,by omega⟩
    next => simp at hu

lemma shift_fits (hm : 0 < m) (he : 0 < e) (ha : a < e+m) : a ≤ m*e := by
  have h : 1*m + e ≤ m*e + 1 := by
    have ht : m ≤ m*e := Nat.le_mul_of_pos_right _ he
    have h1 := Nat.mul_le_mul_left (e-1) (show 1 ≤ m from hm)
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_one,mul_comm e] at h1
    omega
  omega

/-- In this degree every surviving monomial is divisible by the transition monomial. -/
lemma low_bound (hm : 0 < m) (he : 0 < e) (ha : a < e+m) (r : ℕ)
    {u : Fin m →₀ ℕ} (hd : Finsupp.degree u = m*(e+r)-a) (hu : ∀ i, u i < e+r) :
    delta m r ≤ u := by
  intro i
  rw [delta_val]
  have hsum : ∑ j ∈ Finset.univ.erase i, u j ≤ (m-1)*(e+r-1) := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (e+r-1) :=
        Finset.sum_le_sum fun j _ => by have := hu j; omega
      _ = _ := by simp
  have hf := shift_fits hm he ha
  rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ
    (fun j => u j) (Finset.mem_univ i),mul_add] at hd
  have eq : (m-1)*(e+r-1) + (e+r-1) + m = m*e+m*r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, ← Nat.mul_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
      Nat.mul_add]
  omega

lemma descend_mono (hm : 0 < m) (he : 0 < e) (ha : a < e+m) (r : ℕ)
    {u : Fin m →₀ ℕ} (hd : Finsupp.degree u = m*(e+r)-a) (c : k) :
    ∃ p : Pol k m, p.IsHomogeneous (m*e-a) ∧
      monomial u c - diag k m r * p ∈ trunc k m (e+r) := by
  by_cases h : ∃ i, e+r ≤ u i
  · refine ⟨0, isHomogeneous_zero _ _ _,?_⟩
    rw [mul_zero,sub_zero,truncated]
    intro v hv
    have hh := Finset.mem_singleton.mp (support_monomial_subset hv)
    exact hh.symm ▸ h
  push Not at h
  have hl := low_bound hm he ha r hd h
  obtain ⟨v,hv⟩ := exists_add_of_le hl
  rw [hv,map_add] at hd
  have hh : Finsupp.degree (delta m r) = m*r := by
    simp [Finsupp.degree_eq_sum,delta_val]
  rw [hh,mul_add] at hd
  have hf := shift_fits hm he ha
  refine ⟨monomial v c,isHomogeneous_monomial c (by omega),?_⟩
  rw [diag_mono,monomial_mul,one_mul,← hv,sub_self]
  exact Ideal.zero_mem _

lemma descend_poly (hm : 0 < m) (he : 0 < e) (ha : a < e+m) (r : ℕ)
    {p : Pol k m} (hp : p.IsHomogeneous (m*(e+r)-a)) :
    ∃ v : Pol k m, v.IsHomogeneous (m*e-a) ∧
      p - diag k m r * v ∈ trunc k m (e+r) := by
  have hs : ∀ u ∈ p.support, ∃ v : Pol k m, v.IsHomogeneous (m*e-a) ∧
      monomial u (coeff u p) - diag k m r * v ∈ trunc k m (e+r) := by
    intro u hu
    exact descend_mono hm he ha r (by rw [Finsupp.degree_apply]; exact
      (hp.degree_eq_sum_deg_support hu).symm) _
  choose! v hv hv' using hs
  refine ⟨∑ u ∈ p.support,v u, IsHomogeneous.sum _ _ _ hv,?_⟩
  nth_rw 1 [p.as_sum]
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Ideal.sum_mem _ hv'

variable {I I' O : Type}

lemma box_mem {w : I → ℕ} {p : I → Pol k m} :
    p ∈ box k m w e ↔ ∀ i, (p i).IsHomogeneous (m*e - w i) := by
  simp [box, Submodule.mem_pi]

lemma descend_vec (hm : 0 < m) (he : 0 < e) {w : I → ℕ} (hw : ∀ i, w i < e+m) (r : ℕ)
    {p : I → Pol k m} (hp : p ∈ box k m w (e+r)) :
    ∃ v ∈ box k m w e, negligible (e+r) (p - liftVec r v) := by
  choose v hv ht using fun i => descend_poly hm he (hw i) r (box_mem.mp hp i)
  exact ⟨v,box_mem.mpr hv,ht⟩

lemma up_vec (hm : 0 < m) (he : 0 < e) {w : I → ℕ} (hw : ∀ i, w i < e+m) (r : ℕ)
    {p : I → Pol k m} (hp : p ∈ box k m w e) :
    liftVec r p ∈ box k m w (e+r) := by
  apply box_mem.mpr
  intro i
  have hf := shift_fits hm he (hw i)
  have h : Finsupp.degree (delta m r) = m*r := by
    simp [Finsupp.degree_eq_sum,delta_val]
  rw [mul_add,show m*e+m*r-w i = m*r+(m*e-w i) by omega,liftVec,diag_mono]
  exact (isHomogeneous_monomial 1 h).mul (box_mem.mp hp _)

lemma vec_inj (p : I → Pol k m) (e r : ℕ) :
    negligible (e+r) (liftVec r p) ↔ negligible e p :=
  forall_congr' fun i => diag_inj (p i) e r

lemma vec_sub (p q : I → Pol k m) (r : ℕ) :
    liftVec r (p - q) = liftVec r p - liftVec r q := by
  ext i : 1
  exact mul_sub _ _ _

lemma mat_lift [Fintype I] (B : O → I → Pol k m) (r : ℕ) (p : I → Pol k m) :
    applyMat B (liftVec r p) = liftVec r (applyMat B p) := by
  funext i
  simp only [liftVec,applyMat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma mat_respects [Fintype I] (B : O → I → Pol k m)
    {p q : I → Pol k m} (hp : negligible e (p-q)) :
    negligible e (applyMat B p - applyMat B q) := by
  intro j
  simp only [Pi.sub_apply,applyMat,← Finset.sum_sub_distrib,← mul_sub]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hp i)

lemma descend_cycle [Fintype I] (B : O → I → Pol k m)
    (hm : 0 < m) (he : 0 < e) {w : I → ℕ} (hw : ∀ i, w i < e+m) (r : ℕ)
    {p : I → Pol k m} (hp : p ∈ box k m w (e+r)) (hc : negligible (e+r) (applyMat B p)) :
    ∃ v ∈ box k m w e, negligible e (applyMat B v) ∧ negligible (e+r) (p - liftVec r v) := by
  obtain ⟨v,hv,ht⟩ := descend_vec hm he hw r hp
  refine ⟨v,hv,?_,ht⟩
  rw [← vec_inj _ e r,← mat_lift]
  intro j
  have hd := (trunc k m (e+r)).sub_mem (hc j) (mat_respects B ht j)
  rwa [Pi.sub_apply,sub_sub_cancel] at hd

lemma boundary_iff [Fintype I'] (B : I → I' → Pol k m)
    (hm : 0 < m) (he : 0 < e) {w : I' → ℕ} (hw : ∀ i, w i < e+m) (r : ℕ)
    (p : I → Pol k m) :
    (∃ v ∈ box k m w (e+r), negligible (e+r) (liftVec r p - applyMat B v)) ↔
      ∃ v ∈ box k m w e, negligible e (p - applyMat B v) := by
  constructor
  · rintro ⟨v,hv,ht⟩
    obtain ⟨u,hu,hh⟩ := descend_vec hm he hw r hv
    refine ⟨u,hu,?_⟩
    rw [← vec_inj _ e r, vec_sub, ← mat_lift]
    intro j
    have hd := (trunc k m (e+r)).add_mem (ht j) (mat_respects B hh j)
    simpa only [Pi.sub_apply,sub_add_sub_cancel] using hd
  · rintro ⟨u,hu,hh⟩
    refine ⟨liftVec r u, up_vec hm he hw r hu,?_⟩
    rw [mat_lift,← vec_sub,vec_inj]
    exact hh

end uniform

/-- A degree-thirty class killed by a power of each of the four original variables. -/
def tors (k : Type) [Field k] : A k := X 0 ^ 5 * X 1 * X 2 ^ 24

lemma annihilate (k : Type) [Field k] (i : Fin 34) (hi : i.val < 4) :
    (X i ^ 25 * tors k : A k) ∈ J k := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  let f := Ideal.Quotient.mk (J k)
  let x := f (X 0)
  let y := f (X 1)
  let z := f (X 2)
  let w := f (X 3)
  have hx : x^6 = 0 := by
    unfold x f
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hy : y^6 = 0 := by
    unfold y f
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hz : x * z ^ 5 = y * w ^ 5 := by
    unfold x y z w f
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  change f _ = 0
  rw [tors,map_mul,map_pow,map_mul,map_mul,map_pow,map_pow]
  change f (X i) ^ 25 * (x ^ 5 * y * z ^ 24) = 0
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hc with rfl|rfl|rfl|rfl
  · change x ^ 25 * _ = 0
    have h : x^25 = 0 := pow_eq_zero_of_le (by decide : 6 ≤ 25) hx
    rw [h,zero_mul]
  · change y ^ 25 * _ = 0
    have h : y^25 = 0 := pow_eq_zero_of_le (by decide : 6 ≤ 25) hy
    rw [h,zero_mul]
  · change z ^ 25 * _ = 0
    calc
      _ = (x*z^5)^5 * y * z^24 := by ring
      _ = y^6 * w^25 * z^24 := by rw [hz]; ring
      _ = 0 := by rw [hy,zero_mul,zero_mul]
  · change w ^ 25 * _ = 0
    calc
      _ = x^5 * (y*w^5) * w^20 * z^24 := by ring
      _ = x^6 * w^20 * z^29 := by rw [← hz]; ring
      _ = 0 := by rw [hx,zero_mul,zero_mul]

def T : Face 30 := Fin.natAddOrderEmb 4
def test : Face 31 := Fin.natAddOrderEmb 3

lemma T_val (j : Fin 30) : (T j).val = 4 + j.val := rfl
lemma test_zero : test 0 = 3 := rfl
lemma test_succ (j : Fin 30) : test j.succ = T j := by
  ext
  change 3 + (j.val+1) = 4+j.val
  omega

def block (k : Type) [Field k] (n : ℕ) : Ideal (A k) :=
  Ideal.span ((fun s => monomial s 1) '' Set.range (fun j => Finsupp.single (T j) n))

lemma T_mem (k : Type) [Field k] (n : ℕ) (j : Fin 30) :
    (X (T j) ^ n : A k) ∈ block k n := by
  rw [X_pow_eq_monomial]
  exact Ideal.subset_span ⟨_,⟨j,rfl⟩,rfl⟩

/-- A power of w is a nonzerodivisor modulo the powers of the T variables. -/
lemma cancel_block (n : ℕ) (p : A k) (h : X 3 ^ n * p ∈ block k n) :
    p ∈ block k n := by
  rw [block,mem_ideal_span_monomial_image] at h ⊢
  intro m hm
  have he : Finsupp.single 3 n + m ∈ (X 3 ^ n * p).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hm
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := h _ he
  have hn : 3 ≠ T j := by have := T_val j; omega
  exact ⟨_,⟨j,rfl⟩,by simpa [Finsupp.single_le_iff, Finsupp.single_apply, hn] using hj⟩

def repl (i : Fin 34) : A k :=
  if i = 0 then X 3 ^ 5 else if i = 1 then X 2 ^ 5 else X i

lemma repl_T (j : Fin 30) : (repl (T j) : A k) = X (T j) := by
  have h := T_val j
  simp [repl, show T j ≠ 0 by omega,show T j ≠ 1 by omega]

def forbidden (n : ℕ) : Set (Fin 34 →₀ ℕ) :=
  insert (Finsupp.single 3 30) (insert (Finsupp.single 2 30)
    (Set.range (fun j => Finsupp.single (T j) n)))

def bad (k : Type) [Field k] (n : ℕ) : Ideal (A k) :=
  Ideal.span ((fun s => monomial s 1) '' forbidden n)

lemma J_bad (n : ℕ) : J k ≤ Ideal.comap (bind₁ repl) (bad k n) := by
  rw [J,Ideal.span_le]
  rintro p (rfl|rfl|h)
  · rw [SetLike.mem_coe,Ideal.mem_comap,map_pow,bind₁_X_right]
    have h : (repl 0 : A k) = X 3 ^ 5 := by simp [repl]
    rw [h, ← pow_mul, X_pow_eq_monomial]
    exact Ideal.subset_span ⟨_,Set.mem_insert _ _,rfl⟩
  · rw [SetLike.mem_coe,Ideal.mem_comap,map_pow,bind₁_X_right]
    have h : (repl 1 : A k) = X 2 ^ 5 := by simp [repl]
    rw [h, ← pow_mul, X_pow_eq_monomial]
    exact Ideal.subset_span ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),rfl⟩
  · rw [Set.mem_singleton_iff.mp h,SetLike.mem_coe,Ideal.mem_comap]
    simp [repl,mul_comm]

lemma block_bad (n : ℕ) : block k n ≤ Ideal.comap (bind₁ repl) (bad k n) := by
  rw [block,Ideal.span_le]
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  change monomial (Finsupp.single (T j) n) 1 ∈ Ideal.comap (bind₁ repl) (bad k n)
  rw [Ideal.mem_comap,← X_pow_eq_monomial,map_pow,bind₁_X_right,
    repl_T,X_pow_eq_monomial]
  exact Ideal.subset_span ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j,rfl⟩),rfl⟩

def tot (n : ℕ) : Fin 34 →₀ ℕ := ∑ j, Finsupp.single (T j) n

lemma prod_T (k : Type) [Field k] (n : ℕ) :
    (∏ j, (X (T j) : A k)) ^ n = monomial (tot n) 1 := by
  rw [← Finset.prod_pow]
  unfold tot
  generalize (Finset.univ : Finset (Fin 30)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,X_pow_eq_monomial,
      monomial_mul,one_mul]

lemma tot_T (n : ℕ) (j : Fin 30) : tot n (T j) = n := by
  simp [tot,Finsupp.finsetSum_apply,Finsupp.single_apply,T.injective.eq_iff]

lemma tot_low (n : ℕ) (i : Fin 34) (hi : i.val < 4) : tot n i = 0 := by
  have hn : ∀ j, T j ≠ i := by intro j; have := T_val j; omega
  simp [tot,Finsupp.finsetSum_apply,hn]

def leading (n : ℕ) : Fin 34 →₀ ℕ :=
  tot n + (Finsupp.single 3 25 + Finsupp.single 2 29)

lemma leading_free {n : ℕ} : ∀ m ∈ forbidden (n+1), ¬ m ≤ leading n := by
  rintro m (rfl|rfl|⟨j,rfl⟩)
  · simp [Finsupp.single_le_iff,leading,tot_low n 3 (by decide)]
  · simp [Finsupp.single_le_iff,leading,tot_low n 2 (by decide)]
  · have h := T_val j
    rw [Finsupp.single_le_iff]
    simp [leading,tot_T,
      show 2 ≠ T j by omega, show 3 ≠ T j by omega]

def topNum (k : Type) [Field k] (n : ℕ) : A k :=
  (∏ j, X (T j)) ^ n * tors k

lemma subst_num (k : Type) [Field k] (n : ℕ) :
    bind₁ repl (topNum k n) = monomial (leading n) 1 := by
  have h1 : (bind₁ repl (tors k)) = (X 3 ^ 25 * X 2 ^ 29 : A k) := by
    simp [tors,repl]
    ring
  rw [topNum,map_mul,h1,map_pow,map_prod]
  simp only [bind₁_X_right,repl_T]
  rw [prod_T,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,monomial_mul,one_mul,one_mul]
  rfl

/-- The residual coefficient survives every increase of the denominator. -/
lemma nonzero_num (n : ℕ) (v : A k) (hv : v ∈ J k) :
    X 3^(n+1) * (topNum k n - v) ∉ block k (n+1) := by
  intro h
  have h1 := cancel_block _ _ h
  have h2 : bind₁ repl (topNum k n) ∈ bad k (n+1) := by
    have hh := (bad k (n+1)).add_mem (Ideal.mem_comap.mp (block_bad _ h1))
      (Ideal.mem_comap.mp (J_bad _ hv))
    rwa [map_sub,sub_add_cancel] at hh
  rw [subst_num, bad, mem_ideal_span_monomial_image] at h2
  obtain ⟨m,hm,hle⟩ := h2 (leading n) (by simp [mem_support_iff])
  exact leading_free m hm hle

open Classical in
def seed (k : Type) [Field k] (n : ℕ) : Face 30 → A k :=
  fun I => if I = T then topNum k n else 0

lemma outside {I : Face 31} {j : Fin 31} (h : del I j = T) : (I j).val < 4 := by
  by_contra! hn
  let a : Fin 30 := ⟨(I j).val - 4,by omega⟩
  have eq : T a = I j := by
    ext
    rw [T_val]
    dsimp [a]
    omega
  rw [← h] at eq
  exact Fin.succAbove_ne j a (I.injective eq)

lemma del_test : del test 0 = T := by
  ext j : 1
  change test ((0 : Fin 31).succAbove j) = T j
  rw [Fin.zero_succAbove,test_succ]

/-- All faces except the T face make a contribution in the truncation ideal. -/
lemma trace_D (e : ℕ) (p : Face 30 → A k) :
    D e p test - X 3 ^ e * p T ∈ block k e := by
  rw [D,Fin.sum_univ_succ,test_zero,del_test]
  simp only [Fin.val_zero,pow_zero,one_mul,add_sub_cancel_left]
  apply Ideal.sum_mem
  intro j _
  rw [test_succ]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (T_mem k e j))

lemma no_boundary (n : ℕ) {p : Face 30 → A k} (hp : p T ∈ J k) :
    D (n+1) p ≠ D (n+1) (seed k n) := by
  intro he
  have h := (block k (n+1)).sub_mem (trace_D (n+1) p) (trace_D (n+1) (seed k n))
  rw [he,sub_sub_sub_cancel_left,← mul_sub] at h
  exact nonzero_num n _ hp (by simpa [seed] using h)

lemma top_hom (k : Type) [Field k] (n : ℕ) :
    (topNum k n).IsHomogeneous (30*(n+1)) := by
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin 30))
    (fun i => (X (T i) : A k)) (fun _ => 1) (fun i _ => isHomogeneous_X k (T i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h1
  have h2 : (tors k).IsHomogeneous 30 :=
    (((isHomogeneous_X k (0 : Fin 34)).pow 5).mul
      (isHomogeneous_X k (1 : Fin 34))).mul ((isHomogeneous_X k (2 : Fin 34)).pow 24)
  rw [topNum,Nat.mul_add,mul_one]
  exact (h1.pow n).mul h2

lemma value_mem (k : Type) [Field k] (n : ℕ) (hn : 24 ≤ n)
    (i : Fin 34) (hi : i.val < 4) :
    X i ^ (n+1) * topNum k n ∈ J k := by
  have h : n+1 = (n-24)+25 := by omega
  rw [h, pow_add, topNum]
  rw [show X i^(n-24) * X i^25 * ((∏ j, X (T j)) ^ n * tors k) =
    (X i^(n-24) * (∏ j, X (T j)) ^ n) * (X i^25 * tors k) by ring]
  exact Ideal.mul_mem_left _ _ (annihilate k i hi)

lemma seed_cochain (k : Type) [Field k] (n : ℕ) (hn : 24 ≤ n) :
    cochain (n+1) (D (n+1) (seed k n)) := by
  intro I
  constructor
  · apply Ideal.sum_mem
    intro j _
    rw [mul_assoc]
    apply Ideal.mul_mem_left
    by_cases h : del I j = T
    · simpa [h,seed] using value_mem k n hn _ (outside h)
    simp [seed,h]
  · rw [show 31*(n+1) = 0 + 1*(n+1) + 30*(n+1) by omega]
    apply (mem_homogeneousSubmodule _ _).mp
    apply Submodule.sum_mem
    intro j _
    apply (mem_homogeneousSubmodule _ _).mpr
    have h0 : ((-1 : A k)^j.val).IsHomogeneous 0 := by
      simpa using (((isHomogeneous_one (Fin 34) k).neg).pow j.val)
    refine (h0.mul ((isHomogeneous_X k (I j)).pow (n+1))).mul ?_
    unfold seed
    split
    · exact top_hom k n
    · exact isHomogeneous_zero _ _ _

theorem delete_switch (I : Face (q+2)) (i : Fin (q+2)) (j : Fin (q+1)) :
    del (del I (i.succAbove j)) (j.predAbove i) = del (del I i) j := by
  ext t : 1
  exact congrArg I (Fin.succAbove_succAbove_succAbove_predAbove i j t)

/-- The two orders of deleting a pair of vertices contribute opposite signs. -/
theorem matrix_square (e : ℕ) (p : Face q → A k) :
    D e (D e p) = 0 := by
  funext I
  let t (x : Fin (q+2) × Fin (q+1)) :=
    (-1 : A k)^(x.1.val + x.2.val) * (X (I x.1)^e * X (I (x.1.succAbove x.2))^e) *
      p (del (del I x.1) x.2)
  have hsum : D e (D e p) I = ∑ x, t x := by
    rw [Fintype.sum_prod_type]
    simp only [D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (-1 : A k)^i.val * X (I i)^e *
      ((-1 : A k)^j.val * X (I (i.succAbove j))^e * p (del (del I i) j)) = _
    dsimp [t]
    rw [pow_add]
    ring
  rw [hsum]
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp [t]
    rw [Fin.neg_one_pow_succAbove_add_predAbove, Fin.succAbove_succAbove_predAbove,
      delete_switch]
    ring
  · rintro ⟨i,j⟩ _ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · exact fun _ _ => Finset.mem_univ _
  · rintro ⟨i,j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

lemma D_advance (e r : ℕ) (p : Face q → A k) :
    D (e+r) (advance r p) = advance r (D e p) := by
  funext I
  simp only [D,advance,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (∏ i, (X (I i) : A k)) = X (I j) * ∏ i, X (del I j i) :=
    Fin.prod_univ_succAbove (fun i => X (I i)) j
  rw [h,pow_add,mul_pow]
  ring

lemma seed_advance (k : Type) [Field k] (n r : ℕ) :
    advance r (seed k n) = seed k (n+r) := by
  funext I
  by_cases h : I = T
  · subst I
    simp only [advance,seed,if_true,topNum,pow_add]
    ring
  simp [advance,seed,h]

/-- A persistent cocycle in the J summand. -/
lemma example_class (k : Type) [Field k] :
    ∃ p : Face 31 → A k, cochain 25 p ∧ D 25 p = 0 ∧
      ∀ r : ℕ, cochain (25+r) (advance r p) ∧
        ∀ v : Face 30 → A k, cochain (25+r) v → D (25+r) v ≠ advance r p := by
  refine ⟨D 25 (seed k 24),seed_cochain k 24 le_rfl,matrix_square _ _,?_⟩
  intro r
  rw [← D_advance,seed_advance,show 25+r = 24+r+1 by omega]
  exact ⟨seed_cochain k (24+r) (by omega),fun v hv => no_boundary _ (hv T).1⟩

lemma pack_degree (u : Fin 3 → k) : (pack u).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le _ (Polynomial.natDegree_C_mul_X_pow_le _ _)
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

lemma pack_zero (u : Fin 3 → k) : pack u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have he := congrArg (fun p : Polynomial k => p.coeff i.val) h
    fin_cases i <;> simpa [pack,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X,Polynomial.coeff_C] using he
  · rintro rfl
    simp [pack]

lemma split_equations (a : Fin 34 → k) (u : Fin 3 → k) :
    (∀ i : Fin 5, equations a u i = 0) ↔ u = 0 ∨ aux a u = 0 := by
  rw [← pack_zero,← pack_zero (aux a u),← mul_eq_zero]
  constructor
  · intro h
    have hd : (pack u * pack (aux a u)).natDegree ≤ 4 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (pack_degree _) (pack_degree _))
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 5
    · exact h ⟨n,hn⟩
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h i
    rw [equations,h,Polynomial.coeff_zero]

lemma diff_sub (e : ℕ) (u v : Face q → A k) :
    D e (u-v) = D e u - D e v := by
  funext I
  simp only [D, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma inj_regular (e : ℕ) (p : Face q → A k) (hp : cochain e p) :
    regular e (show Parts k q from (p,0)) := by
  refine ⟨fun I => (hp I).2,fun _ _ => isHomogeneous_zero _ _ _,?_⟩
  intro I
  simpa using (hp I).1

lemma proj_regular (e : ℕ) (p : Parts k q) (hp : regular e p) :
    cochain e (p.1 - p.2 0) := by
  intro I
  have h0 : (p.2 0 I).IsHomogeneous (q*e) := by simpa using hp.2.1 0 I
  exact ⟨hp.2.2 I,(hp.1 I).sub h0⟩

/-- The maps p ↦ (p,0) and (a,b) ↦ a-b₀ split this summand on the full cover. -/
lemma nonvanishing (k : Type) [Field k] :
    ∃ p : Parts k 31, regular 25 p ∧ diff 25 p = 0 ∧
      ∀ r : ℕ, regular (25+r) (step r p) ∧
      ∀ v : Parts k 30, regular (25+r) v → diff (25+r) v ≠ step r p := by
  obtain ⟨p,hp,hd,ha⟩ := example_class k
  refine ⟨(p,0),inj_regular _ _ hp,?_,?_⟩
  · refine Prod.ext hd ?_
    funext v I
    simp [diff,D]
  intro r
  have hstep : step r ((p,0) : Parts k 31) = (advance r p,0) := by
    refine Prod.ext rfl ?_
    funext v I
    simp [step, advance]
  rw [hstep]
  refine ⟨inj_regular _ _ (ha r).1,?_⟩
  intro v hv h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun a => a.2 0) h
  change D (25+r) v.1 = advance r p at h1
  change D (25+r) (v.2 0) = 0 at h2
  apply (ha r).2 _ (proj_regular _ v hv)
  rw [diff_sub,h1,h2,sub_zero]

end
end OMA.S_mo_319020

open OMA.S_mo_319020 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_319020.main := by
  refine ⟨?_,fun _ _ => split_equations,nonvanishing⟩
  intro k _ m I I' O _ _ _ L B w b e hm he hw hb
  have h1 : (box k m w e).FG := Submodule.fg_pi fun i => homogeneousSubmodule_fg _ _ _
  have h2 : (box k m b e).FG := Submodule.fg_pi fun i => homogeneousSubmodule_fg _ _ _
  refine ⟨h1,h2,fun r => ⟨?_,fun _ hp hc => descend_cycle L hm he hw r hp hc,
    boundary_iff B hm he hb r⟩⟩
  intro v hv
  refine ⟨up_vec hm he hw r hv,?_⟩
  rw [mat_lift,vec_inj]
