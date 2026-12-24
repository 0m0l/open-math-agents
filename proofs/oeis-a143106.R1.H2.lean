import OMAReductions.R_oeis_a143106_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
The two branches are indexed by i, with monomials x^(d-2i) y^i
and their transposes. Write F, G for the two sums in the first
orientation. Evaluating F(t) + G(1-t) = 1 at -x/y and -y/x, where
x+y=1, cancels the G part after clearing denominators. This gives
F(x)-F(y) = x^d-y^d. Thus the combined coefficients are forced by
the ordinary Lucas polynomials. Minimal support prevents splitting
any interior coefficient between orientations.

Finally, in either orientation, compare the smallest powers at 0 and
1 of the symmetric part. If its first noncentral term has index j
and its last index h, we would need d=j+2h with equal Lucas weights
at j and h. For 1<j<h the weight at j is strictly larger.
-/
namespace SharpBranches
open Finset

def mon (n i : ℕ) (x : ℝ) : ℝ := x^(n-2*i)*(1-x)^i

def fterm (n i : ℕ) (x : ℝ) := ((n-i).choose i : ℝ)*mon n i x

def fib (n : ℕ) (x : ℝ) := ∑ i ∈ range (n+1), fterm n i x

lemma fterm_zero {n i : ℕ} (h : n < 2*i) (x : ℝ) : fterm n i x = 0 := by
  simp [fterm,Nat.choose_eq_zero_of_lt (by omega : n-i < i)]

lemma fstep (n i : ℕ) (x : ℝ) :
    fterm (n+2) (i+1) x = x * fterm (n+1) (i+1) x + (1-x)*fterm n i x := by
  by_cases hi : n < 2*i
  · rw [fterm_zero (by omega),fterm_zero (by omega),fterm_zero hi]
    ring
  by_cases he : n = 2*i
  · rw [fterm_zero (by omega : n+1 < 2*(i+1))]
    simp only [fterm,mon,show n+2-(i+1) = i+1 by omega,show n-i=i by omega,
      Nat.choose_self,Nat.cast_one,show n+2-2*(i+1) = 0 by omega,
      show n-2*i = 0 by omega,pow_zero,pow_succ]
    ring
  simp only [fterm,mon,show n+2-(i+1)=n-i+1 by omega,show n+1-(i+1)=n-i by omega,
    Nat.choose_succ_succ',Nat.cast_add,show n+2-2*(i+1)=n-2*i by omega,
    show n-2*i=n+1-2*(i+1)+1 by omega,pow_succ]
  ring

lemma fib_step (n : ℕ) (x : ℝ) :
    fib (n+2) x = x*fib (n+1) x + (1-x)*fib n x := by
  unfold fib
  rw [sum_range_succ' _ (n+2),sum_range_succ' (fun i => fterm (n+1) i x) (n+1)]
  rw [sum_range_succ _ (n+1),fterm_zero (by omega : n+2 < 2*(n+1+1))]
  simp only [fstep, sum_add_distrib, ← mul_sum]
  have h0 (j : ℕ) : fterm j 0 x = x^j := by simp [fterm,mon]
  rw [h0,h0,pow_succ x (n+1)]
  ring

lemma fib_diff (n : ℕ) (x : ℝ) : fib (n+1) x - fib n x = (x-1)^(n+1) := by
  induction n with
  | zero => simp [fib,sum_range_succ,fterm,mon]
  | succ n ih => rw [fib_step,pow_succ _ (n+1),← ih]; ring

def luc (n i : ℕ) : ℕ :=
  (n-i).choose i + if i=0 then 0 else (n-i-1).choose (i-1)

lemma luc_pos {n i : ℕ} (h : 2*i ≤ n) : 0 < luc n i :=
  Nat.add_pos_left (Nat.choose_pos (by omega : i ≤ n-i)) _

lemma lucas_sum (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n+2+1), (luc (n+2) i : ℝ)*mon (n+2) i x = 1+(x-1)^(n+2) := by
  have hv : fib (n+2) x + (1-x)*fib n x = 1+(x-1)^(n+2) := by
    have h (n : ℕ) : fib (n+1) x = 1+(x-1)*fib n x := by
      induction n with
      | zero => simp [fib,sum_range_succ,fterm,mon]
      | succ n ih => rw [fib_step]; linarith
    rw [h (n+1),pow_succ _ (n+1),← fib_diff]
    ring
  rw [← hv]
  unfold fib
  simp only [luc,Nat.cast_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_range_succ' _ (n+2),sum_range_succ _ (n+1)]
  simp only [Nat.add_one_ne_zero,if_false,if_true,Nat.cast_zero,zero_mul,add_zero]
  rw [Nat.choose_eq_zero_of_lt (show n+2-(n+1+1)-1 < n+1+1-1 by omega),
    Nat.cast_zero,zero_mul,add_zero,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  simp only [Nat.add_sub_cancel,show n+2-(i+1)-1 = n-i by omega,fterm,mon,
    show n+2-2*(i+1) = n-2*i by omega,pow_succ]
  ring

def val (k : ℕ) (f : ℕ → ℝ) (x : ℝ) := ∑ i ∈ range (k+1), f i * mon (2*k+1) i x

lemma lucas (k : ℕ) (hk : 0 < k) (x : ℝ) :
    val k (fun i => (luc (2*k+1) i : ℝ)) x = 1-(1-x)^(2*k+1) := by
  have h := lucas_sum (2*k-1) x
  rw [show 2*k-1+2=2*k+1 by omega,show x-1 = -(1-x) by ring,
    (show Odd (2*k+1) from ⟨k,rfl⟩).neg_pow,← sub_eq_add_neg] at h
  rw [← h]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  have hi' := not_lt.mp (fun h => hi (mem_range.mpr h))
  simp [luc,Nat.choose_eq_zero_of_lt (by omega : 2*k+1-i < i),
    Nat.choose_eq_zero_of_lt (by omega : 2*k+1-i-1 < i-1)]

lemma weight_lt {i h n : ℕ} (hi : 1 < i) (hh : i < h) (hn : n = i+2*h) :
    luc n h < luc n i := by
  have a := Nat.add_one_mul_choose_eq (n-i-1) (i-1)
  rw [show n-i-1+1=n-i by omega,show i-1+1=i by omega] at a
  have l : luc n i * i = n * (n-i-1).choose (i-1) := by
    rw [luc,if_neg (by omega : i ≠ 0),add_mul,← a,mul_comm _ i,← add_mul,Nat.sub_add_cancel (by omega : i ≤ n)]
  have b := Nat.add_one_mul_choose_eq (n-h-1) (i-1)
  rw [show n-h-1+1=n-h by omega,show i-1+1=i by omega,
    Nat.choose_symm_of_eq_add (show n-h=i+h by omega),
    Nat.choose_symm_of_eq_add (show n-h-1=i-1+h by omega)] at b
  have c := Nat.choose_succ_right_eq (n-h-1) (h-1)
  rw [show h-1+1=h by omega,show n-h-1-(h-1)=i by omega] at c
  have r : luc n h * i = n * (n-h-1).choose (i-1) := by
    rw [luc,if_neg (by omega : h≠0),add_mul,← b,← c,mul_comm _ h,← add_mul,
      Nat.sub_add_cancel (by omega : h≤n),Nat.choose_symm_of_eq_add (show n-h-1=h+(i-1) by omega)]
  apply Nat.lt_of_mul_lt_mul_right (a:=i)
  rw [r,l]
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  have hs := Nat.choose_le_choose (i-1) (show n-h-1+1 ≤ n-i-1 by omega)
  refine lt_of_lt_of_le ?_ hs
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-1 ≠ 0)
  rw [hj,Nat.choose_succ_succ']
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

variable {k : ℕ} {f g : ℕ → ℝ}

lemma at_zero (k : ℕ) (f : ℕ → ℝ) : val k f 0 = 0 := by
  apply sum_eq_zero
  intro i hi
  simp only [mem_range] at hi
  simp [mon,zero_pow (by omega : 2*k+1-2*i ≠ 0)]

lemma at_one (k : ℕ) (f : ℕ → ℝ) : val k f 1 = f 0 := by
  unfold val
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [mon]
  · intro i _ hi
    simp [mon,zero_pow hi]

def form (k : ℕ) (f : ℕ → ℝ) (x z : ℝ) : ℝ :=
  ∑ i ∈ range (k+1), f i * (x^(2*k+1-2*i)*(z*(z-x))^i)

lemma scale (k : ℕ) (f : ℕ → ℝ) (x z : ℝ) (hz : z ≠ 0) :
    z^(2*k+1)*val k f (x/z) = form k f x z := by
  unfold val form
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h : z^(2*k+1) = z^(2*k+1-2*i)*z^i*z^i := by
    rw [← pow_add,← pow_add, show 2*k+1-2*i+i+i = 2*k+1 by omega]
  rw [h,mon,show 1-x/z = (z-x)/z by field_simp,div_pow,div_pow,mul_pow]
  field_simp

lemma swap_form (k : ℕ) (f : ℕ → ℝ) (x y : ℝ) (h : x+y = 1) :
    form k f (-x) y = -val k f x := by
  unfold form val
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have odd : Odd (2*k+1-2*i) := ⟨k-i,by omega⟩
  rw [odd.neg_pow,show y*(y- -x)=1-x by rw [sub_neg_eq_add,add_comm y,h];linarith,mon]
  ring

lemma one_form (k : ℕ) (f : ℕ → ℝ) (x y : ℝ) (h : x+y=1) :
    form k f 1 y = form k f 1 x := by
  have h' : y*(y-1) = x*(x-1) := by rw [← h];ring
  simp only [form,h']

lemma symm_val (hf : ∀ t, val k f t + val k g (1-t) = 1) (x : ℝ) :
    val k f x - x^(2*k+1) = val k f (1-x) - (1-x)^(2*k+1) := by
  have f1 : val k f 1 = 1 := by simpa [at_zero] using hf 1
  by_cases hx : x = 0
  · simp [hx,at_zero,f1]
  by_cases he : x = 1
  · simp [he,at_zero,f1]
  have aux (x y : ℝ) (hy : y ≠ 0) (h : x+y = 1) :
      -val k f x + form k g 1 y = y^(2*k+1) := by
    rw [← swap_form k f x y h,← scale _ _ _ _ hy,← scale _ _ _ _ hy,← mul_add,
      show 1/y = 1-(-x)/y by field_simp; linarith,hf,mul_one]
  have a := aux x (1-x) (by exact sub_ne_zero.mpr (Ne.symm he)) (by ring)
  have b := aux (1-x) x hx (by ring)
  rw [one_form k g x (1-x) (by ring)] at a
  linarith

open Polynomial

noncomputable def curve (s : Finset ℕ) (f : ℕ → ℝ) (a b : ℕ → ℕ) : ℝ[X] :=
  ∑ i ∈ s, C (f i) * (X^(a i)*(1-X)^(b i))

lemma curve_eval (s : Finset ℕ) (f : ℕ → ℝ) (a b : ℕ → ℕ) (x : ℝ) :
    eval x (curve s f a b) = ∑ i ∈ s, f i*(x^(a i)*(1-x)^(b i)) := by
  simp [curve,eval_finsetSum]

lemma first_coeff {s : Finset ℕ} (f : ℕ → ℝ) {a : ℕ → ℕ} (b : ℕ → ℕ)
    {i : ℕ} (hi : i ∈ s) (h : ∀ j ∈ s, j ≠ i → a i < a j) :
    (curve s f a b).coeff (a i) = f i := by
  rw [curve,finsetSum_coeff,sum_eq_single_of_mem i hi]
  · rw [coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    simp
  · intro j hj hne
    rw [coeff_C_mul,coeff_X_pow_mul',if_neg (not_le.mpr (h j hj hne)),mul_zero]

lemma below_coeff {s : Finset ℕ} (f : ℕ → ℝ) {a : ℕ → ℕ} (b : ℕ → ℕ)
    {i : ℕ} (h : ∀ j ∈ s, i < a j) : (curve s f a b).coeff i = 0 := by
  rw [curve,finsetSum_coeff]
  apply sum_eq_zero
  intro j hj
  rw [coeff_C_mul,coeff_X_pow_mul',if_neg (not_le.mpr (h j hj)),mul_zero]

def aexp (k i : ℕ) : ℕ := 2*k+1-2*i

lemma val_ext (he : ∀ x, val k f x = val k g x) (i : ℕ) (hi : i ≤ k) : f i = g i := by
  let s := (range (k+1)).filter fun i => f i ≠ g i
  let d := fun i => f i - g i
  have hz : curve s d (aexp k) id = 0 := by
    apply Polynomial.funext
    intro x
    rw [curve_eval,eval_zero]
    calc
      _ = ∑ j ∈ range (k+1), d j * (x^(aexp k j)*(1-x)^j) := by
        apply sum_subset (filter_subset _ _)
        intro j hj hne
        have hh : f j = g j := by simpa [s,hj] using hne
        simp [d,hh]
      _ = 0 := by
        simp only [d,sub_mul,sum_sub_distrib]
        exact sub_eq_zero.mpr (he x)
  by_contra hn
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩⟩
  let j := s.max' hs
  have hj : j ∈ s := s.max'_mem _
  have hne := (mem_filter.mp hj).2
  have hfirst : ∀ t ∈ s, t ≠ j → aexp k j < aexp k t := by
    intro t ht h
    have hl : t ≤ j := le_max' _ _ ht
    have := mem_range.mp (mem_filter.mp hj).1
    unfold aexp
    omega
  have hv := first_coeff d id hj hfirst
  rw [hz,coeff_zero] at hv
  exact hne (sub_eq_zero.mp hv.symm)

lemma coefficients (hk : 0 < k) (hf : ∀ t, val k f t + val k g (1-t) = 1)
    (h0 : f 0 = 1) (i : ℕ) (hi : i ≤ k) (ip : 0 < i) :
    f i + g i = luc (2*k+1) i := by
  let u := fun j => (if j=0 then (0:ℝ) else f j) + g j
  have hv : ∀ x, val k u x = val k (fun j => (luc (2*k+1) j : ℝ)) x := by
    intro x
    have split : val k u x + x^(2*k+1) = val k f x + val k g x := by
      unfold val
      rw [← sum_add_distrib]
      have r (j : ℕ) : f j * mon (2*k+1) j x + g j * mon (2*k+1) j x =
          u j * mon (2*k+1) j x + (if j=0 then x^(2*k+1) else 0) := by
        by_cases h : j=0
        · subst j; simp [u,h0,mon,add_comm]
        · simp [u,h,add_mul]
      simp_rw [r,sum_add_distrib]
      simp
    rw [lucas k hk]
    have hs := symm_val hf x
    have hr := hf (1-x)
    rw [sub_sub_cancel] at hr
    linarith
  simpa [u,ip.ne'] using val_ext hv i hi

noncomputable def active (k : ℕ) (f : ℕ → ℝ) := (range (k+1)).filter
  (fun i => 0 < i ∧ 3*i ≠ 2*k+1 ∧ f i ≠ 0)

lemma symmetric_curve (h0 : f 0 = 1)
    (he : ∀ x, val k f x - x^(2*k+1) = val k f (1-x) - (1-x)^(2*k+1)) :
    curve (active k f) f (aexp k) id = curve (active k f) f id (aexp k) := by
  apply Polynomial.funext
  intro x
  rw [curve_eval,curve_eval]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  let u := fun i => f i * mon (2*k+1) i x - f i * mon (2*k+1) i (1-x)
  have h : ∑ i ∈ (range (k+1)).erase 0, u i = 0 := by
    have hh : ∑ i ∈ range (k+1), u i = x^(2*k+1) - (1-x)^(2*k+1) := by
      dsimp only [u]
      rw [sum_sub_distrib]
      change val k f x - val k f (1-x) = _
      linarith [he x]
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega) : 0 ∈ range (k+1))] at hh
    have hz : u 0 = x^(2*k+1) - (1-x)^(2*k+1) := by simp [u,h0,mon]
    rw [hz] at hh
    linarith
  have sub : active k f ⊆ (range (k+1)).erase 0 := by
    intro i hi
    obtain ⟨hm,hu,_⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hu.ne',hm⟩
  have hz : ∑ i ∈ active k f, u i = 0 := by
    rw [← h]
    apply sum_subset sub
    intro i hi hs
    obtain ⟨nz,hm⟩ := mem_erase.mp hi
    by_cases hf : f i = 0
    · simp [u,hf]
    have hi : 3*i = 2*k+1 := by
      by_contra hn
      exact hs (mem_filter.mpr ⟨hm, Nat.pos_of_ne_zero nz,hn,hf⟩)
    simp only [u,mon,sub_sub_cancel,show 2*k+1-2*i=i by omega]
    ring
  simpa only [u,mon,sub_sub_cancel,aexp,id_eq,mul_comm] using hz

lemma missing_first (h0 : f 0 = 1) (h1 : f 1 = 0)
    (he : ∀ x, val k f x - x^(2*k+1) = val k f (1-x) - (1-x)^(2*k+1))
    (hc : ∀ i, 0 < i → i ≤ k → f i ≠ 0 → f i = luc (2*k+1) i) :
    ∀ i, 0 < i → i ≤ k → f i ≠ 0 → 3*i = 2*k+1 := by
  intro i hi hl hf
  by_contra hn
  let s := active k f
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hi,hn,hf⟩⟩
  let j := s.min' hs
  let h := s.max' hs
  have hj : j ∈ s := min'_mem _ _
  have hh : h ∈ s := max'_mem _ _
  obtain ⟨jm,jp,jd,jf⟩ := mem_filter.mp hj
  obtain ⟨hm,hp,_,hff⟩ := mem_filter.mp hh
  have hj' := mem_range.mp jm
  have hh' := mem_range.mp hm
  have jbig : 1 < j := by
    by_contra! jl
    exact jf ((congrArg f (show j=1 by omega)).trans h1)
  have left (t) (ht : t ∈ s) : j ≤ t := min'_le _ _ ht
  have right (t) (ht : t ∈ s) : t ≤ h := le_max' _ _ ht
  have a : ∀ t ∈ s, t ≠ j → id j < id t := fun t ht ne => lt_of_le_of_ne (left _ ht) ne.symm
  have b : ∀ t ∈ s, t ≠ h → aexp k h < aexp k t := by
    intro t ht ne
    have := right t ht
    unfold aexp
    omega
  have u := first_coeff f (aexp k) hj a
  have v := first_coeff f id hh b
  have eq : curve s f (aexp k) id = curve s f id (aexp k) := symmetric_curve h0 he
  rw [eq] at v
  have e : j = aexp k h := by
    rcases lt_trichotomy j (aexp k h) with lt|e|lt
    · have z : (curve s f (aexp k) id).coeff j = 0 := by
        apply below_coeff
        intro t ht
        have := right t ht
        unfold aexp at *
        omega
      rw [eq] at z
      exact (jf (u.symm.trans z)).elim
    · exact e
    · have z : (curve s f id (aexp k)).coeff (aexp k h) = 0 :=
        below_coeff f _ (fun t ht => lt.trans_le (left t ht))
      exact (hff (v.symm.trans z)).elim
  rw [show aexp k h = id j from e.symm] at v
  have val_eq := v.symm.trans u
  rw [hc h hp (by omega) hff,hc j jp (by omega) jf] at val_eq
  have jl := left h hh
  unfold aexp at e
  have wt := weight_lt (n:=2*k+1) (h:=h) jbig (by omega) (by omega)
  exact wt.ne (by exact_mod_cast val_eq)

noncomputable def supp (k : ℕ) (f : ℕ → ℝ) :=
  (range (k+1)).filter (fun i => f i ≠ 0)

lemma only_one (hk : 0 < k) (hf : ∀ t, val k f t + val k g (1-t) = 1)
    (hc : (supp k f).card + (supp k g).card ≤ k+2) :
    (∀ i, 0 < i → i ≤ k → f i ≠ 0 → 3*i = 2*k+1) ∨
    (∀ i, 0 < i → i ≤ k → g i ≠ 0 → 3*i = 2*k+1) := by
  have hf0 : f 0 = 1 := by simpa [at_zero,at_one] using hf 1
  have hg0 : g 0 = 1 := by simpa [at_zero,at_one] using hf 0
  have eq := coefficients hk hf hf0
  have hu : supp k f ∪ supp k g = range (k+1) := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro i hi
    have h := mem_range.mp hi
    by_cases hfi : f i ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hfi⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hi,?_⟩)
    push Not at hfi
    by_contra hgi
    by_cases h0 : i = 0
    · simp [h0,hf0] at hfi
    have e := eq i (by omega) (by omega)
    have ht : 0 < (luc (2*k+1) i : ℝ) := by
      exact_mod_cast luc_pos (by omega : 2*i ≤ 2*k+1)
    linarith
  have hs : (supp k f ∩ supp k g).card ≤ 1 := by
    have ht := card_union_add_card_inter (supp k f) (supp k g)
    rw [hu,card_range] at ht
    omega
  have zero : 0 ∈ supp k f ∩ supp k g := by simp [supp,hf0,hg0]
  have ex (i) (ip : 0 < i) (il : i ≤ k) : f i = 0 ∨ g i = 0 := by
    by_contra! h
    have hm : i ∈ supp k f ∩ supp k g := by simp [supp,h.1,h.2,il]
    exact ip.ne (card_le_one.mp hs 0 zero i hm)
  rcases ex 1 (by decide) hk with e|e
  · left
    apply missing_first hf0 e (symm_val hf)
    intro i ip il hn
    have h0 := (ex i ip il).resolve_left hn
    simpa [h0] using eq i il ip
  · right
    have hg (x) : val k g x + val k f (1-x) = 1 := by
      simpa [add_comm] using hf (1-x)
    apply missing_first hg0 e (symm_val hg)
    intro i ip il hn
    have h0 := (ex i ip il).resolve_right hn
    simpa [h0] using eq i il ip

abbrev Exp := Fin 2 →₀ ℕ
abbrev Poly := MvPolynomial (Fin 2) ℝ

def west (k : ℕ) (m : Exp) := m 0 + 2*m 1 = 2*k+1
def east (k : ℕ) (m : Exp) := 2*m 0 + m 1 = 2*k+1
def idx (k : ℕ) (m : Exp) : ℕ := 2*k+1 - (m 0+m 1)

lemma w_coord (m : Exp) (h : west k m) :
    idx k m ≤ k ∧ m 0 = aexp k (idx k m) ∧ m 1 = idx k m := by
  unfold west at h
  unfold idx aexp
  omega

lemma e_coord (m : Exp) (h : east k m) :
    idx k m ≤ k ∧ m 1 = aexp k (idx k m) ∧ m 0 = idx k m := by
  unfold east at h
  unfold idx aexp
  omega

noncomputable def weights (k : ℕ) (p : Poly) (s : Finset Exp) (i : ℕ) : ℝ :=
  ∑ m ∈ s with idx k m = i, p.coeff m

lemma supp_bound (k : ℕ) (p : Poly) (s : Finset Exp) :
    (supp k (weights k p s)).card ≤ s.card := by
  refine (card_le_card (t:=s.image (idx k)) ?_).trans card_image_le
  intro i hi
  have hn := (mem_filter.mp hi).2
  by_contra h
  apply hn
  apply sum_eq_zero
  intro m hm
  have u := mem_filter.mp hm
  exact (h (mem_image.mpr ⟨m,u.1,u.2⟩)).elim

lemma present {p : Poly} {s : Finset Exp} (h : ∀ m ∈ p.support, 0 < p.coeff m)
    (hs : s ⊆ p.support) {m : Exp} (hm : m ∈ s) (k : ℕ) : weights k p s (idx k m) ≠ 0 := by
  apply ne_of_gt
  exact sum_pos (fun i hi => h i (hs (mem_filter.mp hi).1))
    ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩

lemma group_sum (k : ℕ) (p : Poly) (s : Finset Exp) (x : ℝ)
    (h : ∀ m ∈ s, idx k m ≤ k) :
    val k (weights k p s) x = ∑ m ∈ s, p.coeff m * mon (2*k+1) (idx k m) x := by
  have hg : ∀ m ∈ s, idx k m ∈ range (k+1) := fun m hm =>
    mem_range.mpr (Nat.lt_succ_of_le (h m hm))
  rw [← sum_fiberwise_of_maps_to hg]
  unfold val
  refine sum_congr rfl ?_
  intro i _
  rw [weights,sum_mul]
  exact sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]

end SharpBranches

open SharpBranches Finset OMA.S_oeis_a143106

theorem OMA.solution : OMA.R_oeis_a143106_R1.H2 := by
  classical
  intro k p hp hb
  by_cases hk : k = 0
  · left
    intro m hm
    have := hb m hm
    omega
  let s := p.support.filter (west k)
  let t := p.support.filter (fun m => ¬west k m)
  have hs : ∀ m ∈ s, west k m := fun _ hm => (mem_filter.mp hm).2
  have ht : ∀ m ∈ t, east k m := by
    intro m hm
    obtain ⟨hu,hv⟩ := mem_filter.mp hm
    have := hb m hu
    unfold west at hv
    unfold east
    omega
  have hs' : s ⊆ p.support := filter_subset _ _
  have ht' : t ⊆ p.support := filter_subset _ _
  have hcard : (supp k (weights k p s)).card + (supp k (weights k p t)).card ≤ k+2 := by
    apply (Nat.add_le_add (supp_bound k p s) (supp_bound k p t)).trans
    have h : s.card + t.card = p.support.card := card_filter_add_card_filter_not (west k)
    rw [h,hp.2.2.1]
    omega
  have hv (x : ℝ) : val k (weights k p s) x + val k (weights k p t) (1-x) = 1 := by
    rw [group_sum k p s _ (fun m hm => (w_coord m (hs m hm)).1),
      group_sum k p t _ (fun m hm => (e_coord m (ht m hm)).1)]
    have hl := hp.2.2.2 x
    rw [MvPolynomial.eval_eq'] at hl
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hl
    rw [← sum_filter_add_sum_filter_not _ (west k)] at hl
    refine Eq.trans ?_ hl
    congr 1
    · refine sum_congr rfl ?_
      intro m hm
      obtain ⟨_,h₁,h₂⟩ := w_coord m (hs m hm)
      unfold mon
      exact congrArg (fun z => p.coeff m * z)
        (congrArg₂ (· * ·) (congrArg (fun i => x^i) h₁.symm)
          (congrArg (fun i => (1-x)^i) h₂.symm))
    · refine sum_congr rfl ?_
      intro m hm
      obtain ⟨_,h₁,h₂⟩ := e_coord m (ht m hm)
      unfold mon
      rw [sub_sub_cancel,mul_comm ((1-x)^_)]
      exact congrArg (fun z => p.coeff m * z)
        (congrArg₂ (· * ·) (congrArg (fun i => x^i) h₂.symm)
          (congrArg (fun i => (1-x)^i) h₁.symm))
  rcases only_one (Nat.pos_of_ne_zero hk) hv hcard with h|h
  · right
    intro m hm
    by_cases hw : west k m
    · have hne := present hp.1 hs' (mem_filter.mpr ⟨hm,hw⟩) k
      have hh := w_coord m hw
      by_cases hz : idx k m = 0
      · unfold aexp at hh
        omega
      have a := h (idx k m) (Nat.pos_of_ne_zero hz) hh.1 hne
      unfold aexp at hh
      omega
    · exact Or.inl (ht m (mem_filter.mpr ⟨hm,hw⟩))
  · left
    intro m hm
    by_cases hw : west k m
    · exact Or.inl hw
    have hm' : m ∈ t := mem_filter.mpr ⟨hm,hw⟩
    have hne := present hp.1 ht' hm' k
    have hh := e_coord m (ht m hm')
    by_cases hz : idx k m = 0
    · unfold aexp at hh
      omega
    have a := h (idx k m) (Nat.pos_of_ne_zero hz) hh.1 hne
    unfold aexp at hh
    omega
