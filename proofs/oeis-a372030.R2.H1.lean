import OMAReductions.R_oeis_a372030_R2

-- Credit: @a458312
-- uses note #2478858
-- uses note #2622396

/-!
## The cost of a missing label in A372030

Use the tent T(x) = max(0, min(2x-L,L-x)), L = qm. Put the residuals of
T(pi) and T(pi-L) after charging for the displacement on e_i and e_i-m,
where e_i = a(2i). Only pay the first residual if e_(2i) > m. If this
fails, row 2i can absorb the loss. On a shared label e_i = e_j-m the
greedy rule forces j < 2i, so the two residuals fit under a single tent.
Finally sum the tents exactly up to bounded endpoint errors using ramps.

The translated intervals are inspired by notes 2478858 and 2622396 at
https://lefttosolve.com/p/oeis-a372030 .
-/

/-! ## Pointwise inequalities -/

namespace MeanTree
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

/-- A triangular weight supported on (L/2,L). -/
def tent (L x : ℤ) := max 0 (min (2*x-L) (L-x))

def residual (L p x : ℤ) := max 0 (tent L p - 2*|x-p|)

/-- Reserve some of the error at j in case the smaller parent j/2
cannot be used because its free label is at most the missing value. -/
def reserve (L p x : ℤ) := if x ≤ L then max 0 (p-L) else 0

lemma tent_nonneg (L x : ℤ) : 0 ≤ tent L x := le_max_left .. 

lemma bounded_residual (L p x : ℤ) :
    0 ≤ residual L p x ∧ residual L p x ≤ tent L x := by
  unfold residual tent
  rw [abs_eq_max_neg]
  omega

lemma residual_support {L p x : ℤ} (h : 0 < residual L p x) :
    L < 2*x ∧ x < L := by
  have := (bounded_residual L p x).2
  unfold tent at this
  omega

/-- If the two lists share a label, the index order imposed by the
greedy choice allows the two residual weights to fit into one slot. -/
lemma shared_cost {L p t : ℤ} (h : t+L ≤ 2*p) (x : ℤ) :
    residual L p x + residual L t x ≤ tent L x := by
  have := (bounded_residual L p x).2
  have := (bounded_residual L t x).2
  by_cases hp : residual L p x ≤ 0
  · omega
  by_cases ht : residual L t x ≤ 0
  · omega
  have e : residual L p x = tent L p - 2*|x-p| := by
    unfold residual at *; omega
  have f : residual L t x = tent L t - 2*|x-t| := by
    unfold residual at *; omega
  have hpos : 0 < tent L p := by have := abs_nonneg (x-p); omega
  rw [e,f]
  simp only [abs_eq_max_neg]
  unfold tent at hpos ⊢
  omega

lemma reserved (L p x : ℤ) : 0 ≤ reserve L p x := by
  unfold reserve; split <;> omega

lemma debit (L p x y : ℤ) (hL : 0 ≤ L) :
    tent L p + tent L (p-L) + reserve L p x ≤
      (if L < y then residual L p x else 0) +
      residual L (p-L) (x-L) + 2*|x-p| +
      (if p ≤ L then reserve L (2*p) y else 0) := by
  by_cases hp : p ≤ L
  · have h0 : tent L (p-L) = 0 := by unfold tent; omega
    have hr : reserve L p x = 0 := by unfold reserve; split <;> omega
    have hn := (bounded_residual L (p-L) (x-L)).1
    rw [h0,hr,if_pos hp]
    split
    · have h := reserved L (2*p) y
      unfold residual at *
      omega
    · have := abs_nonneg (x-p)
      unfold reserve tent
      split <;> omega
  · have h0 : tent L p = 0 := by unfold tent; omega
    have hn := (bounded_residual L p x).1
    rw [h0,if_neg hp]
    unfold reserve residual
    have := abs_nonneg (x-p)
    rw [show x-L-(p-L)=x-p by ring]
    unfold tent
    rw [abs_eq_max_neg]
    split_ifs <;> omega

end
end MeanTree

/-! ## Grouping two families of weights by label -/

namespace MeanTree
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

/-- Sum the positive scores by their common label. -/
def bin (s : Finset ℕ) (u : ℕ → ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ i ∈ s, if u i = x then f i else 0

variable {s t : Finset ℕ} {u v : ℕ → ℕ} {f g c : ℕ → ℤ}

lemma collect (hn : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, 0 < f i → u i ∈ t) :
    ∑ x ∈ t, bin s u f x = ∑ i ∈ s, f i := by
  unfold bin
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  by_cases hp : 0 < f i
  · simp [h i hi hp]
  · have := hn i hi
    have e : f i = 0 := by omega
    simp [e]

lemma one_value (x : ℕ) (hn : ∀ i ∈ s, 0 ≤ f i)
    (inj : ∀ i ∈ s, 0 < f i → ∀ j ∈ s, 0 < f j → u i = u j → i = j) :
    bin s u f x = 0 ∨ ∃ i ∈ s, 0 < f i ∧ u i = x ∧ bin s u f x = f i := by
  by_cases ha : ∃ i ∈ s, 0 < f i ∧ u i = x
  · obtain ⟨i,hi,hp,rfl⟩ := ha
    right
    refine ⟨i,hi,hp,rfl,?_⟩
    unfold bin
    rw [sum_eq_single_of_mem i hi]
    · simp
    intro j hj hji
    have := hn j hj
    split
    · next he =>
        by_contra hne
        exact hji (inj j hj (by omega) i hi hp he)
    · rfl
  left
  push Not at ha
  unfold bin
  apply sum_eq_zero
  intro i hi
  have := hn i hi
  split
  · next he =>
      by_contra hne
      exact ha i hi (by omega) he
  · rfl

lemma two_lists (hC : ∀ x ∈ t, 0 ≤ c x)
    (nf : ∀ i ∈ s, 0 ≤ f i) (ng : ∀ j ∈ s, 0 ≤ g j)
    (hf : ∀ i ∈ s, 0 < f i → u i ∈ t ∧ f i ≤ c (u i))
    (hg : ∀ j ∈ s, 0 < g j → v j ∈ t ∧ g j ≤ c (v j))
    (hf' : ∀ i ∈ s, 0 < f i → ∀ j ∈ s, 0 < f j → u i = u j → i = j)
    (hg' : ∀ i ∈ s, 0 < g i → ∀ j ∈ s, 0 < g j → v i = v j → i = j)
    (both : ∀ i ∈ s, 0 < f i → ∀ j ∈ s, 0 < g j → u i = v j →
      f i + g j ≤ c (u i)) :
    (∑ i ∈ s, f i) + (∑ j ∈ s, g j) ≤ ∑ x ∈ t, c x := by
  rw [← collect nf (fun i hi hp => (hf i hi hp).1),
      ← collect ng (fun i hi hp => (hg i hi hp).1),← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rcases one_value x nf hf' with h|⟨i,hi,hp,e,a⟩ <;>
    rcases one_value x ng hg' with h'|⟨j,hj,hq,e',b⟩
  · rw [h,h',zero_add]; exact hC x hx
  · rw [h,b,zero_add,← e']; exact (hg j hj hq).2
  · rw [a,h',add_zero,← e]; exact (hf i hi hp).2
  · rw [a,b,← e]; exact both i hi hp j hj hq (e.trans e'.symm)

lemma collision {m i j N : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h2 : 2*i ≤ N) (hs : m < a (2*(2*i))) (e : m + a (2*i) = a (2*j))
    (hole : ∀ n : ℕ, 1 ≤ n → n < 2*N → a n ≠ m) :
    j < 2*i := by
  obtain ⟨l,hl,hl',alt⟩ := greedy_alternative (by omega : 1 ≤ 2*i) hm hs
  have he := (alt.resolve_left (hole l hl (by omega))).trans e
  have := a_injOn hl (show 1 ≤ 2*j by omega) he
  omega

end
end MeanTree

/-! ## The greedy rule controls coincident labels -/

namespace MeanTree
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

variable {p q : ℤ} {m i N : ℕ}

def leftCredit (p q : ℤ) (m i : ℕ) : ℤ :=
  if q*m < q*a (2*(2*i)) then residual (q*m) (p*i) (q*a (2*i)) else 0

def rightCredit (p q : ℤ) (m i : ℕ) : ℤ :=
  residual (q*m) (p*i-q*m) (q*a (2*i)-q*m)

lemma credit_support {L t x : ℤ} (h : 0 < residual L t x) : t < L := by
  have := abs_nonneg (x-t)
  unfold residual tent at h
  omega

lemma left_pos (hl : 0 < leftCredit p q m i) :
    q*m < q*a (2*(2*i)) ∧ 0 < residual (q*m) (p*i) (q*a (2*i)) := by
  unfold leftCredit at hl
  split at hl
  · exact ⟨by assumption,hl⟩
  · omega

lemma upper_half (hp : 0 < p) (hN : 2*(q*m) ≤ p*N)
    (hi : p*i ≤ q*m) : 2*i ≤ N := by
  have he : p*((2:ℤ)*i) ≤ p*N := by linarith
  exact_mod_cast (le_of_mul_le_mul_left he hp)

lemma left_fit (hq : 0 < q) (hi : 1 ≤ i) (hl : 0 < leftCredit p q m i) :
    a (2*i) ∈ Icc 1 m ∧ leftCredit p q m i ≤ tent (q*m) (q*a (2*i)) := by
  obtain ⟨hm,hc⟩ := left_pos hl
  have le : a (2*i) < m := by
    exact_mod_cast (lt_of_mul_lt_mul_left (residual_support hc).2 hq.le)
  unfold leftCredit
  rw [if_pos hm]
  exact ⟨mem_Icc.mpr ⟨a_pos (by omega),le.le⟩,(bounded_residual ..).2⟩

lemma right_label (hq : 0 < q) (hm : 1 ≤ m) (hr : 0 < rightCredit p q m i) :
    m < a (2*i) ∧ a (2*i) < 2*m := by
  have hu := residual_support hr
  have h0 : 0 < q*m := mul_pos hq (by omega)
  have he : q*m < q*a (2*i) := by omega
  have he' : q*a (2*i) < q*(2*(m:ℤ)) := by linarith
  constructor
  · exact_mod_cast (lt_of_mul_lt_mul_left he hq.le)
  · exact_mod_cast (lt_of_mul_lt_mul_left he' hq.le)

lemma right_fit (hq : 0 < q) (hm : 1 ≤ m) (hr : 0 < rightCredit p q m i) :
    a (2*i)-m ∈ Icc 1 m ∧ rightCredit p q m i ≤ tent (q*m) (q*(↑(a (2*i)-m : ℕ))) := by
  obtain ⟨h1,h2⟩ := right_label hq hm hr
  rw [Nat.cast_sub h1.le,mul_sub]
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(bounded_residual ..).2⟩

lemma all_credits (hp : 0 < p) (hq : 0 < q) (hm : 1 ≤ m) (hN : 2*(q*m) ≤ p*N)
    (hole : ∀ n : ℕ, 1 ≤ n → n < 2*N → a n ≠ m) :
    (∑ i ∈ Icc 1 N, leftCredit p q m i) +
      (∑ j ∈ Icc 1 N, rightCredit p q m j) ≤ ∑ t ∈ Icc 1 m, tent (q*m) (q*t) := by
  apply two_lists (u:=fun i => a (2*i)) (v:=fun i => a (2*i)-m)
  · exact fun _ _ => tent_nonneg ..
  · intro i _
    unfold leftCredit
    split
    · exact (bounded_residual ..).1
    · exact le_rfl
  · exact fun _ _ => (bounded_residual ..).1
  · exact fun _ hi => left_fit hq (mem_Icc.mp hi).1
  · exact fun _ _ => right_fit hq hm
  · intro i hi _ j hj _ e
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).1
    have := a_injOn (show 1 ≤ 2*i by omega) (show 1 ≤ 2*j by omega) e
    omega
  · intro i hi h1 j hj h2 e
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).1
    have := (right_label hq hm h1).1
    have := (right_label hq hm h2).1
    have he : a (2*i) = a (2*j) := by omega
    have := a_injOn (show 1 ≤ 2*i by omega) (show 1 ≤ 2*j by omega) he
    omega
  · intro i hi hl j hj hr e
    obtain ⟨hy,hc⟩ := left_pos hl
    have h2 := upper_half hp hN (credit_support hc).le
    have hjm := (right_label hq hm hr).1
    have eq : m+a (2*i) = a (2*j) := by omega
    have y : m < a (2*(2*i)) := by exact_mod_cast lt_of_mul_lt_mul_left hy hq.le
    have less := collision hm (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 h2 y eq hole
    have hn : (j:ℤ) < 2*(i:ℤ) := by exact_mod_cast less
    have hmul := mul_lt_mul_of_pos_left hn hp
    have hz : q*a (2*j)-q*m = q*a (2*i) := by rw [← eq,Nat.cast_add]; ring
    unfold leftCredit rightCredit
    rw [if_pos hy,hz]
    apply shared_cost
    linarith

end
end MeanTree

/-! ## Summing the displacement costs -/

namespace MeanTree
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

def errorSum (p q : ℤ) (N : ℕ) : ℤ :=
  ∑ i ∈ Icc 1 N, |q*a (2*i)-p*i|

variable {p q : ℤ} {m i N : ℕ}

lemma subreserve (hp : 0 < p) (hN : 2*(q*m) ≤ p*N) :
    (∑ i ∈ Icc 1 N, (if p*i ≤ q*m then reserve (q*m) (2*(p*i)) (q*a (2*(2*i)))
      else 0)) ≤ ∑ j ∈ Icc 1 N, reserve (q*m) (p*j) (q*a (2*j)) := by
  let s := (Icc 1 N).filter (fun i : ℕ => p*i ≤ q*m)
  let R (j : ℕ) := reserve (q*m) (p*j) (q*a (2*j))
  have sub : s.image (fun i => 2*i) ⊆ Icc 1 N := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hp'⟩ := mem_filter.mp hi
    have := (mem_Icc.mp hi).1
    exact mem_Icc.mpr ⟨by omega,upper_half hp hN hp'⟩
  have hh : Set.InjOn (fun i : ℕ => 2*i) ↑s := by
    intro i _ j _ e
    dsimp at e
    omega
  have h := sum_le_sum_of_subset_of_nonneg sub (f:=R) (by intro j _ _;exact reserved ..)
  rw [sum_image hh] at h
  rw [← sum_filter]
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold R
  rw [show (p:ℤ)*↑(2*i:ℕ) = 2*(p*i) by push_cast; ring]

theorem overlap (hp : 0 < p) (hq : 0 < q) (hm : 1 ≤ m) (hN : 2*(q*m) ≤ p*N)
    (hole : ∀ n : ℕ, 1 ≤ n → n < 2*N → a n ≠ m) :
    (∑ i ∈ Icc 1 N, tent (q*m) (p*i)) +
      (∑ i ∈ Icc 1 N, tent (q*m) (p*i-q*m)) ≤
      (∑ t ∈ Icc 1 m, tent (q*m) (q*t)) + 2*errorSum p q N := by
  have hc := all_credits hp hq hm hN hole
  have ht := subreserve hp hN
  have h := sum_le_sum (s:=Icc 1 N) (fun i _ =>
    debit (q*m) (p*i) (q*a (2*i)) (q*a (2*(2*i))) (by positivity))
  simp only [sum_add_distrib,← mul_sum] at h
  unfold leftCredit rightCredit at hc
  unfold errorSum
  omega

end
end MeanTree

/-! ## Discrete triangular sums -/

namespace MeanTree
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

/-- The arithmetic progression starts at a nonpositive argument. -/
def ramp (p b : ℤ) (N : ℕ) := ∑ i ∈ Icc 1 N, max 0 (p*i-b)

lemma ramp_step (p b : ℤ) (N : ℕ) :
    ramp p b (N+1) = ramp p b N + max 0 (p*(N+1)-b) := by
  unfold ramp
  rw [sum_Icc_succ_top (by omega : 1 ≤ N+1)]
  push_cast
  rfl

lemma ramp_vanish {p b : ℤ} {N : ℕ} (hp : 0 < p) (h : p*N ≤ b) :
    ramp p b N = 0 := by
  unfold ramp
  apply sum_eq_zero
  intro i hi
  have le : (i:ℤ) ≤ N := by exact_mod_cast (mem_Icc.mp hi).2
  have := mul_le_mul_of_nonneg_left le hp.le
  omega

/-- Twice the area of a triangle and a linear endpoint term approximate
the sum, with a rounding error bounded independently of the length. -/
lemma ramp_bounds {p b : ℤ} (hp : 0 < p) (hb : 0 ≤ b) (N : ℕ)
    (h : b ≤ p*N) :
    4*(p*N-b)*(p*N-b+p) ≤ 8*p*ramp p b N ∧
    8*p*ramp p b N ≤ 4*(p*N-b)*(p*N-b+p) + p^2 := by
  induction N with
  | zero =>
    simp at h
    have := ramp_vanish hp (show p*(↑(0:ℕ):ℤ) ≤ b by simpa)
    have : b = 0 := by omega
    subst b
    simp [ramp]
    exact sq_nonneg _
  | succ N ih =>
    push_cast at h ⊢
    rw [ramp_step, max_eq_right (by omega : 0 ≤ p*(N+1)-b)]
    by_cases hn : b ≤ p*N
    · obtain ⟨hl,hu⟩ := ih hn
      constructor <;> nlinarith only [hl,hu]
    rw [ramp_vanish hp (show p*N ≤ b by omega)]
    have hn' : 0 ≤ b-p*N := by omega
    have hy : 0 ≤ p*(N+1)-b := by omega
    constructor
    · nlinarith only [mul_nonneg hn' hy]
    · nlinarith only [sq_nonneg (2*(p*(N+1)-b)-p)]

lemma tent_parts {L : ℤ} (hL : 0 ≤ L) (x : ℤ) :
    tent L x = max 0 (2*x-L) - max 0 (3*x-2*L) + max 0 (x-L) := by
  unfold tent
  omega

lemma tent_sum {p b L : ℤ} (hL : 0 ≤ L) (N : ℕ) :
    ∑ i ∈ Icc 1 N, tent L (p*i - b) =
      ramp (2*p) (L+2*b) N - ramp (3*p) (2*L+3*b) N + ramp p (L+b) N := by
  unfold ramp
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [tent_parts hL]
  rw [show 2*(p*i-b)-L = 2*p*i-(L+2*b) by ring,
      show 3*(p*i-b)-2*L = 3*p*i-(2*L+3*b) by ring,
      show p*i-b-L = p*i-(L+b) by ring]

set_option maxHeartbeats 1300000 in
lemma tent_area {p b L : ℤ} (hp : 0 < p) (hL : 0 ≤ L) (hb : 0 ≤ b) (N : ℕ)
    (hN : L+b ≤ p*N) :
    let S := (∑ i ∈ Icc 1 N, tent L (p*i - b))
    4*L^2 - 18*p^2 ≤ 48*p*S ∧ 48*p*S ≤ 4*L^2 + 18*p^2 := by
  dsimp only
  rw [tent_sum hL]
  obtain ⟨x₁,x₂⟩ := ramp_bounds (p:=2*p) (b:=L+2*b) (by omega) (by omega) N (by linarith)
  obtain ⟨y₁,y₂⟩ := ramp_bounds (p:=3*p) (b:=2*L+3*b) (by omega) (by omega) N (by linarith)
  obtain ⟨z₁,z₂⟩ := ramp_bounds hp (by omega : 0 ≤ L+b) N hN
  constructor
  · linear_combination 3*x₁ + 2*y₂ + 6*z₁
  · linear_combination 3*x₂ + 2*y₁ + 6*z₂

end
end MeanTree

/-! ## The lower bound -/

namespace MeanTree
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

variable {p q : ℤ} {m i N : ℕ}

lemma direct_cost {p L : ℤ} (hp : 0 < p) (hL : 0 ≤ L) (n : ℕ) (hn : L ≤ p*n) :
    let S := (∑ i ∈ Icc 1 n, tent L (p*i))
    4*L^2 - 18*p^2 ≤ 48*p*S ∧ 48*p*S ≤ 4*L^2 + 18*p^2 := by
  simpa only [sub_zero] using
    tent_area hp hL (le_refl 0) n (by omega : L+0 ≤ p*n)

lemma target_upper (hq : 0 < q) (m : ℕ) :
    48*(∑ i ∈ Icc 1 m, tent (q*m) (q*i)) ≤ 4*q*(m:ℤ)^2 + 18*q := by
  have h := (direct_cost hq (by positivity : 0 ≤ q*m) m le_rfl).2
  apply le_of_mul_le_mul_left _ hq
  linarith only [h]

set_option maxHeartbeats 1300000 in
theorem necessary (hp : 0 < p) (hq : 0 < q) (hm : 1 ≤ m) (hN : 2*(q*m) ≤ p*N)
    (hole : ∀ n : ℕ, 1 ≤ n → n < 2*N → a n ≠ m) :
    2*q*(2*q-p)*(m:ℤ)^2 ≤ 48*p*errorSum p q N + 18*p^2 + 9*p*q := by
  have pos : 0 ≤ q*m := by positivity
  have x := (direct_cost hp pos N (by omega)).1
  have y := (tent_area hp pos pos N (by omega)).1
  have z := target_upper hq m
  have ht := overlap hp hq hm hN hole
  have hm1 := mul_le_mul_of_nonneg_left z hp.le
  have hm2 := mul_le_mul_of_nonneg_left ht hp.le
  linarith only [x,y,hm1,hm2]

end
end MeanTree

theorem OMA.solution : OMA.R_oeis_a372030_R2.H1 := by
  intro m N p q hp hq hm hn hole
  exact MeanTree.necessary hp hq hm hn hole
