import OMAReductions.R_oeis_a372030_R2_H2_R1

-- Credit: @a458312

/-!
## A lower estimate for sums of clipped weights

Let U(c,x) be the sum of (x-98ci-61a(i))_+ over the first 2n+1 entries,
and V(c,x) = U(c,x) + (x-61)_+. In a descent c goes to 2c+1, x to x-98c.
Even terms give an arithmetic progression and odd terms give the next V.
Both together cost at most twice the sum of the positive errors through
floor(n/(2c+1)). Nine descents suffice. Injectivity bounds U(0,98n) above
by the corresponding sum over all positive integers.
-/

namespace Above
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


/-- Scale by 61 and compare with the line of slope 98/61. -/
def excess (i : ℕ) : ℤ := max 0 (61*a (2*i)-98*i)
def posSum (n : ℕ) := ∑ i ∈ Icc 1 n, excess i
def absSum (n : ℕ) : ℤ := ∑ i ∈ Icc 1 n, |61*(a (2*i):ℤ)-98*i|

def fall (s x : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Icc 1 n, max 0 (x-s*i)

def mass (c x : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Icc 1 (2*n+1), max 0 (x-98*c*i-61*a i)

def full (c x : ℤ) (n : ℕ) : ℤ := max 0 (x-61) + mass c x n

lemma pairs (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Icc 1 (2*n+1), f i =
      f 1 + ∑ i ∈ Icc 1 n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    rw [sum_Icc_succ_top (by omega : 1 ≤ 2*n+1+1+1),
        sum_Icc_succ_top (by omega : 1 ≤ 2*n+1+1),
        sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma linear (s x : ℤ) (n : ℕ) :
    2*(∑ i ∈ Icc 1 n, (x-s*i)) = 2*n*x-s*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    linarith

lemma fall_bounds {s x : ℤ} (hs : 0 < s) (hx : 0 ≤ x) (n : ℕ) (hn : x ≤ s*n) :
    4*x*(x-s) ≤ 8*s*fall s x n ∧
    8*s*fall s x n ≤ 4*x*(x-s)+s^2 := by
  have E : fall s x n = ramp s x n + ∑ i ∈ Icc 1 n, (x-s*i) := by
    unfold fall ramp
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    omega
  rw [E]
  obtain ⟨hl,hu⟩ := ramp_bounds hs hx n hn
  have h := congrArg (fun u : ℤ => 4*s*u) (linear s x n)
  constructor <;> linarith only [hl,hu,h]

theorem capacity (n : ℕ) :
    488*mass 0 (98*n) n ≤ 4*(98*n)*(98*n-61)+61^2 := by
  let I := Icc 1 (2*n+1)
  let f (i : ℕ) : ℤ := max 0 (98*n-61*(i:ℤ))
  have hi : Set.InjOn a ↑I := fun _ h _ h' e =>
    a_injOn (mem_Icc.mp h).1 (mem_Icc.mp h').1 e
  have he : mass 0 (98*n) n = ∑ t ∈ I.image a, f t := by
    rw [sum_image hi]
    simp [mass,I,f]
  have sub : I.image a ⊆ I ∪ I.image a := subset_union_right
  have h : (∑ t ∈ I.image a, f t) ≤ ∑ t ∈ I, f t := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (f:=f)
      (by intro i _ _; exact le_max_left ..))
    apply le_of_eq
    symm
    apply sum_subset subset_union_left
    intro i hi hnot
    have him : i ∈ I.image a := (mem_union.mp hi).resolve_left hnot
    obtain ⟨j,hj,rfl⟩ := mem_image.mp him
    have hpos := a_pos (mem_Icc.mp hj).1
    have hlarge : 2*n+1 < a j := by
      by_contra! hle
      exact hnot (mem_Icc.mpr ⟨hpos,hle⟩)
    unfold f
    omega
  rw [he]
  have hu := (fall_bounds (s:=61) (x:=98*n) (by decide) (by positivity)
    (2*n+1) (by omega)).2
  change 8*61*(∑ t ∈ I, f t) ≤ _ at hu
  linarith only [h,hu]

end
end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

variable {c x : ℤ} {n i k : ℕ}

lemma shorten (hc : 1 ≤ c) (hx : x ≤ 98*n) :
    mass c x n = ∑ i ∈ Icc 1 n, max 0 (x-98*c*i-61*a i) := by
  symm
  unfold mass
  apply sum_subset (Icc_subset_Icc le_rfl (by omega))
  intro i hi hnot
  have h := (mem_Icc.mp hi).1
  have hn : n < i := by
    by_contra! hle
    exact hnot (mem_Icc.mpr ⟨h,hle⟩)
  have := mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg i)
  rw [mul_assoc (98:ℤ) c (i:ℤ)]
  omega

lemma restricted (k n : ℕ) :
    ∑ i ∈ Icc 1 n, (if i ≤ n/k then excess i else 0) = posSum (n/k) := by
  rw [← sum_filter]
  unfold posSum
  congr 1
  ext i
  have := Nat.div_le_self n k
  simp only [mem_filter,mem_Icc]
  omega

lemma transfer (y : ℤ) (i : ℕ) (h : i ≤ n/k ∨ y ≤ 0) :
    max 0 y ≤ max 0 (y+98*i-61*a (2*i)) +
      (if i ≤ n/k then excess i else 0) := by
  unfold excess
  split <;> omega

/-- At each level only the first n/(2c+1) positive deviations are charged. -/
theorem descent (n : ℕ) (c : ℕ) (x : ℤ) (hx : x ≤ 98*n) :
    max 0 (x-61) + fall (98*(2*c+1)) x n +
      full (2*c+1) (x-98*c) n ≤
      full c x n + 2*posSum (n/(2*c+1)) := by
  let k := 2*c+1
  have hk : 0 < k := by unfold k; omega
  have he (i : ℕ) (hi : i ∈ Icc 1 n) :
      max 0 (x-98*(2*(c:ℤ)+1)*i) +
        max 0 (x-98*c-98*(2*(c:ℤ)+1)*i-61*a i) ≤
      (max 0 (x-98*(c:ℤ)*(↑(2*i:ℕ))-61*a (2*i)) +
       max 0 (x-98*(c:ℤ)*(↑(2*i+1:ℕ))-61*a (2*i+1))) +
      2*(if i ≤ n/k then excess i else 0) := by
    have hc : i ≤ n/k ∨ x-98*(2*(c:ℤ)+1)*i ≤ 0 := by
      by_cases hl : i ≤ n/k
      · exact Or.inl hl
      right
      have hh := Nat.lt_mul_of_div_lt (not_le.mp hl) hk
      rw [mul_comm] at hh
      unfold k at hh
      have hh' : (n:ℤ) < (2*(c:ℤ)+1)*i := by exact_mod_cast hh
      linarith
    have hl := transfer _ i hc
    have hr := transfer (n:=n) (k:=k) (x-98*c-98*(2*(c:ℤ)+1)*i-61*a i) i (by omega)
    rw [a_recurrence (mem_Icc.mp hi).1]
    push_cast
    rw [show x-98*(2*(c:ℤ)+1)*i+98*i-61*a (2*i) =
            x-98*c*(2*(i:ℤ))-61*a (2*i) by ring] at hl
    rw [show x-98*c-98*(2*(c:ℤ)+1)*i-61*a i+98*i-61*a (2*i) =
            x-98*c*(2*(i:ℤ)+1)-61*((a (2*i):ℤ)+a i) by ring] at hr
    linarith only [hl,hr]
  have h := sum_le_sum he
  rw [sum_add_distrib, sum_add_distrib (f:=fun i =>
    max 0 (x-98*(c:ℤ)*(↑(2*i:ℕ))-61*a (2*i)) +
    max 0 (x-98*(c:ℤ)*(↑(2*i+1:ℕ))-61*a (2*i+1))),
    ← mul_sum, restricted k _] at h
  unfold full
  rw [shorten (by omega : 1 ≤ 2*(c:ℤ)+1) (by omega : x-98*c ≤ 98*n)]
  unfold mass fall
  rw [pairs]
  simp only [a_one, Nat.cast_one, mul_one]
  unfold k at h
  linarith only [h]

end
end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

/-- The even rows pay the signed error exactly. Bounding the odd rows costs
one further copy of the total positive excess. -/
theorem initial (n : ℕ) :
    49*(n:ℤ)*(n-1) + absSum n + full 1 (98*n) n ≤
      mass 0 (98*n) n + 3*posSum n := by
  have he (i : ℕ) (hi : i ∈ Icc 1 n) :
      98*(n:ℤ)-98*i + |61*(a (2*i):ℤ)-98*i| +
        max 0 (98*(n:ℤ)-98*i-61*a i) ≤
      (max 0 (98*(n:ℤ)-61*a (2*i)) + max 0 (98*(n:ℤ)-61*a (2*i+1))) +
      3*excess i := by
    rw [a_recurrence (mem_Icc.mp hi).1]
    push_cast
    unfold excess
    rw [abs_eq_max_neg]
    omega
  have h := sum_le_sum he
  simp only [sum_add_distrib,← mul_sum] at h
  have hsum := linear 98 (98*n) n
  unfold full
  rw [shorten (le_refl 1) (le_refl _)]
  unfold mass
  rw [pairs]
  unfold posSum absSum
  simp only [a_one, Nat.cast_one, mul_one, mul_zero, zero_mul, sub_zero, sum_add_distrib]
  linarith only [h,hsum]

lemma full_nonneg (c x : ℤ) (n : ℕ) : 0 ≤ full c x n :=
  add_nonneg (le_max_left ..) (sum_nonneg (by intro i _; exact le_max_left ..))

end
end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

def level (c b n : ℕ) := full c (98*((n:ℤ)-b)) n

lemma level_nonneg (c b n : ℕ) : 0 ≤ level c b n := full_nonneg ..

/-- Pay for a whole family of right descendants with a single arithmetic progression. -/
theorem one_level (n c b : ℕ) (hb : b ≤ n) :
    49*((n:ℤ)-b)*(n-b+(2*(c:ℤ)+1)) - 61*(2*(c:ℤ)+1) +
        (2*(c:ℤ)+1)*level (2*c+1) (b+c) n ≤
      (2*(c:ℤ)+1)*level c b n + 2*(2*(c:ℤ)+1)*posSum (n/(2*c+1)) := by
  let x := 98*((n:ℤ)-b)
  have hx : x ≤ 98*n := by unfold x; omega
  have hw : 0 < 2*(c:ℤ)+1 := by omega
  have hx' : x ≤ 98*(2*(c:ℤ)+1)*n := by
    unfold x
    nlinarith only [Int.natCast_nonneg b,mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg n)]
  have g := (fall_bounds (by omega : 0 < 98*(2*(c:ℤ)+1))
    (by unfold x; omega : 0 ≤ x) n hx').1
  have h := descent n c x hx
  have hh : x-61 + fall (98*(2*(c:ℤ)+1)) x n +
      full (2*c+1) (x-98*c) n ≤
      full c x n + 2*posSum (n/(2*c+1)) :=
    le_trans (add_le_add_left (add_le_add_left (le_max_right ..) _) _) h
  have u := mul_le_mul_of_nonneg_left hh hw.le
  unfold level
  push_cast
  rw [show 98*((n:ℤ)-((b:ℤ)+c)) = x - 98*c by unfold x; ring]
  unfold x at g u ⊢
  linarith only [g,u]

end
end Above

namespace Above
open OMA.S_oeis_a372030 OMA.R_oeis_a372030_R2 Finset Filter
noncomputable section
open scoped Classical

/-- The extra prefix sums are taken at the reciprocals of 3, 7, ..., 1023. -/
def subsums (n : ℕ) := posSum (n/3) + posSum (n/7) + posSum (n/15) +
  posSum (n/31) + posSum (n/63) + posSum (n/127) +
  posSum (n/255) + posSum (n/511) + posSum (n/1023)

set_option maxHeartbeats 2200000 in
theorem mass_cost (n : ℕ) (hn : 502 ≤ n) :
    500*absSum n ≤ 1500*posSum n + 1000*subsums n +
      21*(n:ℤ)^2 - 70000*n + 12650000 := by
  have h1 := one_level n 1 0 (by omega)
  have h2 := one_level n 3 1 (by omega)
  have h3 := one_level n 7 4 (by omega)
  have h4 := one_level n 15 11 (by omega)
  have h5 := one_level n 31 26 (by omega)
  have h6 := one_level n 63 57 (by omega)
  have h7 := one_level n 127 120 (by omega)
  have h8 := one_level n 255 247 (by omega)
  have h9 := one_level n 511 502 (by omega)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hu := capacity n
  have hi := initial n
  have hl := level_nonneg 1023 1013 n
  have h0 : level 1 0 n = full 1 (98*n) n := by simp [level]
  rw [← h0] at hi
  unfold subsums
  have hnn := Int.natCast_nonneg n
  have hsq := sq_nonneg (n:ℤ)
  linarith only [hu,hi,hl,hnn,hsq,h1,h2,h3,h4,h5,h6,h7,h8,h9]

end
end Above

theorem OMA.solution : OMA.R_oeis_a372030_R2_H2_R1.H1 := by
  intro n hn
  exact Above.mass_cost n hn
