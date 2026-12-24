import OMAStatements.S_oeis_a235230

-- Credit: @para1lel
-- The quarter-disk formulas were described numerically in a desk note by @kenja-b.

namespace OMA.R_oeis_a235230_R1
open OMA.S_oeis_a235230 Finset

/-- Pair each interval [i,i+1] with its reflection [-i-1,-i]. -/
private lemma mirror (r : ℕ) (f : ℤ → ℤ → ℕ) :
    (∑ i ∈ Icc (-(r : ℤ)) (r-1), f (near i) (far i)) =
      2 * ∑ i ∈ range r, f i (i+1) := by
  let g : ℕ × Bool → ℤ := fun ⟨i,b⟩ => if b then i else -(i : ℤ)-1
  have h : (∑ p ∈ range r ×ˢ (univ : Finset Bool), f p.1 (p.1+1)) =
      (∑ i ∈ Icc (-(r : ℤ)) (r-1), f (near i) (far i)) := by
    refine sum_bij (fun p _ => g p) ?_ ?_ ?_ ?_
    · rintro ⟨i,b⟩ h
      simp only [mem_product, mem_range, mem_univ, and_true] at h
      cases b <;> simp [g] <;> omega
    · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ h
      cases b <;> cases c <;> simp [g] at h ⊢ <;> omega
    · intro i h
      rw [mem_Icc] at h
      by_cases e : 0 ≤ i
      · refine ⟨(i.toNat,true), by simp; omega, ?_⟩
        simp [g,e]
      · refine ⟨((-i-1).toNat,false), by simp; omega, ?_⟩
        simp [g]; omega
    · rintro ⟨i,b⟩ _
      have hn : 0 ≤ (i : ℤ) := by positivity
      cases b
      · simp only [g, Bool.false_eq_true, ↓reduceIte, near, far, sub_add_cancel,
          abs_of_nonpos (show -(i:ℤ)-1 ≤ 0 by omega), abs_neg, abs_of_nonneg hn]
        congr 1 <;> omega
      · simp only [g, ↓reduceIte, near, far, abs_of_nonneg hn,
          abs_of_nonneg (show 0 ≤ (i:ℤ)+1 by omega)]
        congr 1 <;> omega
  rw [← h, sum_product]
  simp only [Fintype.sum_bool, sum_add_distrib, two_mul]

private lemma reflect (r : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℕ) :
    (∑ p ∈ tiles r, f (near p.1) (far p.1) (near p.2) (far p.2)) =
      4 * ∑ x ∈ range r, ∑ y ∈ range r, f x (x+1) y (y+1) := by
  unfold tiles
  rw [sum_product, mirror r (fun a b => ∑ j ∈ Icc (-(r:ℤ)) (r-1), f a b (near j) (far j))]
  simp_rw [mirror r]
  simp only [← mul_sum, ← mul_assoc]
  rfl

private lemma uncut_row (r i : ℕ) (hi : i < r) :
    (∑ j ∈ range r, if ((i:ℤ)+1)^2 + ((j:ℤ)+1)^2 ≤ (r:ℤ)^2 then 1 else 0) =
      Nat.sqrt (r*r-(i+1)*(i+1)) := by
  have ei := Nat.mul_self_le_mul_self_iff.mpr (show i+1 ≤ r from hi)
  let k := Nat.sqrt (r*r-(i+1)*(i+1))
  have ek : k ≤ r := le_trans (Nat.sqrt_le_sqrt (Nat.sub_le _ _)) (by rw [Nat.sqrt_eq])
  rw [← card_filter]
  suffices h : (range r).filter (fun j : ℕ => ((i:ℤ)+1)^2 + ((j:ℤ)+1)^2 ≤ (r:ℤ)^2) = range k by
    rw [h,card_range]
  ext j
  have e : ((i:ℤ)+1)^2 + ((j:ℤ)+1)^2 ≤ (r:ℤ)^2 ↔ j < k := by
    change _ ↔ j+1 ≤ Nat.sqrt _
    rw [Nat.le_sqrt, Nat.le_sub_iff_add_le ei, add_comm, sq, sq, sq]
    exact_mod_cast Iff.rfl
  simp only [mem_filter, mem_range, e]
  omega

private lemma near_row (r i : ℕ) (hi : i < r) :
    let k := Nat.sqrt (r*r-i*i)
    (∑ j ∈ range r, if (i:ℤ)^2 + (j:ℤ)^2 < (r:ℤ)^2 then 1 else 0) +
      (if k*k = r*r-i*i then 1 else 0) = k+1 := by
  intro k
  let t := r*r-i*i
  have h : 0 < t := Nat.sub_pos_of_lt (Nat.mul_self_lt_mul_self_iff.mpr hi)
  have e : ∀ j : ℕ, (i:ℤ)^2 + (j:ℤ)^2 < (r:ℤ)^2 ↔ j*j < t := by
    intro j
    rw [Nat.lt_sub_iff_add_lt, add_comm, sq, sq, sq]
    exact_mod_cast Iff.rfl
  have hf : (range r).filter (fun j : ℕ => (i:ℤ)^2 + (j:ℤ)^2 < (r:ℤ)^2) =
      range (if k*k = t then k else k+1) := by
    ext j
    have hi' : j*j < t → j < r := fun hj => Nat.mul_self_lt_mul_self_iff.mp
      (hj.trans_le (Nat.sub_le _ _))
    simp only [mem_filter, mem_range, e, and_iff_right_of_imp hi']
    split_ifs with hk
    · rw [← hk, Nat.mul_self_lt_mul_self_iff]
    · have le : k*k ≤ t := Nat.sqrt_le t
      constructor
      · intro hj; exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hj.le)
      · intro hj
        exact lt_of_le_of_lt (Nat.mul_self_le_mul_self_iff.mpr (Nat.le_of_lt_succ hj))
          (lt_of_le_of_ne le hk)
  rw [← card_filter, hf, card_range]
  unfold t
  split_ifs <;> omega

private lemma countUncut (r : ℕ) :
    uncut r = 4 * ∑ i ∈ range r, Nat.sqrt (r*r-(i+1)*(i+1)) := by
  unfold uncut
  rw [card_filter, reflect r (fun _ b _ d => if b^2+d^2 ≤ (r:ℤ)^2 then 1 else 0)]
  exact congrArg (4*·) (sum_congr rfl fun i hi => uncut_row r i (mem_range.mp hi))

private lemma disjoint (r : ℕ) :
    cut r + uncut r = 4 * ∑ i ∈ range r, ∑ j ∈ range r,
      if (i:ℤ)^2 + (j:ℤ)^2 < (r:ℤ)^2 then 1 else 0 := by
  unfold cut uncut
  rw [card_filter,card_filter,← sum_add_distrib,
    ← reflect r (fun a _ c _ => if a^2+c^2 < (r:ℤ)^2 then 1 else 0)]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  dsimp only
  have lt : ∀ n : ℤ, (near n)^2 < (far n)^2 := by
    intro n
    have h : 0 ≤ near n ∧ near n + 1 = far n := by
      unfold near far
      rcases le_or_gt 0 n with hn|hn
      · rw [abs_of_nonneg hn, abs_of_nonneg (show 0 ≤ n+1 by omega)]; omega
      · rw [abs_of_nonpos hn.le, abs_of_nonpos (show n+1 ≤ 0 by omega)]; omega
    rw [← h.2]; nlinarith [h.1]
  have h := add_lt_add (lt i) (lt j)
  split_ifs <;> omega

private lemma counts (r : ℕ) :
    let F := fun i : ℕ => Nat.sqrt (r*r-i*i)
    let C := 2*r - ((range r).filter fun i => F i*F i = r*r-i*i).card
    cut r = 4*C ∧ r ≤ C ∧ C ≤ 2*r := by
  intro F C
  let A := fun i : ℕ => ∑ j ∈ range r, if (i:ℤ)^2 + (j:ℤ)^2 < (r:ℤ)^2 then 1 else 0
  let B := ((range r).filter fun i => F i*F i = r*r-i*i).card
  have hB : B ≤ r := (card_filter_le _ _).trans (card_range r).le
  have hC : C + B = 2*r := Nat.sub_add_cancel (by omega : B ≤ 2*r)
  have hrow : (∑ i ∈ range r, A i) + B = (∑ i ∈ range r, F i) + r := by
    unfold B
    rw [card_filter, ← sum_add_distrib, show (∑ i ∈ range r, F i) + r =
      (∑ i ∈ range r, (F i + 1)) by simp [sum_add_distrib]]
    exact sum_congr rfl fun i hi => near_row r i (mem_range.mp hi)
  have hs : (∑ i ∈ range r, F i) = (∑ i ∈ range r, F (i+1)) + r := by
    have hz : F 0 = r := by simp [F, Nat.sqrt_eq]
    have hr : F r = 0 := by simp [F]
    have h := sum_range_succ' F r
    rw [sum_range_succ, hz, hr, add_zero] at h
    exact h
  have hU : uncut r = 4 * ∑ i ∈ range r, F (i+1) := countUncut r
  have hD : cut r + uncut r = 4 * ∑ i ∈ range r, A i := disjoint r
  omega

/-- Real part of the orthogonality relation, with the zero mode separated off. -/
private lemma orthogonal (c u : ℕ) (hc : 0 < c) (p : ℕ → Prop) [DecidablePred p] :
    let f := fun h : ℕ => Real.cos (2 * Real.pi * (u:ℝ) * h / c) / c
    let F := (range c).erase 0
    1/(c:ℝ) + (∑ h ∈ F with p h, f h) + (∑ h ∈ F with ¬p h, f h) =
      if c ∣ u then (1:ℝ) else 0 := by
  intro f F
  have hf : f 0 = 1/(c:ℝ) := by simp [f]
  rw [add_assoc, sum_filter_add_sum_filter_not, ← hf,
    add_sum_erase (range c) f (mem_range.mpr hc)]
  let ζ := Complex.exp (2 * Real.pi * Complex.I / c)
  have hp : IsPrimitiveRoot ζ c := Complex.isPrimitiveRoot_exp c hc.ne'
  have h : (∑ k ∈ range c, (ζ^u)^k) = if c ∣ u then (c:ℂ) else 0 := by
    split_ifs with hd
    · simp [(hp.pow_eq_one_iff_dvd u).mpr hd]
    · have he : ζ^u - 1 ≠ 0 := sub_ne_zero.mpr (mt (hp.pow_eq_one_iff_dvd u).mp hd)
      refine (mul_eq_zero.mp ?_).resolve_right he
      rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self]
  have hζ : ∀ k : ℕ, ((ζ^u)^k).re = Real.cos (2 * Real.pi * (u:ℝ) * k / c) := by
    intro k
    unfold ζ
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 2
    ring
  have g := congrArg Complex.re h
  rw [Complex.re_sum] at g
  simp_rw [hζ] at g
  unfold f
  rw [← sum_div, g]
  split_ifs <;> simp [hc.ne']

private lemma harmonic (r : ℕ) :
    let F := fun i : ℕ => Nat.sqrt (r*r-i*i)
    let C := 2*r - ((range r).filter fun i => F i*F i = r*r-i*i).card
    1 ≤ r → 1/(r:ℝ) ≤ 2*(1/(C:ℝ)) := by
  intro F C hr
  have h : cut r = 4*C ∧ r ≤ C ∧ C ≤ 2*r := counts r
  have e : 0 < C := hr.trans h.2.1
  have hle : (C:ℝ) ≤ 2*r := by exact_mod_cast h.2.2
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  field_simp
  linarith

private lemma mainTerm (C : ℕ → ℕ) (hC : ∀ r : ℕ, 1 ≤ r → 1/(r:ℝ) ≤ 2*(1/(C r:ℝ))) :
    ∀ B : ℝ, ∃ N : ℕ, B < ∑ i ∈ range N, 1/(C (i+1):ℝ) := by
  intro B
  by_contra! h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (fun n => by positivity) (c := 2*B)
  intro N
  apply le_trans _ (mul_le_mul_of_nonneg_left (h N) (show 0 ≤ (2:ℝ) by norm_num))
  rw [mul_sum]
  exact sum_le_sum fun i _ => hC (i+1) (Nat.succ_pos _)

private lemma sufficient (C : ℕ → ℕ) (L H : ℕ → ℝ)
    (hC : ∀ r : ℕ, 1 ≤ r → 1/(r:ℝ) ≤ 2*(1/(C r:ℝ)))
    (h : ∀ r : ℕ, 1 ≤ r → 1/(C r:ℝ) + L r + H r = if cut r ∣ uncut r then 1 else 0)
    (hL : ∃ δ B : ℝ, 0 < δ ∧ ∀ N : ℕ, (δ-1/2) * (∑ i ∈ range N, 1/(C (i+1):ℝ)) ≤
      B + ∑ i ∈ range N, L (i+1))
    (hH : ∃ δ B : ℝ, 0 < δ ∧ ∀ N : ℕ, (δ-1/2) * (∑ i ∈ range N, 1/(C (i+1):ℝ)) ≤
      B + ∑ i ∈ range N, H (i+1)) : Set.Infinite {r : ℕ | 1 ≤ r ∧ cut r ∣ uncut r} := by
  rintro hfin
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨δ,B,hδ,lo⟩ := hL
  obtain ⟨ε,D,hε,hi⟩ := hH
  obtain ⟨N,hN⟩ := mainTerm C hC ((M+B+D)/(δ+ε))
  rw [div_lt_iff₀ (by positivity)] at hN
  let f := fun i : ℕ => if cut (i+1) ∣ uncut (i+1) then (1:ℝ) else 0
  have bound : (∑ i ∈ range N, f i) ≤ M := by
    have e : (∑ i ∈ range N, f i) = ∑ i ∈ (range N).filter (· < M), f i := by
      symm
      apply sum_filter_of_ne
      intro i _ hi
      have hh : cut (i+1) ∣ uncut (i+1) := by simpa [f] using hi
      exact hM (show i+1 ∈ {r : ℕ | 1 ≤ r ∧ cut r ∣ uncut r} from ⟨by omega,hh⟩)
    rw [e]
    calc
      _ ≤ ∑ _i ∈ (range N).filter (· < M), (1:ℝ) := sum_le_sum (fun _ _ => by unfold f; split <;> norm_num)
      _ ≤ ∑ _i ∈ range M, (1:ℝ) := sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (by intros; norm_num)
      _ = _ := by simp
  have eq : (∑ i ∈ range N, (1/(C (i+1):ℝ) + L (i+1) + H (i+1))) = ∑ i ∈ range N, f i :=
    sum_congr rfl (fun i _ => h (i+1) (Nat.succ_pos _))
  rw [sum_add_distrib, sum_add_distrib] at eq
  linarith only [hN,lo N,hi N,bound,eq]

/-- The nonzero frequencies in the two outer quarters of the period.
A one-sided loss strictly smaller than half the constant mode suffices. -/
def H1 : Prop :=
  let F := fun r i : ℕ => Nat.sqrt (r*r-i*i)
  let C := fun r : ℕ => 2*r - ((range r).filter fun i => F r i*F r i = r*r-i*i).card
  let U := fun r : ℕ => ∑ i ∈ range r, F r (i+1)
  let A := fun r : ℕ => ∑ h ∈ (range (C r)).erase 0 with 4 * min h (C r-h) ≤ C r,
    Real.cos (2 * Real.pi * (U r:ℝ) * h / (C r)) / (C r)
  ∃ δ B : ℝ, 0 < δ ∧ ∀ N : ℕ, (δ - 1/2) * (∑ i ∈ range N, 1/(C (i+1):ℝ)) ≤
    B + ∑ i ∈ range N, A (i+1)

/-- The complementary middle half of the period. Its allowance and additive
constant are independent of those for the outer quarters. -/
def H2 : Prop :=
  let F := fun r i : ℕ => Nat.sqrt (r*r-i*i)
  let C := fun r : ℕ => 2*r - ((range r).filter fun i => F r i*F r i = r*r-i*i).card
  let U := fun r : ℕ => ∑ i ∈ range r, F r (i+1)
  let A := fun r : ℕ => ∑ h ∈ (range (C r)).erase 0 with 4 * min h (C r-h) > C r,
    Real.cos (2 * Real.pi * (U r:ℝ) * h / (C r)) / (C r)
  ∃ δ B : ℝ, 0 < δ ∧ ∀ N : ℕ, (δ - 1/2) * (∑ i ∈ range N, 1/(C (i+1):ℝ)) ≤
    B + ∑ i ∈ range N, A (i+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235230.main := by
  intro h₁ h₂
  let F := fun r i : ℕ => Nat.sqrt (r*r-i*i)
  let C := fun r : ℕ => 2*r - ((range r).filter fun i => F r i*F r i = r*r-i*i).card
  let U := fun r : ℕ => ∑ i ∈ range r, F r (i+1)
  let L := fun r : ℕ => ∑ h ∈ (range (C r)).erase 0 with 4 * min h (C r-h) ≤ C r,
    Real.cos (2 * Real.pi * (U r:ℝ) * h / (C r)) / (C r)
  let H := fun r : ℕ => ∑ h ∈ (range (C r)).erase 0 with 4 * min h (C r-h) > C r,
    Real.cos (2 * Real.pi * (U r:ℝ) * h / (C r)) / (C r)
  refine sufficient C L H (fun r hr => harmonic r hr) ?_ h₁ h₂
  intro r hr
  have hc : cut r = 4 * C r ∧ r ≤ C r ∧ C r ≤ 2*r := counts r
  have hu : uncut r = 4 * U r := countUncut r
  simp only [hc.1, hu, Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]
  have h := orthogonal (C r) (U r) (hr.trans hc.2.1) (fun j => 4 * min j (C r-j) ≤ C r)
  simpa only [not_le] using h

end OMA.R_oeis_a235230_R1
