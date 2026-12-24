import OMAReductions.R_arxiv_2606_27606_R2

-- Reduction arxiv-2606.27606.R2.H2.R1 of step arxiv-2606.27606.R2.H2
-- Credit: @moussan

/-!
# Peng's cubic convolution inequality at the critical parity scale

Source: Sai Peng, arXiv:2606.27606v2, Problem 3.4, equation (3.13).
The parent parity reduction is by ArtemCherbaev.

An offending row system gives a negative cubic deficit at scale one.
Scale the odd coefficients by t. Minimizing the deficit divided by t^2
fixes a relation between the odd energy and the even deficit.
An asymmetric allocation of the convolution kernel gives an active shift
with correlation greater than 19/20 of the full energy. That same shift
must occur as the common difference of an eighteen-term progression
of active indices. Neither result requires a bound on the cutoff.

The remaining estimates concern mixed triples on that critical surface.
An odd shift meeting both conditions forces the odd energy to be less
than 33/17 times the even energy. Otherwise the witness shift is even.
Both estimates are open hypotheses.
-/

namespace OMA.R_arxiv_2606_27606_R2_H2_R1
open OMA.S_arxiv_2606_27606 Finset

/-- The large shift with an eighteen-term run can be odd, forcing comparable energies. -/
def H1 : Prop :=
  ∀ (N : ℕ) (e v : ℕ → ℝ),
    (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    0 < A N v → 0 < E3 N e → E3 N e ≤ E3 N v →
    2 * A N e * E3 N e - C N e = A N v * (E3 N v - E3 N e) →
    let x := fun i => e i + v i
    let u := fun i : ℕ => (i:ℝ) * Real.sqrt i * x i
    let R := fun n : ℕ => ∑ i ∈ Icc 1 N, u i * u (i+n)
    (∃ n ∈ Icc 1 N, 0 < x n ∧ n % 2 = 1 ∧ (19/20:ℝ) * E3 N x < R n ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < x (i+k*n)) →
    17 * E3 N v < 33 * E3 N e →
    C N x - C N e ≤ 2 * A N e * E3 N v + A N v * (3 * E3 N v + E3 N e)

/-- Every active odd shift either has low correlation or lacks an eighteen-term run. -/
def H2 : Prop :=
  ∀ (N : ℕ) (e v : ℕ → ℝ),
    (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    0 < A N v → 0 < E3 N e → E3 N e ≤ E3 N v →
    2 * A N e * E3 N e - C N e = A N v * (E3 N v - E3 N e) →
    let x := fun i => e i + v i
    let u := fun i : ℕ => (i:ℝ) * Real.sqrt i * x i
    let R := fun n : ℕ => ∑ i ∈ Icc 1 N, u i * u (i+n)
    (∃ n ∈ Icc 1 N, 0 < x n ∧ n % 2 = 0 ∧ (19/20:ℝ) * E3 N x < R n ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < x (i+k*n)) →
    (∀ m ∈ Icc 1 N, 0 < x m → m % 2 = 1 → (19/20:ℝ) * E3 N x < R m →
      ∀ i : ℕ, 1 ≤ i → ∃ k : ℕ, k < 18 ∧ x (i+k*m) ≤ 0) →
    C N x - C N e ≤ 2 * A N e * E3 N v + A N v * (3 * E3 N v + E3 N e)

/-- Shifting a finite vector loses exactly the prefix. -/
theorem shift_sum_eq (N n : ℕ) (f : ℕ → ℝ) (hs : ∀ k, N < k → f k = 0) :
    (∑ i ∈ Icc 1 N, f (i + n)) + (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ Icc 1 N, f i := by
  have un : (Icc 1 N).image (fun i => i+n) ∪ Icc 1 n = Icc 1 (N+n) := by
    ext j
    simp only [mem_union, mem_image, mem_Icc]
    constructor
    · rintro (⟨i, ⟨hi, hN⟩, rfl⟩ | ⟨hj, hn⟩) <;> omega
    · intro hj
      by_cases h : j ≤ n
      · exact Or.inr ⟨hj.1,h⟩
      · exact Or.inl ⟨j-n, by omega, by omega⟩
  have dj : Disjoint ((Icc 1 N).image (fun i => i+n)) (Icc 1 n) := by
    rw [disjoint_left]
    intro j hj hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨hi1, _⟩ := mem_Icc.mp hi
    obtain ⟨_, hn'⟩ := mem_Icc.mp hn
    omega
  calc
    _ = (∑ j ∈ (Icc 1 N).image (fun i => i+n), f j) + ∑ i ∈ Icc 1 n, f i := by
      rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
    _ = ∑ i ∈ Icc 1 (N+n), f i := by rw [← sum_union dj, un]
    _ = _ := by
      symm
      refine sum_subset (Icc_subset_Icc le_rfl (Nat.le_add_right N n)) ?_
      intro j hj hnot
      exact hs j (lt_of_not_ge (fun h => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, h⟩)))

/-!

The coefficient allocated to a shift of size n depends on the location i along
the shift. Its largest value is used only on the first edge of a run. All
rates below are scaled by 1000 to keep the chain estimates integral.
-/
/-- With a² = i, b² = n and c² = i+n, use the lower bound
a³c ≥ c⁴ - 3 b²c² / 2 + 3 b⁴ / 8. Each range admits a separate
polynomial certificate. The case i ≤ 2n uses 7b ≥ 4c. -/
private lemma quartic (edgeRate : ℕ → ℕ → ℝ)
    (hrate : ∀ n i, edgeRate n i =
      if i ≤ n then 1500 else if i ≤ 2*n then 910 else if i ≤ 3*n then 965 else 1012)
    (i n : ℕ) (hle : n ≤ i) (a b c : ℝ) (hb : 0 ≤ b)
    (hbc : b ≤ c) (h1 : (n:ℝ) = b^2) (h2 : (i:ℝ) = a^2) (hs : a^2+b^2-c^2 = 0) :
    c^4-b^2*c^2+b^4 ≤ (3/2:ℝ)*b^3*c + (edgeRate n i / 1000)*(c^4-3/2*b^2*c^2+3/8*b^4) := by
  have hc : 0 ≤ c := hb.trans hbc
  have hcb := sub_nonneg.mpr hbc
  by_cases h : i ≤ 2*n
  · have h' : 4*c ≤ 7*b := by
      have ht : (i:ℝ) ≤ 2*n := by exact_mod_cast h
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [ht,h1,h2,hs,sq_nonneg b]
    have hk : (910:ℝ) ≤ edgeRate n i := by rw [hrate]; split_ifs <;> norm_num
    have ht : 0 ≤ c^4-3/2*b^2*c^2+3/8*b^4 := by
      have hi : b^2 ≤ a^2 := by rw [← h1, ← h2]; exact_mod_cast hle
      have hx : 0 ≤ c^2-2*b^2 := by linarith
      nlinarith only [mul_nonneg hx (sq_nonneg c), sq_nonneg (c^2), sq_nonneg (b^2)]
    have h4 : 0 ≤ 888*c^4 + 153824*(7*b-4*c)*c^3 +
        (7*b-4*c)^2 * (27596*c^2 + 3465*b*c + 25823*b*(c-b)) := by
      have h0 := sub_nonneg.mpr h'
      positivity
    linear_combination h4 / 1920800 + (c^4-3/2*b^2*c^2+3/8*b^4)/1000 * hk
  · by_cases h' : i ≤ 3*n
    · have hk : 0 ≤ 2*b-c := by
        have ht : (i:ℝ) ≤ 3*n := by exact_mod_cast h'
        apply sub_nonneg.mpr
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        nlinarith only [ht,h1,h2,hs]
      have he : edgeRate n i = 965 := by rw [hrate]; split_ifs <;> first | rfl | omega
      rw [he]
      have h4 : 0 ≤ 19*c^4 + 4588*(2*b-c)*c^3 +
          (2*b-c)^2 * (3673*c^2 + 1432*b*c + 4084*b*(c-b)) := by positivity
      linear_combination h4 / 25600
    · have he : edgeRate n i = 1012 := by rw [hrate]; split_ifs <;> first | rfl | omega
      rw [he]
      have h4 : 0 ≤ 16553643*c^4 + 104641200*(c-b)*c^3 +
          (100*b-27*c)^2 * (3125933*c^2 + 10888600*b*c + 12410000*b*(c-b)) := by positivity
      linear_combination h4 / 200000000000

private theorem asym_one (edgeRate : ℕ → ℕ → ℝ)
    (hrate : ∀ n i, edgeRate n i =
      if i ≤ n then 1500 else if i ≤ 2*n then 910 else if i ≤ 3*n then 965 else 1012)
    (i n : ℕ) (hle : n ≤ i) :
    ((i:ℝ)+n)*((i:ℝ)^2+i*n+n^2) ≤ (edgeRate n i/1000 * ((i:ℝ)*Real.sqrt i) +
      edgeRate i n/1000 * ((n:ℝ)*Real.sqrt n)) * (((i:ℝ)+n)*Real.sqrt (i+n)) := by
  have ha := Real.sqrt_nonneg (i:ℝ)
  have hb := Real.sqrt_nonneg (n:ℝ)
  have hac := Real.sqrt_le_sqrt (show (i:ℝ) ≤ i+n by simp)
  have hbc := Real.sqrt_le_sqrt (show (n:ℝ) ≤ i+n by simp)
  have qa := (Real.sq_sqrt (show 0 ≤ (i:ℝ) by positivity)).symm
  have qb := (Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)).symm
  have hs : (Real.sqrt i)^2+(Real.sqrt n)^2-(Real.sqrt ((i:ℝ)+n))^2 = 0 := by
    rw [← qa,← qb,Real.sq_sqrt (by positivity),sub_self]
  have h := quartic edgeRate hrate i n hle _ _ _ hb hbc qb qa hs
  have he : edgeRate i n = 1500 := by simp [hrate,hle]
  have hn : 0 ≤ edgeRate n i := by rw [hrate]; split_ifs <;> norm_num
  have bound : (i:ℝ)^2+i*n+n^2 ≤ (edgeRate n i/1000 * ((i:ℝ)*Real.sqrt i) +
      edgeRate i n/1000 * ((n:ℝ)*Real.sqrt n)) * Real.sqrt (i+n) := by
    rw [he]
    let a := Real.sqrt (i:ℝ)
    let b := Real.sqrt (n:ℝ)
    let c := Real.sqrt ((i:ℝ)+n)
    have hm : 0 ≤ edgeRate n i * ((c-a)^3*(c+3*a)) := by
      have h0 : 0 ≤ c-a := sub_nonneg.mpr hac
      have hc : 0 ≤ c := by unfold c; positivity
      have ha' : 0 ≤ a := ha
      positivity
    change 0 ≤ edgeRate n i * ((Real.sqrt ((i:ℝ)+n)-Real.sqrt (i:ℝ))^3*
      (Real.sqrt ((i:ℝ)+n)+3*Real.sqrt (i:ℝ))) at hm
    have result : (a^2)^2 + a^2*b^2 + (b^2)^2 ≤
        (edgeRate n i/1000 * (a^2*a) + 1500/1000 * (b^2*b)) * c := by
      dsimp [a,b,c]
      linear_combination h + hm / 8000 +
        ((Real.sqrt ((i:ℝ)+n))^2 + (Real.sqrt i)^2 -
        edgeRate n i/1000 * (3*(Real.sqrt i)^2 - 3*(Real.sqrt n)^2 +
          9*(Real.sqrt ((i:ℝ)+n))^2)/8) * hs
    dsimp [a,b,c] at result
    rw [← qa,← qb] at result
    exact result
  linear_combination ((i:ℝ)+n)*bound

/-- The two orders of a pair distribute their shared kernel asymmetrically. -/
theorem asym_kernel (edgeRate : ℕ → ℕ → ℝ)
    (hrate : ∀ n i, edgeRate n i =
      if i ≤ n then 1500 else if i ≤ 2*n then 910 else if i ≤ 3*n then 965 else 1012)
    (i n : ℕ) :
    ((i:ℝ)+n)*((i:ℝ)^2+i*n+n^2) ≤ (edgeRate n i/1000 * ((i:ℝ)*Real.sqrt i) +
      edgeRate i n/1000 * ((n:ℝ)*Real.sqrt n)) * (((i:ℝ)+n)*Real.sqrt (i+n)) := by
  rcases le_total n i with h|h
  · exact asym_one edgeRate hrate i n h
  · have t := asym_one edgeRate hrate n i h
    rw [add_comm (n:ℝ) i, add_comm (edgeRate i n / 1000 * _)] at t
    linarith only [t]

/-- Count consecutive nonzero predecessors with step n. Counting backwards
lets us assign the most expensive rate to the first edge of each run. -/
private lemma backward_length (n : ℕ) (u : ℕ → ℝ)
    (hap : ∀ i : ℕ, 1 ≤ i → ∃ k : ℕ, k < 18 ∧ u (i+k*n)=0) :
    ∃ d : ℕ → ℕ, (∀ i, d i < 17) ∧
      ∀ i, 1 ≤ i → u i ≠ 0 → u (i+n) ≠ 0 → d (i+n) = d i + 1 ∧ d i * n < i := by
  classical
  let P (i k : ℕ) := i ≤ (k+1)*n ∨ u (i-(k+1)*n) = 0
  have first : ∀ i : ℕ, ∃ m : ℕ, m < 17 ∧
      (u i ≠ 0 → P i m ∧ ∀ k < m, ¬ P i k) := by
    intro i
    by_cases hi : u i ≠ 0
    · have ex : ∃ k : ℕ, k < 17 ∧ P i k := by
        by_cases h : i ≤ 17*n
        · exact ⟨16,by decide,Or.inl h⟩
        obtain ⟨j,hj,hz⟩ := hap (i-17*n) (by omega)
        have h17 : j < 17 := by
          by_contra! hh
          rw [show j=17 by omega, Nat.sub_add_cancel (by omega)] at hz
          exact hi hz
        refine ⟨16-j,by omega,Or.inr ?_⟩
        rw [show i-(16-j+1)*n = i-17*n+j*n by
              rw [show 16-j+1=17-j by omega, Nat.sub_mul]
              have hj' := Nat.mul_le_mul_right n h17.le
              omega]
        exact hz
      have h := Nat.find_spec ex
      exact ⟨Nat.find ex, h.1, fun _ => ⟨h.2, fun k hk he =>
        Nat.find_min ex hk ⟨lt_trans hk h.1, he⟩⟩⟩
    · exact ⟨0,by decide,fun hh => (hi hh).elim⟩
  choose d hd using first
  refine ⟨d, fun i => (hd i).1, ?_⟩
  intro i hi h0 h1
  obtain ⟨hs,hs'⟩ := (hd i).2 h0
  obtain ⟨ht,ht'⟩ := (hd (i+n)).2 h1
  have he (k : ℕ) : P (i+n) (k+1) ↔ P i k := by
    unfold P
    rw [Nat.add_mul (k+1) 1 n,one_mul,Nat.add_le_add_iff_right,
      Nat.add_sub_add_right]
  have hpos : 0 < d (i+n) := by
    by_contra! hh
    unfold P at ht
    rw [show d (i+n)=0 by omega,zero_add,one_mul,Nat.add_sub_cancel] at ht
    exact ht.elim (by omega) h0
  constructor
  · apply le_antisymm
    · by_contra! hh
      exact ht' _ hh ((he _).mpr hs)
    · by_contra! hh
      have h' := hs' (d (i+n)-1) (by omega)
      rw [← he, Nat.sub_add_cancel (by omega)] at h'
      exact h' ht
  · by_cases h : d i = 0
    · rw [h,zero_mul]; omega
    have h' := hs' (d i-1) (by omega)
    unfold P at h'
    rw [Nat.sub_add_cancel (by omega)] at h'
    exact lt_of_not_ge (fun hl => h' (Or.inl hl))

private lemma square_edge (a b p x y : ℝ) (ha : 0 < a) (hab : p^2 ≤ a*b) :
    2 * p * (x*y) ≤ a*x^2 + b*y^2 := by
  apply le_of_mul_le_mul_left _ ha
  have h := mul_le_mul_of_nonneg_right hab (sq_nonneg y)
  linarith only [sq_nonneg (a*x-p*y), h]

/-- Summing the weighted two-square bounds along all shifts of size n. -/
theorem shift_no_eighteen (edgeRate : ℕ → ℕ → ℝ)
    (hrate : ∀ n i, edgeRate n i =
      if i ≤ n then 1500 else if i ≤ 2*n then 910 else if i ≤ 3*n then 965 else 1012)
    (N n : ℕ) (u : ℕ → ℝ) (hs : ∀ k, N < k → u k = 0)
    (hap : ∀ i : ℕ, 1 ≤ i → ∃ k : ℕ, k < 18 ∧ u (i+k*n)=0) :
    (∑ i ∈ Icc 1 N, edgeRate n i/1000 * (u i * u (i+n))) ≤ ∑ i ∈ Icc 1 N, (u i)^2 := by
  /- The amount of the square at i assigned to its outgoing edge.
  The incoming edge gets the remaining part of 2000. -/
  let budget (d i n : ℕ) : ℝ :=
    match d with
    | 0 => 2000
    | 1 => if i ≤ 2*n then 875 else 1400
    | 2 => if i ≤ 3*n then 1053 else 1200
    | 3 => 1115
    | 4 => 1081
    | 5 => 1052
    | 6 => 1026
    | 7 => 1001
    | 8 => 976
    | 9 => 950
    | 10 => 921
    | 11 => 888
    | 12 => 846
    | 13 => 789
    | 14 => 701
    | 15 => 539
    | _ => 99

  have budget_size (d i n : ℕ) (hd : d < 17) :
      0 < budget d i n ∧ budget d i n ≤ 2000 := by
    interval_cases d <;> simp only [budget] <;> (try split_ifs) <;> norm_num

  /- The entries satisfy the product bound for the two ends of an edge.
  After the first three positions one can round the recurrence
  w(d+1) = 2000 - 1012² / w(d) down to the previous integer. -/
  have budget_edge (d i n : ℕ) (hd : d < 16) (h : d*n < i) :
      edgeRate n i ^ 2 ≤ budget d i n * (2000 - budget (d+1) (i+n) n) := by
    by_cases he : d ≤ 2
    · interval_cases d <;> simp only [budget,hrate] <;> split_ifs <;> first | omega | norm_num
    · have hi : 3*n < i := lt_of_le_of_lt (Nat.mul_le_mul_right n (by omega)) h
      have hr : edgeRate n i = 1012 := by rw [hrate]; split_ifs <;> first | rfl | omega
      rw [hr]
      have h3 : 3 ≤ d := by omega
      interval_cases d <;> norm_num [budget]

  obtain ⟨d, hd, hlink⟩ := backward_length n u hap
  let g : ℕ → ℝ := fun i => (2000-budget (d i) i n) * (u i)^2
  have hg (i : ℕ) : 0 ≤ g i :=
    mul_nonneg (sub_nonneg.mpr (budget_size _ _ _ (hd i)).2) (sq_nonneg _)
  have hg' := shift_sum_eq N n g (fun k hk => by simp [g, hs k hk])
  have hloss : 0 ≤ ∑ i ∈ Icc 1 n, g i := sum_nonneg fun i _ => hg i
  have hmain : 2000 * (∑ i ∈ Icc 1 N, edgeRate n i/1000 * (u i * u (i+n))) ≤
      (2000 * (∑ i ∈ Icc 1 N, (u i)^2) - (∑ i ∈ Icc 1 N, g i)) +
        ∑ i ∈ Icc 1 N, g (i+n) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hh : 2000 * (u i)^2 - g i = budget (d i) i n * (u i)^2 := by dsimp [g]; ring
    rw [hh]
    have hp := (budget_size _ i n (hd i)).1
    have hnn := add_nonneg (mul_nonneg hp.le (sq_nonneg (u i))) (hg (i+n))
    by_cases h0 : u i = 0
    · simp only [h0, zero_mul, mul_zero] at hnn ⊢
      exact hnn
    by_cases h1 : u (i+n) = 0
    · simp only [h1, mul_zero] at hnn ⊢
      exact hnn
    obtain ⟨he,hp'⟩ := hlink i (mem_Icc.mp hi).1 h0 h1
    have hd' := hd (i+n)
    have h := budget_edge (d i) i n (by omega) hp'
    rw [← he] at h
    have hw := square_edge _ _ _ (u i) (u (i+n)) hp h
    dsimp [g]
    linarith only [hw]
  linarith only [hg', hloss, hmain]

/-- Subtract one quarter of the ordinary correlation from the weighted shift.
The remaining terms admit a two-square bound independent of run length. -/
lemma quarter_shift (edgeRate : ℕ → ℕ → ℝ)
    (hrate : ∀ n i, edgeRate n i =
      if i ≤ n then 1500 else if i ≤ 2*n then 910 else if i ≤ 3*n then 965 else 1012)
    (N n : ℕ) (u : ℕ → ℝ) (hs : ∀ k, N < k → u k = 0) :
    (∑ i ∈ Icc 1 N, edgeRate n i / 1000 * (u i * u (i+n))) ≤
      61/80 * (∑ i ∈ Icc 1 N, (u i)^2) + 1/4 * (∑ i ∈ Icc 1 N, u i * u (i+n)) := by
  let w (i : ℕ) : ℝ :=
    if i ≤ n then 1525 else if i ≤ 2*n then 500 else if i ≤ 3*n then 653 else 740
  have hw (i : ℕ) : 0 < w i ∧ w i ≤ 1525 := by unfold w; split_ifs <;> norm_num
  have he (i : ℕ) (hi : 1 ≤ i) : (edgeRate n i - 250)^2 ≤ w i * (1525 - w (i+n)) := by
    rw [hrate]
    unfold w
    split_ifs <;> first | omega | norm_num
  let g (i : ℕ) : ℝ := (1525-w i)*(u i)^2
  have hg (i : ℕ) : 0 ≤ g i := mul_nonneg (sub_nonneg.mpr (hw i).2) (sq_nonneg _)
  have hg' := shift_sum_eq N n g (fun k hk => by simp [g, hs k hk])
  have hloss : 0 ≤ ∑ i ∈ Icc 1 n, g i := sum_nonneg fun i _ => hg i
  have hmain : 2000 * (∑ i ∈ Icc 1 N, edgeRate n i/1000 * (u i * u (i+n))) -
      500 * (∑ i ∈ Icc 1 N, u i * u (i+n)) ≤
      (1525 * (∑ i ∈ Icc 1 N, (u i)^2) - (∑ i ∈ Icc 1 N, g i)) +
        ∑ i ∈ Icc 1 N, g (i+n) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    apply le_of_mul_le_mul_left _ (hw i).1
    have h := mul_le_mul_of_nonneg_right (he i (mem_Icc.mp hi).1) (sq_nonneg (u (i+n)))
    dsimp only [g]
    linarith only [sq_nonneg (w i*u i-(edgeRate n i-250)*u (i+n)), h]
  linarith only [hg', hloss, hmain]

/-- One and the same active shift must have both a long run and high correlation. -/
theorem common_shift (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ k, N < k → x k = 0) (bad : 2 * A N x * E3 N x < C N x) :
    let u := fun i : ℕ => (i:ℝ) * Real.sqrt i * x i
    ∃ n ∈ Icc 1 N, 0 < x n ∧ (19/20:ℝ) * E3 N x < (∑ i ∈ Icc 1 N, u i * u (i+n)) ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < x (i+k*n) := by
  intro u
  let edgeRate (n i : ℕ) : ℝ :=
    if i ≤ n then 1500 else if i ≤ 2*n then 910 else if i ≤ 3*n then 965 else 1012
  let f := fun n i : ℕ => x n * (edgeRate n i/1000 * (u i * u (i+n)))
  have h1 : C N x ≤ 2 * ∑ n ∈ Icc 1 N, ∑ i ∈ Icc 1 N, f n i := by
    rw [two_mul]
    conv_rhs => arg 2; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_right (asym_kernel edgeRate (fun _ _ => rfl) n i)
      (show 0 ≤ x n * x i * x (n+i) from mul_nonneg (mul_nonneg (hx n) (hx i)) (hx _))
    simp only [f, u, add_comm i n, Nat.cast_add, add_comm (i:ℝ) (n:ℝ)]
    linarith only [h]
  have heu : (∑ i ∈ Icc 1 N, (u i)^2) = E3 N x := by
    unfold E3
    refine sum_congr rfl fun i _ => ?_
    dsimp only [u]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hsu : ∀ k, N < k → u k = 0 := by intro k hk; simp [u, hs k hk]
  by_contra! contra
  apply (not_le_of_gt bad)
  apply h1.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold A
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  dsimp [f]
  rw [← mul_sum]
  by_cases h : x n = 0
  · simp [h]
  have hnz : 0 < x n := lt_of_le_of_ne (hx n) (Ne.symm h)
  apply mul_le_mul_of_nonneg_left _ hnz.le
  by_cases hcorr : (19/20:ℝ) * E3 N x < (∑ i ∈ Icc 1 N, u i * u (i+n))
  · have hrun := contra n hn hnz hcorr
    rw [← heu]
    refine shift_no_eighteen edgeRate (fun _ _ => rfl) N n u hsu ?_
    intro i hi
    obtain ⟨k,hk,he⟩ := hrun i hi
    exact ⟨k,hk,by simp [u,le_antisymm he (hx _)]⟩
  · have q := quarter_shift edgeRate (fun _ _ => rfl) N n u hsu
    linarith only [le_of_not_gt hcorr, q, heu]

/-- The optimum scale for the cubic divided by the square of the scale
depends only on its constant, linear, and cubic coefficients. -/
theorem critical_scale (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (hp : 0 < a + b) :
    ∃ t : ℝ, 0 < t ∧ d * t^3 = 2*a + b*t ∧
      ∀ c : ℝ, a+b+c+d<0 → a+b*t+c*t^2+d*t^3<0 := by
  let l := min 1 ((2*a+b)/d)
  let r := max 1 ((2*a+b)/d)
  have hl : 0 < l := lt_min one_pos (div_pos (by linarith only [ha,hp]) hd)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr : 0 < r := lt_of_lt_of_le one_pos hr1
  have hl' : l * d ≤ 2*a+b := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hr' : 2*a+b ≤ r * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  let F := fun t : ℝ => d * t^3 - (2*a + b*t)
  have hf : Continuous F :=
    (continuous_const.mul (continuous_id.pow 3)).sub
      (continuous_const.add (continuous_const.mul continuous_id))
  have hfl : F l ≤ 0 := by
    dsimp only [F]
    linarith only [mul_le_mul_of_nonneg_right hl' (sq_nonneg l),
      mul_le_mul_of_nonneg_left hl1 (show 0 ≤ a*(l+1) by positivity),
      mul_le_mul_of_nonneg_left hl1 (mul_nonneg hb hl.le)]
  have hfr : 0 ≤ F r := by
    dsimp only [F]
    linarith only [mul_le_mul_of_nonneg_right hr' (sq_nonneg r),
      mul_le_mul_of_nonneg_left hr1 (show 0 ≤ a*(r+1) by positivity),
      mul_le_mul_of_nonneg_left hr1 (mul_nonneg hb hr.le)]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (hl1.trans hr1) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F l) (F r) from ⟨hfl,hfr⟩)
  have ht0 : 0 < t := hl.trans_le ht.1
  have he' : d*t^3 = 2*a + b*t := sub_eq_zero.mp he
  refine ⟨t, ht0, he', ?_⟩
  intro c hc
  have hid : t * (a + b*t + c*t^2 + d*t^3) =
      t^3 * (a+b+c+d) - (t-1)^2 * (a*(t+2)+b*t) := by
    linarith only [congrArg (fun y : ℝ => t*y) he', he']
  have hneg : t * (a + b*t + c*t^2 + d*t^3) < 0 := by
    rw [hid]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg (by positivity) hc).trans_le (by positivity))
  exact neg_of_mul_neg_right hneg ht0.le

/-- Reindexing the lower triangle according to the two input frequencies. -/
lemma row_triangle (N : ℕ) (f : ℕ → ℕ → ℝ) (hs : ∀ i j, N < i+j → f i j = 0) :
    (∑ k ∈ Icc 1 N, ∑ i ∈ Icc 1 (k-1), f i (k-i)) =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j := by
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ i ∈ Icc 1 N, if i < k then f i (k-i) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [mem_filter, mem_Icc] at *
      omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter]
      have he : (∑ j ∈ Icc 1 (N-i), f i j) = ∑ j ∈ Icc 1 N, f i j := by
        refine sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le N i)) ?_
        intro j hj hj'
        simp only [mem_Icc] at *
        exact hs i j (by omega)
      rw [← he]
      refine sum_bij' (fun k _ => k-i) (fun j _ => j+i) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_Icc] at *
        omega
      · intro j hj
        simp only [mem_filter, mem_Icc] at *
        omega
      · intro k hk
        exact Nat.sub_add_cancel (le_of_lt (mem_filter.mp hk).2)
      · intro j hj
        exact Nat.add_sub_cancel j i
      · intro k hk
        rfl

/-- A mixed triple has precisely two odd positions. -/
lemma row_expand (N : ℕ) (e v : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0)
    (hv : ∀ i, i % 2 = 0 ∨ N < i → v i = 0) (i j : ℕ) (b : ℝ) :
    b * (e i + v i) * (e j + v j) * (e (i+j) + v (i+j)) - b * e i * e j * e (i+j) =
      v i * (b * (e j * v (i+j) + v j * e (i+j))) + v (i+j) * (b * e i * v j) := by
  by_cases hi : i % 2 = 0
  · rw [hv i (Or.inl hi)]
    by_cases hj : j % 2 = 0
    · rw [hv j (Or.inl hj), hv (i+j) (Or.inl (by omega))]
      ring
    · rw [he j (Or.inl (by omega)), he (i+j) (Or.inl (by omega))]
      ring
  · rw [he i (Or.inl (by omega))]
    by_cases hj : j % 2 = 0
    · rw [hv j (Or.inl hj), he (i+j) (Or.inl (by omega))]
      ring
    · rw [he j (Or.inl (by omega)), hv (i+j) (Or.inl (by omega))]
      ring

/-- Evaluating the odd quadratic form on a solution of the active row equations. -/
theorem row_identity : ∀ (N : ℕ) (e v : ℕ → ℝ) (a l : ℝ),
    (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i, i % 2 = 1 ∨ N < i → e i = 0) →
    (∀ i, i % 2 = 0 ∨ N < i → v i = 0) →
    C N e ≤ 2 * A N e * E3 N e →
    A N e < a → A N v = a - A N e → 0 < l →
    let K := fun a b : ℕ => ((a : ℝ) + b) * ((a : ℝ)^2 + a * b + (b : ℝ)^2)
    let L := fun i : ℕ =>
      (∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      (∑ j ∈ Icc 1 (i-1), K j (i-j) * e j * v (i-j)) -
      2 * a * (i : ℝ)^3 * v i
    (∀ i ∈ Icc 1 N, i % 2 = 1 → L i ≤ l ∧ (0 < v i → L i = l)) →
    C N (fun i => e i + v i) - C N e - 2 * a * E3 N v = l * (a - A N e) := by
  intro N e v a l _ hv0 he hv _ _ hm _ K L hrow
  have hL : (∑ i ∈ Icc 1 N, v i * L i) = l * (a - A N e) := by
    rw [← hm, A, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : v i = 0
    · rw [h, zero_mul, mul_zero]
    · have ho : i % 2 = 1 := by
        by_contra hh
        exact h (hv i (Or.inl (by omega)))
      rw [(hrow i hi ho).2 (lt_of_le_of_ne (hv0 i) (Ne.symm h)), mul_comm]
  let f := fun i j => v (i+j) * (K i j * e i * v j)
  have ht : (∑ k ∈ Icc 1 N, v k * ∑ i ∈ Icc 1 (k-1), K i (k-i) * e i * v (k-i)) =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j := by
    rw [← row_triangle N f (by intro i j h; simp [f, hv (i+j) (Or.inr h)])]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hid : i + (k-i) = k := by
      simp only [mem_Icc] at *
      omega
    simp only [f, hid]
  have hc : C N (fun i => e i + v i) - C N e =
      (∑ i ∈ Icc 1 N, v i * ∑ j ∈ Icc 1 N, K i j * (e j * v (i+j) + v j * e (i+j))) +
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, f i j := by
    unfold C
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => row_expand N e v he hv i j (K i j))
  rw [hc, ← ht, ← hL, E3, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  dsimp only [L]
  ring

/-- At an odd lag each edge pairs an even index to an odd one. -/
theorem odd_balance (N n : ℕ) (e v : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0)
    (hv : ∀ i, i % 2 = 0 ∨ N < i → v i = 0)
    (hn : n % 2 = 1)
    (hc : (19/20:ℝ) * E3 N (fun i => e i + v i) <
       ∑ i ∈ Icc 1 N, ((i:ℝ) * Real.sqrt i * (e i + v i)) *
         (((i+n:ℕ):ℝ) * Real.sqrt (i+n:ℕ) * (e (i+n) + v (i+n)))) :
    17 * E3 N v < 33 * E3 N e := by
  let X := fun i : ℕ => (i:ℝ) * Real.sqrt i * (e i + v i)
  let g := fun i : ℕ => 9 * ((i:ℝ)^3 * (e i)^2) + 4 * ((i:ℝ)^3 * (v i)^2)
  have hg (i : ℕ) : 0 ≤ g i := by dsimp [g]; positivity
  have hg0 (i : ℕ) (hi : N < i) : g i = 0 := by
    simp [g, he i (Or.inr hi), hv i (Or.inr hi)]
  have hg1 : (∑ i ∈ Icc 1 N, g (i+n)) ≤ ∑ i ∈ Icc 1 N, g i := by
    have hp : 0 ≤ ∑ i ∈ Icc 1 n, g i := sum_nonneg fun i _ => hg i
    exact (le_add_of_nonneg_right hp).trans_eq (shift_sum_eq N n g hg0)
  have hx (i : ℕ) : (X i)^2 = (i:ℝ)^3 * (e i + v i)^2 := by
    dsimp [X]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have ge (i : ℕ) (hi : i % 2 = 0) : g i = 9 * (X i)^2 := by
    rw [hx]
    simp [g, hv i (Or.inl hi)]
  have go (i : ℕ) (hi : i % 2 = 1) : g i = 4 * (X i)^2 := by
    rw [hx]
    simp [g, he i (Or.inl hi)]
  have prodBound : 12 * (∑ i ∈ Icc 1 N, X i * X (i+n)) ≤
      (∑ i ∈ Icc 1 N, g i) + (∑ i ∈ Icc 1 N, g (i+n)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i % 2 = 0
    · rw [ge i hi, go (i+n) (by omega)]
      linarith only [sq_nonneg (3*X i - 2*X (i+n))]
    · rw [go i (by omega), ge (i+n) (by omega)]
      linarith only [sq_nonneg (2*X i - 3*X (i+n))]
  have gsum : (∑ i ∈ Icc 1 N, g i) = 9 * E3 N e + 4 * E3 N v := by
    simp only [g, E3, sum_add_distrib, mul_sum]
  have split : E3 N (fun i => e i + v i) = E3 N e + E3 N v := by
    unfold E3
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i % 2 = 0
    · simp [hv i (Or.inl hi)]
    · simp [he i (Or.inl (by omega))]
  change (19/20:ℝ) * E3 N (fun i => e i + v i) < ∑ i ∈ Icc 1 N, X i * X (i+n) at hc
  rw [split] at hc
  linarith only [hc, prodBound, gsum, hg1]

/-- Under the parity split the mass, energy and mixed part scale with
degrees one, two, and two respectively. -/
lemma scaled (N : ℕ) (e v : ℕ → ℝ)
    (he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0)
    (hv : ∀ i, i % 2 = 0 ∨ N < i → v i = 0) (t : ℝ) :
    A N (fun i => t*v i) = t*A N v ∧
    E3 N (fun i => t*v i) = t^2*E3 N v ∧
    A N (fun i => e i + t*v i) = A N e + t*A N v ∧
    E3 N (fun i => e i + t*v i) = E3 N e + t^2*E3 N v ∧
    C N (fun i => e i + t*v i) =
       C N e + t^2*(C N (fun i => e i + v i) - C N e) := by
  have h₁ : ∀ i, i%2=1 → e i = 0 := fun i h => he i (.inl h)
  have h₂ : ∀ i, i%2=0 → v i = 0 := fun i h => hv i (.inl h)
  refine ⟨?_,?_,OMA.R_arxiv_2606_27606_R2.mass N e v t,
    OMA.R_arxiv_2606_27606_R2.energy N e v h₁ h₂ t,
    OMA.R_arxiv_2606_27606_R2.mixed N e v h₁ h₂ t⟩
  · simp only [A, mul_sum]
  · unfold E3
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)

lemma vanishing_energy (N : ℕ) (v : ℕ → ℝ) (hs : ∀ i, N < i → v i = 0)
    (hz : E3 N v ≤ 0) : ∀ i : ℕ, 1 ≤ i → v i = 0 := by
  intro i hi
  by_cases h : N < i
  · exact hs i h
  by_contra hh
  have hpos : 0 < (i:ℝ)^3 * (v i)^2 := by
    have : 0 < i := hi
    positivity
  apply (not_lt_of_ge hz)
  exact hpos.trans_le (single_le_sum (f := fun j : ℕ => (j:ℝ)^3 * (v j)^2)
    (fun j _ => by positivity) (mem_Icc.mpr ⟨hi,le_of_not_gt h⟩))

/-- A failure with an admissible even part persists at a positive scale
where its deficit divided by the square of the scale is minimal. -/
lemma critical_witness (N : ℕ) (e v : ℕ → ℝ)
    (hen : ∀ i, 0 ≤ e i) (hvn : ∀ i, 0 ≤ v i)
    (he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0)
    (hv : ∀ i, i % 2 = 0 ∨ N < i → v i = 0)
    (base : C N e ≤ 2 * A N e * E3 N e)
    (hm : 0 < A N v)
    (bad : 2 * A N (fun i => e i + v i) * E3 N (fun i => e i + v i) <
        C N (fun i => e i + v i)) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i % 2 = 0 ∨ N < i → w i = 0) ∧
      0 < A N w ∧ 0 < E3 N e ∧ E3 N e ≤ E3 N w ∧
      2 * A N e * E3 N e - C N e = A N w * (E3 N w - E3 N e) ∧
      2 * A N (fun i => e i + w i) * E3 N (fun i => e i + w i) <
        C N (fun i => e i + w i) := by
  have en : 0 < E3 N e := by
    by_contra! hz
    have he0 := vanishing_energy N e (fun i h => he i (.inr h)) hz
    obtain ⟨n,hn,hx,_,i,hi,hp⟩ := (common_shift N (fun i => e i + v i)
      (fun i => add_nonneg (hen i) (hvn i))
      (fun i h => by rw [he i (.inr h),hv i (.inr h),add_zero]) bad)
    have hn1 := (mem_Icc.mp hn).1
    have hnodd : n % 2 = 1 := by
      by_contra h
      simp [he0 n hn1, hv n (.inl (by omega))] at hx
    by_cases h : i%2=0
    · have := hp 0 (by decide)
      simp [he0 i hi,hv i (.inl h)] at this
    · have := hp 1 (by decide)
      simp [he0 (i+n) (by omega),hv (i+n) (.inl (by omega))] at this
  have vn : 0 < E3 N v := by
    by_contra! hz
    have hv0 := vanishing_energy N v (fun i h => hv i (.inr h)) hz
    exact (ne_of_gt hm) (sum_eq_zero fun i hi => hv0 i (mem_Icc.mp hi).1)
  let a := 2 * A N e * E3 N e - C N e
  let b := 2 * A N v * E3 N e
  let c := 2 * A N e * E3 N v - (C N (fun i => e i + v i) - C N e)
  let d := 2 * A N v * E3 N v
  have ha : 0 ≤ a := sub_nonneg.mpr base
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  have h1 := scaled N e v he hv 1
  have hA := h1.2.2.1
  have hE := h1.2.2.2.1
  simp only [one_mul,one_pow] at hA hE
  rw [hA,hE] at bad
  have neg : a+b+c+d < 0 := by
    dsimp only [a,b,c,d]
    linarith only [bad]
  obtain ⟨t,ht,hbal,htneg⟩ := critical_scale a b d ha hb.le hd (add_pos_of_nonneg_of_pos ha hb)
  specialize htneg c neg
  obtain ⟨mt,et,At,Et,Ct⟩ := scaled N e v he hv t
  have hpos : 0 < A N (fun i => t*v i) := mt.symm ▸ mul_pos ht hm
  have eq : a = A N (fun i => t*v i) * (E3 N (fun i => t*v i) - E3 N e) := by
    rw [mt,et]
    unfold d b at hbal
    linarith only [hbal]
  refine ⟨fun i => t*v i,fun i => mul_nonneg ht.le (hvn i),
    fun i h => by simp only [hv i h,mul_zero],hpos,en,?_,eq,?_⟩
  · apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right (eq ▸ ha) hpos
  · rw [At,Et,Ct]
    dsimp only [a,b,c,d] at htneg
    linarith only [htneg]

/-- The two estimates for the interaction between odd and even indices
are sufficient once the scale of the odd part has been chosen. -/
lemma close_critical (h₁ : H1) (h₂ : H2) (N : ℕ) (e v : ℕ → ℝ)
    (hen : ∀ i, 0 ≤ e i) (hvn : ∀ i, 0 ≤ v i)
    (he : ∀ i, i % 2 = 1 ∨ N < i → e i = 0)
    (hv : ∀ i, i % 2 = 0 ∨ N < i → v i = 0)
    (hm : 0 < A N v) (hb : 0 < E3 N e) (hord : E3 N e ≤ E3 N v)
    (eq : 2 * A N e * E3 N e - C N e = A N v * (E3 N v - E3 N e))
    (bad : 2 * A N (fun i => e i + v i) * E3 N (fun i => e i + v i) <
        C N (fun i => e i + v i)) : False := by
  let x := fun i => e i + v i
  let u := fun i : ℕ => (i:ℝ) * Real.sqrt i * x i
  let R := fun n : ℕ => ∑ i ∈ Icc 1 N, u i * u (i+n)
  have hx : ∀ i, 0 ≤ x i := fun i => add_nonneg (hen i) (hvn i)
  have hcut : ∀ i, N < i → x i = 0 := by
    intro i h
    simp only [x, he i (.inr h), hv i (.inr h),add_zero]
  obtain ⟨n,hn,hpos,high,i,hi,run⟩ := common_shift N x hx hcut bad
  have hmix : C N x - C N e ≤ 2 * A N e * E3 N v + A N v * (3 * E3 N v + E3 N e) := by
    by_cases ho : ∃ m ∈ Icc 1 N, 0 < x m ∧ m % 2 = 1 ∧ (19/20:ℝ) * E3 N x < R m ∧
        ∃ j : ℕ, 1 ≤ j ∧ ∀ k : ℕ, k < 18 → 0 < x (j+k*m)
    · obtain ⟨m,hm1,hm2,hm3,hm4,hm5⟩ := ho
      exact h₁ N e v hen hvn he hv hm hb hord eq ⟨m,hm1,hm2,hm3,hm4,hm5⟩
        (odd_balance N m e v he hv hm3 hm4)
    · push Not at ho
      have hn2 : n % 2 = 0 := by
        by_contra h
        obtain ⟨k,hk,hz⟩ := ho n hn hpos (by omega) high i hi
        exact (not_le_of_gt (run k hk)) hz
      exact h₂ N e v hen hvn he hv hm hb hord eq ⟨n,hn,hpos,hn2,high,i,hi,run⟩ ho
  have h1 := scaled N e v he hv 1
  have hA := h1.2.2.1
  have hE := h1.2.2.2.1
  simp only [one_mul,one_pow] at hA hE
  rw [hA,hE] at bad
  dsimp only [x] at hmix
  linarith only [bad,eq,hmix]

theorem main : H1 → H2 → OMA.R_arxiv_2606_27606_R2.H2 := by
  intro h₁ h₂ N e v a l hen hvn he hv base hlt hm hl K L hrow _
  by_contra! fail
  have hq := row_identity N e v a l hen hvn he hv base hlt hm hl hrow
  have h1 := scaled N e v he hv 1
  have hA := h1.2.2.1
  have hE := h1.2.2.2.1
  simp only [one_mul,one_pow] at hA hE
  have haa : A N (fun i => e i + v i) = a := by linarith only [hA,hm]
  have bad : 2 * A N (fun i => e i + v i) * E3 N (fun i => e i + v i) <
      C N (fun i => e i + v i) := by
    rw [haa,hE]
    linarith only [hq,fail]
  obtain ⟨w,hwn,hw,hwpos,henpos,hord,eq,neg⟩ :=
    critical_witness N e v hen hvn he hv base (by linarith only [hlt,hm]) bad
  exact close_critical h₁ h₂ N e w hen hwn he hw hwpos henpos hord eq neg

end OMA.R_arxiv_2606_27606_R2_H2_R1
