import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R1

/-!
# Reciprocal differences in a moving interval

A short difference d contributes to many sliding window counts. Summing
these estimates at dyadic radii with inverse radius weights charges each
length at most twice its reciprocal after normalization. This proves H1
below using the parent window estimate.

For H2 only the differences with both endpoints in (2^n, 2^(2n)] matter.
Starting at a good exponent n, we charge the normalized prefix counts
to successive disjoint shells of four exponents. Each step spends a
constant amount of reciprocal mass divided by the threshold parameter.
The uniqueness of positive differences allows all these charges to be
made against a single set of lengths.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R1_H2_R1

open Finset
open scoped Classical

/-- A local bound using the harmonic weight of any cover of the positive differences. -/
def H1 : Prop :=
  ∀ (j a : ℕ) (S D : Finset ℕ), 16 ≤ j → 4*a ≤ j →
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ 2^(j+4)) → IsSidon (S : Set ℕ) →
    (∀ d ∈ D, 0 < d) → (∀ x ∈ S, ∀ y ∈ S, x < y → y-x ∈ D) →
    (a : ℝ) * j * (S.card : ℝ)^2 ≤
      2^j * (1 + 1024 * a * ∑ d ∈ D, (1 : ℝ) / d)

/-- In the sparse regime, find one late good scale where the realized
differences in the following interval have small harmonic weight. -/
def H2 : Prop :=
  ∀ a : ℕ, 7 ≤ a → ∀ A : Set ℕ, A ⊆ Set.Ici 1 → A.Infinite → IsSidon A →
    let good := fun j : ℕ => a * (A ∩ Set.Icc 1 (2^j)).ncard^2 * j ≤ 512*2^j
    (∃ J, ∀ j ≥ J, 512*2^j < (2*a)*(A ∩ Set.Icc 1 (2^j)).ncard^2*j) →
    (∀ N, ∃ j ≥ N, good j) →
    (∀ m : ℕ, 0 < m → ∃ N, ∀ R ≥ N,
      m * (@Finset.filter ℕ good (fun j => Classical.propDecidable (good j)) (Icc R (2*R))).card < R) →
    ∀ N : ℕ, ∃ n ≥ N, good n ∧
      let D := (Icc 1 (2^(2*n))).filter fun d =>
        ∃ x ∈ A, ∃ y ∈ A, 2^n < x ∧ x < y ∧ y ≤ 2^(2*n) ∧ y-x = d
      16 * (a : ℝ) * (∑ d ∈ D, (1 : ℝ) / d) ≤ n

section Proof

private lemma geometric (m B d : ℕ) (hd : 0 < d) :
    (∑ k ∈ range m, if 2^k*d ≤ B then (2:ℝ)^k else 0) ≤
      2 * B * (1 / (d : ℝ)) := by
  rw [← sum_filter]
  let F := (range m).filter fun k => 2^k*d ≤ B
  by_cases h : F.Nonempty
  · let i := F.max' h
    have hi : 2^i*d ≤ B := (mem_filter.mp (F.max'_mem h)).2
    have hi' : (2:ℝ)^i * d ≤ B := by exact_mod_cast hi
    have sub : F ⊆ range (i+1) := fun k hk => mem_range.mpr
      (Nat.lt_succ_of_le (F.le_max' k hk))
    calc
      _ ≤ ∑ k ∈ range (i+1), (2:ℝ)^k :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ ≤ 2 * (2:ℝ)^i := by
        have e := geom_sum_mul (2:ℝ) (i+1)
        rw [pow_succ] at e
        linarith
      _ ≤ _ := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < d)]
        linarith
  · change (∑ k ∈ F, (2:ℝ)^k) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    positivity

private lemma charge (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (m B : ℕ) :
    (∑ k ∈ range m, (2:ℝ)^k * ((D.filter fun d => 2^k*d ≤ B).card : ℝ)) ≤
      2 * B * ∑ d ∈ D, (1:ℝ)/d := by
  calc
    _ = ∑ k ∈ range m, ∑ d ∈ D, if 2^k*d ≤ B then (2:ℝ)^k else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun d hd => geometric m B d (hD d hd)

private lemma at_radius (S D : Finset ℕ) (j k : ℕ) (hk : k ≤ j+4)
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 2^(j+4)) (hs : IsSidon (S : Set ℕ))
    (hc : ∀ x ∈ S, ∀ y ∈ S, x < y → y-x ∈ D) :
    S.card^2 ≤ 2 * 2^k * (S.card + 2 * (D.filter fun d => 2^k*d ≤ 2^(j+4)).card) := by
  let r := 2^(j+4-k)
  let B := 2^(j+4)
  let F := D.filter fun d => 2^k*d ≤ B
  have hr : 0 < r := by unfold r; positivity
  have he : 2^k*r = B := by unfold r B; rw [← pow_add, Nat.add_sub_of_le hk]
  have hrB : r ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have h := SidonDoubling.annulus_population_reserve S F 1 B r hr
    (fun x hx => ⟨(hS x hx).1, by have := (hS x hx).2; unfold B; omega⟩) hs
    (fun x hx y hy hxy hlt => mem_filter.mpr
      ⟨hc x hx y hy hxy, (Nat.mul_le_mul_left _ hlt.le).trans he.le⟩)
  have ht : (∑ d ∈ F, (r-d)) ≤ F.card*r := by
    calc
      _ ≤ ∑ _ ∈ F, r := sum_le_sum fun d _ => Nat.sub_le r d
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
  calc
    r^2 * S.card^2 = (r*S.card)^2 := (mul_pow _ _ _).symm
    _ ≤ _ := h
    _ ≤ 2*B * (r*S.card + 2*(F.card*r)) := Nat.mul_le_mul (by omega) (by omega)
    _ = r^2 * (2 * 2^k * (S.card + 2*F.card)) := by rw [← he]; ring

/-- The finite estimate is unconditional. -/
theorem harmonic_bound : H1 := by
  intro j a S D hj ha hS hs hD hc
  let m := j/4
  have hm : 4 ≤ m := by unfold m; omega
  have hmj : 4*m ≤ j := by unfold m; omega
  have hjm : j+8 ≤ 8*m := by unfold m; omega
  have hdiag : a*8*(2^m)^2 ≤ 2^j := by
    have ha' : a ≤ 2^m := le_trans (show a ≤ m by unfold m; omega) Nat.lt_two_pow_self.le
    calc
      _ ≤ 2^m*2^3*(2^m)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha')
      _ = 2^(m+3+m*2) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  let E := ∑ d ∈ D, (1:ℝ)/d
  have hsum : (m:ℝ) * (S.card:ℝ)^2 ≤
      2 * (2:ℝ)^m * S.card + 8 * (2:ℝ)^(j+4) * E := by
    have hg := geom_sum_mul (2:ℝ) m
    have hw := charge D hD m (2^(j+4))
    push_cast at hw
    have h := sum_le_sum (s := range m) (fun k hk => show
        (S.card:ℝ)^2 ≤ 2 * (2:ℝ)^k * S.card +
          4 * ((2:ℝ)^k * ((D.filter fun d => 2^k*d ≤ 2^(j+4)).card:ℝ)) from by
      rw [show ∀ x y z : ℝ, 2*x*y + 4*(x*z) = 2*x*(y+2*z) by intros; ring]
      have hk' := mem_range.mp hk
      exact_mod_cast at_radius S D j k (by omega) hS hs hc)
    rw [sum_const, nsmul_eq_mul, card_range, sum_add_distrib, ← sum_mul,
      ← mul_sum, ← mul_sum] at h
    dsimp [E]
    nlinarith only [h, hw, congrArg (fun x : ℝ => x * S.card) hg, Nat.cast_nonneg (α := ℝ) S.card]
  have hh : (j:ℝ) * (S.card:ℝ)^2 ≤ 8*((2:ℝ)^m)^2 + 64*(2:ℝ)^(j+4)*E := by
    have hjm' : (j:ℝ)+8 ≤ 8*m := by exact_mod_cast hjm
    nlinarith only [hsum, sq_nonneg ((2:ℝ)^m - S.card),
      mul_le_mul_of_nonneg_right hjm' (sq_nonneg (S.card:ℝ))]
  have hd : (a:ℝ)*8*((2:ℝ)^m)^2 ≤ (2:ℝ)^j := by exact_mod_cast hdiag
  rw [pow_add] at hh
  change _ ≤ 2^j * (1 + 1024 * a * E)
  linarith only [hd, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) a)]

private noncomputable def gaps (A : Set ℕ) (n j : ℕ) :=
  (Icc 1 (2^j)).filter fun d =>
    ∃ x ∈ A, ∃ y ∈ A, 2^n < x ∧ x < y ∧ y ≤ 2^j ∧ y-x = d

private lemma mem_gaps {A : Set ℕ} {n j d : ℕ} :
    d ∈ gaps A n j ↔ ∃ x ∈ A, ∃ y ∈ A, 2^n < x ∧ x < y ∧ y ≤ 2^j ∧ y-x = d := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_Icc.mpr ?_, h⟩⟩
  obtain ⟨x, _, y, _, _, _, _, _⟩ := h
  omega

private noncomputable def weight (A : Set ℕ) (n j : ℕ) : ℝ :=
  ∑ d ∈ gaps A n j, (1:ℝ)/d

private lemma join {A : Set ℕ} (hs : IsSidon A) {n j l : ℕ} (hn : n ≤ j) (hj : j ≤ l) :
    weight A n j + weight A j l ≤ weight A n l := by
  have hd : Disjoint (gaps A n j) (gaps A j l) := by
    refine Finset.disjoint_left.mpr ?_
    intro d h h'
    obtain ⟨x,hx,y,hy,_,hxy,hu,e⟩ := mem_gaps.mp h
    obtain ⟨u,hu',v,hv,hl,huv,_,e'⟩ := mem_gaps.mp h'
    have := OMA.SidonQuantitative.sidon_diff_inj hs hx hy hu' hv hxy huv (e.trans e'.symm)
    omega
  have sub : gaps A n j ∪ gaps A j l ⊆ gaps A n l := by
    intro d hd'
    rcases mem_union.mp hd' with h|h
    · obtain ⟨x,hx,y,hy,hx',hxy,hy',e⟩ := mem_gaps.mp h
      exact mem_gaps.mpr ⟨x,hx,y,hy,hx',hxy,hy'.trans (Nat.pow_le_pow_right (by decide) hj),e⟩
    · obtain ⟨x,hx,y,hy,hx',hxy,hy',e⟩ := mem_gaps.mp h
      exact mem_gaps.mpr ⟨x,hx,y,hy,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hn) hx',
        hxy,hy',e⟩
  unfold weight
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)

private noncomputable def mass (A : Set ℕ) (a j : ℕ) : ℝ :=
  (a : ℝ) * j * ((A ∩ Set.Icc 1 (2^j)).ncard : ℝ)^2 / 2^j

private lemma advance (h : H1) {A : Set ℕ} (hs : IsSidon A)
    {a j : ℕ} (hj : 16 ≤ j) (ha : 4*a ≤ j) :
    4 * mass A a (j+4) ≤ mass A a j + 1 + 1024 * a * weight A j (j+4) := by
  let S := (Ioc (2^j) (2^(j+4))).filter (· ∈ A)
  have setS : (S : Set ℕ) = A ∩ Set.Ioc (2^j) (2^(j+4)) := by
    ext x
    simp only [S, mem_coe, mem_filter, mem_Ioc, Set.mem_inter_iff, Set.mem_Ioc]
    exact and_comm
  have sub : (S : Set ℕ) ⊆ A := by rw [setS]; exact Set.inter_subset_left
  have hS (x : ℕ) (hx : x ∈ S) : 2^j < x ∧ x ≤ 2^(j+4) :=
    mem_Ioc.mp (mem_filter.mp hx).1
  have b := h j a S (gaps A j (j+4)) hj ha
    (fun x hx => ⟨Nat.succ_le_of_lt (lt_trans (by positivity) (hS x hx).1), (hS x hx).2⟩)
    (Set.IsSidon.subset hs sub)
    (fun _ hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
    (fun x hx y hy hxy => mem_gaps.mpr ⟨x,sub hx,y,sub hy,(hS x hx).1,hxy,(hS y hy).2,rfl⟩)
  let c : ℝ := (A ∩ Set.Icc 1 (2^j)).ncard
  let s : ℝ := S.card
  have add : ((A ∩ Set.Icc 1 (2^(j+4))).ncard : ℝ) = c + s := by
    dsimp [c,s]
    rw [← SidonDoubling.prefix_add_shell, ← setS, Set.ncard_coe_finset, Nat.cast_add]
  have hj' : (j:ℝ) + 4 ≤ 2 * j := by exact_mod_cast (show j+4 ≤ 2*j by omega)
  have aux : ((j:ℝ) + 4) * (c+s)^2 ≤ 4*j*(c^2+s^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hj' (sq_nonneg (c+s)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg (c-s))]
  have bound : (a:ℝ)*j*s^2 ≤ 2^j*(1 + 1024*a*weight A j (j+4)) := b
  unfold mass
  rw [add, pow_add, Nat.cast_add, Nat.cast_ofNat]
  change 4 * ((a:ℝ) * (j+4) * (c+s)^2 / (2^j * 2^4)) ≤
    a * (j:ℝ) * c^2 / 2^j + 1 + 1024*a*weight A j (j+4)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α := ℝ) a), bound]

private lemma accumulate (h : H1) {A : Set ℕ} (hs : IsSidon A)
    {a n : ℕ} (hn : 16 ≤ n) (ha : 4*a ≤ n)
    (hb : ∀ j ≥ n, 256 < mass A a j) (k : ℕ) :
    mass A a (n+4*k) + 767*k ≤ mass A a n + 1024*a*weight A n (n+4*k) := by
  induction k with
  | zero =>
    simp only [mul_zero, add_zero, Nat.cast_zero, le_add_iff_nonneg_right]
    unfold weight
    positivity
  | succ k ih =>
    let j := n+4*k
    have hj : n ≤ j := by unfold j; omega
    have step := advance h hs (hn.trans hj) (ha.trans hj)
    have w := join hs hj (show j ≤ j+4 by omega)
    rw [show n+4*(k+1) = j+4 by unfold j; omega, Nat.cast_succ]
    change mass A a j + 767*k ≤ mass A a n + 1024*a*weight A n j at ih
    linarith only [step, ih, hb (j+4) (by omega),
      mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ 1024*a by positivity)]

end Proof

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R1.H2 := by
  intro h low a ha A hpos hinf J
  dsimp only
  intro bad _ _ often sparse hs
  obtain ⟨n,hn,good,small⟩ :=
    low a ha A hpos hinf hs ⟨J,bad⟩ often sparse (max J (max 64 (4*a)))
  change 16 * (a:ℝ) * weight A n (2*n) ≤ n at small
  have start : mass A a n ≤ 512 := by
    rw [mass, div_le_iff₀ (by positivity), mul_right_comm]
    exact_mod_cast good
  have lb (j : ℕ) (hj : n ≤ j) : 256 < mass A a j := by
    have b := bad j (by omega)
    have b' : 512*(2:ℝ)^j < (2*a:ℝ)*((A ∩ Set.Icc 1 (2^j)).ncard:ℝ)^2*j := by
      exact_mod_cast b
    rw [mass, lt_div_iff₀ (by positivity)]
    linarith
  have total := accumulate h hs (by omega : 16 ≤ n) (by omega : 4*a ≤ n) lb (n/4)
  have lower := lb (n+4*(n/4)) (by omega)
  have w := join hs (show n ≤ n+4*(n/4) by omega) (show n+4*(n/4) ≤ 2*n by omega)
  have w0 : 0 ≤ weight A (n+4*(n/4)) (2*n) := by unfold weight; positivity
  have comp := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right w0) w)
    (show (0:ℝ) ≤ 1024*a by positivity)
  have hk : (n:ℝ) ≤ 5*((n/4:ℕ):ℝ) := by exact_mod_cast (show n ≤ 5*(n/4) by omega)
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
  linarith only [total, lower, comp, small, start, hk, hn']

end OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R1_H2_R1
