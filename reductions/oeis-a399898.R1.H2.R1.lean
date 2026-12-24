import OMAReductions.R_oeis_a399898_R1

-- Reduction oeis-a399898.R1.H2.R1 of step oeis-a399898.R1.H2
-- Credit: @a458312
-- Parent construction and interval estimates by @jh005479-sudo (PR 163662).

/-!
# Grasshopper barrycade: testing the sequence of first entries

H1 concerns the rows at late columns. The offsets from triangular numbers
are eventually periodic, with one common period for any finite set of rows.
This implies a uniform bound on those offsets by folding arbitrary columns
into one finite initial segment.

H2 concerns the rows at two cuts. For a row with an odd number of sums
below a head, the distances to the last and the next sum add to its current
least unused target. The two lists of distances are injective. This gives
both a local square bound and a restriction on the gap between two heads.

H3 asks only about the first column. It suffices to find arbitrarily deep
visits to even triangular intervals, or gaps in an explicit middle range,
or sufficiently compressed blocks of heads. The alternative can depend on
the requested margin. No parity statistics of earlier rows occur in H3.
-/

namespace OMA.R_oeis_a399898_R1_H2_R1

open OMA.S_oeis_a399898 ParallelA399898 Finset
open scoped Classical

/-- Eventual common period of the errors, with an explicit finite bound. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ B : ℕ,
    let D := 4744*B^2
    ∃ N p : ℕ, Even N ∧ Even p ∧ 0 < p ∧ N+p ≤ 2*((D+1)^(2*D+3))^B ∧
      ∀ i < B, ∀ c ≥ N,
        2*sumPrefix g i (c+p) - (c+p)*(c+p+1) = 2*sumPrefix g i c - c*(c+1)

/-- Two deterministic estimates at the heads, using truncated subtraction. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g →
    let E := fun R : ℕ => R - ∑ i ∈ range R,
      ((Ico 1 (g R 0)).filter (fun s => ∃ c ∈ Icc 1 (g R 0), sumPrefix g i c = s)).card % 2
    (∀ j R : ℕ, j ≤ R →
      g j 0 + (R-j-E R)*(R-j-E R+2) ≤ g R 0) ∧
    (∀ R S : ℕ, R < S →
      let M := (2*g R 0).sqrt
      let D := g S 0 - g R 0
      2*R ≤ 2*(E R + E S) + D + 2*(M-D-2))

/-- The outstanding recurrence problem on H(R) = g R 0 alone. -/
def H3 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ A : ℕ,
    (∃ R n : ℕ, A ≤ R ∧ n % 2 = 0 ∧ n*(n+1)+A < 2*g R 0 ∧
      2*g R 0 ≤ (n+1)*(n+2)) ∨
    (∃ R S : ℕ, R < S ∧ 2*(2*g R 0).sqrt + 4*A ≤ 2*R + (g S 0 - g R 0) ∧
      g S 0 - g R 0 + 4*A ≤ 2*R) ∨
    (∃ j q R : ℕ, j+q+A ≤ R ∧ g R 0 < g j 0 + q*(q+2))

lemma rising (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (i : ℕ) :
    StrictMono (sumPrefix g i) := by
  apply strictMono_nat_of_lt_succ
  intro c
  unfold sumPrefix
  rw [sum_range_succ]
  exact Nat.lt_add_of_pos_right ((row_permutation g hg i).1 c)

lemma finite_bound (h : H1) (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (B : ℕ) :
    ∃ A : ℕ, B ≤ A ∧ ∀ i < B, ∀ c, 2*sumPrefix g i c ≤ c*(c+1)+A := by
  obtain ⟨N,p,_,_,hp,_,per⟩ := h g hg B
  let A := ∑ i ∈ range B, 2*sumPrefix g i (N+p)
  refine ⟨A+B,by omega,?_⟩
  intro i hi
  have b : 2*sumPrefix g i (N+p) ≤ A :=
    single_le_sum (f := fun j => 2*sumPrefix g j (N+p)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr hi)
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc : c ≤ N+p
    · have hle := (rising g hg i).monotone hc
      omega
    · have hper := per i hi (c-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ c)] at hper
      have := ih (c-p) (by omega)
      omega

lemma locate (g : ℕ → ℕ → ℕ) (hg : IsConstruction g) (i n H : ℕ)
    (lo : sumPrefix g i n < H) (hi : H ≤ sumPrefix g i (n+1)) :
    ((Ico 1 H).filter (fun s => ∃ c ∈ Icc 1 H, sumPrefix g i c = s)).card = n := by
  have hm := rising g hg i
  have he : (Ico 1 H).filter (fun s => ∃ c ∈ Icc 1 H, sumPrefix g i c = s) =
      (Icc 1 n).image (sumPrefix g i) := by
    ext s
    simp only [mem_filter,mem_Ico,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨_,hs⟩,c,⟨hp,_⟩,rfl⟩
      exact ⟨c,⟨hp,Nat.le_of_lt_succ (hm.lt_iff_lt.mp (hs.trans_le hi))⟩,rfl⟩
    · rintro ⟨c,⟨hp,hc⟩,rfl⟩
      have h := (hm.monotone hc).trans_lt lo
      exact ⟨⟨hp.trans (hm.id_le c),h⟩,c,⟨hp,(hm.id_le c).trans h.le⟩,rfl⟩
  rw [he,card_image_of_injective _ hm.injective,Nat.card_Icc]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a399898_R1.H2 := by
  intro periodic spacing heads g hg B
  let C := fun R i : ℕ =>
    ((Ico 1 (g R 0)).filter (fun s => ∃ c ∈ Icc 1 (g R 0), sumPrefix g i c = s)).card
  let E := fun R : ℕ => R - ∑ i ∈ range R, C R i % 2
  change ∃ R, B ≤ E R
  obtain ⟨A,hb,hA⟩ := finite_bound periodic g hg B
  obtain ⟨short,gap⟩ := spacing g hg
  rcases heads g hg A with ⟨R,n,hr,hn,lo,hi⟩ | ⟨R,S,hrs,lo,hi⟩ | ⟨j,q,R,hj,hs⟩
  · have eq (i : ℕ) (h : i < B) : C R i = n := by
      have a := hA i h n
      have b : (n+1)*(n+2) ≤ 2*sumPrefix g i (n+1) :=
        (quadratic_prefix_bounds g hg i (n+1)).1
      exact locate g hg i n (g R 0) (by omega) (by omega)
    have hz : ∑ i ∈ range B, C R i % 2 = 0 := by
      exact sum_eq_zero (fun i h => by rw [eq i (mem_range.mp h),hn])
    have ht : ∑ i ∈ Ico B R, C R i % 2 ≤ ∑ _i ∈ Ico B R, (1 : ℕ) :=
      sum_le_sum (fun i _ => by omega)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.card_Ico,mul_one] at ht
    have hc := sum_range_add_sum_Ico (fun i => C R i % 2) (hb.trans hr)
    refine ⟨R,?_⟩
    unfold E
    omega
  · have h := gap R S hrs
    change 2*R ≤ 2*(E R+E S) + (g S 0-g R 0) +
      2*((2*g R 0).sqrt-(g S 0-g R 0)-2) at h
    by_cases hR : B ≤ E R
    · exact ⟨R,hR⟩
    · exact ⟨S,by omega⟩
  · have h := short j R (by omega)
    change g j 0 + (R-j-E R)*(R-j-E R+2) ≤ g R 0 at h
    refine ⟨R,?_⟩
    by_contra! hbad
    have le : q ≤ R-j-E R := by omega
    have mul := Nat.mul_le_mul le (Nat.add_le_add_right le 2)
    omega

end OMA.R_oeis_a399898_R1_H2_R1
