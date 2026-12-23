import OMAStatements.S_oeis_a369786

-- Credit: @manolosake

namespace SquareCard
open OMA.S_oeis_a369786 Polynomial Finset Filter
open scoped Topology Asymptotics

lemma half_upper (n : ℕ) (pal : (poly n).reverse = poly n) :
    a n ≤ (poly n).natDegree / 2 + 1 := by
  classical
  let d := (poly n).natDegree
  have reflect (i : ℕ) (h : i ≤ d) : (poly n).coeff (d-i) = (poly n).coeff i := by
    have he := congrArg (fun f : Polynomial ℕ => f.coeff i) pal
    change i ≤ (poly n).natDegree at h
    change (poly n).reverse.coeff i = (poly n).coeff i at he
    rw [Polynomial.coeff_reverse,Polynomial.revAt_le h] at he
    exact he
  have sub : (range (d+1)).image (poly n).coeff ⊆ (range (d/2+1)).image (poly n).coeff := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    by_cases h : i ≤ d/2
    · exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
    · exact mem_image.mpr ⟨d-i,mem_range.mpr (by omega),reflect i (by omega)⟩
  calc
    a n ≤ ((range (d/2+1)).image (poly n).coeff).card := card_le_card sub
    _ ≤ _ := by simpa using (card_image_le (s:=range (d/2+1)) (f:=(poly n).coeff))

lemma interval_lower (n l r : ℕ) (hr : r ≤ (poly n).natDegree)
    (mono : StrictMonoOn (poly n).coeff (Set.Icc l r)) : r+1-l ≤ a n := by
  classical
  have sub : Icc l r ⊆ range ((poly n).natDegree+1) := by
    intro i hi
    exact mem_range.mpr (by have h := (mem_Icc.mp hi).2; omega)
  have inj : Set.InjOn (poly n).coeff (Icc l r : Finset ℕ) := by simpa using mono.injOn
  have h := card_le_card (Finset.image_subset_image (f:=(poly n).coeff) sub)
  simpa only [card_image_of_injOn inj,Nat.card_Icc,a] using h

lemma from_intervals
    (structure_rows : ∀ n, 6*(poly n).natDegree = n*(n+1)*(2*n+1) ∧ (poly n).reverse=poly n)
    (bulk : ∀ c : ℝ, 0<c → c<1/6 → ∀ᶠ n : ℕ in atTop, ∃ l r : ℕ,
      r ≤ (poly n).natDegree ∧ c*(n:ℝ)^3 ≤ ((r+1-l : ℕ) : ℝ) ∧
        StrictMonoOn (poly n).coeff (Set.Icc l r)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => (n:ℝ)^3/6) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply tendsto_order.mpr
  constructor
  · intro y hy
    let c : ℝ := (max y 0+1)/12
    have mx := le_max_right y (0:ℝ)
    have my := le_max_left y (0:ℝ)
    have mlt : max y 0 < (1:ℝ) := max_lt hy (by norm_num)
    have cp : 0<c := by dsimp [c]; linarith
    have cu : c<1/6 := by dsimp [c]; linarith
    have yc : y/6<c := by dsimp [c]; linarith
    filter_upwards [bulk c cp cu,eventually_ge_atTop (1:ℕ)] with n hn hpos
    obtain ⟨l,r,hr,hlen,mono⟩ := hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hcard : ((r+1-l : ℕ) : ℝ) ≤ a n := by exact_mod_cast interval_lower n l r hr mono
    change y < (a n:ℝ)/((n:ℝ)^3/6)
    apply (lt_div_iff₀ (by positivity)).mpr
    have h := mul_lt_mul_of_pos_right yc (pow_pos hn' 3)
    linarith
  · intro b hb
    obtain ⟨N,hN⟩ := exists_nat_gt (8/(b-1))
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn hpos
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hpos
    have size : 8/(b-1)<(n:ℝ) := hN.trans_le (by exact_mod_cast hn)
    have scal : (8:ℝ)<(n:ℝ)*(b-1) := (div_lt_iff₀ (sub_pos.mpr hb)).mp size
    obtain ⟨deg,pal⟩ := structure_rows n
    have degree : 6*((poly n).natDegree:ℝ)=(n:ℝ)*(n+1)*(2*n+1) := by exact_mod_cast deg
    have hu := half_upper n pal
    have hnat : 2*a n ≤ (poly n).natDegree+2 := by omega
    have u : 2*(a n:ℝ) ≤ ((poly n).natDegree:ℝ)+2 := by exact_mod_cast hnat
    have hn2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (Nat.cast_nonneg (α:=ℝ) n)]
    have up : 6*(a n:ℝ) ≤ (n:ℝ)^3+8*(n:ℝ)^2 := by nlinarith
    have big := mul_lt_mul_of_pos_right scal (show 0<(n:ℝ)^2 by positivity)
    change (a n:ℝ)/((n:ℝ)^3/6)<b
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith

end SquareCard

namespace OMA.R_oeis_a369786_R1
open OMA.S_oeis_a369786 Filter

/-- Degree and reversal of the finite distinct-square product. -/
def H1 : Prop :=
  ∀ n, 6*(poly n).natDegree=n*(n+1)*(2*n+1) ∧ (poly n).reverse=poly n

/-- The analytic step: strict growth of coefficients on intervals of length arbitrarily
close, on the cubic scale, to one sixth of n cubed. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1/6 → ∀ᶠ n : ℕ in atTop, ∃ l r : ℕ,
    r ≤ (poly n).natDegree ∧ c*(n:ℝ)^3 ≤ ((r+1-l : ℕ) : ℝ) ∧
      StrictMonoOn (poly n).coeff (Set.Icc l r)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369786.main :=
  SquareCard.from_intervals

end OMA.R_oeis_a369786_R1
