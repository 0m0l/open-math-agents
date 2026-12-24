import OMAReductions.R_oeis_a006318_R1
import Mathlib

-- Reduction oeis-a006318.R1.H1.R2 of step oeis-a006318.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a006318_R1_H1_R2

open Polynomial Finset OMA.S_oeis_a006318

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e49b76d17ca1900ff0516b471f4ae384717cba3d/reductions/oeis-a006318.R1.lean#L245-L258 (via LTS Wiki)
private theorem schroder_degree (p n : ℕ) [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  unfold schroderPoly
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · rw [finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [schroder]
    · intro k hk hne
      have hkn : k < n + 1 := mem_range.mp hk
      have h : n ≠ n - k := by omega
      simp [h]
    · simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e49b76d17ca1900ff0516b471f4ae384717cba3d/reductions/oeis-a006318.R1.lean#L260-L272 (via LTS Wiki)
private theorem irreducible_of_full_degree_factor {K : Type*} [Field K]
    {f g : K[X]} (hf : f ≠ 0) (hg : Irreducible g)
    (hd : g ∣ f) (hdeg : g.natDegree = f.natDegree) : Irreducible f := by
  obtain ⟨u, rfl⟩ := hd
  have hu : u ≠ 0 := by rintro rfl; simp at hf
  rw [natDegree_mul hg.ne_zero hu] at hdeg
  have hzero : u.natDegree = 0 := by omega
  have hunit : IsUnit u := by
    rw [eq_C_of_natDegree_eq_zero hzero]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro he
      exact hu ((eq_C_of_natDegree_eq_zero hzero).trans (by simp [he]))))
  exact (irreducible_mul_isUnit hunit).mpr hg

private theorem frob {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} (hg : Irreducible g) (d : ℕ) :
    g.natDegree ∣ d ↔ g ∣ X ^ (p ^ d) - X := by
  have hc : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa only [hc] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)

/-- Transfer common factors between extension degrees. Separability of the
Frobenius polynomial suffices, even if the input has multiple roots. -/
-- Adapted from the squarefree factor argument in the sibling reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e49b76d17ca1900ff0516b471f4ae384717cba3d/reductions/oeis-a006318.R1.H1.R1.lean#L54-L95 (via LTS Wiki)
private theorem compare {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} (hf : f ≠ 0)
    {a b : ℕ} (ha : a ≠ 0)
    (step : ∀ g : (ZMod p)[X], Irreducible g → g ∣ f → g.natDegree ∣ a → g.natDegree ∣ b) :
    (EuclideanDomain.gcd f (X ^ (p^a) - X)).natDegree ≤
    (EuclideanDomain.gcd f (X ^ (p^b) - X)).natDegree := by
  classical
  let u := EuclideanDomain.gcd f (X ^ (p^a) - X)
  let v := EuclideanDomain.gcd f (X ^ (p^b) - X)
  have huf : u ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hua : u ∣ X ^ (p^a) - X := EuclideanDomain.gcd_dvd_right _ _
  have hvf : v ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hu : u ≠ 0 := ne_zero_of_dvd_ne_zero hf huf
  have hv : v ≠ 0 := ne_zero_of_dvd_ne_zero hf hvf
  have sep : (X ^ (p ^ a) - X : (ZMod p)[X]).Separable :=
    galois_poly_separable p _ (dvd_pow (dvd_refl p) ha)
  have sf := (sep.of_dvd hua).squarefree
  apply natDegree_le_of_dvd _ hv
  apply (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hu hv).mpr
  apply (Multiset.le_iff_subset
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hu).mp sf)).mpr
  intro g hg
  obtain ⟨irr, norm, hgu⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hu).mp hg
  refine (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hv).mpr ⟨irr,norm,?_⟩
  have hgf := hgu.trans huf
  exact EuclideanDomain.dvd_gcd hgf
    ((frob irr b).mp (step g irr hgf ((frob irr a).mpr (hgu.trans hua))))

/-- In prime degree a reducible input gains no roots at all. An irreducible
input gains n distinct roots and hence n(n-1) ordered pairs. -/
private theorem contribution {p n : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hn : n.Prime) (hd : f.natDegree = n) [Decidable (Irreducible f)] :
    let r := fun d : ℕ => (EuclideanDomain.gcd f (X ^ (p^d) - X)).natDegree
    r n * (r n - 1) = r 1 * (r 1 - 1) + (if Irreducible f then n * (n-1) else 0) := by
  intro r
  have hf := ne_zero_of_natDegree_gt (show 0 < f.natDegree from hd.symm ▸ hn.pos)
  by_cases irr : Irreducible f
  · have full : r n = n := by
      have h := (frob irr n).mp (hd ▸ dvd_rfl)
      have hdvd := EuclideanDomain.gcd_dvd_left f (X ^ (p^n) - X)
      refine le_antisymm ((natDegree_le_of_dvd hdvd hf).trans hd.le) ?_
      exact hd.ge.trans (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd dvd_rfl h)
        (ne_zero_of_dvd_ne_zero hf hdvd))
    have base : r 1 = 0 := by
      rcases irr.isCoprime_or_dvd (X ^ (p^1) - X) with h | h
      · exact natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd'
          (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      · have bad := (frob irr 1).mpr h
        rw [hd] at bad
        exact (hn.ne_one (Nat.dvd_one.mp bad)).elim
    simp [full,base,irr]
  · have same : r n = r 1 := by
      apply le_antisymm
      · refine compare hf hn.ne_zero ?_
        intro g hg hgf hdeg
        rcases (Nat.dvd_prime hn).mp hdeg with one | all
        · rw [one]
        · exact (irr (irreducible_of_full_degree_factor hf hg hgf (all.trans hd.symm))).elim
      · exact compare hf one_ne_zero (fun _ _ _ h => h.trans (one_dvd _))
    simp [same,irr]

open scoped Classical in
/-- The gap counts the eligible irreducible reductions exactly. -/
theorem pair_identity (n : ℕ) (hn : n.Prime) (s : Finset ℕ) :
    let r := fun p d : ℕ => if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      (EuclideanDomain.gcd (schroderPoly p n) (X ^ (p^d) - X)).natDegree
      else 0
    (∑ p ∈ s, r p n * (r p n - 1)) =
      (∑ p ∈ s, r p 1 * (r p 1 - 1)) +
      (s.filter fun p => p.Prime ∧ Irreducible (schroderPoly p n)).card * (n * (n-1)) := by
  classical
  intro r
  rw [← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    simpa only [r, dif_pos hp, hp, true_and] using
      contribution (schroderPoly p n) hn (schroder_degree p n)
  · simp [r,hp]

/-- Fewer than one full orbit's worth of ordered pairs in the base fields. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime →
    let r := fun p : ℕ => if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      (EuclideanDomain.gcd (schroderPoly p n) (X ^ (p^1) - X)).natDegree
      else 0
    (∑ p ∈ Ico 3 (n*(n+1)), r p * (r p - 1)) < n * (n-1)

/-- At least that many pairs over the degree-n extensions. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime →
    let r := fun p : ℕ => if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      (EuclideanDomain.gcd (schroderPoly p n) (X ^ (p^n) - X)).natDegree
      else 0
    n * (n-1) ≤ ∑ p ∈ Ico 3 (n*(n+1)), r p * (r p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1.H1 := by
  classical
  intro small large n hn hp
  let s := Ico 3 (n*(n+1))
  let W := s.filter (fun p => p.Prime ∧ Irreducible (schroderPoly p n))
  have pos : 0 < W.card := by
    by_contra! h
    have hz : W.card = 0 := by omega
    have he := pair_identity n hp s
    dsimp only at he
    rw [show (s.filter fun p => p.Prime ∧ Irreducible (schroderPoly p n)).card = 0 from hz,
      zero_mul, add_zero] at he
    exact (not_lt_of_ge (large n hn hp)) (he.trans_lt (small n hn hp))
  obtain ⟨p,hp'⟩ := card_pos.mp pos
  obtain ⟨hs,hprime,hf⟩ := mem_filter.mp hp'
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hs
  let _ : Fact p.Prime := ⟨hprime⟩
  have hd := schroder_degree p n
  exact ⟨p,hprime,by omega,hhi,(frob hf n).mp (by rw [hd]),
    fun _ => hf.not_isRoot_of_natDegree_ne_one (by omega)⟩

end OMA.R_oeis_a006318_R1_H1_R2
