import OMAReductions.R_arxiv_2507_01332_R1

/-!
# Symmetry, ranks two and three, and the remaining inequalities for inverse Z-polynomials

Gao, Ruan and Xie formulate the all-rank assertion as Conjecture 1.5
(https://arxiv.org/abs/2507.01332). Here the inverse Kazhdan–Lusztig
recurrence from the parent implies palindromicity of the exact polynomial
it defines. The proof expands characteristic polynomials on intervals of the
flat lattice by grouping subsets according to their closure. Convolution on
the right by the Möbius function then cancels a zeta factor.

In rank two, with m rank-one flats, the coefficients are (m−1,m,m−1).
In rank three they are (u,v,v,u), with 0 < u ≤ v. If there are s points,
l lines and I incident point–line pairs, then v = I−s and u = I−s−l+1.
Every line contains at least two points and every point lies on at least
two lines. Double counting proves positivity and the middle inequality.

H1 isolates a rank-four comparison proved for Nistal's independently defined
polynomial in the rank-four project cited below. Connecting its recurrence
to the one here is a separate formal obligation. H2 and H3 concern ranks
five and above. The surrounding proof supplies both inequalities past the
center and every remaining internal-zero condition by symmetry.

[Nistal’s rank-four audit](https://github.com/n1stal/conjecture-lab/blob/fba1c28396deea5482f5f38f077c6117c49dbf8e/results/inverse-z-rank-four/audit.md)
-/

namespace OMA.R_arxiv_2507_01332_R1_H2_R1
open Finset IncidenceAlgebra Polynomial
open OMA.S_arxiv_2507_01332 OMA.R_arxiv_2507_01332_R1
open scoped Classical
variable {n : ℕ}

/-- In rank four, positivity at the endpoint and the two successive increments
from the endpoint to the middle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → rankNat M = 4 →
      let Y := inverseZ Q M
      0 < Y.coeff 0 ∧ Y.coeff 1 ≤ Y.coeff 2 ∧
        Y.coeff 2 - Y.coeff 1 ≤ Y.coeff 1 - Y.coeff 0

/-- The adjacent Turán inequalities up to and including the center, starting in rank five. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 5 ≤ rankNat M →
    ∀ i : ℕ, 2*(i+1) ≤ rankNat M →
      (inverseZ Q M).coeff i * (inverseZ Q M).coeff (i+2) ≤ ((inverseZ Q M).coeff (i+1))^2

/-- In the lower half, once a coefficient is nonzero every subsequent coefficient
through the middle is nonzero. -/
def H3 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 5 ≤ rankNat M →
    ∀ i j : ℕ, i < j → 2*j ≤ rankNat M →
      (inverseZ Q M).coeff i ≠ 0 → (inverseZ Q M).coeff j ≠ 0

/-! ## Closure and polynomial identities -/

section
variable {E P R : Type*} [DecidableEq E] [PartialOrder P] [LocallyFiniteOrder P]
  [DecidableEq P] [DecidableLE P] [CommRing R]

omit [DecidableLE P] in
theorem sum_fiberWeight (C : P → Finset E) (cl : Finset E → P)
    (ord : ∀ u v, u ≤ v ↔ C u ⊆ C v)
    (exten : ∀ U z, U ⊆ C z → U ⊆ C (cl U))
    (least : ∀ U z, U ⊆ C z → cl U ≤ z)
    {a b : P} (hab : a ≤ b) :
    (∑ c ∈ Icc a b, (∑ U ∈ ((C c \ C a).powerset.filter fun U => cl (C a ∪ U) = c), (-1 : ℤ)^U.card)) = if a = b then 1 else 0 := by
  have inside (U : Finset E) (hU : U ⊆ C b \ C a) : C a ∪ U ⊆ C b :=
    union_subset ((ord a b).mp hab) (fun x hx => (mem_sdiff.mp (hU hx)).1)
  have maps (U : Finset E) (hU : U ∈ (C b \ C a).powerset) :
      cl (C a ∪ U) ∈ Icc a b := by
    have upper := inside U (mem_powerset.mp hU)
    have lower := exten _ b upper
    exact mem_Icc.mpr ⟨(ord a _).mpr (fun x hx => lower (mem_union_left U hx)), least _ b upper⟩
  have same (c : P) (hc : c ∈ Icc a b) :
      ((C c \ C a).powerset.filter fun U => cl (C a ∪ U) = c) =
      ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = c) := by
    ext U
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hU,h⟩
      refine ⟨fun x hx => ?_, h⟩
      obtain ⟨hxc,hxa⟩ := mem_sdiff.mp (hU hx)
      exact mem_sdiff.mpr ⟨(ord c b).mp (mem_Icc.mp hc).2 hxc, hxa⟩
    · rintro ⟨hU,h⟩
      have lower := exten _ b (inside U hU)
      rw [h] at lower
      exact ⟨fun x hx => mem_sdiff.mpr ⟨lower (mem_union_right _ hx),
        (mem_sdiff.mp (hU hx)).2⟩, h⟩
  have empty : C b \ C a = ∅ ↔ a = b := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => le_antisymm hab ((ord b a).mpr h), fun h => h ▸ Subset.rfl⟩
  calc
    _ = ∑ c ∈ Icc a b, ∑ U ∈ ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = c),
          (-1 : ℤ) ^ U.card := by
      exact sum_congr rfl fun c hc => by rw [same c hc]
    _ = ∑ U ∈ (C b \ C a).powerset, (-1 : ℤ) ^ U.card := sum_fiberwise_of_maps_to maps _
    _ = _ := by rw [sum_powerset_neg_one_pow_card]; simp only [empty]

theorem fiberWeight_eq_mu (C : P → Finset E) (cl : Finset E → P)
    (ord : ∀ u v, u ≤ v ↔ C u ⊆ C v)
    (exten : ∀ U z, U ⊆ C z → U ⊆ C (cl U))
    (least : ∀ U z, U ⊆ C z → cl U ≤ z)
    {a b : P} (hab : a ≤ b) : (∑ U ∈ ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = b), (-1 : ℤ)^U.card) = mu ℤ a b := by
  let W : IncidenceAlgebra ℤ P := ⟨fun x y => if x ≤ y then (∑ U ∈ ((C y \ C x).powerset.filter fun U => cl (C x ∪ U) = y), (-1 : ℤ)^U.card) else 0,
    fun _ _ h => if_neg h⟩
  have wz : W * zeta ℤ = 1 := by
    apply IncidenceAlgebra.ext
    intro i j hij
    rw [mul_apply, one_apply]
    calc
      _ = ∑ c ∈ Icc i j, (∑ U ∈ ((C c \ C i).powerset.filter fun U => cl (C i ∪ U) = c), (-1 : ℤ)^U.card) := by
        refine sum_congr rfl fun c hc => ?_
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hc
        change (if i ≤ c then _ else 0) * _ = _
        rw [if_pos h₁, zeta_of_le h₂, mul_one]
      _ = _ := sum_fiberWeight C cl ord exten least hij
  have eq : W = mu ℤ := left_inv_eq_right_inv wz zeta_mul_mu
  have point := congrArg (fun f : IncidenceAlgebra ℤ P => f a b) eq
  change (if a ≤ b then (∑ U ∈ ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = b), (-1 : ℤ)^U.card) else 0) = _ at point
  simpa only [if_pos hab] using point

theorem closure_weighted_sum (C : P → Finset E) (cl : Finset E → P)
    (ord : ∀ u v, u ≤ v ↔ C u ⊆ C v)
    (exten : ∀ U z, U ⊆ C z → U ⊆ C (cl U))
    (least : ∀ U z, U ⊆ C z → cl U ≤ z)
    {a b : P} (hab : a ≤ b) (W : P → R) (φ : ℤ →+* R) :
    (∑ U ∈ (C b \ C a).powerset, φ ((-1 : ℤ) ^ U.card) * W (cl (C a ∪ U))) =
      ∑ c ∈ Icc a b, φ (mu ℤ a c) * W c := by
  have inside (U : Finset E) (hU : U ⊆ C b \ C a) : C a ∪ U ⊆ C b :=
    union_subset ((ord a b).mp hab) (fun x hx => (mem_sdiff.mp (hU hx)).1)
  have maps (U : Finset E) (hU : U ∈ (C b \ C a).powerset) :
      cl (C a ∪ U) ∈ Icc a b := by
    have upper := inside U (mem_powerset.mp hU)
    have lower := exten _ b upper
    exact mem_Icc.mpr ⟨(ord a _).mpr (fun x hx => lower (mem_union_left U hx)), least _ b upper⟩
  have same (c : P) (hc : c ∈ Icc a b) :
      ((C c \ C a).powerset.filter fun U => cl (C a ∪ U) = c) =
      ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = c) := by
    ext U
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hU,h⟩
      refine ⟨fun x hx => ?_, h⟩
      obtain ⟨hxc,hxa⟩ := mem_sdiff.mp (hU hx)
      exact mem_sdiff.mpr ⟨(ord c b).mp (mem_Icc.mp hc).2 hxc, hxa⟩
    · rintro ⟨hU,h⟩
      have lower := exten _ b (inside U hU)
      rw [h] at lower
      exact ⟨fun x hx => mem_sdiff.mpr ⟨lower (mem_union_right _ hx),
        (mem_sdiff.mp (hU hx)).2⟩, h⟩
  have value (c : P) (hc : c ∈ Icc a b) :
      (∑ U ∈ ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = c),
        φ ((-1 : ℤ) ^ U.card)) = φ (mu ℤ a c) := by
    rw [← fiberWeight_eq_mu C cl ord exten least (mem_Icc.mp hc).1]
    rw [map_sum, same c hc]
  calc
    _ = ∑ c ∈ Icc a b, ∑ U ∈ ((C b \ C a).powerset.filter fun U => cl (C a ∪ U) = c),
        φ ((-1 : ℤ) ^ U.card) * W (cl (C a ∪ U)) := (sum_fiberwise_of_maps_to maps _).symm
    _ = _ := by
      refine sum_congr rfl fun c hc => ?_
      rw [← value c hc, Finset.sum_mul]
      refine sum_congr rfl fun U hU => ?_
      rw [(mem_filter.mp hU).2]

end

section
variable {A P : Type*} [CommRing A] [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]

theorem change_mu (φ : ℤ →+* A) (a b : P) : φ (mu ℤ a b) = mu A a b := by
  let f : IncidenceAlgebra A P := ⟨fun i j => φ (mu ℤ i j), fun i j h => by
    rw [apply_eq_zero_of_not_le h, map_zero]⟩
  have inv : f * zeta A = 1 := by
    apply IncidenceAlgebra.ext
    intro i j _
    rw [mul_apply, one_apply]
    calc
      _ = ∑ x ∈ Icc i j, φ (mu ℤ i x) := by
        refine sum_congr rfl fun x hx => ?_
        rw [zeta_of_le (mem_Icc.mp hx).2, mul_one]
        rfl
      _ = φ (∑ x ∈ Icc i j, mu ℤ i x) := (map_sum ..).symm
      _ = _ := by rw [sum_Icc_mu_right]; split_ifs <;> simp
  have eq : f = mu A := by
    calc
      f = f * (zeta A * mu A) := by rw [zeta_mul_mu, mul_one]
      _ = mu A := by rw [← mul_assoc, inv, one_mul]
  exact congrArg (fun g : IncidenceAlgebra A P => g a b) eq

end

theorem contract_rank_add (M : FiniteMatroid n) {F S : Set (Fin n)}
    (hFS : F ⊆ S) (hS : S ⊆ M.E) :
    ((M.contract F).eRk (S \ F)).toNat + (M.eRk F).toNat = (M.eRk S).toNat := by
  obtain ⟨I, hI⟩ := M.exists_isBasis F (hFS.trans hS)
  obtain ⟨J, hJ, hJF⟩ := hI.exists_isBasis_inter_eq_of_superset hFS hS
  have union_eq : (J \ F) ∪ I = J := by rw [← hJF]; tauto_set
  have hd : J \ F = J \ I := by rw [← hJF]; tauto_set
  have hIJ : I ⊆ J := by rw [← hJF]; exact Set.inter_subset_left
  have hb := hJ.contract_isBasis hI (by rw [union_eq]; exact hJ.indep)
  rw [← hb.encard_eq_eRk, ← hI.encard_eq_eRk, ← hJ.encard_eq_eRk, hd]
  exact Set.ncard_sdiff_add_ncard_of_subset hIJ

theorem reverse_sum_C {P : Type*} (s : Finset P) (r : ℕ) (d : P → ℕ) (z : P → ℤ)
    (hd : ∀ x ∈ s, d x ≤ r) :
    reverseAt r (∑ x ∈ s, C (z x) * X ^ (r - d x)) =
      ∑ x ∈ s, C (z x) * X ^ d x := by
  ext j
  simp only [coeff_reverseAt, finsetSum_coeff]
  by_cases hj : j ≤ r
  · rw [if_pos hj]
    refine sum_congr rfl fun x hx => ?_
    have dx := hd x hx
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases eq : j = d x
    · rw [eq, if_pos rfl, if_pos rfl]
    · rw [if_neg eq, if_neg (show r - j ≠ r - d x by omega)]
  · rw [if_neg hj]
    symm
    refine sum_eq_zero fun x hx => ?_
    have dx := hd x hx
    simp [coeff_X_pow, show j ≠ d x by omega]

theorem reverse_reflect {p : Polynomial ℤ} {r : ℕ} (h : p.natDegree ≤ r) :
    reverseAt r p = p.reflect r := by
  ext j
  rw [coeff_reverseAt, coeff_reflect]
  by_cases hj : j ≤ r
  · rw [if_pos hj, Polynomial.revAt_le hj]
  · rw [if_neg hj, Polynomial.revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem reverse_bound (r : ℕ) (p : Polynomial ℤ) : (reverseAt r p).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reverseAt, if_neg (by omega)]

theorem reverse_product {r s : ℕ} {p q : Polynomial ℤ} (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ s) :
    reverseAt (r+s) (p*q) = reverseAt r p * reverseAt s q := by
  rw [reverse_reflect (natDegree_mul_le.trans (Nat.add_le_add hp hq)), reflect_mul p q hp hq,
    ← reverse_reflect hp, ← reverse_reflect hq]

theorem reverse_sum {P : Type*} (r : ℕ) (s : Finset P) (f : P → Polynomial ℤ) :
    reverseAt r (∑ x ∈ s, f x) = ∑ x ∈ s, reverseAt r (f x) := by
  ext j
  simp only [coeff_reverseAt, finsetSum_coeff]
  split_ifs <;> simp_all

theorem reverse_C_mul (r : ℕ) (z : ℤ) (p : Polynomial ℤ) :
    reverseAt r (C z * p) = C z * reverseAt r p := by
  ext j
  by_cases hj : j ≤ r <;> simp [coeff_reverseAt, hj]

theorem weighted_mobius_row {P A : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [DecidableEq P] [DecidableLE P] [CommRing A]
    (t : A) (r : P → ℕ) (p : P → A) (a b : P) :
    (∑ c ∈ Icc a b, (∑ u ∈ Icc a c, p u *
       (∑ v ∈ Icc u c, mu A u v * t ^ (r v - r u))) * mu A c b) =
      ∑ c ∈ Icc a b, p c * (mu A c b * t ^ (r b - r c)) := by
  let v : IncidenceAlgebra A P := ⟨fun i j => if i ≤ j then p j else 0, fun _ _ h => if_neg h⟩
  let w : IncidenceAlgebra A P := ⟨fun i j => mu A i j * t ^ (r j-r i), fun _ _ h =>
    by rw [apply_eq_zero_of_not_le h, zero_mul]⟩
  have zv (i j : P) : (w * zeta A : IncidenceAlgebra A P) i j = ∑ k ∈ Icc i j, mu A i k * t ^ (r k-r i) := by
    rw [mul_apply]
    refine sum_congr rfl fun k hk => ?_
    rw [zeta_of_le (mem_Icc.mp hk).2, mul_one]
    rfl
  have vv {i j : P} (h : i ≤ j) : v i j = p j := if_pos h
  have prod (i j : P) : (v * (w * zeta A) : IncidenceAlgebra A P) i j =
      ∑ u ∈ Icc i j, p u * (∑ k ∈ Icc u j, mu A u k * t ^ (r k-r u)) := by
    rw [mul_apply]
    refine sum_congr rfl fun u hu => ?_
    rw [vv (mem_Icc.mp hu).1, zv]
  have eq : (v * (w * zeta A)) * mu A = v * w := by
    rw [mul_assoc, mul_assoc, zeta_mul_mu, mul_one]
  have pt := congrArg (fun z : IncidenceAlgebra A P => z a b) eq
  change ((v * (w * zeta A)) * mu A : IncidenceAlgebra A P) a b = (v*w : IncidenceAlgebra A P) a b at pt
  rw [mul_apply, mul_apply] at pt
  simp only [prod] at pt
  refine pt.trans (sum_congr rfl fun c hc => ?_)
  rw [vv (mem_Icc.mp hc).1]
  rfl

theorem reverse_sign (r s : ℕ) (p : Polynomial ℤ) :
    reverseAt r ((-1 : Polynomial ℤ)^s * p) = (-1)^s * reverseAt r p := by
  simpa only [map_pow, map_neg, map_one] using reverse_C_mul r ((-1 : ℤ)^s) p

theorem reverse_monomial (r : ℕ) (z : ℤ) : reverseAt r (C z * X^r) = C z := by
  have h := reverse_sum_C ({()} : Finset Unit) r (fun _ => 0) (fun _ => z) (by simp)
  simpa using h

theorem lower_half {r : ℕ} {f : Polynomial ℤ} (rev : reverseAt r f = f)
    (curvature : ∀ i, 2*(i+1) ≤ r →
      f.coeff i * f.coeff (i+2) ≤ (f.coeff (i+1))^2)
    (support : ∀ i j, i < j → 2*j ≤ r → f.coeff i ≠ 0 → f.coeff j ≠ 0) :
    (∀ i, f.coeff i * f.coeff (i+2) ≤ (f.coeff (i+1))^2) ∧
    (∀ i j k, i < j → j < k → f.coeff i ≠ 0 → f.coeff k ≠ 0 → f.coeff j ≠ 0) := by
  have symm (j : ℕ) (hj : j ≤ r) : f.coeff (r-j) = f.coeff j := by
    have h := congrArg (fun p : Polynomial ℤ => p.coeff j) rev
    simpa only [coeff_reverseAt, if_pos hj] using h
  have beyond (j : ℕ) (hj : r < j) : f.coeff j = 0 := by
    have h := congrArg (fun p : Polynomial ℤ => p.coeff j) rev
    simpa only [coeff_reverseAt, if_neg (Nat.not_le.mpr hj)] using h.symm
  constructor
  · intro i
    by_cases h : 2*(i+1) ≤ r
    · exact curvature i h
    by_cases hi : i+2 ≤ r
    · have t := curvature (r-(i+2)) (by omega)
      rw [show r-(i+2)+2 = r-i by omega, show r-(i+2)+1 = r-(i+1) by omega,
        symm (i+2) hi, symm i (by omega), symm (i+1) (by omega), mul_comm] at t
      exact t
    · rw [beyond (i+2) (by omega), mul_zero]
      exact sq_nonneg _
  · intro i j k hij hjk hi hk
    by_cases hj : 2*j ≤ r
    · exact support i j hij hj hi
    have hk' : k ≤ r := by
      by_contra! bad
      exact hk (beyond _ bad)
    have h := support (r-k) (r-j) (by omega) (by omega) (by rwa [symm k hk'])
    rwa [symm j (by omega)] at h

/-! ## The flat lattice and its interval minors -/

theorem flat_calculus (M₀ : FiniteMatroid n) (h₀ : M₀.Loopless) :
    let P := {F : Finset (Fin n) // M₀.IsFlat (F : Set (Fin n))}
    let r (c : P) := (M₀.eRk (c.val : Set (Fin n))).toNat
    let N (a b : P) := (M₀.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))
    ∃ o b : P, o.val = ∅ ∧ b.val = M₀.E.toFinite.toFinset ∧
      (∀ c, o ≤ c) ∧ (∀ c, c ≤ b) ∧ StrictMono r ∧
      (∀ a b, a ≤ b → rankNat (N a b) = r b - r a) ∧
      (∀ a b, a ≤ b → (characteristic (N a b)).coeff 0 = mu ℤ a b) ∧
      (∀ a b, a ≤ b → reverseAt (rankNat (N a b)) (characteristic (N a b)) =
        ∑ u ∈ Icc a b, mu (Polynomial ℤ) a u * X^(r u-r a)) ∧
      (∀ (b : P) (f : Finset (Fin n) → Polynomial ℤ),
        (∑ F ∈ flats (M₀.restrict (b.val : Set (Fin n))), f F) = ∑ c ∈ Icc o b, f c.val) := by
  let FlatP (M : FiniteMatroid n) := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let close (M : FiniteMatroid n) (U : Finset (Fin n)) : FlatP M :=
    ⟨(M.closure (U : Set (Fin n))).toFinite.toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact M.isFlat_closure _⟩
  let carrier (M : FiniteMatroid n) (F : FlatP M) := F.val
  have carrier_order (M : FiniteMatroid n) (a b : FlatP M) :
      a ≤ b ↔ carrier M a ⊆ carrier M b := Iff.rfl
  have close_extensive (M : FiniteMatroid n) (U : Finset (Fin n)) (F : FlatP M)
      (h : U ⊆ carrier M F) : U ⊆ carrier M (close M U) := by
    have sub : (U : Set (Fin n)) ⊆ M.E := (Finset.coe_subset.mpr h).trans F.property.subset_ground
    exact fun _ hx => ((M.closure (U : Set (Fin n))).toFinite.mem_toFinset).mpr (M.subset_closure _ sub hx)
  have close_least (M : FiniteMatroid n) (U : Finset (Fin n)) (F : FlatP M)
      (h : U ⊆ carrier M F) : close M U ≤ F := by
    have inc : M.closure (U : Set (Fin n)) ⊆ M.closure (F.val : Set (Fin n)) :=
      M.closure_subset_closure (Finset.coe_subset.mpr h)
    rw [F.property.closure] at inc
    exact fun _ hx => inc (((M.closure (U : Set (Fin n))).toFinite.mem_toFinset).mp hx)
  let full (M : FiniteMatroid n) : FlatP M :=
    ⟨M.E.toFinite.toFinset, by simpa only [Set.Finite.coe_toFinset] using M.ground_isFlat⟩
  let bottom (M : FiniteMatroid n) (h : M.Loopless) : FlatP M := ⟨∅, by
    rw [Finset.coe_empty, Matroid.isFlat_iff_closure_eq, Matroid.closure_empty, h.loops_eq_empty]⟩
  let flatRank (M : FiniteMatroid n) (F : FlatP M) : ℕ :=
    (M.eRk (F.val : Set (Fin n))).toNat
  have flatRank_mono (M : FiniteMatroid n) : Monotone (flatRank M) := by
    intro a b h
    exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr h))
      (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))
  have minor_corank (M : FiniteMatroid n) {a b : FlatP M} (hab : a ≤ b)
      {U : Finset (Fin n)} (hU : U ⊆ b.val \ a.val) :
      rankNat ((M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))) -
          (((M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))).eRk
            (U : Set (Fin n))).toNat =
        flatRank M b - flatRank M (close M (a.val ∪ U)) := by
    let A : Set (Fin n) := a.val
    let B : Set (Fin n) := b.val
    let V : Set (Fin n) := U
    have hAB : A ⊆ B := Finset.coe_subset.mpr hab
    have hV : V ⊆ B \ A := by simpa only [A, B, V, Finset.coe_sdiff] using Finset.coe_subset.mpr hU
    have hAV : A ∪ V ⊆ B := Set.union_subset hAB (hV.trans Set.sdiff_subset)
    have dif : (A ∪ V) \ A = V := by tauto_set
    have topRank := contract_rank_add (M.restrict B) hAB (show B ⊆ (M.restrict B).E from Set.Subset.rfl)
    have subRank := contract_rank_add (M.restrict B) (F := A) (S := A ∪ V) Set.subset_union_left hAV
    rw [dif] at subRank
    rw [M.restrict_eRk_eq hAB, M.restrict_eRk_eq (Set.Subset.rfl : B ⊆ B)] at topRank
    rw [M.restrict_eRk_eq hAB, M.restrict_eRk_eq hAV] at subRank
    change rankNat ((M.restrict B).contract A) - (((M.restrict B).contract A).eRk V).toNat = _
    rw [rankNat, Matroid.eRank_def, Matroid.contract_ground, Matroid.restrict_ground_eq]
    simp only [flatRank, close, Set.Finite.coe_toFinset, Matroid.eRk_closure_eq, Finset.coe_union]
    change _ = (M.eRk B).toNat - (M.eRk (A ∪ V)).toNat
    omega
  have characteristic_interval (M : FiniteMatroid n) {a b : FlatP M} (hab : a ≤ b) :
      characteristic ((M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))) =
        ∑ c ∈ Icc a b, mu (Polynomial ℤ) a c * X ^ (flatRank M b - flatRank M c) := by
    let W (c : FlatP M) : Polynomial ℤ := X ^ (flatRank M b - flatRank M c)
    have eq := closure_weighted_sum (carrier M) (close M) (carrier_order M)
      (close_extensive M) (close_least M) hab W Polynomial.C
    rw [characteristic_eq]
    have hg : (((M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))).E).toFinite.toFinset =
        b.val \ a.val := by
      apply Finset.coe_injective
      simp only [Set.Finite.coe_toFinset, Matroid.contract_ground, Matroid.restrict_ground_eq,
        Finset.coe_sdiff]
    rw [hg]
    simp_rw [change_mu] at eq
    refine Eq.trans ?_ eq
    refine sum_congr rfl fun U hU => ?_
    simp only [map_pow, map_neg, map_one, W, carrier]
    rw [minor_corank M hab (mem_powerset.mp hU)]
  let minorAt (M : FiniteMatroid n) (a b : FlatP M) :=
    (M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))
  have rank_interval (M : FiniteMatroid n) {a b : FlatP M} (hab : a ≤ b) :
      rankNat (minorAt M a b) = flatRank M b - flatRank M a := by
    have h := minor_corank M hab (U := ∅) (empty_subset _)
    have hc : close M a.val = a := by
      apply le_antisymm (close_least M a.val a (Finset.Subset.refl _))
      exact (carrier_order M a _).mpr (close_extensive M a.val a (Finset.Subset.refl _))
    simpa only [Finset.coe_empty, Matroid.eRk_empty, ENat.toNat_zero, Nat.sub_zero,
      union_empty, hc] using h
  have reverse_characteristic_interval (M : FiniteMatroid n) {a b : FlatP M} (hab : a ≤ b) :
      reverseAt (rankNat (minorAt M a b)) (characteristic (minorAt M a b)) =
        ∑ c ∈ Icc a b, mu (Polynomial ℤ) a c * X ^ (flatRank M c - flatRank M a) := by
    rw [rank_interval M hab, characteristic_interval M hab]
    let r := flatRank M b - flatRank M a
    let d (c : FlatP M) := flatRank M c - flatRank M a
    have bounds (c : FlatP M) (hc : c ∈ Icc a b) :=
      And.intro (flatRank_mono M (mem_Icc.mp hc).1) (flatRank_mono M (mem_Icc.mp hc).2)
    have hd (c : FlatP M) (hc : c ∈ Icc a b) : d c ≤ r :=
      Nat.sub_le_sub_right (bounds c hc).2 _
    have eq := reverse_sum_C (Icc a b) r d (fun c => mu ℤ a c) hd
    simp_rw [change_mu] at eq
    refine Eq.trans ?_ eq
    congr 1
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨low, high⟩ := bounds c hc
    dsimp [r, d]
    rw [show flatRank M b - flatRank M a - (flatRank M c - flatRank M a) =
      flatRank M b - flatRank M c by omega]
  have bottom_le_flat (M : FiniteMatroid n) (hm : M.Loopless) (c : FlatP M) : bottom M hm ≤ c :=
    empty_subset _
  have flat_le_full (M : FiniteMatroid n) (c : FlatP M) : c ≤ full M := by
    intro x hx
    exact M.E.toFinite.mem_toFinset.mpr (c.property.subset_ground hx)
  have restrict_flat (M : FiniteMatroid n) (b : FlatP M) (S : Set (Fin n)) :
      (M.restrict (b.val : Set (Fin n))).IsFlat S ↔ M.IsFlat S ∧ S ⊆ (b.val : Set (Fin n)) := by
    have closure (hs : S ⊆ (b.val : Set (Fin n))) :
        (M.restrict (b.val : Set (Fin n))).closure S = M.closure S := by
      rw [M.restrict_closure_eq hs b.property.subset_ground, Set.inter_eq_self_of_subset_left]
      simpa only [b.property.closure] using M.closure_subset_closure hs
    constructor
    · intro h
      have hs := h.subset_ground
      exact ⟨Matroid.isFlat_iff_closure_eq.mpr ((closure hs).symm.trans h.closure),hs⟩
    · rintro ⟨h, hs⟩
      exact Matroid.isFlat_iff_closure_eq.mpr ((closure hs).trans h.closure)
  have sum_restrict_flats (M : FiniteMatroid n)
      (hM : M.Loopless) (b : FlatP M) (f : Finset (Fin n) → Polynomial ℤ) :
      (∑ F ∈ flats (M.restrict (b.val : Set (Fin n))), f F) =
        ∑ c ∈ Icc (bottom M hM) b, f c.val := by
    refine sum_bij' (fun F hF => (⟨F, ((restrict_flat M b _).mp (mem_flats.mp hF)).1⟩ : FlatP M))
      (fun c _ => c.val) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro F hF
      exact mem_Icc.mpr ⟨bottom_le_flat M hM _, Finset.coe_subset.mp
        (((restrict_flat M b _).mp (mem_flats.mp hF)).2)⟩
    · intro c hc
      exact mem_flats.mpr ((restrict_flat M b _).mpr ⟨c.property, Finset.coe_subset.mpr (mem_Icc.mp hc).2⟩)
  let chi (M : FiniteMatroid n) (a b : FlatP M) :=
    characteristic (minorAt M a b)
  have rank_strict (M : FiniteMatroid n) : StrictMono (flatRank M) := by
    intro a b hab
    by_contra! bad
    have nc (F : FlatP M) : ((flatRank M F : ℕ) : ℕ∞) = M.eRk (F.val : Set (Fin n)) :=
      ENat.natCast_toNat (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))
    have leq : M.eRk (b.val : Set (Fin n)) ≤ M.eRk (a.val : Set (Fin n)) := by
      rw [← nc b, ← nc a]
      exact_mod_cast bad
    have eq := (M.isRkFinite_of_finite (a.val : Set (Fin n)).toFinite).closure_eq_closure_of_subset_of_eRk_ge_eRk
      (Finset.coe_subset.mpr hab.le) leq
    rw [a.property.closure, b.property.closure] at eq
    exact hab.ne (Subtype.ext (Finset.coe_injective eq))
  have chi_zero (M : FiniteMatroid n) {a b : FlatP M} (hab : a ≤ b) :
      (chi M a b).coeff 0 = mu ℤ a b := by
    change (characteristic ((M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n)))).coeff 0 = _
    rw [characteristic_interval M hab]
    simp_rw [← change_mu Polynomial.C]
    rw [finsetSum_coeff, sum_eq_single b]
    · simp
    · intro c hc hne
      have hlt := rank_strict M (lt_of_le_of_ne (mem_Icc.mp hc).2 hne)
      simp [coeff_X_pow, show 0 ≠ flatRank M b - flatRank M c by omega]
    · intro hn
      exact False.elim (hn (mem_Icc.mpr ⟨hab, le_rfl⟩))
  exact ⟨bottom M₀ h₀, full M₀, rfl, rfl, bottom_le_flat M₀ h₀, flat_le_full M₀, rank_strict M₀,
    fun _ _ h => rank_interval M₀ h, fun _ _ h => chi_zero M₀ h,
    fun _ _ h => reverse_characteristic_interval M₀ h, sum_restrict_flats M₀ h₀⟩

/-! ## The inverse Z-polynomial on the flat lattice -/

theorem flat_row_pal {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [DecidableLE P]
    (r : P → ℕ) (mono : Monotone r) (o b : P)
    (p : P → Polynomial ℤ) (deg : ∀ c, (p c).natDegree ≤ r c)
    (recurs : ∀ c, reverseAt (r c) (p c) =
      ∑ u ∈ Icc o c, p u * (∑ v ∈ Icc u c, mu (Polynomial ℤ) u v *
        X ^ (r v - r u))) :
    reverseAt (r b) (∑ c ∈ Icc o b, p c * (mu (Polynomial ℤ) c b *
      X^(r b - r c))) =
      ∑ c ∈ Icc o b, p c * (mu (Polynomial ℤ) c b * X^(r b-r c)) := by
  rw [reverse_sum]
  refine Eq.trans ?_ (weighted_mobius_row X (r) p o b)
  refine sum_congr rfl fun c hc => ?_
  have cb := (mem_Icc.mp hc).2
  let d := r b - r c
  have he : r c + d = r b := by
    dsimp only [d]
    have lt := mono cb
    omega
  have db : (mu (Polynomial ℤ) c b * X^d).natDegree ≤ d := by
    rw [← change_mu Polynomial.C]
    exact natDegree_C_mul_X_pow_le _ _
  have e := reverse_product (deg c) db
  rw [he, recurs] at e
  have m : reverseAt d (mu (Polynomial ℤ) c b * X^d) = mu (Polynomial ℤ) c b := by
    rw [← change_mu Polynomial.C]
    exact reverse_monomial d _
  rw [m] at e
  exact e

theorem family_flat_formula (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hm : M.Loopless) :
    let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
    let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
    let p (c : P) := (-1 : Polynomial ℤ)^r c * Q (M.restrict (c.val : Set (Fin n)))
    ∃ o b : P, o.val = ∅ ∧ b.val = M.E.toFinite.toFinset ∧
      (∀ c, o ≤ c) ∧ (∀ c, c ≤ b) ∧ StrictMono r ∧
      (∀ c, (p c).natDegree ≤ r c) ∧
      (∀ c, reverseAt (r c) (p c) = ∑ u ∈ Icc o c, p u *
        (∑ w ∈ Icc u c, mu (Polynomial ℤ) u w * X^(r w-r u))) ∧
      (inverseZ Q M = (-1 : Polynomial ℤ)^rankNat M *
        (∑ c ∈ Icc o b, p c * (mu (Polynomial ℤ) c b * X^(r b-r c)))) := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  let p (c : P) := (-1 : Polynomial ℤ)^r c * Q (M.restrict (c.val : Set (Fin n)))
  let N (a b : P) := (M.restrict (b.val : Set (Fin n))).contract (a.val : Set (Fin n))
  obtain ⟨o,b,ho,hb,lo,hi,strict,ranks,chi0,reversed,sums⟩ := flat_calculus M hm
  refine ⟨o,b,ho,hb,lo,hi,strict,?_,?_,?_⟩
  · intro c
    let L := M.restrict (c.val : Set (Fin n))
    have : M.Loopless := hm
    have lp : L.Loopless := (M.restrict_isRestriction _ c.property.subset_ground).loopless
    have q : (Q L).natDegree ≤ rankNat L := by
      rcases Nat.eq_zero_or_pos (rankNat L) with hz | hp
      · rw [(hQ L lp).1 hz, natDegree_one]
        omega
      · have h := (hQ L lp).2.1 hp
        omega
    have bs := natDegree_C_mul_le ((-1 : ℤ)^rankNat L) (Q L)
    simp only [map_pow, map_neg, map_one] at bs
    exact bs.trans q
  · intro c
    let L := M.restrict (c.val : Set (Fin n))
    have : M.Loopless := hm
    have lp : L.Loopless := (M.restrict_isRestriction _ c.property.subset_ground).loopless
    change reverseAt (rankNat L) ((-1 : Polynomial ℤ)^rankNat L * Q L) = _
    rw [reverse_sign, recurrence hQ L lp, sums c]
    refine sum_congr rfl fun u hu => ?_
    have uc := (mem_Icc.mp hu).2
    have sub : (u.val : Set (Fin n)) ⊆ (c.val : Set (Fin n)) := Finset.coe_subset.mpr uc
    change (-1 : Polynomial ℤ)^rankNat ((M.restrict (c.val : Set (Fin n))).restrict (u.val : Set (Fin n))) *
        Q ((M.restrict (c.val : Set (Fin n))).restrict (u.val : Set (Fin n))) *
        reverseAt (rankNat (N u c)) (characteristic (N u c)) = _
    rw [M.restrict_restrict_eq sub, reversed u c uc]
    rfl
  · have ground : M.restrict (b.val : Set (Fin n)) = M := by
      rw [hb, Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self]
    have allsum (f : Finset (Fin n) → Polynomial ℤ) :
        (∑ F ∈ flats M, f F) = ∑ c ∈ Icc o b, f c.val := by
      have eq := sums b f
      rwa [ground] at eq
    rw [inverseZ_of_loopless Q hm, allsum]
    congr 1
    refine sum_congr rfl fun c hc => ?_
    have cb := hi c
    have mc : N c b = M.contract (c.val : Set (Fin n)) := by dsimp only [N]; rw [ground]
    change p c * X^(rankNat (M.contract (c.val : Set (Fin n)))) *
      C ((characteristic (M.contract (c.val : Set (Fin n)))).coeff 0) =
      p c * (mu (Polynomial ℤ) c b * X^(r b-r c))
    rw [← mc, ranks c b cb, chi0 c b cb, change_mu]
    ring

theorem inverseZ_palindromic (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hm : M.Loopless) : reverseAt (rankNat M) (inverseZ Q M) = inverseZ Q M := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  let p (c : P) := (-1 : Polynomial ℤ)^r c * Q (M.restrict (c.val : Set (Fin n)))
  obtain ⟨o,b,_,hb,_,_,strict,deg,recurs,form⟩ := family_flat_formula Q hQ M hm
  have rankB : r b = rankNat M := by simp [r, hb, rankNat]
  have eq := flat_row_pal r strict.monotone o b p deg recurs
  change inverseZ Q M = (-1 : Polynomial ℤ)^rankNat M *
    (∑ c ∈ Icc o b, p c * (mu (Polynomial ℤ) c b * X^(r b-r c))) at form
  rw [rankB] at eq
  rw [form, reverse_sign, rankB, eq]

/-! ## Rank-two intervals -/

theorem cover_mu {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (r : P → ℕ) (strict : StrictMono r) {a b : P} (hab : a ≤ b) (hr : r b = r a + 1) :
    mu ℤ a b = -1 := by
  have ne : a ≠ b := by intro h; subst b; omega
  have single : Ico a b = {a} := by
    ext c
    rw [mem_Ico, mem_singleton]
    constructor
    · rintro ⟨low,high⟩
      by_contra h
      have l := strict (lt_of_le_of_ne low (Ne.symm h))
      have h' := strict high
      omega
    · rintro rfl
      exact ⟨le_rfl,lt_of_le_of_ne hab ne⟩
  rw [mu_eq_neg_sum_Ico_of_ne ne, single, sum_singleton, mu_self]

theorem rank_two_intervals {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (r : P → ℕ) (strict : StrictMono r) (a b : P) (hab : a ≤ b) {base : ℕ} (ha : r a=base) (hb : r b=base+2) :
    let T := (Icc a b).filter (fun c => r c = base+1)
    Icc a b = insert a (insert b T) ∧ a ∉ insert b T ∧ b ∉ T ∧
      mu ℤ a b = (T.card : ℤ)-1 ∧
      (∀ c ∈ T, mu ℤ c b = -1 ∧ mu ℤ a c = -1) := by
  let T := (Icc a b).filter (fun c => r c = base+1)
  have ne : a ≠ b := by intro h; rw [h, hb] at ha; omega
  have ha' : a ∉ insert b T := by simp [T, ne, ha]
  have hb' : b ∉ T := by simp [T, hb]
  have parts : Icc a b = insert a (insert b T) := by
    ext c
    simp only [T, mem_insert, mem_filter, mem_Icc]
    constructor
    · rintro ⟨lo,hi⟩
      by_cases ac : c=a
      · exact Or.inl ac
      by_cases bc : c=b
      · exact Or.inr (Or.inl bc)
      have l := strict (lt_of_le_of_ne lo (Ne.symm ac))
      have u := strict (lt_of_le_of_ne hi bc)
      exact Or.inr (Or.inr ⟨⟨lo,hi⟩,by omega⟩)
    · rintro (rfl|rfl|⟨h,_⟩)
      · exact ⟨le_rfl,hab⟩
      · exact ⟨hab,le_rfl⟩
      · exact h
  have covers (c : P) (hc : c ∈ T) : mu ℤ c b = -1 ∧ mu ℤ a c = -1 := by
    obtain ⟨interval, rank⟩ := mem_filter.mp hc
    exact ⟨cover_mu r strict (mem_Icc.mp interval).2 (by omega),
      cover_mu r strict (mem_Icc.mp interval).1 (by omega)⟩
  refine ⟨parts, ha', hb', ?_, covers⟩
  have eq := sum_Icc_mu_right (𝕜 := ℤ) a b
  rw [parts, sum_insert ha', sum_insert hb', mu_self, if_neg ne] at eq
  have total : (∑ c ∈ T, mu ℤ a c) = -(T.card : ℤ) := by
    calc
      _ = ∑ _c ∈ T, (-1 : ℤ) := sum_congr rfl fun c hc => (covers c hc).2
      _ = _ := by simp
  change mu ℤ a b = (T.card : ℤ)-1
  rw [total] at eq
  omega

/-! ## Points in a nontrivial interval -/

theorem two_flat_successors (M : FiniteMatroid n)
    (a b : {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}) (ab : a ≤ b)
    (gap : (M.eRk (a.val : Set (Fin n))).toNat + 2 ≤ (M.eRk (b.val : Set (Fin n))).toNat) :
    2 ≤ ((Icc a b).filter fun c => (M.eRk (c.val : Set (Fin n))).toNat =
      (M.eRk (a.val : Set (Fin n))).toNat + 1).card := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  change r a + 2 ≤ r b at gap
  have mono : Monotone r := by
    intro c d cd
    exact ENat.toNat_le_toNat (M.eRk_mono (Finset.coe_subset.mpr cd))
      (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _)))
  have extend (x : Fin n) (hxb : x ∈ b.val) (hxa : x ∉ a.val) :
      ∃ c : P, a ≤ c ∧ c ≤ b ∧ r c = r a + 1 ∧ x ∈ c.val := by
    let S := insert x (a.val : Set (Fin n))
    have sub : S ⊆ (b.val : Set (Fin n)) := Set.insert_subset hxb (Finset.coe_subset.mpr ab)
    have upper := M.closure_subset_closure sub
    rw [b.property.closure] at upper
    have ext := M.subset_closure S (sub.trans b.property.subset_ground)
    have flat : M.IsFlat ((M.closure S).toFinite.toFinset : Set (Fin n)) := by
      rw [Set.Finite.coe_toFinset]
      exact M.isFlat_closure _
    let c : P := ⟨(M.closure S).toFinite.toFinset, flat⟩
    have coe : (c.val : Set (Fin n)) = M.closure S := (M.closure S).toFinite.coe_toFinset
    have low : (a.val : Set (Fin n)) ⊆ (c.val : Set (Fin n)) := by
      rw [coe]
      exact (Set.subset_insert _ _).trans ext
    have up : (c.val : Set (Fin n)) ⊆ (b.val : Set (Fin n)) := by rwa [coe]
    have xc : x ∈ c.val := by
      change x ∈ (c.val : Set (Fin n))
      rw [coe]
      exact ext (Set.mem_insert x _)
    refine ⟨c, Finset.coe_subset.mp low, Finset.coe_subset.mp up, ?_, xc⟩
    have out : x ∈ M.E \ M.closure (a.val : Set (Fin n)) := by
      rw [a.property.closure]
      exact ⟨b.property.subset_ground hxb,hxa⟩
    simp only [r, coe, Matroid.eRk_closure_eq]
    rw [show S = insert x (a.val : Set (Fin n)) from rfl, Matroid.eRk_insert_eq_add_one out,
      ENat.toNat_add (Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite _))) (by simp),
      ENat.toNat_one]
  have outside (c : P) (small : r c < r b) : ∃ x, x ∈ b.val ∧ x ∉ c.val := by
    by_contra! h
    have cb : b ≤ c := h
    exact (Nat.not_le_of_gt small) (mono cb)
  obtain ⟨x,hxb,hxa⟩ := outside a (by omega)
  obtain ⟨c,ac,cb,rc,_⟩ := extend x hxb hxa
  obtain ⟨y,hyb,hyc⟩ := outside c (by omega)
  obtain ⟨d,ad,db,rd,hyd⟩ := extend y hyb (fun h => hyc (ac h))
  have ne : c ≠ d := by rintro rfl; exact hyc hyd
  exact one_lt_card.mpr ⟨c, mem_filter.mpr ⟨mem_Icc.mpr ⟨ac,cb⟩,rc⟩,
    d, mem_filter.mpr ⟨mem_Icc.mpr ⟨ad,db⟩,rd⟩,ne⟩

/-! ## The rank-two polynomial -/

theorem inverseZ_rank_two (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hm : M.Loopless) (hr : rankNat M = 2) :
    ∃ m : ℕ, 2 ≤ m ∧ inverseZ Q M =
      C ((m : ℤ)-1) + C (m : ℤ)*X + C ((m : ℤ)-1)*X^2 := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  let p (c : P) := (-1 : Polynomial ℤ)^r c * Q (M.restrict (c.val : Set (Fin n)))
  obtain ⟨o,b,ho,hb,low,upper,strict,_,_,form⟩ := family_flat_formula Q hQ M hm
  have ro : r o = 0 := by simp [r, ho]
  have rb : r b = 2 := by simpa [r, hb, rankNat] using hr
  let T := (Icc o b).filter (fun c => r c = 1)
  obtain ⟨parts, onot, bnot, mob, covers⟩ := rank_two_intervals r strict o b (low b) ro rb
  change Icc o b = insert o (insert b T) at parts
  change mu ℤ o b = (T.card : ℤ)-1 at mob
  have card : 2 ≤ T.card := by
    have raw := two_flat_successors M o b (low b) (show r o+2 ≤ r b by omega)
    change 2 ≤ ((Icc o b).filter (fun c => r c = r o+1)).card at raw
    simpa only [ro, Nat.zero_add, T] using raw
  refine ⟨T.card,card,?_⟩
  let f (c : P) := p c * (mu (Polynomial ℤ) c b * X^(r b-r c))
  have po : p o = 1 := by
    simp only [p, ro, pow_zero, one_mul, ho, Finset.coe_empty, Matroid.restrict_empty,
      (hQ _ emptyOn_loopless).1 rankNat_emptyOn]
  have pb : p b = Q M := by
    simp only [p, rb, hb, Set.Finite.coe_toFinset, Matroid.restrict_ground_eq_self]
    ring
  have qc : Q M = C ((Q M).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    have bd := (hQ M hm).2.1 (show 0 < rankNat M by omega)
    omega
  have fo : f o = C ((T.card : ℤ)-1)*X^2 := by
    dsimp only [f]
    rw [po, rb, ro, Nat.sub_zero, ← change_mu Polynomial.C, mob, one_mul]
  have fb : f b = C ((Q M).coeff 0) := by
    simp only [f, pb, Nat.sub_self, mu_self, pow_zero, mul_one]
    exact qc
  have atom (c : P) (hc : c ∈ T) : f c = X := by
    have rc := (mem_filter.mp hc).2
    change r c = 1 at rc
    let L := M.restrict (c.val : Set (Fin n))
    have : M.Loopless := hm
    have hl : L.Loopless := (M.restrict_isRestriction _ c.property.subset_ground).loopless
    have q1 : Q L = 1 := inverseKL_of_rank_one hQ hl rc
    change ((-1 : Polynomial ℤ)^r c * Q L) * (mu (Polynomial ℤ) c b * X^(r b-r c)) = X
    rw [rc, q1, rb, ← change_mu Polynomial.C, (covers c hc).1]
    norm_num
  have sumT : (∑ c ∈ T, f c) = C (T.card : ℤ)*X := by
    calc
      _ = ∑ _c ∈ T, (X : Polynomial ℤ) := sum_congr rfl atom
      _ = _ := by simp [nsmul_eq_mul]
  have shape : inverseZ Q M = C ((Q M).coeff 0) + C (T.card : ℤ)*X + C ((T.card : ℤ)-1)*X^2 := by
    change inverseZ Q M = (-1 : Polynomial ℤ)^rankNat M * ∑ c ∈ Icc o b, f c at form
    rw [hr, parts, sum_insert onot, sum_insert bnot, fo, fb, sumT] at form
    rw [form]
    ring
  have edges := congrArg (fun g : Polynomial ℤ => g.coeff 0) (inverseZ_palindromic Q hQ M hm)
  change (reverseAt (rankNat M) (inverseZ Q M)).coeff 0 = _ at edges
  rw [coeff_reverseAt, hr, if_pos (by decide), Nat.sub_zero, shape] at edges
  simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] at edges
  norm_num at edges
  rw [shape, ← edges]

/-! ## Rank-three incidences -/

theorem rank_three_counts {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    (r : P → ℕ) (strict : StrictMono r) (o b : P) (low : ∀ c, o ≤ c) (up : ∀ c, c ≤ b)
    (ro : r o = 0) (rb : r b = 3)
    (step : ∀ c d : P, c ≤ d → r c+2 ≤ r d →
      2 ≤ ((Icc c d).filter fun v => r v = r c+1).card) :
    let A := (Icc o b).filter (fun c => r c=1)
    let L := (Icc o b).filter (fun c => r c=2)
    let B := ∑ c ∈ A, mu ℤ c b
    0 < -(mu ℤ o b) ∧ -(mu ℤ o b) ≤ B ∧ B - (-(mu ℤ o b)) = (L.card : ℤ)-1 := by
  let A := (Icc o b).filter (fun c => r c=1)
  let L := (Icc o b).filter (fun c => r c=2)
  let T (c : P) := (Icc c b).filter (fun v => r v=2)
  let U (d : P) := (Icc o d).filter (fun v => r v=1)
  let I := ∑ c ∈ A, (T c).card
  have tr (c : P) : T c = L.filter (fun d => c ≤ d) := by
    ext d
    simp only [T,L,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨⟨low _,h.1.2⟩,h.2⟩,h.1.1⟩, fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  have ur (d : P) : U d = A.filter (fun c => c ≤ d) := by
    ext c
    simp only [U,A,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨⟨h.1.1,up _⟩,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
  have count : I = ∑ d ∈ L, (U d).card := by
    calc
      _ = ∑ c ∈ A, ∑ d ∈ L, if c ≤ d then 1 else 0 := by
        refine sum_congr rfl fun c _ => ?_
        rw [tr]
        simp
      _ = ∑ d ∈ L, ∑ c ∈ A, if c ≤ d then 1 else 0 := sum_comm
      _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        rw [ur]
        simp
  have twoT (c : P) (hc : c ∈ A) : 2 ≤ (T c).card := by
    have rc : r c = 1 := (mem_filter.mp hc).2
    simpa only [rc, Nat.reduceAdd, T] using step c b (up c) (by omega)
  have twoU (d : P) (hd : d ∈ L) : 2 ≤ (U d).card := by
    have rd : r d = 2 := (mem_filter.mp hd).2
    simpa only [ro, Nat.reduceAdd, U] using step o d (low d) (by omega)
  have ia : 2*A.card ≤ I := by
    calc
      _ = ∑ _c ∈ A, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum twoT
  have il : 2*L.card ≤ I := by
    rw [count]
    calc
      _ = ∑ _d ∈ L, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum twoU
  have ac : 2 ≤ A.card := by
    simpa only [ro, Nat.reduceAdd, A] using step o b (low b) (by omega)
  have lc : 0 < L.card := by
    by_contra! h
    have nil : L = ∅ := card_eq_zero.mp (by omega)
    rw [nil] at count
    simp only [sum_empty] at count
    omega
  have mup (c : P) (hc : c ∈ A) : mu ℤ c b = ((T c).card : ℤ)-1 := by
    have rc : r c = 1 := (mem_filter.mp hc).2
    exact (rank_two_intervals r strict c b (up c) rc (by omega)).2.2.2.1
  have muline (d : P) (hd : d ∈ L) : mu ℤ o d = ((U d).card : ℤ)-1 := by
    have rd : r d = 2 := (mem_filter.mp hd).2
    exact (rank_two_intervals r strict o d (low d) ro (by omega)).2.2.2.1
  have totalT : (∑ c ∈ A, mu ℤ c b) = (I : ℤ) - (A.card : ℤ) := by
    rw [sum_congr rfl mup, Finset.sum_sub_distrib]
    simp [I]
  have totalU : (∑ d ∈ L, mu ℤ o d) = (I : ℤ) - (L.card : ℤ) := by
    rw [sum_congr rfl muline, Finset.sum_sub_distrib, count]
    simp
  have totalA : (∑ c ∈ A, mu ℤ o c) = -(A.card : ℤ) := by
    calc
      _ = ∑ _c ∈ A, (-1 : ℤ) := by
        refine sum_congr rfl fun c hc => cover_mu r strict (low c) ?_
        have rc : r c=1 := (mem_filter.mp hc).2
        omega
      _ = _ := by simp
  have ob : o ≠ b := by intro e; rw [e, rb] at ro; omega
  have onot : o ∉ insert b (A ∪ L) := by simp [A,L,ro,ob]
  have bnot : b ∉ A ∪ L := by simp [A,L,rb]
  have dis : Disjoint A L := disjoint_left.mpr fun c hc hd => by
    have h1 : r c=1 := (mem_filter.mp hc).2
    have h2 : r c=2 := (mem_filter.mp hd).2
    omega
  have parts : Icc o b = insert o (insert b (A ∪ L)) := by
    ext c
    simp only [A,L,mem_insert,mem_union,mem_filter,mem_Icc,low,up,true_and,and_true]
    by_cases oc : c=o
    · simp [oc]
    by_cases bc : c=b
    · simp [bc]
    have h1 := strict (lt_of_le_of_ne (low c) (Ne.symm oc))
    have h2 := strict (lt_of_le_of_ne (up c) bc)
    have either : r c=1 ∨ r c=2 := by omega
    simp [oc,bc,either]
  have total := sum_Icc_mu_right (𝕜 := ℤ) o b
  rw [parts, sum_insert onot, sum_insert bnot, sum_union dis, totalU, totalA, mu_self, if_neg ob] at total
  change 0 < -(mu ℤ o b) ∧ -(mu ℤ o b) ≤ ∑ c ∈ A, mu ℤ c b ∧
    (∑ c ∈ A, mu ℤ c b) - (-(mu ℤ o b)) = (L.card : ℤ)-1
  rw [totalT]
  omega

/-! ## The rank-three polynomial -/

theorem inverseZ_rank_three (Q : FiniteMatroid n → Polynomial ℤ) (hQ : IsInverseKLFamily Q)
    (M : FiniteMatroid n) (hm : M.Loopless) (hr : rankNat M = 3) :
    ∃ u v : ℤ, 0 < u ∧ u ≤ v ∧ inverseZ Q M = C u + C v*X + C v*X^2 + C u*X^3 := by
  let P := {F : Finset (Fin n) // M.IsFlat (F : Set (Fin n))}
  let r (c : P) := (M.eRk (c.val : Set (Fin n))).toNat
  let p (c : P) := (-1 : Polynomial ℤ)^r c * Q (M.restrict (c.val : Set (Fin n)))
  obtain ⟨o,b,ho,hb,low,up,strict,_,_,form⟩ := family_flat_formula Q hQ M hm
  change StrictMono r at strict
  have ro : r o = 0 := by simp [r, ho]
  have rb : r b = 3 := by simpa [r, hb, rankNat] using hr
  let A := (Icc o b).filter (fun c => r c = 1)
  let v := ∑ c ∈ A, mu ℤ c b
  obtain ⟨pos,order,_⟩ := rank_three_counts r strict o b low up ro rb (two_flat_successors M)
  refine ⟨-(mu ℤ o b),v,pos,order,?_⟩
  let f (c : P) := p c * (C (mu ℤ c b) * X^(r b-r c))
  have shape : inverseZ Q M = -(∑ c ∈ Icc o b, f c) := by
    simp_rw [← change_mu Polynomial.C] at form
    change inverseZ Q M = (-1 : Polynomial ℤ)^rankNat M * ∑ c ∈ Icc o b, f c at form
    rw [form, hr]
    ring
  have fo : f o = C (mu ℤ o b)*X^3 := by
    simp only [f, p, ro, rb, pow_zero, one_mul, Nat.sub_zero, ho, Finset.coe_empty,
      Matroid.restrict_empty, (hQ _ emptyOn_loopless).1 rankNat_emptyOn]
  have lp (c : P) : (M.restrict (c.val : Set (Fin n))).Loopless := by
    have : M.Loopless := hm
    exact (M.restrict_isRestriction _ c.property.subset_ground).loopless
  have atom (c : P) (rc : r c = 1) : f c = -(C (mu ℤ c b)*X^2) := by
    have q1 : Q (M.restrict (c.val : Set (Fin n))) = 1 := inverseKL_of_rank_one hQ (lp c) rc
    simp only [f, p, rc, rb, q1, pow_one, mul_one, neg_one_mul, Nat.reduceSub]
  have small (c : P) (rc : 2 ≤ r c) : (f c).natDegree < 2 := by
    let R := M.restrict (c.val : Set (Fin n))
    have rr : rankNat R = r c := rfl
    have qp : 2*(Q R).natDegree < r c := (hQ R (lp c)).2.1 (by change 0 < r c; omega)
    have m := natDegree_C_mul_le ((-1 : ℤ)^r c) (Q R)
    simp only [map_pow, map_neg, map_one] at m
    change (p c).natDegree ≤ (Q R).natDegree at m
    have cb : r c ≤ r b := strict.monotone (up c)
    have mon := natDegree_C_mul_X_pow_le (mu ℤ c b) (r b-r c)
    have mult : (f c).natDegree ≤ (p c).natDegree + (C (mu ℤ c b) * X^(r b-r c)).natDegree :=
      natDegree_mul_le
    rw [rb] at mon mult cb
    omega
  have topcoef : (inverseZ Q M).coeff 3 = -(mu ℤ o b) := by
    rw [shape, coeff_neg, finsetSum_coeff, sum_eq_single o]
    · rw [fo, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro c _ hne
      have gt : r o < r c := strict (lt_of_le_of_ne (low c) (Ne.symm hne))
      by_cases rc : r c=1
      · rw [atom c rc]
        simp only [coeff_neg, coeff_C_mul, coeff_X_pow]
        norm_num
      · exact coeff_eq_zero_of_natDegree_lt (by have h := small c (by omega); omega)
    · intro h
      exact False.elim (h (mem_Icc.mpr ⟨le_rfl,up o⟩))
  have midcoef : (inverseZ Q M).coeff 2 = v := by
    rw [shape, coeff_neg, finsetSum_coeff]
    have subs : (∑ c ∈ A, (f c).coeff 2) = ∑ c ∈ Icc o b, (f c).coeff 2 := by
      refine sum_subset (filter_subset _ _) fun c hc hcA => ?_
      by_cases same : c = o
      · rw [same, fo, coeff_C_mul, coeff_X_pow, if_neg (by decide), mul_zero]
      · have gt : r o < r c := strict (lt_of_le_of_ne (low c) (Ne.symm same))
        have nr : r c ≠ 1 := fun e => hcA (mem_filter.mpr ⟨hc,e⟩)
        exact coeff_eq_zero_of_natDegree_lt (small c (by omega))
    rw [← subs, ← sum_neg_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [atom c (mem_filter.mp hc).2, coeff_neg, coeff_C_mul, coeff_X_pow_self, mul_one, neg_neg]
  have pal := inverseZ_palindromic Q hQ M hm
  rw [hr] at pal
  have symm (j : ℕ) (hj : j ≤ 3) : (inverseZ Q M).coeff (3-j) = (inverseZ Q M).coeff j := by
    have e := congrArg (fun g : Polynomial ℤ => g.coeff j) pal
    simpa only [coeff_reverseAt, if_pos hj] using e
  have c0 : (inverseZ Q M).coeff 0 = -(mu ℤ o b) := (symm 0 (by decide)).symm.trans topcoef
  have c1 : (inverseZ Q M).coeff 1 = v := (symm 1 (by decide)).symm.trans midcoef
  ext j
  by_cases hj : j ≤ 3
  · interval_cases j <;>
      simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, c0, c1, midcoef, topcoef] <;>
      norm_num
  · have e := congrArg (fun g : Polynomial ℤ => g.coeff j) pal
    have above : (inverseZ Q M).coeff j = 0 := by simpa only [coeff_reverseAt, if_neg hj] using e.symm
    rw [above]
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X]
    simp [show j ≠ 0 by omega, show 1 ≠ j by omega, show j ≠ 2 by omega, show j ≠ 3 by omega]

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2507_01332_R1.H2 := by
  intro four curve supp n Q hQ M hm hr
  let Y := inverseZ Q M
  have symm : reverseAt (rankNat M) Y = Y := inverseZ_palindromic Q hQ M hm
  by_cases high : 5 ≤ rankNat M
  · exact lower_half symm (curve n Q hQ M hm high) (supp n Q hQ M hm high)
  by_cases h4 : rankNat M = 4
  · obtain ⟨pos, mid, diff⟩ := four n Q hQ M hm h4
    change 0 < Y.coeff 0 at pos
    change Y.coeff 1 ≤ Y.coeff 2 at mid
    change Y.coeff 2-Y.coeff 1 ≤ Y.coeff 1-Y.coeff 0 at diff
    have bpos : 0 < Y.coeff 1 := by omega
    have cpos : 0 < Y.coeff 2 := by omega
    have c3 : Y.coeff 3 = Y.coeff 1 := by
      have eq := congrArg (fun g : Polynomial ℤ => g.coeff 1) symm
      change (reverseAt (rankNat M) Y).coeff 1 = Y.coeff 1 at eq
      rw [h4, coeff_reverseAt, if_pos (by decide)] at eq
      exact eq
    apply lower_half symm
    · intro i hc
      obtain rfl | rfl : i=0 ∨ i=1 := by omega
      · change Y.coeff 0 * Y.coeff 2 ≤ (Y.coeff 1)^2
        nlinarith [sq_nonneg (Y.coeff 1-Y.coeff 0),
          mul_nonneg pos.le (sub_nonneg.mpr diff)]
      · change Y.coeff 1 * Y.coeff 3 ≤ (Y.coeff 2)^2
        rw [c3, pow_two]
        exact mul_self_le_mul_self bpos.le mid
    · intro i j ij hj _
      obtain rfl | rfl : j=1 ∨ j=2 := by omega
      · exact ne_of_gt bpos
      · exact ne_of_gt cpos
  have lowCoeffs : Y.coeff 0 * Y.coeff 2 ≤ (Y.coeff 1)^2 ∧ Y.coeff 1 ≠ 0 := by
    obtain rk | rk : rankNat M=2 ∨ rankNat M=3 := by omega
    · obtain ⟨m,m2,shape⟩ := inverseZ_rank_two Q hQ M hm rk
      have m2' : (2 : ℤ) ≤ m := by exact_mod_cast m2
      change Y = _ at shape
      rw [shape]
      constructor <;> simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] <;>
        norm_num <;> nlinarith
    · obtain ⟨u,v,upos,uv,shape⟩ := inverseZ_rank_three Q hQ M hm rk
      have order := mul_nonneg (sub_nonneg.mpr uv) (show 0 ≤ v by omega)
      change Y = _ at shape
      rw [shape]
      constructor <;> simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X] <;>
        norm_num <;> nlinarith
  apply lower_half symm
  · intro i hi
    obtain rfl : i=0 := by omega
    exact lowCoeffs.1
  · intro i j ij hj _
    obtain rfl : j=1 := by omega
    exact lowCoeffs.2

end OMA.R_arxiv_2507_01332_R1_H2_R1
