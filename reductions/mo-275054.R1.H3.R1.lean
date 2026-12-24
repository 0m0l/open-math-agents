import OMAReductions.R_mo_275054_R1

-- Reduction mo-275054.R1.H3.R1 of step mo-275054.R1.H3
-- Credit: @yxchen-leo
-- Model: gpt-6.3-astra

/-!
# Element-order density via the prime divisors of the group order

Use an induction along minimal normal subgroups and a finite Euler product.
For the history of prime-divisor bounds see A. Moretó, On the number of
different prime divisors of element orders. The present reduction does not
require a conjectural sharp bound for products of simple groups.
-/

namespace OMA.R_mo_275054_R1_H3_R1

open OMA.S_mo_275054
open Finset Filter
open scoped Topology

/-- A bound on prime support in the solvable case, uniform in the order cap. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 < n →
    ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → (∀ g : G, orderOf g ≤ n) →
      ((Nat.card G).primeFactors.card : ℝ) ≤ C * Real.log n

/-- The corresponding quadratic logarithmic bound for simple groups. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 < n →
    ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → (∀ g : G, orderOf g ≤ n) →
      ((Nat.card G).primeFactors.card : ℝ) ≤ C * (Real.log n) ^ 2

section Euler

open Real

private theorem pow_flip (m a : ℕ) (s : ℝ) :
    ((↑(m ^ a) : ℝ) ^ (-s)) = ((m : ℝ) ^ (-s)) ^ a := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (a : ℝ),
    Real.rpow_mul_natCast (by positivity)]

private theorem prime_small {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)

private theorem pow_sum {s : ℝ} (hs : 0 < s) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    HasSum (fun a : Nat.factoredNumbers P => ((a.val : ℝ) ^ (-s)))
      (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) := by
  let f : ℕ → ℝ := fun m => (m : ℝ) ^ (-s)
  have h₁ : f 1 = 1 := by simp [f]
  have hm : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b := by
    intro a b _
    simp only [f, Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun a : ℕ => ‖f (p ^ a)‖) := by
    intro p h
    have hq : 0 ≤ (p : ℝ) ^ (-s) := by positivity
    simp only [f, pow_flip, Real.norm_of_nonneg (pow_nonneg hq _)]
    exact summable_geometric_of_lt_one hq (prime_small hs h)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    h₁ hm hsum P).2
  rw [filter_true_of_mem hp] at h
  have he : (∏ p ∈ P, ∑' a : ℕ, f (p ^ a)) = ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    refine prod_congr rfl (fun p hP => ?_)
    simp only [f, pow_flip]
    exact tsum_geometric_of_lt_one (by positivity) (prime_small hs (hp p hP))
  rw [he] at h
  exact h

/-- Count an arbitrary set of admissible positive integers by independent
prime exponent coordinates. The exponent s may be less than one. -/
theorem rankin {s : ℝ} (hs : 0 < s) (P B : Finset ℕ) (n : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hB : ∀ m ∈ B, m ∈ Nat.factoredNumbers P)
    (hmax : ∀ m ∈ B, m ≤ n) :
    (B.card : ℝ) ≤ (n : ℝ) ^ s * ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  classical
  let F : ℕ → ℝ := fun m => (m : ℝ) ^ (-s)
  let g : B → Nat.factoredNumbers P := fun m => ⟨m, hB m m.property⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun x : Nat.factoredNumbers P => x.val) h)
  have h := pow_sum hs P hp
  have hpart : ∑ m ∈ B, F m ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    rw [← h.tsum_eq]
    have hi := h.summable.sum_le_tsum (B.attach.image g) (fun _ _ => by positivity)
    rw [sum_image hg.injOn] at hi
    rw [← sum_attach]
    exact hi
  apply le_trans _ (mul_le_mul_of_nonneg_left hpart (by positivity))
  have hcard : ∑ _m ∈ B, (1 : ℝ) = (B.card : ℝ) := by simp
  rw [mul_sum, ← hcard]
  apply sum_le_sum
  intro m hm
  have pos : (0 : ℝ) < m := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_factoredNumbers.mp (hB m hm)).1
  dsimp only [F]
  rw [Real.rpow_neg pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos pos s)]
  exact Real.rpow_le_rpow pos.le (by exact_mod_cast hmax m hm) hs.le

end Euler

section Product

open Real

private theorem log_geometric {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    log (1 - (p : ℝ) ^ (-s))⁻¹ ≤ (1 - (2 : ℝ) ^ (-s))⁻¹ * (p : ℝ) ^ (-s) := by
  have h : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  have h₂ : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hp' := sub_pos.mpr (prime_small hs hp)
  calc
    _ ≤ (1 - (p : ℝ) ^ (-s))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hp')
    _ = (1 - (p : ℝ) ^ (-s))⁻¹ * (p : ℝ) ^ (-s) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ h₂ (sub_le_sub_left h _))
      (by positivity)

private theorem prime_sum {s p q : ℝ} (hpq : p.HolderConjugate q) (hsp : 1 < s * p)
    (P : Finset ℕ) :
    ∑ i ∈ P, (i : ℝ) ^ (-s) ≤
      (∑' i : ℕ, (i : ℝ) ^ (-(s * p))) ^ (1/p) * (P.card : ℝ) ^ (1/q) := by
  have hp : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg P (f := fun i => (i : ℝ) ^ (-s))
    (g := fun _ => 1) hpq (fun _ _ => by positivity) (fun _ _ => zero_le_one)
  have he (i : ℕ) : ((i : ℝ) ^ (-s)) ^ p = (i : ℝ) ^ (-(s * p)) := by
    rw [← Real.rpow_mul (by positivity), neg_mul]
  simp only [he, mul_one, Real.one_rpow, sum_const, nsmul_eq_mul] at h
  have hsum : Summable (fun i : ℕ => (i : ℝ) ^ (-(s*p))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (hsum.sum_le_tsum P (fun _ _ => by positivity))
      (by have : 0 < p := zero_lt_one.trans hp; positivity)) (by positivity))

theorem product_log_bound {s p q : ℝ} (hs : 0 < s)
    (hpq : p.HolderConjugate q) (hsp : 1 < s * p)
    (P : Finset ℕ) (hp : ∀ i ∈ P, i.Prime) :
    log (∏ i ∈ P, (1 - (i : ℝ) ^ (-s))⁻¹) ≤
      (1 - (2 : ℝ) ^ (-s))⁻¹ * (∑' i : ℕ, (i : ℝ) ^ (-(s * p))) ^ (1/p) *
      (P.card : ℝ) ^ (1/q) := by
  have h₂ : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  rw [Real.log_prod (fun i hi => (inv_pos.mpr (sub_pos.mpr (prime_small hs (hp i hi)))).ne')]
  have h := sum_le_sum (fun i hi => log_geometric hs (hp i hi))
  rw [← mul_sum] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (prime_sum hpq hsp P) (inv_pos.mpr h₂).le)

end Product

section Uniform

open Real

/-- A fixed multiple of a sublinear power of log n is negligible. -/
private theorem lower_order {a b : ℝ} (ha : a < 1) (hb : 0 < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (log n) ^ a ≤ b * log n := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h₀ : Tendsto (fun n : ℕ => C * (log n) ^ (-(1 - a))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using h.const_mul C
  filter_upwards [h₀.eventually (gt_mem_nhds hb), eventually_ge_atTop 2] with n hcn hn
  have hpos : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change C * (log n) ^ (-(1-a)) < b at hcn
  rw [neg_sub, Real.rpow_sub hpos, Real.rpow_one, ← mul_div_assoc,
    div_lt_iff₀ hpos] at hcn
  exact hcn.le

private theorem choose_parameters {D t : ℝ} (hD : 1 < D)
    (ht : 1 - D⁻¹ < t) (ht' : t < 1) :
    ∃ p q s : ℝ, p.HolderConjugate q ∧ 0 < s ∧ s < t ∧ 1 < s*p ∧ D * (1/q) < 1 := by
  obtain ⟨u, hu, hu'⟩ := exists_between ht
  obtain ⟨s, hus, hst⟩ := exists_between hu'
  have hd : 0 < D := zero_lt_one.trans hD
  have hu₀ : 0 < u := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hD)).trans hu
  have hu₁ : u < 1 := hu'.trans ht'
  refine ⟨u⁻¹, (1-u)⁻¹, s, Real.holderConjugate_iff.mpr ⟨?_, ?_⟩,
    hu₀.trans hus, hst, ?_, ?_⟩
  · exact (one_lt_inv₀ hu₀).mpr hu₁
  · rw [inv_inv, inv_inv]
    ring
  · rw [← div_eq_mul_inv, one_lt_div hu₀]
    exact hus
  · rw [one_div, inv_inv]
    have h : 1-u < D⁻¹ := by linarith
    exact (mul_lt_mul_of_pos_left h hd).trans_eq (mul_inv_cancel₀ hd.ne')

end Uniform

section Counting

open Real

/-- Each admissible integer set with at most a fixed power of log n many
supporting primes satisfies a power saving. The assertion is uniform in both sets. -/
theorem uniform_count {C D t : ℝ} (hC : 0 ≤ C) (hD : 1 < D)
    (ht : 1 - D⁻¹ < t) (ht' : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P B : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (P.card : ℝ) ≤ C * (log n) ^ D → (∀ m ∈ B, m ∈ Nat.factoredNumbers P) →
      (∀ m ∈ B, m ≤ n) → (B.card : ℝ) ≤ (n : ℝ) ^ t := by
  obtain ⟨p, q, s, hpq, hs, hst, hsp, hq⟩ := choose_parameters hD ht ht'
  let A := (1 - (2 : ℝ) ^ (-s))⁻¹ * (∑' i : ℕ, (i : ℝ) ^ (-(s * p))) ^ (1/p)
  have hp₀ : 0 < p := zero_lt_one.trans (Real.holderConjugate_iff.mp hpq).1
  have hq₀ : 0 < q := zero_lt_one.trans (Real.holderConjugate_iff.mp hpq.symm).1
  have hA : 0 ≤ A := by
    have h₂ : 0 < 1 - (2 : ℝ) ^ (-s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hsum : 0 ≤ ∑' i : ℕ, (i : ℝ) ^ (-(s * p)) :=
      tsum_nonneg (fun _ => by positivity)
    unfold A
    exact mul_nonneg (inv_pos.mpr h₂).le (Real.rpow_nonneg hsum _)
  filter_upwards [lower_order hq (sub_pos.mpr hst) (A * C ^ (1/q)),
    eventually_ge_atTop 2] with n he hn
  intro P B hp hB hmem hm
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := log_natCast_nonneg n
  have h₁ := product_log_bound hs hpq hsp P hp
  have h₂ := (Real.rpow_le_rpow (Nat.cast_nonneg _ : (0 : ℝ) ≤ P.card) hB
    (by positivity : 0 ≤ 1/q))
  rw [Real.mul_rpow hC (Real.rpow_nonneg hlog _), ← Real.rpow_mul hlog] at h₂
  rw [mul_assoc A] at he
  have h₃ := h₁.trans ((mul_le_mul_of_nonneg_left h₂ hA).trans he)
  apply (rankin hs P B n hp hmem hm).trans
  have hz : 0 < ∏ i ∈ P, (1 - (i : ℝ) ^ (-s))⁻¹ :=
    prod_pos (fun i hi => inv_pos.mpr (sub_pos.mpr (prime_small hs (hp i hi))))
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hn₀ s) hz)
    (Real.rpow_pos_of_pos hn₀ t)).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hn₀ s).ne' hz.ne',
      Real.log_rpow hn₀, Real.log_rpow hn₀]
  linarith only [h₃]

theorem spectrum_supported (G : Type) [Group G] [Fintype G] :
    ∀ m ∈ elementOrderSpectrum G, m ∈ Nat.factoredNumbers (Nat.card G).primeFactors := by
  intro m hm
  obtain ⟨g, _, rfl⟩ := mem_image.mp hm
  exact Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨(orderOf_pos g).ne',
    fun p _ hp hd => Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (orderOf_dvd_natCard g), Nat.card_pos.ne'⟩⟩

end Counting

section Lift

open Subgroup Group

variable {G H : Type} [Group G] [Group H]

/-- A minimal supplement of the kernel has its own kernel in the Frattini subgroup. -/
private theorem kernel_frattini (j : G →* H)
    (hm : ∀ U : Subgroup G, ∀ (_ : ∀ x : G, ∃ y ∈ U, j y = j x), U = ⊤) :
    j.ker ≤ frattini G := by
  rw [frattini, Order.radical]
  apply le_iInf
  intro U
  apply le_iInf
  intro hu
  change IsCoatom U at hu
  by_contra h
  have ht : U ⊔ j.ker = ⊤ := hu.2 _ (lt_of_le_not_ge le_sup_left
    (fun h' => h (le_trans le_sup_right h')))
  apply hu.1 (hm U _)
  intro x
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup_of_normal_right.mp (ht.ge (mem_top x))
  refine ⟨y, hy, ?_⟩
  rw [map_mul, MonoidHom.mem_ker.mp hz, mul_one]

/-- Lift a solvable subgroup through a homomorphism onto its image.
The lift can be made inside any specified subgroup with sufficient image. -/
private theorem lift_solvable [Finite G] (f : G →* H) (L : Subgroup G)
    (Y : Subgroup H) (hY : Group.IsSolvable Y) (hL : Y ≤ L.map f) :
    ∃ M : Subgroup G, M ≤ L ∧ M.map f = Y ∧ Group.IsSolvable M := by
  classical
  let S : Set (Subgroup G) := {M | M ≤ L ∧ M.map f = Y}
  have hs : S.Nonempty := by
    refine ⟨L ⊓ Y.comap f, inf_le_left, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hL hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  obtain ⟨M, hM, hmin⟩ := (Set.toFinite S).exists_minimal hs
  have m : M.map f = Y := hM.2
  let j : M →* Y := (f.comp M.subtype).codRestrict Y
    (fun x => m ▸ (show f x ∈ M.map f from ⟨x, x.property, rfl⟩))
  have hk : j.ker ≤ frattini M := by
    apply kernel_frattini
    intro U hu
    have hu' : (U.map M.subtype).map f = Y := by
      apply le_antisymm
      · exact (Subgroup.map_mono (f := f) (map_subtype_le U)).trans_eq m
      · rw [← m]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, he⟩ := hu ⟨x, hx⟩
        exact ⟨y, ⟨y, hy, rfl⟩, congrArg (fun z : Y => z.val) he⟩
    have hle : M ≤ U.map M.subtype :=
      hmin (show U.map M.subtype ∈ S from ⟨(map_subtype_le U).trans hM.1, hu'⟩)
        (map_subtype_le U)
    apply top_le_iff.mp
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.property
    exact M.subtype_injective he ▸ hy
  have hnil : IsNilpotent (frattini M) := frattini_nilpotent
  exact ⟨M, hM.1, m, isSolvable_of_ker_le_range (frattini M).subtype j
    (by rw [range_subtype]; exact hk)⟩

end Lift

section SylowLift

open Subgroup

variable {G : Type} [Group G]

private theorem solvable_sup (M P : Subgroup G) (hn : M ≤ normalizer P)
    (hM : Group.IsSolvable M) (hP : Group.IsSolvable P) :
    Group.IsSolvable (M ⊔ P : Subgroup G) := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hn
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hn
  apply (Group.isSolvable_iff_subgroup_quotient (P.subgroupOf (M ⊔ P))).mpr
  constructor
  · exact Group.isSolvable_of_isSolvable_injective
      (f := (subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)).toMonoidHom)
      (subgroupOfEquivOfLe (show P ≤ M ⊔ P from le_sup_right)).injective
  · let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient M P hn
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

/-- If p divides the order of the kernel, one can add p to the prime
support of every solvable subgroup of the quotient and stay solvable. -/
theorem add_prime [Finite G] (N : Subgroup G) [N.Normal]
    (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card N)
    (Y : Subgroup (G ⧸ N)) (hY : Group.IsSolvable Y) :
    ∃ W : Subgroup G, Group.IsSolvable W ∧ p ∣ Nat.card W ∧ Nat.card Y ∣ Nat.card W := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p N := Classical.arbitrary _
  let P := Q.toSubgroup.map N.subtype
  let L := normalizer (P : Set G)
  have hL : L ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top Q
  let f := QuotientGroup.mk' N
  have hu : Y ≤ L.map f := by
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_sup_of_normal_right.mp (hL.ge (mem_top x))
    refine ⟨z, hz, ?_⟩
    rw [map_mul, show QuotientGroup.mk' N w = 1 from
      MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hw), mul_one]
  obtain ⟨M, hM, hv, hs⟩ := lift_solvable f L Y hY hu
  have hP : Group.IsSolvable P := by
    have : Group.IsNilpotent Q.toSubgroup := Q.isPGroup'.isNilpotent
    let e := Q.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨M ⊔ P, solvable_sup M P hM hs hP, ?_, ?_⟩
  · apply dvd_trans _ (card_dvd_of_le (show P ≤ M ⊔ P from le_sup_right))
    dsimp only [P]
    rw [Subgroup.card_map_of_injective N.subtype_injective]
    exact Q.dvd_card_of_dvd_card hd
  · apply dvd_trans _ (card_dvd_of_le (show M ≤ M ⊔ P from le_sup_left))
    rw [← hv]
    exact Subgroup.card_map_dvd _ _

end SylowLift

section Simple

open Subgroup

variable {G : Type} [Group G]

private theorem simple_quot [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, ∃ _ : M.Normal, IsSimpleGroup (G ⧸ M) := by
  let X : Set (Subgroup G) := {N | N.Normal ∧ N ≠ ⊤}
  obtain ⟨M, hm, hmax⟩ := (Set.toFinite X).exists_maximal
    (show X.Nonempty from ⟨⊥, normal_bot, bot_ne_top⟩)
  have hM : M.Normal := hm.1
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hm.2
  refine ⟨M, hM, IsSimpleGroup.mk ?_⟩
  intro U hu
  let f := QuotientGroup.mk' M
  have hk : f.ker = M := QuotientGroup.ker_mk' M
  have h : M ≤ U.comap f := hk.ge.trans (ker_le_comap f U)
  have he := map_comap_eq_self_of_surjective (show Function.Surjective f from
    QuotientGroup.mk'_surjective M) U
  rw [← he]
  by_cases htop : U.comap f = ⊤
  · right
    rw [htop, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective M)
  · left
    apply (Subgroup.map_eq_bot_iff _).mpr
    rw [hk]
    exact hmax (show U.comap f ∈ X from ⟨by infer_instance, htop⟩) h

/-- A minimal nontrivial normal subgroup has the prime support of a simple
quotient. Use the diagonal map over the conjugates of the quotient map. -/
private theorem simple_support [Finite G] (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ N → N ≤ K) :
    ∃ M : Subgroup N, ∃ _ : M.Normal, IsSimpleGroup (N ⧸ M) ∧
      (Nat.card N).primeFactors ⊆ (Nat.card (N ⧸ M)).primeFactors := by
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨M, hn, hs⟩ := simple_quot (G := N)
  have hm : M ≠ ⊤ := QuotientGroup.nontrivial_iff.mp (by infer_instance)
  let θ := QuotientGroup.mk' M
  let a := MulAut.conjNormal (H := N)
  let F : N →* (G → N ⧸ M) := MonoidHom.pi (fun g : G => θ.comp (a g).toMonoidHom)
  have he (x : N) : x ∈ F.ker ↔ ∀ g : G, θ (a g x) = 1 := by
    rw [MonoidHom.mem_ker, funext_iff]
    rfl
  have hK : (F.ker.map N.subtype).Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨a g x, (he _).mpr ?_, rfl⟩
    intro t
    simpa only [map_mul, MulAut.mul_apply] using (he x).mp hx (t * g)
  have hbot : F.ker.map N.subtype = ⊥ := by
    by_contra hd
    have hk := hmin _ hK hd (map_subtype_le _)
    apply hm (top_le_iff.mp _)
    intro x _
    obtain ⟨y, hy, hv⟩ := hk x.property
    have hyx : y = x := N.subtype_injective hv
    have hv' := (he y).mp hy 1
    rw [hyx, map_one, MulAut.one_apply] at hv'
    exact (QuotientGroup.eq_one_iff x).mp hv'
  have hi : Function.Injective F := F.ker_eq_bot_iff.mp
    (Subgroup.map_subtype_inj.mp (hbot.trans (map_bot N.subtype).symm))
  have h := Subgroup.card_dvd_of_injective F hi
  rw [Nat.card_fun] at h
  refine ⟨M, hn, hs, ?_⟩
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow (hd.trans h), Nat.card_pos.ne'⟩

end Simple

section Induction

variable {G : Type} [Group G]

private theorem bounded_sub {n : ℕ} (N : Subgroup G) (h : ∀ g : G, orderOf g ≤ n)
    (x : N) : orderOf x ≤ n :=
  (orderOf_injective N.subtype N.subtype_injective x).symm.le.trans (h (N.subtype x))

private theorem bounded_quot [Finite G] {n : ℕ} (N : Subgroup G) [N.Normal]
    (h : ∀ g : G, orderOf g ≤ n) (y : G ⧸ N) : orderOf y ≤ n := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  have hd : orderOf (QuotientGroup.mk' N x) ∣ orderOf x :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact (Nat.le_of_dvd (orderOf_pos x) hd).trans (h x)

end Induction

/-- Control the prime support of the whole group by the prime support of
one solvable subgroup times a bound for the simple sections. The subgroup
and quotient operations preserve the cap on element orders. -/
theorem charge (n : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (∀ x : S, orderOf x ≤ n) →
      ((Nat.card S).primeFactors.card : ℝ) ≤ K)
    (G : Type) [Group G] [Finite G] (hG : ∀ x : G, orderOf x ≤ n) :
    ∃ U : Subgroup G, Group.IsSolvable U ∧
      ((Nat.card G).primeFactors.card : ℝ) ≤ ((Nat.card U).primeFactors.card : ℝ) * K := by
  classical
  suffices ht : ∀ m : ℕ, ∀ (T : Type) [Group T] [Finite T], Nat.card T = m →
      (∀ x : T, orderOf x ≤ n) → ∃ U : Subgroup T, Group.IsSolvable U ∧
        ((Nat.card T).primeFactors.card : ℝ) ≤ ((Nat.card U).primeFactors.card : ℝ) * K from
    ht _ G rfl hG
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T _ _ ht hc
    rcases subsingleton_or_nontrivial T with hT | hT
    · refine ⟨⊥, inferInstance, ?_⟩
      rw [show Nat.card T = 1 from Nat.card_eq_one_iff_unique.mpr ⟨hT, inferInstance⟩]
      simp
    let X : Set (Subgroup T) := {N | N.Normal ∧ N ≠ ⊥}
    obtain ⟨N, hm, hmin⟩ := (Set.toFinite X).exists_minimal
      (show X.Nonempty from ⟨⊤, Subgroup.normal_top, top_ne_bot⟩)
    have hN : N.Normal := hm.1
    have hne : N ≠ ⊥ := hm.2
    have hn := N.one_lt_card_iff_ne_bot.mpr hne
    have hcard : Nat.card (T ⧸ N) * Nat.card N = Nat.card T := N.index_mul_card
    have hlt : Nat.card (T ⧸ N) < m := by
      rw [← ht, ← hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos hn
    obtain ⟨Y, hY, hy⟩ := ih _ hlt (T ⧸ N) rfl (bounded_quot N hc)
    obtain ⟨p, hp, hopt⟩ : ∃ p, p ∈ (Nat.card N).primeFactors ∧
        (p ∈ (Nat.card (T ⧸ N)).primeFactors →
          (Nat.card N).primeFactors ⊆ (Nat.card (T ⧸ N)).primeFactors) := by
      by_cases h : (Nat.card N).primeFactors ⊆ (Nat.card (T ⧸ N)).primeFactors
      · obtain ⟨p, h1, h2⟩ := Nat.exists_prime_and_dvd hn.ne'
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨h1, h2, Nat.card_pos.ne'⟩, fun _ => h⟩
      · obtain ⟨p, hp, hnot⟩ := Finset.not_subset.mp h
        exact ⟨p, hp, fun h => (hnot h).elim⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨W, hW, hw, hdiv⟩ := add_prime N p hp hd Y hY
    refine ⟨W, hW, ?_⟩
    have hYW := Nat.primeFactors_mono hdiv Nat.card_pos.ne'
    rw [← hcard, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne']
    by_cases h : p ∈ (Nat.card (T ⧸ N)).primeFactors
    · rw [Finset.union_eq_left.mpr (hopt h)]
      exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hYW)) hK)
    have hy' : p ∉ (Nat.card Y).primeFactors :=
      fun hy' => h (Nat.primeFactors_mono Y.card_subgroup_dvd_card Nat.card_pos.ne' hy')
    have hw' := card_le_card (Finset.insert_subset
      (Nat.mem_primeFactors.mpr ⟨hp, hw, Nat.card_pos.ne'⟩) hYW)
    rw [card_insert_of_notMem hy'] at hw'
    obtain ⟨M, hnM, hs, hsub⟩ := simple_support N hne
      (fun _ ha hd hu => hmin (show _ ∈ X from ⟨ha, hd⟩) hu)
    have hk : ((Nat.card N).primeFactors.card : ℝ) ≤ K :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans
        (hb _ hs (bounded_quot M (bounded_sub N hc)))
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hy hk).trans ?_
    have hw'' : ((Nat.card Y).primeFactors.card : ℝ) + 1 ≤
        ((Nat.card W).primeFactors.card : ℝ) := by exact_mod_cast hw'
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hw'' hK

theorem cubic_support (h1 : H1) (h2 : H2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 8 < n → ∀ (G : Type) [Group G] [Finite G],
      (∀ g : G, orderOf g ≤ n) →
        ((Nat.card G).primeFactors.card : ℝ) ≤ C * (Real.log n) ^ 3 := by
  obtain ⟨A, hA, ha⟩ := h1
  obtain ⟨B, hB, hb⟩ := h2
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro n hn G _ _ hc
  have hk := mul_nonneg hB (sq_nonneg (Real.log n))
  obtain ⟨U, hU, hg⟩ := charge n _ hk (hb n hn) G hc
  refine hg.trans ((mul_le_mul_of_nonneg_right (ha n hn U hU (bounded_sub U hc)) hk).trans ?_)
  exact le_of_eq (by ring)

/-- A uniform power saving, without any nilpotence condition. -/
theorem spectrum_bound (h1 : H1) (h2 : H2) {t : ℝ} (ht : 2/3 < t) (ht' : t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Type) [Group G] [Fintype G],
      ElementOrderSpectrumWithin G n → ((elementOrderSpectrum G).card : ℝ) ≤ (n : ℝ) ^ t := by
  obtain ⟨C, hC, hb⟩ := cubic_support h1 h2
  filter_upwards [uniform_count hC (by norm_num : (1 : ℝ) < 3)
      (show 1 - (3 : ℝ)⁻¹ < t by linarith) ht', eventually_gt_atTop 8] with n h hn
  intro G _ _ hc
  have hm : ∀ g : G, orderOf g ≤ n := fun g => (mem_Icc.mp (hc g)).2
  refine h _ _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1) ?_ (spectrum_supported G) ?_
  · simpa only [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast] using hb n hn G hm
  · intro d hd
    obtain ⟨g, _, rfl⟩ := mem_image.mp hd
    exact hm g

theorem density (h1 : H1) (h2 : H2) : ElementOrderDensityTendsToZero := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((spectrum_bound h1 h2 (by norm_num : (2 : ℝ)/3 < 3/4) (by norm_num)).and
      (hlim.eventually_lt_const hε))
  refine ⟨N, ?_⟩
  intro n hn h8 G _ _ hc
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hb, hsmall⟩ := hN n hn
  have he : (n : ℝ) ^ (-(1/4 : ℝ)) = (n : ℝ) ^ (3/4 : ℝ) / n := by
    rw [show -(1/4 : ℝ) = 3/4 - 1 by norm_num, Real.rpow_sub hn₀, Real.rpow_one]
  rw [he] at hsmall
  exact (div_le_div_of_nonneg_right (hb G hc) hn₀.le).trans_lt hsmall

theorem main : H1 → H2 → OMA.R_mo_275054_R1.H3 := by
  intro h1 h2 ε hε
  obtain ⟨N, hN⟩ := density h1 h2 ε hε
  exact ⟨N, fun n hn h8 G _ _ _ hc => hN n hn h8 G hc⟩

end OMA.R_mo_275054_R1_H3_R1
