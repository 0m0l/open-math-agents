import OMAReductions.R_Green4_large_green_4_R1
import Mathlib

/-! A reduction of the registered stability statement using the heavy star and point-stabilizer
mixing estimates of Keevash, Lifshitz and Minzer (arXiv:2205.15191). The avoidance count
adapts minimumnz’s merged proof #40103, revision 20a42da4395927428a3d72154c4ab19693b0565f. -/

section

/- The star concentration and point-stabilizer mixing inputs of KLM. -/

open Filter Green4

namespace OMA.R_Green4_large_green_4_R1_H2_R1

/-- Star concentration with heavy target fibres, the specialization of KLM
Proposition 5.1 to the density threshold in Theorem 1.2. -/
def H1 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
  ∀ᶠ n : ℕ in atTop, ∀ S : Set (alternatingGroup (Fin n)), ProdFree S →
  (n:ℝ)^(-(33:ℝ)/50) ≤ (S.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) →
  ∃ (T : Set (alternatingGroup (Fin n))) (x : Fin n) (I : Set (Fin n)),
    (T = S ∨ T = S.image (·⁻¹)) ∧
    (∀ i ∈ I, (n:ℝ)^(-(1:ℝ)/3) ≤
      ({π ∈ T | π.val x = i}.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)) ∧
    ({π ∈ T | π.val x ∉ I}.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) ≤
      C * Real.log n ^ k * (n:ℝ)^(-(2:ℝ)/3)

/-- Unbalanced three-set mixing in a point stabilizer (isomorphic to A_(n-1)),
at the single fibre-density threshold needed from KLM Corollary 3.10. -/
def H2 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
  ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n)
    (A B D : Set (MulAction.stabilizer (alternatingGroup (Fin n)) x)),
    (∀ a ∈ A, ∀ b ∈ B, a * b ∉ D) →
    (n:ℝ)^(-(1:ℝ)/3) ≤ (B.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) →
    (n:ℝ)^(-(1:ℝ)/3) ≤ (D.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) →
    (A.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) ≤
      C * Real.log n ^ k * (n:ℝ)^(-(2:ℝ)/3)

end OMA.R_Green4_large_green_4_R1_H2_R1

end

section

/- Fibre transport for Keevash–Lifshitz–Minzer, Lemma 6.1. -/

namespace OMA.Green4Stability

theorem fibre_transport_with_reps {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hS : Green4.ProdFree S) (x : X) (u v : G) :
    ∃ A B C : Set (MulAction.stabilizer G x),
      A.ncard = {g ∈ S | g • (u • x) = v • x}.ncard ∧
      B.ncard = {g ∈ S | g • x = u • x}.ncard ∧
      C.ncard = {g ∈ S | g • x = v • x}.ncard ∧
      ∀ a ∈ A, ∀ b ∈ B, a*b ∉ C := by
  let F (a b : G) : Set (MulAction.stabilizer G x) := {r | b*(r:G)*a⁻¹ ∈ S}
  have card (a b : G) : (F a b).ncard = {g ∈ S | g • (a • x) = b • x}.ncard := by
    apply Set.ncard_congr'
    refine ⟨fun z => ⟨b*(z.val:G)*a⁻¹,z.property,?_⟩,
      fun g => ⟨⟨b⁻¹*g.val*a,?_⟩,?_⟩,?_,?_⟩
    · have fix : (z.val:G) • x = x := z.val.property
      simp only [mul_smul, inv_smul_smul, fix]
    · have hg : g.val • (a • x) = b • x := g.property.2
      change ((b⁻¹*g.val)*a) • x = x
      rw [mul_smul, mul_smul, hg, inv_smul_smul]
    · change b*(b⁻¹*g.val*a)*a⁻¹ ∈ S
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using g.property.1
    · intro z
      apply Subtype.ext
      apply Subtype.ext
      change b⁻¹*(b*(z.val:G)*a⁻¹)*a = (z.val:G)
      simp [mul_assoc]
    · intro g
      apply Subtype.ext
      change b*(b⁻¹*g.val*a)*a⁻¹ = g.val
      simp [mul_assoc]
  refine ⟨F u v,F 1 u,F 1 v,card u v,by simpa only [one_smul] using card 1 u,
    by simpa only [one_smul] using card 1 v,?_⟩
  intro a ha b hb hab
  apply hS _ ha _ hb
  change v*((a:G)*(b:G))*(1:G)⁻¹ ∈ S at hab
  simpa [mul_assoc] using hab

theorem alternating_fibre_triple {n : ℕ} (hn : 3 ≤ n)
    {S : Set (alternatingGroup (Fin n))} (hS : Green4.ProdFree S) (x i j : Fin n) :
    ∃ A B C : Set (MulAction.stabilizer (alternatingGroup (Fin n)) x),
      A.ncard = {σ ∈ S | σ.val i = j}.ncard ∧
      B.ncard = {σ ∈ S | σ.val x = i}.ncard ∧
      C.ncard = {σ ∈ S | σ.val x = j}.ncard ∧
      ∀ a ∈ A, ∀ b ∈ B, a*b ∉ C := by
  let := alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using hn)
  obtain ⟨u,hu⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) x i
  obtain ⟨v,hv⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) x j
  have h := fibre_transport_with_reps hS x u v
  rw [hu,hv] at h
  exact h

theorem alternating_card_stabilizer {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    n * Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) =
      Fintype.card (alternatingGroup (Fin n)) := by
  classical
  let := alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using hn)
  let := Fintype.ofFinite (MulAction.orbit (alternatingGroup (Fin n)) x)
  let := Fintype.ofFinite (MulAction.stabilizer (alternatingGroup (Fin n)) x)
  have orbitCard : Fintype.card (MulAction.orbit (alternatingGroup (Fin n)) x) = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, MulAction.orbit_eq_univ, Set.ncard_univ]
    simp
  have eq := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (alternatingGroup (Fin n)) x
  rwa [orbitCard, ← Nat.card_eq_fintype_card (α := MulAction.stabilizer (alternatingGroup (Fin n)) x)] at eq

end OMA.Green4Stability

end

section

open scoped BigOperators Classical

namespace OMA.Green4Stability

/-- Count the permutations for which two specified points of the index set match. -/
theorem overlap_ncard_le_fibre_sum {n : ℕ}
    (S : Set (alternatingGroup (Fin n))) (I : Set (Fin n)) :
    {π ∈ S | ¬ Disjoint (I.image π.val) I}.ncard ≤
      ∑ i ∈ I.toFinset, ∑ j ∈ I.toFinset, {π ∈ S | π.val i = j}.ncard := by
  classical
  let F (i j : Fin n) := {π ∈ S | π.val i = j}
  have covered : {π ∈ S | ¬ Disjoint (I.image π.val) I} ⊆
      ⋃ i ∈ I.toFinset, ⋃ j ∈ I.toFinset, F i j := by
    intro π hπ
    rcases Set.not_disjoint_iff.mp hπ.2 with ⟨j, ⟨i, hi, hij⟩, hj⟩
    simpa only [Set.mem_iUnion, Set.mem_toFinset, exists_prop] using
      (show ∃ i ∈ I, ∃ j ∈ I, π ∈ F i j from ⟨i, hi, j, hj, hπ.1, hij⟩)
  exact (Set.ncard_le_ncard covered).trans <|
    (I.toFinset.set_ncard_biUnion_le (fun i ↦ ⋃ j ∈ I.toFinset, F i j)).trans <|
      Finset.sum_le_sum (fun i _ ↦ I.toFinset.set_ncard_biUnion_le (F i))

theorem overlap_ncard_le_uniform {n : ℕ}
    (S : Set (alternatingGroup (Fin n))) (I : Set (Fin n)) (B : ℕ)
    (bound : ∀ i ∈ I, ∀ j ∈ I, {π ∈ S | π.val i = j}.ncard ≤ B) :
    {π ∈ S | ¬ Disjoint (I.image π.val) I}.ncard ≤ I.ncard ^ 2 * B := by
  classical
  refine (overlap_ncard_le_fibre_sum S I).trans ?_
  calc
    _ ≤ ∑ i ∈ I.toFinset, ∑ j ∈ I.toFinset, B := Finset.sum_le_sum
      (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ bound i (by simpa using hi) j (by simpa using hj)))
    _ = _ := by simp [Set.ncard_eq_toFinset_card', pow_two, Nat.mul_assoc]

theorem overlap_ncard_le_uniform_real {n : ℕ}
    (S : Set (alternatingGroup (Fin n))) (I : Set (Fin n)) (B : ℝ)
    (bound : ∀ i ∈ I, ∀ j ∈ I, ({π ∈ S | π.val i = j}.ncard : ℝ) ≤ B) :
    ({π ∈ S | ¬ Disjoint (I.image π.val) I}.ncard : ℝ) ≤ (I.ncard : ℝ) ^ 2 * B := by
  classical
  calc
    _ ≤ ((∑ i ∈ I.toFinset, ∑ j ∈ I.toFinset, {π ∈ S | π.val i = j}.ncard : ℕ) : ℝ) := by
      exact_mod_cast overlap_ncard_le_fibre_sum S I
    _ = ∑ i ∈ I.toFinset, ∑ j ∈ I.toFinset, ({π ∈ S | π.val i = j}.ncard : ℝ) := by simp
    _ ≤ ∑ i ∈ I.toFinset, ∑ j ∈ I.toFinset, B := Finset.sum_le_sum
      (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ bound i (by simpa using hi) j (by simpa using hj)))
    _ = _ := by simp [Set.ncard_eq_toFinset_card', pow_two, mul_assoc]

/-- Bound density by the model's avoidance probability and a uniform error per ordered pair. -/
theorem density_le_avoid_add_uniform {n : ℕ}
    (S : Set (alternatingGroup (Fin n))) (J : Finset (Fin n)) (B : ℝ)
    (bound : ∀ i ∈ J, ∀ j ∈ J, ((S ∩ {π | π.val i = j}).ncard : ℝ) /
      Fintype.card (alternatingGroup (Fin n)) ≤ B) :
    (S.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) ≤
      ((Finset.univ.filter (fun π : alternatingGroup (Fin n) ↦ ∀ i ∈ J, π.val i ∉ J)).card : ℝ) /
        Fintype.card (alternatingGroup (Fin n)) + (J.card : ℝ) ^ 2 * B := by
  classical
  let G := alternatingGroup (Fin n)
  let D : ℝ := Fintype.card G
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast Fintype.card_pos (α := G)
  let I : Set (Fin n) := J
  let good := Finset.univ.filter (fun π : alternatingGroup (Fin n) ↦ ∀ i ∈ J, π.val i ∉ J)
  let bad := {π ∈ S | ¬ Disjoint (I.image π.val) I}
  have cov : S ⊆ (good : Set (alternatingGroup (Fin n))) ∪ bad := by
    intro π hπ
    by_cases ha : Disjoint (I.image π.val) I
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact fun i hi hj ↦ Set.disjoint_left.mp ha ⟨i, hi, rfl⟩ hj
    · exact Or.inr ⟨hπ, ha⟩
  have sum_le : (S.ncard : ℝ) ≤ good.card + (bad.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard cov).trans (by simpa using Set.ncard_union_le (good : Set G) bad)
  have bad_le : (bad.ncard : ℝ) ≤ (J.card : ℝ)^2 * (B*D) := by
    simpa [I, bad] using overlap_ncard_le_uniform_real S I (B*D)
      (fun i hi j hj ↦ (div_le_iff₀ hD).mp (bound i hi j hj))
  change (S.ncard : ℝ)/D ≤ (good.card : ℝ)/D + (J.card : ℝ)^2 * B
  apply (div_le_iff₀ hD).mpr
  rw [add_mul, div_mul_cancel₀ _ hD.ne', mul_assoc]
  linarith

end OMA.Green4Stability

end

section

/- Orientation and the two possible errors in the model approximation. -/

open Filter Green4 Set

namespace OMA.Green4Stability

/-- Inverting the error set converts KLM's inverse orientation into the registered one. -/
theorem inverse_error_ncard {G : Type*} [Group G] (S F : Set G) :
    ((S.image (·⁻¹)) \ F).ncard = (S \ F.image (·⁻¹)).ncard := by
  have h : Function.Injective (fun g : G ↦ g⁻¹) := inv_injective
  have hS : (S.image (·⁻¹)).image (·⁻¹) = S := by
    rw [Set.image_image]
    simp
  rw [← Set.ncard_image_of_injective _ h, Set.image_sdiff h, hS]

/-- The two ways to miss a model family are missing the one-point star and
mapping an element of the target set back into that set. -/
theorem model_error_le {n : ℕ} (S : Set (alternatingGroup (Fin n))) (x : Fin n)
    (I : Set (Fin n)) :
    ((S \ extremalFamily x I).ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) ≤
    ({π ∈ S | π.val x ∉ I}.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) +
    ({π ∈ S | ¬ Disjoint (I.image π.val) I}.ncard : ℝ) /
      Fintype.card (alternatingGroup (Fin n)) := by
  classical
  have hsub : S \ extremalFamily x I ⊆
      {π ∈ S | π.val x ∉ I} ∪ {π ∈ S | ¬ Disjoint (I.image π.val) I} := by
    intro g hg
    by_cases hx : g.val x ∈ I
    · exact Or.inr ⟨hg.1, fun h ↦ hg.2 ⟨hx, h⟩⟩
    · exact Or.inl ⟨hg.1, hx⟩
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)

end OMA.Green4Stability

end

section

/- Absorption of logarithmic losses into the power gap in Green's fourth problem. -/

namespace OMA.Green4Stability

open Filter Asymptotics

private theorem eventually_power_bound {F : ℝ → ℝ} {a b : ℝ}
    (hF : F =o[atTop] fun x => x ^ (b - a)) :
    ∀ᶠ n : ℕ in atTop, F n * (n : ℝ) ^ a < (n : ℝ) ^ b := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < ‖x ^ (b-a)‖ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact norm_pos_iff.mpr (Real.rpow_pos_of_pos hx _).ne'
  have hreal : ∀ᶠ x : ℝ in atTop, F x * x^a < x^b := by
    filter_upwards [hF.eventuallyLT_norm_of_eventually_pos hpos,
      eventually_gt_atTop (0:ℝ)] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    calc
      F x * x^a < x^(b-a) * x^a :=
        mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt hx) (Real.rpow_pos_of_pos hx0 _)
      _ = x^b := by rw [← Real.rpow_add hx0, sub_add_cancel]
  exact tendsto_natCast_atTop_atTop.eventually hreal

theorem eventually_log_losses_lt (C D : ℝ) (k j : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, (C * Real.log n ^ k + D * Real.log n ^ j) * (n : ℝ) ^ a <
      (n : ℝ) ^ b := by
  have logLoss (i : ℕ) : (fun x : ℝ => Real.log x ^ i) =o[atTop] fun x => x ^ (b-a) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (i:ℝ) (sub_pos.mpr hab)
  exact eventually_power_bound (((logLoss k).const_mul_left C).add ((logLoss j).const_mul_left D))

theorem eventually_log_loss_lt (C : ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ^ k * (n : ℝ) ^ a < (n : ℝ) ^ b := by
  simpa only [zero_mul, add_zero] using eventually_log_losses_lt C 0 k k hab

theorem eventually_green4_log_loss_lt (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2*C * Real.log n ^ k * (n:ℝ)^(-(2:ℝ)/3) <
      (n:ℝ)^(-(33:ℝ)/50) :=
  eventually_log_loss_lt (2*C) k (by norm_num)

theorem eventually_green4_witness_lt (C₁ C₂ : ℝ) (k₁ k₂ : ℕ) :
    ∀ᶠ n : ℕ in atTop, C₁ * Real.log n ^ k₁ * (n:ℝ)^(-(2:ℝ)/3) +
      10 * (n:ℝ) * Real.log n * (C₂ * Real.log n ^ k₂ * (n:ℝ)^(-(5:ℝ)/3)) <
      (n:ℝ)^(-(33:ℝ)/50) := by
  have bound := eventually_log_losses_lt C₁ (10*C₂) k₁ (k₂+1)
    (show -(2:ℝ)/3 < -(33:ℝ)/50 by norm_num)
  filter_upwards [bound, eventually_ge_atTop 1] with n hn hn₁
  have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs : (n:ℝ)^(-(5:ℝ)/3) * n = (n:ℝ)^(-(2:ℝ)/3) := by
    rw [← Real.rpow_add_one hn₀, show -(5:ℝ)/3 + 1 = -(2:ℝ)/3 by norm_num]
  calc
    _ = C₁ * Real.log n ^ k₁ * (n:ℝ)^(-(2:ℝ)/3) +
        (10*C₂*Real.log n ^ (k₂+1)) * ((n:ℝ)^(-(5:ℝ)/3)*n) := by rw [pow_succ]; ring
    _ = (C₁ * Real.log n ^ k₁ + (10*C₂)*Real.log n ^ (k₂+1)) *
        (n:ℝ)^(-(2:ℝ)/3) := by rw [hs, add_mul]
    _ < _ := hn

end OMA.Green4Stability

end

section

/- Square truncation for the index sets in Keevash–Lifshitz–Minzer, Lemma 6.2. -/

namespace OMA.GreenStability

open Filter

/-- Truncate to the ceiling of the square root of the threshold.
This retains its exponential avoidance cost and bounds the union-bound cost. -/
theorem exists_truncated_square :
    ∀ᶠ n : ℕ in atTop, ∀ I : Finset (Fin n),
      10 * (n : ℝ) * Real.log n < (I.card : ℝ)^2 →
      ∃ J ⊆ I, 2 * J.card ≤ n ∧
        10 * (n : ℝ) * Real.log n ≤ (J.card : ℝ)^2 ∧
        (J.card : ℝ)^2 ≤ 40 * (n : ℝ) * Real.log n := by
  have natlim := tendsto_natCast_atTop_atTop (R := ℝ)
  have small := natlim.eventually <|
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < 1/160 by norm_num)
  have loglarge := (Real.tendsto_log_atTop.comp natlim).eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [small, loglarge, eventually_ge_atTop 4] with n hn hlog hn4 I hI
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  change 1 ≤ Real.log (n : ℝ) at hlog
  change ‖Real.log (n : ℝ)‖ ≤ 1/160 * ‖(n : ℝ)^(1:ℝ)‖ at hn
  rw [Real.rpow_one, Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (n:ℝ)),
    Real.norm_of_nonneg (by positivity)] at hn
  let t : ℝ := 10 * n * Real.log n
  have ht : 1 ≤ t := by
    dsimp [t]
    nlinarith [mul_le_mul hn1 hlog (by norm_num : (0:ℝ) ≤ 1) (by positivity : (0:ℝ) ≤ n)]
  have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
  have hs0 := Real.sqrt_nonneg t
  have hs1 : 1 ≤ Real.sqrt t := by nlinarith
  let k := ⌈Real.sqrt t⌉₊
  have hkI : k ≤ I.card := by
    apply Nat.ceil_le.mpr
    have htI : t < (I.card : ℝ)^2 := hI
    have hI0 : 0 ≤ (I.card:ℝ) := by positivity
    nlinarith
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hkI
  have hlow : Real.sqrt t ≤ (k:ℝ) := Nat.le_ceil _
  have hupp : (k:ℝ) ≤ 2 * Real.sqrt t :=
    (Nat.ceil_lt_add_one hs0).le.trans (by linarith)
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hlo : t ≤ (k:ℝ)^2 := by nlinarith [sq_le_sq' (by linarith : -(k:ℝ) ≤ Real.sqrt t) hlow]
  have hhi : (k:ℝ)^2 ≤ 4*t := by
    nlinarith [sq_le_sq' (by linarith : -(2 * Real.sqrt t) ≤ (k:ℝ)) hupp]
  have hnod : (2:ℝ)*k ≤ n := by
    dsimp [t] at hhi
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-160*Real.log n by linarith) (Nat.cast_nonneg n)]
  refine ⟨J, hJI, ?_, ?_, ?_⟩ <;> rw [hJ]
  · exact_mod_cast hnod
  · exact hlo
  · dsimp [t] at hhi; linarith

end OMA.GreenStability

end

section

/-
# Avoidance probability for a uniformly random even permutation

The five private counting and falling-factorial lemmas below are extracted
from minimumnz's merged proof of `Green4.large_green_4.R1.H3`, PR #40103,
revision `20a42da4395927428a3d72154c4ab19693b0565f`. Source:
https://github.com/lefttosolve2/open-math-agents/pull/40103.

The terminal theorems specialize its exact completion count with no
prescribed points and the same forbidden source and target set.
-/

namespace OMA.GreenStability

open scoped BigOperators Classical
open Finset Set

variable {n : ℕ}

private abbrev Alt (n : ℕ) := alternatingGroup (Fin n)

private lemma card_alt (hn : 2 ≤ n) : 2 * Fintype.card (Alt n) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have hidx : (alternatingGroup (Fin n)).index = 2 := by
    change (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).ker.index = 2
    rw [Subgroup.index_ker]
    have hrange : (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).range = ⊤ :=
      MonoidHom.range_eq_top.mpr hsurj
    rw [hrange]
    simp [Nat.card_eq_fintype_card]
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, hidx] at hmul
  dsimp only [Alt]
  omega

/-- Exact count of permutations in `S_n` agreeing with an injection `f` on a finset `U`. -/
private lemma card_perm_agree_on (U : Finset (Fin n)) (f : Fin n → Fin n)
    (hf : Set.InjOn f (U : Set (Fin n))) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ U, π u = f u).card =
      (n - U.card).factorial := by
  classical
  let V : Finset (Fin n) := U.image f
  have hUV : U.card = V.card := (Finset.card_image_of_injOn hf).symm
  have hcompl : (Finset.univ \ U).card = (Finset.univ \ V).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hUV]
  have hcard_c : Fintype.card {x : Fin n // x ∉ U} = Fintype.card {y : Fin n // y ∉ V} := by
    have h1 : Fintype.card {x : Fin n // x ∉ U} = (Finset.univ \ U).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have h2 : Fintype.card {y : Fin n // y ∉ V} = (Finset.univ \ V).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h1, h2, hcompl]
  let e_c : {x : Fin n // x ∉ U} ≃ {y : Fin n // y ∉ V} := Fintype.equivOfCardEq hcard_c
  let e_U : {x : Fin n // x ∈ U} ≃ {y : Fin n // y ∈ V} :=
    Equiv.ofBijective (fun x => ⟨f x.1, Finset.mem_image_of_mem f x.2⟩) ⟨
      fun a b h => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨u, hu⟩, Subtype.ext heq⟩⟩
  let π₀ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ U)).symm.trans ((Equiv.sumCongr e_U e_c).trans (Equiv.sumCompl (· ∈ V)))
  have hπ₀ : ∀ u ∈ U, π₀ u = f u := by
    intro u hu
    simp [π₀, Equiv.sumCompl_symm_apply_of_pos hu, e_U]
    rfl
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ U, π u = f u
  let H := Finset.univ.filter fun τ : Equiv.Perm (Fin n) => ∀ u ∈ U, τ u = u
  have hSH : S.card = H.card := by
    refine Finset.card_bij (fun π _ => π₀⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, fun u hu => ?_⟩
      change π₀⁻¹ (π u) = u
      rw [hπ.2 u hu, ← hπ₀ u hu]
      exact Equiv.symm_apply_apply π₀ u
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨π₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩, by simp⟩
      change π₀ (τ u) = f u
      rw [hτ.2 u hu, hπ₀ u hu]
  have hH : H.card = Fintype.card (Equiv.Perm {x : Fin n // x ∉ U}) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun τ hτ => Equiv.ofBijective
        (fun x : {x : Fin n // x ∉ U} => ⟨τ x.1, fun hxU => x.2 (by
          have h1 : τ (τ x.1) = τ x.1 := (Finset.mem_filter.mp hτ).2 (τ x.1) hxU
          have h2 : τ x.1 = x.1 := τ.injective h1
          rwa [← h2])⟩)
        ⟨fun a b h => Subtype.ext (τ.injective (congrArg Subtype.val h)),
         fun y => ⟨⟨τ.symm y.1, fun hxU => y.2 (by
           have h1 : τ (τ.symm y.1) = τ.symm y.1 := (Finset.mem_filter.mp hτ).2 (τ.symm y.1) hxU
           have h2 : y.1 = τ.symm y.1 := by simpa using h1
           rwa [h2])⟩, Subtype.ext (by simp)⟩⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      refine Equiv.ext fun x => ?_
      by_cases hx : x ∈ U
      · rw [(Finset.mem_filter.mp hτ₁).2 x hx, (Finset.mem_filter.mp hτ₂).2 x hx]
      · exact congrArg (fun σ => (σ ⟨x, hx⟩).1) heq
    · intro σ _
      let τ : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ U)).symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans (Equiv.sumCompl (· ∈ U)))
      refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩, ?_⟩
      · simp [τ, Equiv.sumCompl_symm_apply_of_pos hu]
      · ext ⟨x, hx⟩
        simp [τ]
  rw [hSH, hH, Fintype.card_perm]
  have hc : Fintype.card {x : Fin n // x ∉ U} = n - U.card := by
    have h1 : Fintype.card {x : Fin n // x ∉ U} = (Finset.univ \ U).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hc]

/-- Exact count of even permutations in `A_n` agreeing with an injection `f` on `U` (`|U| + 2 ≤ n`). -/
private lemma card_alt_agree_on (U : Finset (Fin n)) (hU : U.card + 2 ≤ n)
    (f : Fin n → Fin n) (hf : Set.InjOn f (U : Set (Fin n))) :
    2 * (Finset.univ.filter fun π : Alt n => ∀ u ∈ U, π.1 u = f u).card =
      (n - U.card).factorial := by
  classical
  let S := Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ u ∈ U, π u = f u
  let S_even := S.filter fun π => Equiv.Perm.sign π = 1
  let S_odd := S.filter fun π => Equiv.Perm.sign π = -1
  have hA : (Finset.univ.filter fun π : Alt n => ∀ u ∈ U, π.1 u = f u).card = S_even.card := by
    refine Finset.card_bij (fun π _ => π.1) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩,
        Equiv.Perm.mem_alternatingGroup.mp π.2⟩
    · intro π₁ _ π₂ _ h; exact Subtype.ext h
    · intro π hπ
      obtain ⟨hπS, hsign⟩ := Finset.mem_filter.mp hπ
      exact ⟨⟨π, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπS).2⟩, rfl⟩
  have hcompl_card : 2 ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ U).card)
  have haU : a ∉ U := (Finset.mem_sdiff.mp ha).2
  have hbU : b ∉ U := (Finset.mem_sdiff.mp hb).2
  let t : Equiv.Perm (Fin n) := Equiv.swap a b
  have ht_sign : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap hab
  have heq_eo : S_even.card = S_odd.card := by
    refine Finset.card_bij (fun π _ => π * t) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπS, hsign⟩ := Finset.mem_filter.mp hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩, ?_⟩
      · change π (t u) = f u
        have hua : u ≠ a := fun h => haU (h ▸ hu)
        have hub : u ≠ b := fun h => hbU (h ▸ hu)
        rw [Equiv.swap_apply_of_ne_of_ne hua hub]
        exact (Finset.mem_filter.mp hπS).2 u hu
      · rw [map_mul, hsign, ht_sign, one_mul]
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro π hπ
      obtain ⟨hπS, hsign⟩ := Finset.mem_filter.mp hπ
      refine ⟨π * t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩, ?_⟩, ?_⟩
      · change π (t u) = f u
        have hua : u ≠ a := fun h => haU (h ▸ hu)
        have hub : u ≠ b := fun h => hbU (h ▸ hu)
        rw [Equiv.swap_apply_of_ne_of_ne hua hub]
        exact (Finset.mem_filter.mp hπS).2 u hu
      · rw [map_mul, hsign, ht_sign]; decide
      · simp [mul_assoc, t]
  have hpart : S_even.card + S_odd.card = S.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext π
      simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
        · exact Or.inl ⟨h, hs⟩
        · exact Or.inr ⟨h, hs⟩
    · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  rw [hA]
  have hS : S.card = (n - U.card).factorial := card_perm_agree_on U f hf
  omega

/-- Exact count of even permutations agreeing with `f` on `U` and mapping `A` (disjoint from `U`) outside `B`. -/
private lemma card_alt_agree_and_avoid (U A B : Finset (Fin n)) (hdisj : Disjoint U A)
    (hUA : U.card + A.card + 2 ≤ n) (f : Fin n → Fin n) (hf : Set.InjOn f (U : Set (Fin n))) :
    2 * (Finset.univ.filter fun π : Alt n => (∀ u ∈ U, π.1 u = f u) ∧ ∀ a ∈ A, π.1 a ∉ B).card =
      ((Finset.univ \ (U.image f ∪ B)).card.descFactorial A.card) * (n - U.card - A.card).factorial := by
  classical
  induction A using Finset.induction_on generalizing U f with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.card_empty,
      Nat.descFactorial_zero, one_mul, Nat.sub_zero]
    exact card_alt_agree_on U (by simpa using hUA) f hf
  | @insert a A' haA ih =>
    have haU : a ∉ U := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a A')
    have hdisj' : Disjoint (insert a U) A' := by
      rw [Finset.disjoint_insert_left]
      exact ⟨haA, Disjoint.mono_right (Finset.subset_insert a A') hdisj⟩
    have hcard_ins : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem haU
    have hcard_A : (insert a A').card = A'.card + 1 := Finset.card_insert_of_notMem haA
    let R := Finset.univ \ (U.image f ∪ B)
    let S := Finset.univ.filter fun π : Alt n => (∀ u ∈ U, π.1 u = f u) ∧ ∀ x ∈ insert a A', π.1 x ∉ B
    have hpart : S = R.biUnion fun y =>
        Finset.univ.filter fun π : Alt n =>
          (∀ u ∈ insert a U, π.1 u = Function.update f a y u) ∧ ∀ x ∈ A', π.1 x ∉ B := by
      ext π
      simp only [S, R, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or]
      constructor
      · rintro ⟨hU, hA⟩
        refine ⟨π.1 a, ⟨?_, hA a (Finset.mem_insert_self a A')⟩, ?_, fun x hx => hA x (Finset.mem_insert_of_mem hx)⟩
        · rintro ⟨u, hu, heq⟩
          have : π.1 u = π.1 a := (hU u hu).trans heq
          exact haU (π.1.injective this ▸ hu)
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huU
          · simp
          · have hua : u ≠ a := fun h => haU (h ▸ huU)
            rw [Function.update_of_ne hua]; exact hU u huU
      · rintro ⟨y, ⟨hyf, hyB⟩, hU, hA⟩
        have hπa : π.1 a = y := by simpa using hU a (Finset.mem_insert_self a U)
        refine ⟨fun u hu => ?_, fun x hx => ?_⟩
        · have := hU u (Finset.mem_insert_of_mem hu)
          have hua : u ≠ a := fun h => haU (h ▸ hu)
          rwa [Function.update_of_ne hua] at this
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · rwa [hπa]
          · exact hA x hx'
    have hdisj_y : (R : Set (Fin n)).PairwiseDisjoint fun y =>
        Finset.univ.filter fun π : Alt n =>
          (∀ u ∈ insert a U, π.1 u = Function.update f a y u) ∧ ∀ x ∈ A', π.1 x ∉ B := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      have e1 : π.1 a = y₁ := by simpa using (Finset.mem_filter.mp h1).2.1 a (Finset.mem_insert_self a U)
      have e2 : π.1 a = y₂ := by simpa using (Finset.mem_filter.mp h2).2.1 a (Finset.mem_insert_self a U)
      exact hne (e1.symm.trans e2)
    have hcard_S : 2 * S.card = ∑ y ∈ R, 2 * (Finset.univ.filter fun π : Alt n =>
        (∀ u ∈ insert a U, π.1 u = Function.update f a y u) ∧ ∀ x ∈ A', π.1 x ∉ B).card := by
      rw [hpart, Finset.card_biUnion hdisj_y, Finset.mul_sum]
    rw [hcard_S]
    have hterm : ∀ y ∈ R, 2 * (Finset.univ.filter fun π : Alt n =>
        (∀ u ∈ insert a U, π.1 u = Function.update f a y u) ∧ ∀ x ∈ A', π.1 x ∉ B).card =
        ((R.card - 1).descFactorial A'.card) * (n - U.card - (A'.card + 1)).factorial := by
      intro y hy
      have hy_not_img : y ∉ U.image f := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left B h)
      have hy_not_B : y ∉ B := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right (U.image f) h)
      have hfinj : Set.InjOn (Function.update f a y) ((insert a U : Finset (Fin n)) : Set (Fin n)) := by
        intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hv
        by_cases hua : u = a
        · by_cases hva : v = a
          · exact hua.trans hva.symm
          · have hvU : v ∈ U := hv.resolve_left hva
            rw [hua, Function.update_self, Function.update_of_ne hva] at huv
            exact absurd (huv ▸ Finset.mem_image_of_mem f hvU) hy_not_img
        · have huU : u ∈ U := hu.resolve_left hua
          by_cases hva : v = a
          · rw [hva, Function.update_self, Function.update_of_ne hua] at huv
            exact absurd (huv.symm ▸ Finset.mem_image_of_mem f huU) hy_not_img
          · have hvU : v ∈ U := hv.resolve_left hva
            rw [Function.update_of_ne hua, Function.update_of_ne hva] at huv
            exact hf huU hvU huv
      have hrec := ih (insert a U) hdisj' (by omega) (Function.update f a y) hfinj
      have himg_eq : (insert a U).image (Function.update f a y) = insert y (U.image f) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases hu with rfl | huU
          · exact Or.inl (by simp)
          · have hua : u ≠ a := fun h => haU (h ▸ huU)
            exact Or.inr ⟨u, huU, by rw [Function.update_of_ne hua]⟩
        · intro hz
          rcases hz with rfl | ⟨u, huU, rfl⟩
          · exact ⟨a, Or.inl rfl, by simp⟩
          · have hua : u ≠ a := fun h => haU (h ▸ huU)
            exact ⟨u, Or.inr huU, by rw [Function.update_of_ne hua]⟩
      have hR' : Finset.univ \ ((insert a U).image (Function.update f a y) ∪ B) = R.erase y := by
        ext z
        simp only [R, himg_eq, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [hrec, hR', Finset.card_erase_of_mem hy, hcard_ins, show n - (U.card + 1) - A'.card = n - U.card - (A'.card + 1) by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard_A, ← mul_assoc]
    congr 1
    rcases Nat.eq_zero_or_pos R.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]; simp only [Nat.succ_sub_one, Nat.succ_descFactorial_succ]

private lemma descFactorial_ratio_le_exp {m k r : ℕ} (hm : 0 < m) (hkr : k + r ≤ m) :
    ((m - k).descFactorial r : ℝ) / (m.descFactorial r : ℝ) ≤
      Real.exp (-(k : ℝ) * (r : ℝ) / (m : ℝ)) := by
  have hprod : ∀ j, j ≤ r →
      ((m - k).descFactorial j : ℝ) / (m.descFactorial j : ℝ) ≤
        Real.exp (-(k : ℝ) * (j : ℝ) / (m : ℝ)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hih := ih (by omega)
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
      have hden_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by
        have : 0 < m - j := by omega
        exact_mod_cast this
      have hstep : ((m - k - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) ≤ Real.exp (-(k : ℝ) / (m : ℝ)) := by
        have hsub : ((m - k - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) = 1 - (k : ℝ) / ((m - j : ℕ) : ℝ) := by
          have : m - k - j + k = m - j := by omega
          have hR : ((m - k - j : ℕ) : ℝ) + (k : ℝ) = ((m - j : ℕ) : ℝ) := by exact_mod_cast this
          field_simp; linarith
        rw [hsub]
        have hmj : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
        have hdiv : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) / ((m - j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) hden_pos hmj
        have hexp : 1 - (k : ℝ) / (m : ℝ) ≤ Real.exp (-(k : ℝ) / (m : ℝ)) := by
          rw [neg_div]
          linarith [Real.add_one_le_exp (-((k : ℝ) / (m : ℝ)))]
        linarith
      have hmul_e : Real.exp (-(k : ℝ) * ((j + 1 : ℕ) : ℝ) / (m : ℝ)) =
          Real.exp (-(k : ℝ) / (m : ℝ)) * Real.exp (-(k : ℝ) * (j : ℝ) / (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hmul_e]
      exact mul_le_mul hstep hih (by positivity) (Real.exp_nonneg _)
  exact hprod r le_rfl

/-- The exact probability that an even permutation maps every member of `J` outside `J`. -/
theorem avoidance_density_eq (hn : 4 ≤ n) (J : Finset (Fin n)) (hJ : 2*J.card ≤ n) :
    ((Finset.univ.filter fun π : alternatingGroup (Fin n) => ∀ a ∈ J, π.1 a ∉ J).card : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) =
      ((n-J.card).descFactorial J.card : ℝ) / (n.descFactorial J.card : ℝ) := by
  classical
  let S := Finset.univ.filter fun π : Alt n => ∀ a ∈ J, π.1 a ∉ J
  have hc := card_alt_agree_and_avoid (∅ : Finset (Fin n)) J J (by simp)
    (by simp; omega) id (by simp)
  have count : 2*S.card = (n-J.card).descFactorial J.card*(n-J.card).factorial := by
    simpa [S,Finset.card_sdiff] using hc
  have fac : n.factorial = n.descFactorial J.card*(n-J.card).factorial := by
    rw [mul_comm, Nat.factorial_mul_descFactorial (by omega)]
  have alt : 2*Fintype.card (Alt n) = n.descFactorial J.card*(n-J.card).factorial := (card_alt (by omega)).trans fac
  have countR : (2 : ℝ)*S.card = ((n-J.card).descFactorial J.card : ℝ)*((n-J.card).factorial : ℝ) := by
    exact_mod_cast count
  have altR : (2 : ℝ)*(Fintype.card (Alt n) : ℝ) = (n.descFactorial J.card : ℝ)*((n-J.card).factorial : ℝ) := by
    exact_mod_cast alt
  have pos : (((n-J.card).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n-J.card)).ne'
  change (S.card : ℝ)/(Fintype.card (Alt n) : ℝ) = _
  calc
    _ = ((2 : ℝ)*S.card)/(2*(Fintype.card (Alt n) : ℝ)) :=
      (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
    _ = _ := by rw [countR,altR,mul_div_mul_right _ _ pos]

/-- Avoidance of the set `J` by all of its images has exponentially small density. -/
theorem avoidance_le (hn : 4 ≤ n) (J : Finset (Fin n)) (hJ : 2*J.card ≤ n) :
    ((Finset.univ.filter fun π : alternatingGroup (Fin n) => ∀ a ∈ J, π.1 a ∉ J).card : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ≤ Real.exp (-((J.card : ℝ)^2)/(n : ℝ)) := by
  rw [avoidance_density_eq hn J hJ]
  simpa only [sq,neg_mul] using descFactorial_ratio_le_exp (k := J.card) (r := J.card) (m := n)
    (by omega) (by omega)

end OMA.GreenStability

end

section

/- The index bound from Keevash–Lifshitz–Minzer, Lemma 6.2, for a single star.
The absolute bounds on the individual permutation cells are the only
product-free estimates used in this step. -/

namespace OMA.GreenStability

open Filter

theorem square_cap :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Set (alternatingGroup (Fin n))) (I : Finset (Fin n)) (B : ℝ),
      0 ≤ B →
      (∀ i ∈ I, ∀ j ∈ I, ((S ∩ {π | π.val i = j}).ncard : ℝ) /
        Fintype.card (alternatingGroup (Fin n)) ≤ B) →
      (n:ℝ)^(-10:ℝ) + 40*n*Real.log n*B <
        (S.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) →
      (I.card : ℝ)^2 ≤ 10*n*Real.log n := by
  filter_upwards [exists_truncated_square, eventually_ge_atTop 4] with n trunc hn S I B hB hcell hmass
  by_contra! hI
  obtain ⟨J,hJI,hhalf,hlo,hhi⟩ := trunc I hI
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have havoid := avoidance_le hn J hhalf
  have hexp : Real.exp (-((J.card:ℝ)^2)/(n:ℝ)) ≤ (n:ℝ)^(-10:ℝ) := by
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hnpos).mpr
    linarith
  have hcover := OMA.Green4Stability.density_le_avoid_add_uniform S J B
    (fun i hi j hj ↦ hcell i (hJI hi) j (hJI hj))
  exact (not_lt_of_ge (hcover.trans <| add_le_add (havoid.trans hexp)
    (mul_le_mul_of_nonneg_right hhi hB))) hmass

/-- The density threshold in the registered step dominates both truncation errors. -/
theorem square_cap_budget (C : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-10:ℝ) +
      40*n*Real.log n*(C*Real.log n^d*(n:ℝ)^(-(5:ℝ)/3)) <
      (n:ℝ)^(-(33:ℝ)/50) := by
  have h := OMA.Green4Stability.eventually_green4_witness_lt 1 (4*C) 0 d
  filter_upwards [h, eventually_ge_atTop 1] with n hh hn
  simp only [pow_zero, mul_one, one_mul] at hh
  have hr := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    (show (-10:ℝ) ≤ -(2:ℝ)/3 by norm_num)
  linarith

theorem square_cap_of_fibre_bound (C : ℝ) (d : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Set (alternatingGroup (Fin n))) (I : Finset (Fin n)),
      (∀ i ∈ I, ∀ j ∈ I, ((S ∩ {π | π.val i = j}).ncard : ℝ) /
        Fintype.card (alternatingGroup (Fin n)) ≤
        C*Real.log n^d*(n:ℝ)^(-(5:ℝ)/3)) →
      (n:ℝ)^(-(33:ℝ)/50) ≤ (S.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) →
      (I.card : ℝ)^2 ≤ 10*n*Real.log n := by
  filter_upwards [square_cap_budget C d, square_cap, eventually_ge_atTop 1] with n hb hc hn S I hf hS
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  exact hc S I _ (by positivity) hf (hb.trans_le hS)

end OMA.GreenStability

end

section

namespace OMA.Green4Stability

theorem alternating_density_rescale {n : ℕ} (hn : 3 ≤ n) (x : Fin n) (v : ℝ) :
    v / Fintype.card (alternatingGroup (Fin n)) =
      (v / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)) / n := by
  rw [← alternating_card_stabilizer hn x, Nat.cast_mul, div_div, mul_comm]


end OMA.Green4Stability

end

section

/- Applying the unbalanced three-set mixing estimate at two heavy fibres. -/

open Green4

namespace OMA.Green4Stability

theorem cells_of_mixing {n : ℕ} (hn : 3 ≤ n) (D : ℝ) (k : ℕ)
    (mix : ∀ (x : Fin n) (A B E : Set (MulAction.stabilizer (alternatingGroup (Fin n)) x)),
      (∀ a ∈ A, ∀ b ∈ B, a * b ∉ E) →
      (n:ℝ)^(-(1:ℝ)/3) ≤ (B.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) →
      (n:ℝ)^(-(1:ℝ)/3) ≤ (E.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) →
      (A.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x) ≤
        D * Real.log n ^ k * (n:ℝ)^(-(2:ℝ)/3))
    (S : Set (alternatingGroup (Fin n))) (hS : ProdFree S) (x : Fin n) (I : Set (Fin n))
    (heavy : ∀ i ∈ I, (n:ℝ)^(-(1:ℝ)/3) ≤
      ({π ∈ S | π.val x = i}.ncard : ℝ) / Nat.card (MulAction.stabilizer (alternatingGroup (Fin n)) x)) :
    ∀ i ∈ I, ∀ j ∈ I, ({π ∈ S | π.val i = j}.ncard : ℝ) / Fintype.card (alternatingGroup (Fin n)) ≤
      D * Real.log n ^ k * (n:ℝ)^(-(5:ℝ)/3) := by
  intro i hi j hj
  obtain ⟨A,B,E,hA,hB,hE,free⟩ := alternating_fibre_triple hn hS x i j
  have h := mix x A B E free (hB.symm ▸ heavy i hi) (hE.symm ▸ heavy j hj)
  rw [hA] at h
  rw [alternating_density_rescale hn x]
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ hn0).mpr
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [mul_assoc (D * Real.log n ^ k), ← Real.rpow_add_one hn0.ne',
        show -(5:ℝ)/3+1= -(2:ℝ)/3 by norm_num]

theorem overlap_density_le_uniform {n : ℕ} (S : Set (alternatingGroup (Fin n))) (I : Set (Fin n))
    (B : ℝ) (cells : ∀ i ∈ I, ∀ j ∈ I, ({π ∈ S | π.val i = j}.ncard : ℝ) /
      Fintype.card (alternatingGroup (Fin n)) ≤ B) :
    ({π ∈ S | ¬ Disjoint (I.image π.val) I}.ncard : ℝ) /
      Fintype.card (alternatingGroup (Fin n)) ≤ (I.ncard : ℝ)^2 * B := by
  have pos : (0:ℝ) < Fintype.card (alternatingGroup (Fin n)) := by positivity
  apply (div_le_iff₀ pos).mpr
  rw [mul_assoc]
  exact overlap_ncard_le_uniform_real S I _ (fun i hi j hj ↦ (div_le_iff₀ pos).mp (cells i hi j hj))

end OMA.Green4Stability

end

section

/- Assemble the two structural inputs into KLM Theorem 1.2. -/

open Filter Green4

namespace OMA.R_Green4_large_green_4_R1_H2_R1

open OMA.Green4Stability

theorem main : H1 → H2 → OMA.R_Green4_large_green_4_R1.H2 := by
  rintro ⟨C,_,k,star⟩ ⟨D,hD,j,mixing⟩
  filter_upwards [star, mixing, GreenStability.square_cap_of_fibre_bound D j hD,
    eventually_green4_witness_lt C D k j, eventually_ge_atTop 3] with n hstar hm hcap hgap hn
  intro S free large
  obtain ⟨T,x,I,orientation,heavy,outside⟩ := hstar S free large
  have hT : ProdFree T := by
    rcases orientation with rfl | rfl
    · exact free
    · exact OMA.R_Green4_large_green_4_R1.inverse_product_free free
  have card : T.ncard = S.ncard := by
    rcases orientation with rfl | rfl
    · rfl
    · exact Set.ncard_image_of_injective _ inv_injective
  have cells := cells_of_mixing hn D j hm T hT x I heavy
  classical
  have cap : (I.ncard : ℝ)^2 ≤ 10 * n * Real.log n := by
    rw [Set.ncard_eq_toFinset_card']
    exact hcap T I.toFinset (fun i hi l hl ↦ cells i (by simpa using hi) l (by simpa using hl))
      (card.symm ▸ large)
  have logpos := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have Bpos : 0 ≤ D * Real.log n ^ j * (n:ℝ)^(-(5:ℝ)/3) := by positivity
  have hmodel := (model_error_le T x I).trans_lt <|
    (add_le_add outside ((overlap_density_le_uniform T I _ cells).trans
      (mul_le_mul_of_nonneg_right cap Bpos))).trans_lt hgap
  refine ⟨x,I,?_⟩
  rcases orientation with rfl | rfl
  · exact Or.inl hmodel
  · exact Or.inr (by rwa [inverse_error_ncard] at hmodel)

end OMA.R_Green4_large_green_4_R1_H2_R1

end
