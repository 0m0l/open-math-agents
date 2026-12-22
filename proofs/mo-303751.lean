import OMAStatements.S_mo_303751

open scoped BigOperators
open Finset

namespace OMA.S_mo_303751.Aux
open OMA.S_mo_303751

section Geo
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem relint_mono_of_span {s t : Set V}
    (hst : s ⊆ t) (h : affineSpan ℝ s = affineSpan ℝ t) :
    intrinsicInterior ℝ s ⊆ intrinsicInterior ℝ t := by
  unfold intrinsicInterior
  rw [h]
  exact Set.image_mono (interior_mono (Set.preimage_mono hst))

theorem relint_homothety [FiniteDimensional ℝ V] {K : Set V} (hK : Convex ℝ K) {p q : V}
    (hp : p ∈ intrinsicInterior ℝ K) (hq : q ∈ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    AffineMap.homothety q t p ∈ intrinsicInterior ℝ K := by
  let f : V ≃ᵃ[ℝ] V := AffineEquiv.homothetyUnitsMulHom q (Units.mk0 t ht0.ne')
  have hf : ∀ y, f y = AffineMap.homothety q t y := fun y => rfl
  have himg : f '' K ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hf, AffineMap.homothety_apply]
    have := hK hy hq (le_of_lt ht0) (sub_nonneg.mpr ht1) (by ring)
    convert this using 1
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  have hspan : affineSpan ℝ (f '' K) = affineSpan ℝ K := by
    apply le_antisymm (affineSpan_mono ℝ himg)
    rw [affineSpan_le]
    intro y hy
    have h1 : f q ∈ affineSpan ℝ (f '' K) := subset_affineSpan ℝ _ ⟨q, hq, rfl⟩
    have h2 : f y ∈ affineSpan ℝ (f '' K) := subset_affineSpan ℝ _ ⟨y, hy, rfl⟩
    have := AffineMap.lineMap_mem (t⁻¹) h1 h2
    rw [SetLike.mem_coe]
    convert this using 1
    rw [hf, hf, AffineMap.lineMap_apply, AffineMap.homothety_apply, AffineMap.homothety_apply]
    simp only [vsub_eq_sub, vadd_eq_add, sub_self, smul_zero, zero_add, add_sub_cancel_right]
    rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    abel
  apply relint_mono_of_span himg hspan
  rw [AffineEquiv.intrinsicInterior_image]
  exact ⟨p, hp, rfl⟩

theorem zero_mem_relint [FiniteDimensional ℝ V] {K : Set V} (hK : Convex ℝ K) (h0 : (0:V) ∈ K)
    (hneg : ∀ y ∈ K, -y ∈ K) : (0:V) ∈ intrinsicInterior ℝ K := by
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior hK ⟨0, h0⟩
  let g : V ≃ᵃ[ℝ] V := (LinearEquiv.neg ℝ).toAffineEquiv
  have hg : ∀ y, g y = -y := fun y => rfl
  have hgK : g '' K = K := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hg]; exact hneg x hx
    · intro hy; exact ⟨-y, hneg y hy, by rw [hg, neg_neg]⟩
  have hmp : -p ∈ intrinsicInterior ℝ K := by
    rw [← hgK, AffineEquiv.intrinsicInterior_image]; exact ⟨p, hp, hg p⟩
  have := relint_homothety hK hp (intrinsicInterior_subset hmp) (t := 1/2) (by norm_num) (by norm_num)
  convert this using 1
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

theorem mem_relint_of_smul [FiniteDimensional ℝ V] {K : Set V} (hK : Convex ℝ K) (h0 : (0:V) ∈ K)
    (hneg : ∀ y ∈ K, -y ∈ K) {a : ℝ} (ha : 1 < a) {z : V} (hz : a • z ∈ K) :
    z ∈ intrinsicInterior ℝ K := by
  have := relint_homothety hK (zero_mem_relint hK h0 hneg) hz (t := 1 - a⁻¹)
    (by have := inv_lt_one_of_one_lt₀ ha; linarith)
    (by have := inv_pos.mpr (by linarith : (0:ℝ) < a); linarith)
  convert this using 1
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add, zero_sub, smul_neg, smul_smul]
  rw [show (1 - a⁻¹) * a = a - 1 by field_simp, sub_smul, one_smul]
  abel

theorem exists_gt_one_smul_mem {K : Set V} (h0 : (0:V) ∈ K) {z : V}
    (hz : z ∈ intrinsicInterior ℝ K) : ∃ a : ℝ, 1 < a ∧ a • z ∈ K := by
  rw [mem_intrinsicInterior] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have h0' : (0:V) ∈ affineSpan ℝ K := subset_affineSpan ℝ K h0
  have hmem : ∀ s : ℝ, s • (y:V) ∈ affineSpan ℝ K := by
    intro s
    have := AffineMap.lineMap_mem s h0' y.2
    simpa [AffineMap.lineMap_apply] using this
  let g : ℝ → affineSpan ℝ K := fun s => ⟨s • (y:V), hmem s⟩
  have hg : Continuous g := (continuous_id.smul continuous_const).subtype_mk _
  have hg1 : g 1 = y := by ext; simp [g]
  have hopen : g ⁻¹' interior ((↑) ⁻¹' K) ∈ nhds (1:ℝ) := by
    apply hg.continuousAt.preimage_mem_nhds
    rw [hg1]; exact isOpen_interior.mem_nhds hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
  refine ⟨1 + ε/2, by linarith, ?_⟩
  have hb : (1 + ε/2) ∈ Metric.ball (1:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos] <;> linarith
  have h3 : g (1 + ε/2) ∈ interior ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := hball hb
  have h4 := interior_subset h3
  exact h4

end Geo

theorem mem_ball_iff {n : ℕ} {r : ℝ} (x : LatticePoint n) :
    x ∈ latticeBall n r ↔ (∀ i, -⌊r⌋ ≤ x i ∧ x i ≤ ⌊r⌋) ∧ (∑ i, ((x i : ℤ) : ℝ) ^ 2) ≤ r ^ 2 := by
  simp [latticeBall, Fintype.mem_piFinset]

theorem mem_ball_of_mem_hull {n : ℕ} {r : ℝ} (z : LatticePoint n)
    (hz : realPoint z ∈ convexHull ℝ (realPoint '' (latticeBall n r : Set (LatticePoint n)))) :
    z ∈ latticeBall n r := by
  set m : ℝ := ((⌊r⌋ : ℤ) : ℝ)
  let C1 : Set (Fin n → ℝ) := {y | ∀ i, -m ≤ y i ∧ y i ≤ m}
  let C2 : Set (Fin n → ℝ) := {y | ∑ i, y i ^ 2 ≤ r ^ 2}
  have hC1 : Convex ℝ C1 := by
    have : C1 = Set.pi Set.univ (fun _ => Set.Icc (-m) m) := by ext y; simp only [C1, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    rw [this]; exact convex_pi (fun _ _ => convex_Icc _ _)
  have hC2 : Convex ℝ C2 := by
    intro x hx y hy a b ha hb hab
    simp only [C2, Set.mem_ofPred_eq] at hx hy ⊢
    have h1 : ∀ i, (a • x + b • y) i ^ 2 ≤ a * x i ^ 2 + b * y i ^ 2 := by
      intro i
      have := (Even.convexOn_pow (𝕜 := ℝ) even_two).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
      simpa using this
    calc ∑ i, (a • x + b • y) i ^ 2 ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := Finset.sum_le_sum (fun i _ => h1 i)
      _ = a * ∑ i, x i ^ 2 + b * ∑ i, y i ^ 2 := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * r ^ 2 + b * r ^ 2 := by gcongr
      _ = r ^ 2 := by rw [← add_mul, hab, one_mul]
  have hsub : realPoint '' (latticeBall n r : Set (LatticePoint n)) ⊆ C1 ∩ C2 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, mem_ball_iff] at hx
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · simp only [realPoint, m]; exact_mod_cast (hx.1 i).1
    · simp only [realPoint, m]; exact_mod_cast (hx.1 i).2
    · simpa [C2, realPoint] using hx.2
  have := convexHull_min hsub (hC1.inter hC2) hz
  rw [mem_ball_iff]
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · have := (this.1 i).1; simp only [realPoint, m] at this; exact_mod_cast this
  · have := (this.1 i).2; simp only [realPoint, m] at this; exact_mod_cast this
  · simpa [C2, realPoint] using this.2


section Comb
variable {n : ℕ}

def pt (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) : LatticePoint n := fun i => x (σ.symm i)

theorem permutePoints_eq (σ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    permutePoints σ A = A.image (pt σ) := by
  simp only [permutePoints]; rfl

theorem pt_mul (σ τ : Equiv.Perm (Fin n)) (x : LatticePoint n) : pt (σ * τ) x = pt σ (pt τ x) := by
  funext i; simp [pt, Equiv.Perm.mul_def]

theorem pt_one (x : LatticePoint n) : pt 1 x = x := by funext i; rfl

theorem pt_neg (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) : pt σ (-x) = - pt σ x := by
  funext i; simp [pt]

theorem pt_zero (σ : Equiv.Perm (Fin n)) : pt σ 0 = 0 := by funext i; simp [pt]

theorem pt_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (pt σ) := by
  intro x y h
  funext i
  have := congrFun h (σ i)
  simpa [pt] using this

theorem pt_eq_zero {σ : Equiv.Perm (Fin n)} {x : LatticePoint n} : pt σ x = 0 ↔ x = 0 := by
  constructor
  · intro h; apply pt_injective σ; rw [h, pt_zero]
  · rintro rfl; exact pt_zero σ

theorem mem_pp {σ : Equiv.Perm (Fin n)} {A : Finset (LatticePoint n)} {x : LatticePoint n} :
    x ∈ permutePoints σ A ↔ ∃ y ∈ A, pt σ y = x := by
  rw [permutePoints_eq, Finset.mem_image]

theorem pp_one (A : Finset (LatticePoint n)) : permutePoints 1 A = A := by
  rw [permutePoints_eq, show pt (1 : Equiv.Perm (Fin n)) = id from funext pt_one, Finset.image_id]

theorem pp_mul (σ τ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    permutePoints (σ * τ) A = permutePoints σ (permutePoints τ A) := by
  simp only [permutePoints_eq, Finset.image_image]
  congr 1

theorem pp_card (σ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    (permutePoints σ A).card = A.card := by
  rw [permutePoints_eq]; exact Finset.card_image_of_injective _ (pt_injective σ)

theorem pp_mono {σ : Equiv.Perm (Fin n)} {A B : Finset (LatticePoint n)} (h : A ⊆ B) :
    permutePoints σ A ⊆ permutePoints σ B := by
  simp only [permutePoints_eq]; exact Finset.image_subset_image h

theorem pp_pow_fixed {σ : Equiv.Perm (Fin n)} {S : Finset (LatticePoint n)}
    (h : permutePoints σ S = S) (k : ℕ) : permutePoints (σ ^ k) S = S := by
  induction k with
  | zero => simp [pp_one]
  | succ k ih => rw [pow_succ', pp_mul, ih, h]

theorem pp_pair (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    permutePoints σ {x, -x} = {pt σ x, -pt σ x} := by
  rw [permutePoints_eq]; simp [pt_neg]

variable {r : ℝ}

theorem zero_mem_ball (hr : 0 ≤ r) : (0 : LatticePoint n) ∈ latticeBall n r := by
  rw [mem_ball_iff]
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.zero_apply, Left.neg_nonpos_iff]; exact Int.floor_nonneg.mpr hr
  · simp only [Pi.zero_apply]; exact Int.floor_nonneg.mpr hr
  · simp; positivity

theorem neg_mem_ball {x : LatticePoint n} (hx : x ∈ latticeBall n r) : -x ∈ latticeBall n r := by
  rw [mem_ball_iff] at *
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.neg_apply, neg_le_neg_iff]; exact (hx.1 i).2
  · simp only [Pi.neg_apply]; linarith [(hx.1 i).1]
  · simpa using hx.2

theorem pt_mem_ball (σ : Equiv.Perm (Fin n)) {x : LatticePoint n} (hx : x ∈ latticeBall n r) :
    pt σ x ∈ latticeBall n r := by
  rw [mem_ball_iff] at *
  refine ⟨fun i => hx.1 (σ.symm i), ?_⟩
  have : (∑ i, ((pt σ x i : ℤ) : ℝ) ^ 2) = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
    simp only [pt]
    exact Equiv.sum_comp σ.symm (fun i => ((x i : ℤ) : ℝ) ^ 2)
  rw [this]; exact hx.2

theorem mem_pairs {P : OppositePair n} :
    P ∈ oppositePairs n r ↔ ∃ x ∈ latticeBall n r, x ≠ 0 ∧ ({x, -x} : Finset _) = P := by
  simp only [oppositePairs, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨h0, hx⟩, he⟩; exact ⟨x, hx, h0, he⟩
  · rintro ⟨x, hx, h0, he⟩; exact ⟨x, ⟨h0, hx⟩, he⟩

theorem pair_eq_of_mem {x y : LatticePoint n} (h : y ∈ ({x, -x} : Finset (LatticePoint n))) :
    ({y, -y} : Finset (LatticePoint n)) = {x, -x} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · rw [neg_neg, Finset.pair_comm]

theorem pair_facts {P : OppositePair n} (hP : P ∈ oppositePairs n r) :
    (0 : LatticePoint n) ∉ P ∧ P ⊆ latticeBall n r ∧ (∀ y ∈ P, -y ∈ P) ∧ P.Nonempty ∧
      (∀ y ∈ P, ({y, -y} : Finset _) = P) := by
  obtain ⟨x, hx, hx0, rfl⟩ := mem_pairs.mp hP
  refine ⟨?_, ?_, ?_, ⟨x, by simp⟩, fun y hy => pair_eq_of_mem hy⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx0 h.symm, fun h => hx0 (by rw [← neg_eq_zero, ← h])⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hx
    · exact neg_mem_ball hx
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    rcases hy with rfl | rfl <;> simp

theorem pair_of_mem {x : LatticePoint n} (hx : x ∈ latticeBall n r) (hx0 : x ≠ 0) :
    ({x, -x} : Finset _) ∈ oppositePairs n r := mem_pairs.mpr ⟨x, hx, hx0, rfl⟩

theorem pp_mem_pairs (σ : Equiv.Perm (Fin n)) {P : OppositePair n} (hP : P ∈ oppositePairs n r) :
    permutePoints σ P ∈ oppositePairs n r := by
  obtain ⟨x, hx, hx0, rfl⟩ := mem_pairs.mp hP
  rw [pp_pair]
  exact pair_of_mem (pt_mem_ball σ hx) (fun h => hx0 (pt_eq_zero.mp h))

theorem pair_mem_of_subset {T : Finset (OppositePair n)} (hT : T ⊆ oppositePairs n r)
    {Q : OppositePair n} (hQ : Q ∈ oppositePairs n r) (hsub : Q ⊆ insert 0 (T.biUnion id)) :
    Q ∈ T := by
  obtain ⟨h0, -, -, ⟨x, hx⟩, hpair⟩ := pair_facts hQ
  have := hsub hx
  rw [Finset.mem_insert, Finset.mem_biUnion] at this
  rcases this with rfl | ⟨Q', hQ', hxQ'⟩
  · exact absurd hx h0
  · have e1 := hpair x hx
    have e2 := (pair_facts (hT hQ')).2.2.2.2 x hxQ'
    rw [← e1, e2]; exact hQ'

end Comb

section Cyc
variable {n : ℕ} {r : ℝ}

noncomputable def orb (σ : Equiv.Perm (Fin n)) (P : OppositePair n) : Finset (OppositePair n) :=
  (Finset.range (orderOf σ)).image fun j => permutePoints (σ ^ j) P

theorem mem_cycles {σ : Equiv.Perm (Fin n)} {c : Finset (OppositePair n)} :
    c ∈ cyclesOfPairs r σ ↔ ∃ P ∈ oppositePairs n r, orb σ P = c := by
  simp only [cyclesOfPairs, Finset.mem_image]; rfl

theorem mem_orb {σ : Equiv.Perm (Fin n)} {P Q : OppositePair n} :
    Q ∈ orb σ P ↔ ∃ k : ℕ, permutePoints (σ ^ k) P = Q := by
  simp only [orb, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, -, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k % orderOf σ, Nat.mod_lt _ (orderOf_pos σ), by rw [pow_mod_orderOf]⟩

theorem self_mem_orb (σ : Equiv.Perm (Fin n)) (P : OppositePair n) : P ∈ orb σ P :=
  mem_orb.mpr ⟨0, by simp [pp_one]⟩

theorem orb_eq_of_mem {σ : Equiv.Perm (Fin n)} {P Q : OppositePair n} (h : Q ∈ orb σ P) :
    orb σ Q = orb σ P := by
  obtain ⟨i, rfl⟩ := mem_orb.mp h
  ext X
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + i, by rw [pow_add, pp_mul]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k + (orderOf σ - 1) * i, ?_⟩
    rw [← pp_mul, ← pow_add]
    congr 1
    have h1 : k + (orderOf σ - 1) * i + i = k + orderOf σ * i := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
      rw [hm, Nat.succ_sub_one, Nat.succ_mul]; ring
    rw [h1, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

theorem cycle_subset_pairs {σ : Equiv.Perm (Fin n)} {c : Finset (OppositePair n)}
    (hc : c ∈ cyclesOfPairs r σ) : c ⊆ oppositePairs n r := by
  obtain ⟨P, hP, rfl⟩ := mem_cycles.mp hc
  intro Q hQ; obtain ⟨k, rfl⟩ := mem_orb.mp hQ; exact pp_mem_pairs _ hP

theorem cycle_eq {σ : Equiv.Perm (Fin n)} {c c' : Finset (OppositePair n)} {Q : OppositePair n}
    (hc : c ∈ cyclesOfPairs r σ) (hc' : c' ∈ cyclesOfPairs r σ) (hQ : Q ∈ c) (hQ' : Q ∈ c') :
    c = c' := by
  obtain ⟨P, -, rfl⟩ := mem_cycles.mp hc
  obtain ⟨P', -, rfl⟩ := mem_cycles.mp hc'
  rw [← orb_eq_of_mem hQ, ← orb_eq_of_mem hQ']

theorem exists_cycle (σ : Equiv.Perm (Fin n)) {P : OppositePair n} (hP : P ∈ oppositePairs n r) :
    ∃ c ∈ cyclesOfPairs r σ, P ∈ c :=
  ⟨orb σ P, mem_cycles.mpr ⟨P, hP, rfl⟩, self_mem_orb _ _⟩

theorem cycle_invariant {σ : Equiv.Perm (Fin n)} {c : Finset (OppositePair n)} {Q : OppositePair n}
    (hc : c ∈ cyclesOfPairs r σ) (hQ : Q ∈ c) : permutePoints σ Q ∈ c := by
  obtain ⟨P, -, rfl⟩ := mem_cycles.mp hc
  obtain ⟨k, rfl⟩ := mem_orb.mp hQ
  exact mem_orb.mpr ⟨k+1, by rw [pow_succ', pp_mul]⟩

theorem count_superset (σ : Equiv.Perm (Fin n)) (D : Finset (OppositePair n))
    (hD : D ⊆ oppositePairs n r) :
    ((cyclesOfPairs r σ).powerset.filter (fun K => D ⊆ K.biUnion id)).card =
      2 ^ ((cyclesOfPairs r σ).filter (fun C => Disjoint C D)).card := by
  classical
  set cyc := cyclesOfPairs r σ
  set M := cyc.filter (fun C => ¬ Disjoint C D)
  have key : ∀ K ⊆ cyc, (D ⊆ K.biUnion id ↔ M ⊆ K) := by
    intro K hK
    constructor
    · intro h c hc
      rw [Finset.mem_filter] at hc
      obtain ⟨hc, hnd⟩ := hc
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨Q, hQc, hQD⟩ := hnd
      have := h hQD
      rw [Finset.mem_biUnion] at this
      obtain ⟨c', hc', hQc'⟩ := this
      rw [cycle_eq hc (hK hc') hQc hQc']; exact hc'
    · intro h Q hQ
      obtain ⟨c, hc, hQc⟩ := exists_cycle σ (hD hQ)
      have : c ∈ M := Finset.mem_filter.mpr ⟨hc, Finset.not_disjoint_iff.mpr ⟨Q, hQc, hQ⟩⟩
      exact Finset.mem_biUnion.mpr ⟨c, h this, hQc⟩
  rw [← Finset.card_powerset]
  apply Finset.card_nbij' (fun K => K.filter (fun C => Disjoint C D)) (fun K => K ∪ M)
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK ⊢
    exact Finset.filter_subset_filter _ hK.1
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK ⊢
    have hsub : K ∪ M ⊆ cyc :=
      Finset.union_subset (hK.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    exact ⟨hsub, (key _ hsub).mpr Finset.subset_union_right⟩
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK
    have hM := (key K hK.1).mp hK.2
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, -⟩ | h2)
      · exact h1
      · exact hM h2
    · intro hc
      by_cases hd : Disjoint c D
      · exact Or.inl ⟨hc, hd⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨hK.1 hc, hd⟩)
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_powerset] at hK
    ext c
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h2 (Finset.mem_filter.mp h1).2
    · intro hc
      exact ⟨Or.inl hc, (Finset.mem_filter.mp (hK hc)).2⟩

end Cyc

theorem incl_excl {ι α : Type*} [DecidableEq α] [DecidableEq ι] (S : Finset ι) (u : ι → Finset α)
    (X : Finset (Finset α)) :
    ((S.filter (fun K => ∀ A ∈ X, ¬ A ⊆ u K)).card : ℤ) =
      ∑ F ∈ X.powerset, (-1 : ℤ) ^ F.card * ((S.filter (fun K => F.biUnion id ⊆ u K)).card : ℤ) := by
  have h1 : ∀ K, (X.filter (fun A => A ⊆ u K)).powerset =
      X.powerset.filter (fun F => F.biUnion id ⊆ u K) := by
    intro K; ext F
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.biUnion_subset_iff_forall_subset, id]
    constructor
    · intro h
      exact ⟨fun A hA => (Finset.mem_filter.mp (h hA)).1, fun A hA => (Finset.mem_filter.mp (h hA)).2⟩
    · rintro ⟨h1, h2⟩ A hA; exact Finset.mem_filter.mpr ⟨h1 hA, h2 A hA⟩
  simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  have h2 := Finset.sum_powerset_neg_one_pow_card (x := X.filter (fun A => A ⊆ u K))
  rw [h1, Finset.sum_filter] at h2
  have h3 : ∀ F : Finset (Finset α), (-1:ℤ) ^ F.card * (((if F.biUnion id ⊆ u K then 1 else 0 : ℕ)) : ℤ)
      = if F.biUnion id ⊆ u K then (-1:ℤ) ^ F.card else 0 := by
    intro F; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun F _ => h3 F), h2]
  by_cases hc : ∀ A ∈ X, ¬A ⊆ u K
  · rw [if_pos hc, if_pos (Finset.filter_eq_empty_iff.mpr hc)]; simp
  · rw [if_neg hc, if_neg (fun h => hc (Finset.filter_eq_empty_iff.mp h))]; simp

section Lat
variable {n : ℕ} {r : ℝ}

theorem formula_eq (σ : Equiv.Perm (Fin n)) :
    fixedCountFormula r σ = (((cyclesOfPairs r σ).powerset.filter
      (fun K => ∀ A ∈ forbiddenFamilies n r, ¬ A ⊆ K.biUnion id)).card : ℤ) := by
  classical
  rw [incl_excl]
  unfold fixedCountFormula
  apply Finset.sum_congr rfl
  intro F hF
  congr 1
  have hD : F.biUnion id ⊆ oppositePairs n r := by
    intro Q hQ
    rw [Finset.mem_biUnion] at hQ
    obtain ⟨A, hA, hQA⟩ := hQ
    have := (Finset.mem_powerset.mp hF) hA
    simp only [forbiddenFamilies, Finset.mem_filter, Finset.mem_powerset] at this
    exact this.1 hQA
  rw [count_superset σ _ hD]
  push_cast
  congr 2

theorem realPoint_neg (x : LatticePoint n) : realPoint (-x) = - realPoint x := by
  funext i; simp [realPoint]

theorem realPoint_zero : realPoint (0 : LatticePoint n) = 0 := by
  funext i; simp [realPoint]

theorem realPoint_injective : Function.Injective (realPoint : LatticePoint n → Fin n → ℝ) := by
  intro x y h; funext i; have := congrFun h i; simp only [realPoint] at this; exact_mod_cast this

theorem hull_neg {S : Finset (LatticePoint n)} (hS : ∀ x ∈ S, -x ∈ S) :
    ∀ y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))),
      -y ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) := by
  intro y hy
  have hs : -(realPoint '' (S : Set (LatticePoint n))) = realPoint '' (S : Set (LatticePoint n)) := by
    ext w
    rw [Set.mem_neg]
    constructor
    · rintro ⟨x, hx, hxw⟩
      exact ⟨-x, hS x hx, by rw [realPoint_neg, hxw, neg_neg]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, hS x hx, by rw [realPoint_neg]⟩
  rw [← hs, convexHull_neg, Set.mem_neg, neg_neg]
  exact hy

theorem mem_admissible {S : Finset (LatticePoint n)} :
    S ∈ admissible n r ↔ S ⊆ latticeBall n r ∧ 0 ∈ S ∧ (∀ x ∈ S, -x ∈ S) ∧
      ∀ z : LatticePoint n,
        realPoint z ∈ intrinsicInterior ℝ (convexHull ℝ (realPoint '' (S : Set _))) → z = 0 := by
  simp only [admissible, Finset.mem_filter, Finset.mem_powerset]

theorem mem_forbidden {A : Finset (OppositePair n)} :
    A ∈ forbiddenFamilies n r ↔ A ⊆ oppositePairs n r ∧ A.card ≤ n + 1 ∧
      ∃ z ∈ latticeBall n r, z ≠ 0 ∧ ∃ a : ℝ, 1 < a ∧ a • realPoint z ∈ convexHull ℝ
        (realPoint '' (↑(insert 0 (A.biUnion id)) : Set (LatticePoint n))) := by
  simp only [forbiddenFamilies, Finset.mem_filter, Finset.mem_powerset]

theorem geo1 {S : Finset (LatticePoint n)} (hS : S ∈ admissible n r)
    {A : Finset (OppositePair n)} (hA : A ∈ forbiddenFamilies n r) (hsub : ∀ Q ∈ A, Q ⊆ S) : False := by
  classical
  obtain ⟨-, h0, hneg, hrel⟩ := mem_admissible.mp hS
  obtain ⟨-, -, z, -, hz0, a, ha, hmem⟩ := mem_forbidden.mp hA
  have hins : insert 0 (A.biUnion id) ⊆ S := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨Q, hQ, hxQ⟩
    · exact h0
    · exact hsub Q hQ hxQ
  have hmem' : a • realPoint z ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) :=
    convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hins)) hmem
  have h0' : (0 : Fin n → ℝ) ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) :=
    subset_convexHull ℝ _ ⟨0, h0, realPoint_zero⟩
  exact hz0 (hrel z (mem_relint_of_smul (convex_convexHull ℝ _) h0' (hull_neg hneg) ha hmem'))

theorem geo2 {S : Finset (LatticePoint n)} (hSb : S ⊆ latticeBall n r) (h0 : 0 ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) {z : LatticePoint n} (hz0 : z ≠ 0)
    (hz : realPoint z ∈ intrinsicInterior ℝ (convexHull ℝ (realPoint '' (S : Set _)))) :
    ∃ A ∈ forbiddenFamilies n r, ∀ Q ∈ A, Q ⊆ S := by
  classical
  have h0' : (0 : Fin n → ℝ) ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) := subset_convexHull ℝ _ ⟨0, h0, realPoint_zero⟩
  have hzb : z ∈ latticeBall n r := by
    apply mem_ball_of_mem_hull
    exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hSb)) (intrinsicInterior_subset hz)
  obtain ⟨a, ha, haz⟩ := exists_gt_one_smul_mem h0' hz
  rw [convexHull_eq_union] at haz
  simp only [Set.mem_iUnion] at haz
  obtain ⟨t, hts, hind, hmem⟩ := haz
  have hcard : t.card ≤ n + 1 := by
    have := hind.card_le_finrank_succ
    rw [Fintype.card_coe] at this
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Fin n → ℝ)))
    rw [Module.finrank_fin_fun] at h2
    omega
  set t' := S.filter (fun x => realPoint x ∈ t)
  set A := (t'.erase 0).image (fun x => ({x, -x} : Finset (LatticePoint n)))
  have hA_sub : ∀ Q ∈ A, Q ⊆ S := by
    intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨x, hx, rfl⟩ := hQ
    have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hxS
    · exact hneg _ hxS
  refine ⟨A, ?_, hA_sub⟩
  rw [mem_forbidden]
  refine ⟨?_, ?_, z, hzb, hz0, a, ha, ?_⟩
  · intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨x, hx, rfl⟩ := hQ
    have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
    exact pair_of_mem (hSb hxS) (Finset.ne_of_mem_erase hx)
  · calc A.card ≤ (t'.erase 0).card := Finset.card_image_le
      _ ≤ t'.card := Finset.card_erase_le
      _ = (t'.image realPoint).card := (Finset.card_image_of_injective _ realPoint_injective).symm
      _ ≤ t.card := Finset.card_le_card (by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact (Finset.mem_filter.mp hx).2)
      _ ≤ n + 1 := hcard
  · refine convexHull_mono ?_ hmem
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hts hy
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion]
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · refine Or.inr ⟨{x, -x}, ?_, by simp⟩
      rw [Finset.mem_image]
      exact ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_filter.mpr ⟨hx, hy⟩⟩, rfl⟩

end Lat

section Fix
variable {n : ℕ} {r : ℝ}

theorem fixed_count (hr : 0 < r) (σ : Equiv.Perm (Fin n)) :
    ((admissible n r).filter (fun S => permutePoints σ S = S)).card =
      ((cyclesOfPairs r σ).powerset.filter
        (fun K => ∀ A ∈ forbiddenFamilies n r, ¬ A ⊆ K.biUnion id)).card := by
  classical
  apply Finset.card_nbij'
    (fun S => (cyclesOfPairs r σ).filter (fun c => ∀ Q ∈ c, Q ⊆ S))
    (fun K => insert 0 ((K.biUnion id).biUnion id))
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro A hA hAsub
    apply geo1 hS.1 hA
    intro Q hQ
    have := hAsub hQ
    rw [Finset.mem_biUnion] at this
    obtain ⟨c, hc, hQc⟩ := this
    exact (Finset.mem_filter.mp hc).2 Q hQc
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK ⊢
    obtain ⟨hKc, hgood⟩ := hK
    have hT : K.biUnion id ⊆ oppositePairs n r := by
      intro Q hQ
      rw [Finset.mem_biUnion] at hQ
      obtain ⟨c, hc, hQc⟩ := hQ
      exact cycle_subset_pairs (hKc hc) hQc
    have hmemΦ : ∀ x, x ∈ insert 0 ((K.biUnion id).biUnion id) ↔
        x = 0 ∨ ∃ Q ∈ K.biUnion id, x ∈ Q := by
      intro x; rw [Finset.mem_insert, Finset.mem_biUnion]; rfl
    have hball : insert 0 ((K.biUnion id).biUnion id) ⊆ latticeBall n r := by
      intro x hx
      rcases (hmemΦ x).mp hx with rfl | ⟨Q, hQ, hxQ⟩
      · exact zero_mem_ball hr.le
      · exact (pair_facts (hT hQ)).2.1 hxQ
    have hneg : ∀ x ∈ insert 0 ((K.biUnion id).biUnion id), -x ∈ insert 0 ((K.biUnion id).biUnion id) := by
      intro x hx
      rw [hmemΦ] at hx ⊢
      rcases hx with rfl | ⟨Q, hQ, hxQ⟩
      · left; exact neg_zero
      · right; exact ⟨Q, hQ, (pair_facts (hT hQ)).2.2.1 x hxQ⟩
    refine ⟨?_, ?_⟩
    · rw [mem_admissible]
      refine ⟨hball, Finset.mem_insert_self _ _, hneg, ?_⟩
      intro z hz
      by_contra hz0
      obtain ⟨A, hA, hAsub⟩ := geo2 hball (Finset.mem_insert_self _ _) hneg hz0 hz
      apply hgood A hA
      intro Q hQ
      exact pair_mem_of_subset hT ((mem_forbidden.mp hA).1 hQ) (hAsub Q hQ)
    · apply Finset.eq_of_subset_of_card_le _ (by rw [pp_card])
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_pp.mp hx
      rw [hmemΦ] at hy ⊢
      rcases hy with rfl | ⟨Q, hQ, hyQ⟩
      · left; exact pt_zero σ
      · right
        rw [Finset.mem_biUnion] at hQ
        obtain ⟨c, hc, hQc⟩ := hQ
        refine ⟨permutePoints σ Q, Finset.mem_biUnion.mpr ⟨c, hc, cycle_invariant (hKc hc) hQc⟩, ?_⟩
        exact mem_pp.mpr ⟨y, hyQ, rfl⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter] at hS
    obtain ⟨hS, hfix⟩ := hS
    obtain ⟨hSb, h0, hneg, -⟩ := mem_admissible.mp hS
    ext x
    rw [Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨Q, hQ, hxQ⟩)
      · exact h0
      · rw [Finset.mem_biUnion] at hQ
        obtain ⟨c, hc, hQc⟩ := hQ
        exact (Finset.mem_filter.mp hc).2 Q hQc hxQ
    · intro hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hP := pair_of_mem (hSb hx) hx0
        refine ⟨{x, -x}, Finset.mem_biUnion.mpr ⟨orb σ {x, -x}, ?_, self_mem_orb _ _⟩, by simp⟩
        refine Finset.mem_filter.mpr ⟨mem_cycles.mpr ⟨_, hP, rfl⟩, ?_⟩
        intro Q hQ
        obtain ⟨k, rfl⟩ := mem_orb.mp hQ
        rw [← pp_pow_fixed hfix k]
        apply pp_mono
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hx
        · exact hneg _ hx
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK
    obtain ⟨hKc, -⟩ := hK
    have hT : K.biUnion id ⊆ oppositePairs n r := by
      intro Q hQ
      rw [Finset.mem_biUnion] at hQ
      obtain ⟨c, hc, hQc⟩ := hQ
      exact cycle_subset_pairs (hKc hc) hQc
    ext c
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hc, hall⟩
      obtain ⟨P, hP, rfl⟩ := mem_cycles.mp hc
      have := pair_mem_of_subset hT hP (hall P (self_mem_orb _ _))
      rw [Finset.mem_biUnion] at this
      obtain ⟨c', hc', hPc'⟩ := this
      rw [cycle_eq hc (hKc hc') (self_mem_orb _ _) hPc']
      exact hc'
    · intro hc
      refine ⟨hKc hc, ?_⟩
      intro Q hQ y hy
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨Q, Finset.mem_biUnion.mpr ⟨c, hc, hQ⟩, hy⟩)

end Fix

section Burn
variable {n : ℕ} {r : ℝ}

theorem adm_perm (σ : Equiv.Perm (Fin n)) {S : Finset (LatticePoint n)} (hS : S ∈ admissible n r) :
    permutePoints σ S ∈ admissible n r := by
  obtain ⟨hSb, h0, hneg, hrel⟩ := mem_admissible.mp hS
  rw [mem_admissible]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_pp.mp hx; exact pt_mem_ball σ (hSb hy)
  · exact mem_pp.mpr ⟨0, h0, pt_zero σ⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := mem_pp.mp hx; exact mem_pp.mpr ⟨-y, hneg y hy, pt_neg σ y⟩
  · intro z hz
    let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ σ.symm
    have hL : ∀ x, realPoint (pt σ x) = L.toAffineEquiv (realPoint x) := by
      intro x; funext i; rfl
    have h1 : realPoint '' (permutePoints σ S : Set (LatticePoint n)) =
        L.toAffineEquiv '' (realPoint '' (S : Set (LatticePoint n))) := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, mem_pp]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨realPoint y, ⟨y, hy, rfl⟩, (hL y).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨pt σ y, ⟨y, hy, rfl⟩, hL y⟩
    have hset : convexHull ℝ (realPoint '' (permutePoints σ S : Set (LatticePoint n))) =
        L.toAffineEquiv '' convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) := by
      rw [h1]
      exact (AffineMap.image_convexHull (L.toAffineEquiv : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) _).symm
    rw [hset, AffineEquiv.intrinsicInterior_image] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hw' : w = realPoint (pt σ⁻¹ z) := by
      apply L.toAffineEquiv.injective
      rw [hwz, ← hL, ← pt_mul, mul_inv_cancel, pt_one]
    rw [hw'] at hw
    have := hrel _ hw
    rw [← pt_one z, ← mul_inv_cancel σ, pt_mul, this, pt_zero]

noncomputable def admAction (n : ℕ) (r : ℝ) :
    MulAction (Equiv.Perm (Fin n)) {S // S ∈ admissible n r} where
  smul σ S := ⟨permutePoints σ S.1, adm_perm σ S.2⟩
  one_smul S := Subtype.ext (pp_one S.1)
  mul_smul σ τ S := Subtype.ext (pp_mul σ τ S.1)

noncomputable def orbF (S : Finset (LatticePoint n)) : Finset (Finset (LatticePoint n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ => permutePoints σ S

theorem orbF_pp (g : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n)) :
    orbF (permutePoints g S) = orbF S := by
  ext X
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩; exact ⟨σ * g, pp_mul _ _ _⟩
  · rintro ⟨τ, rfl⟩; exact ⟨τ * g⁻¹, by rw [← pp_mul, inv_mul_cancel_right]⟩

theorem orbitCount_eq : orbitCount n r = ((admissible n r).image orbF).card := by
  unfold orbitCount; rfl

theorem burnside (n : ℕ) (r : ℝ) :
    (Nat.factorial n) * orbitCount n r =
      ∑ σ : Equiv.Perm (Fin n), ((admissible n r).filter (fun S => permutePoints σ S = S)).card := by
  classical
  let _ := admAction n r
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G := Equiv.Perm (Fin n)) (X := {S // S ∈ admissible n r})
  have hfix : ∀ σ : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy {S // S ∈ admissible n r} σ)
      = ((admissible n r).filter (fun S => permutePoints σ S = S)).card := by
    intro σ
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2,
        congrArg Subtype.val (MulAction.mem_fixedBy.mp x.2)⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
        MulAction.mem_fixedBy.mpr (Subtype.ext (Finset.mem_filter.mp x.2).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have horb : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) {S // S ∈ admissible n r}))
      = orbitCount n r := by
    rw [orbitCount_eq, ← Fintype.card_coe]
    let f : Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) {S // S ∈ admissible n r}) →
        {X // X ∈ (admissible n r).image orbF} :=
      Quotient.lift (fun S => ⟨orbF S.1, Finset.mem_image_of_mem _ S.2⟩) (by
        intro a b hab
        have := MulAction.orbitRel_apply.mp hab
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp this
        apply Subtype.ext
        simp only
        rw [← hg]
        exact orbF_pp g b.1)
    apply Fintype.card_of_bijective (f := f)
    constructor
    · intro qa qb hq
      induction qa using Quotient.inductionOn with | h a => ?_
      induction qb using Quotient.inductionOn with | h b => ?_
      have h1 : orbF a.1 = orbF b.1 := congrArg Subtype.val hq
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      rw [MulAction.mem_orbit_iff]
      have : a.1 ∈ orbF b.1 := by
        rw [← h1]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, pp_one _⟩
      obtain ⟨g, -, hg⟩ := Finset.mem_image.mp this
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨X, hX⟩
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
      exact ⟨Quotient.mk _ ⟨S, hS⟩, rfl⟩
  rw [Finset.sum_congr rfl (fun σ _ => (hfix σ).symm), hB, horb, Fintype.card_perm,
    Fintype.card_fin, mul_comm]

end Burn

end OMA.S_mo_303751.Aux

theorem OMA.solution : type_of% @OMA.S_mo_303751.main := by
  intro n _ r hr
  constructor
  · rw [OMA.S_mo_303751.Aux.formula_eq, ← OMA.S_mo_303751.Aux.fixed_count hr,
      Finset.filter_true_of_mem (fun S _ => OMA.S_mo_303751.Aux.pp_one S)]
  · have h := OMA.S_mo_303751.Aux.burnside n r
    have h2 : ∀ σ : Equiv.Perm (Fin n), OMA.S_mo_303751.fixedCountFormula r σ =
        (((OMA.S_mo_303751.admissible n r).filter
          (fun S => OMA.S_mo_303751.permutePoints σ S = S)).card : ℤ) := by
      intro σ
      rw [OMA.S_mo_303751.Aux.formula_eq, ← OMA.S_mo_303751.Aux.fixed_count hr]
    rw [Finset.sum_congr rfl (fun σ _ => h2 σ)]
    exact_mod_cast h
