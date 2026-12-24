import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# Planar contact-graph boundary lemma (`Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H1`)

Credit: `@Stratkoss`

Proves `OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.H1`. Unit contacts of a 1-separated planar set form a non-crossing
straight-line graph; its geometric rotation system is a combinatorial map. Euler's
relation (via a maximal non-crossing triangulation and edge deletion) plus the outer
face walk through the supporting vertices `B` give the walk length bound `L ≤ 4b - 4`,
from which the cardinality bound on `B` and the short flat walk `a → b0 → c` follow.
-/

open Set Metric Real Finset
open scoped InnerProductSpace BigOperators Classical

namespace H1Planar

abbrev P2 := EuclideanSpace ℝ (Fin 2)

/- ### Section A1: Elementary trig & same-side unit-contact gap lemma -/

lemma sameSide_contact_dist_sq_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π) :
    (1 - cos a - cos b) ^ 2 + (sin a - sin b) ^ 2 < 1 := by
  have hs : 0 < (a + b) / 2 := by linarith
  have ht : (a + b) / 2 < π / 2 := by linarith
  have hc : 0 < cos ((a + b) / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩
  have hdiff : |(a - b) / 2| < (a + b) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlt : cos ((a + b) / 2) < cos ((a - b) / 2) := by
    rw [← cos_abs ((a - b) / 2)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hdiff
  have hu : sin a ^ 2 + cos a ^ 2 = 1 := sin_sq_add_cos_sq a
  have hv : sin b ^ 2 + cos b ^ 2 = 1 := sin_sq_add_cos_sq b
  have hcs := cos_add ((a + b) / 2) ((a - b) / 2)
  have hct := cos_sub ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at hcs
  rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at hct
  have hcd : cos (a + b) = cos ((a + b) / 2) ^ 2 - sin ((a + b) / 2) ^ 2 := by
    rw [show a + b = (a + b) / 2 + (a + b) / 2 by ring, cos_add]; ring_nf
  have hcsum : cos a + cos b = 2 * cos ((a + b) / 2) * cos ((a - b) / 2) := by linarith only [hcs, hct]
  have hsum := cos_add a b
  have hp := mul_pos hc (sub_pos.mpr hlt)
  nlinarith only [hu, hv, hcd, hcsum, hsum, hp, sin_sq_add_cos_sq ((a + b) / 2)]

def det2 (u v : P2) : ℝ := u 0 * v 1 - u 1 * v 0

lemma det2_skew (u v : P2) : det2 v u = -det2 u v := by simp [det2]; ring
lemma det2_self (u : P2) : det2 u u = 0 := by simp [det2]; ring

lemma supporting_rays_disjoint {p q u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpq : ⟪q - p, u⟫_ℝ < 0) (hqp : ⟪p - q, v⟫_ℝ < 0) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p + t • u ≠ q + s • v := by
  intro heq
  have hdiff : q - p = t • u - s • v := by
    calc q - p = (q + s • v) - p - s • v := by abel
      _ = (p + t • u) - p - s • v := by rw [← heq]
      _ = t • u - s • v := by abel
  have huv_le : ⟪u, v⟫_ℝ ≤ 1 := by
    have h := abs_real_inner_le_norm u v
    rw [hu, hv, mul_one] at h
    exact (abs_le.mp h).2
  have h1 : t - s * ⟪u, v⟫_ℝ < 0 := by
    rw [hdiff, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hpq
    rw [real_inner_comm] at hpq
    simpa [conj_trivial] using hpq
  have h2 : s - t * ⟪u, v⟫_ℝ < 0 := by
    have hdiff' : p - q = s • v - t • u := by rw [← neg_sub, hdiff]; abel
    rw [hdiff', inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hqp
    simpa [conj_trivial] using hqp
  have h1' : s * ⟪u, v⟫_ℝ ≤ s := mul_le_of_le_one_right hs huv_le
  have h2' : t * ⟪u, v⟫_ℝ ≤ t := mul_le_of_le_one_right ht huv_le
  linarith

/- ### Section A2: Short-arc counting & convex exterior-angle minimum -/

lemma exists_short_arc_min_turn {b : ℕ} (hb : 42 ≤ b) (s : Fin b → ℕ) (τ : Fin b → ℝ)
    (hs_pos : ∀ i, 1 ≤ s i) (hL : ∑ i, s i ≤ 4 * b - 4)
    (hτ_pos : ∀ i, 0 < τ i) (hτ_sum : ∑ i, τ i = 2 * π) :
    ∃ i : Fin b,
      s i + s (finRotate b i) ≤ 8 ∧
      0 < τ i ∧ τ i ≤ 14 * π / ((b : ℝ) + 8) ∧ τ i < π / 2 := by
  classical
  let short : Finset (Fin b) := Finset.univ.filter (fun i => s i + s (finRotate b i) ≤ 8)
  let long : Finset (Fin b) := Finset.univ.filter (fun i => ¬ (s i + s (finRotate b i) ≤ 8))
  have hdisj : Disjoint short long := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : short ∪ long = Finset.univ := by
    ext i; simp only [short, long, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hpart : short.card + long.card = b := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_adj : ∑ i : Fin b, (s i + s (finRotate b i)) = 2 * ∑ i : Fin b, s i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate b) s]; omega
  have hsum_lb : 2 * short.card + 9 * long.card ≤ ∑ i : Fin b, (s i + s (finRotate b i)) := by
    have hsplit : ∑ i : Fin b, (s i + s (finRotate b i)) =
        (∑ i ∈ short, (s i + s (finRotate b i))) + (∑ i ∈ long, (s i + s (finRotate b i))) := by
      rw [← Finset.sum_union hdisj, hunion]
    have h1 : 2 * short.card ≤ ∑ i ∈ short, (s i + s (finRotate b i)) := by
      calc 2 * short.card = ∑ _i ∈ short, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ short, (s i + s (finRotate b i)) :=
          Finset.sum_le_sum fun i _ => by have := hs_pos i; have := hs_pos (finRotate b i); omega
    have h2 : 9 * long.card ≤ ∑ i ∈ long, (s i + s (finRotate b i)) := by
      calc 9 * long.card = ∑ _i ∈ long, 9 := by simp [mul_comm]
        _ ≤ ∑ i ∈ long, (s i + s (finRotate b i)) :=
          Finset.sum_le_sum fun i hi => by
            have hnot := (Finset.mem_filter.mp hi).2; omega
    omega
  have hshort_ge : b + 8 ≤ 7 * short.card := by omega
  have hshort_ne : short.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.card_empty] at hshort_ge; omega
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image short τ hshort_ne
  have hsum_short_le : ∑ i ∈ short, τ i ≤ 2 * π := by
    calc ∑ i ∈ short, τ i ≤ ∑ i : Fin b, τ i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => (hτ_pos i).le
      _ = 2 * π := hτ_sum
  have hmin_mul : (short.card : ℝ) * τ i0 ≤ 2 * π := by
    calc (short.card : ℝ) * τ i0 = ∑ _i ∈ short, τ i0 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ short, τ i := Finset.sum_le_sum fun i hi => hi0_min i hi
      _ ≤ 2 * π := hsum_short_le
  have hshort_real : ((b : ℝ) + 8) ≤ 7 * (short.card : ℝ) := by exact_mod_cast hshort_ge
  have hτ_ub : τ i0 ≤ 14 * π / ((b : ℝ) + 8) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((b : ℝ) + 8) * τ i0 ≤ (7 * (short.card : ℝ)) * τ i0 :=
      mul_le_mul_of_nonneg_right hshort_real (hτ_pos i0).le
    linarith
  have hτ_lt_half : τ i0 < π / 2 := by
    have hb_real : (42 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hfrac : 14 * π / ((b : ℝ) + 8) < π / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pi_pos]
    linarith
  exact ⟨i0, (Finset.mem_filter.mp hi0_mem).2, hτ_pos i0, hτ_ub, hτ_lt_half⟩

/- ### Section B: Pure Finite Permutation Orbits & Swap Surgery -/

noncomputable def orbitOf {α : Type*} [Fintype α] (φ : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (fun y => φ.SameCycle x y)

noncomputable def orbitsOf {α : Type*} [Fintype α] (φ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (orbitOf φ)

noncomputable def orbitCount {α : Type*} (φ : Equiv.Perm α) : ℕ :=
  Nat.card (Quot (fun x y : α => φ.SameCycle x y))

lemma mem_orbitOf_iff {α : Type*} [Fintype α] (φ : Equiv.Perm α) {x y : α} :
    y ∈ orbitOf φ x ↔ φ.SameCycle x y := by
  simp [orbitOf]

lemma orbitOf_eq_iff {α : Type*} [Fintype α] (φ : Equiv.Perm α) {x y : α} :
    orbitOf φ x = orbitOf φ y ↔ φ.SameCycle x y := by
  constructor
  · intro h
    have hx : x ∈ orbitOf φ x := (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl
    rw [h, mem_orbitOf_iff] at hx
    exact hx.symm
  · intro h
    ext z
    simp only [mem_orbitOf_iff]
    exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

lemma orbitCount_eq_card_orbitsOf {α : Type*} [Fintype α] (φ : Equiv.Perm α) :
    orbitCount φ = (orbitsOf φ).card := by
  unfold orbitCount
  have heqv : Quot (fun x y : α => φ.SameCycle x y) ≃ (orbitsOf φ) :=
    { toFun := Quot.lift (fun x => ⟨orbitOf φ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        (fun x y hxy => Subtype.ext ((orbitOf_eq_iff φ).mpr hxy))
      invFun := fun O =>
        let x := Classical.choose (Finset.mem_image.mp O.2)
        Quot.mk _ x
      left_inv := fun q => Quot.inductionOn q fun x => by
        dsimp only
        have hspec := Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (orbitOf φ) (Finset.mem_univ x)))
        exact Quot.sound ((orbitOf_eq_iff φ).mp hspec.2)
      right_inv := fun O => by
        dsimp only
        have hspec := Classical.choose_spec (Finset.mem_image.mp O.2)
        exact Subtype.ext hspec.2 }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]

lemma mem_orbitsOf_iff {α : Type*} [Fintype α] (φ : Equiv.Perm α) {O : Finset α} :
    O ∈ orbitsOf φ ↔ ∃ x : α, orbitOf φ x = O := by
  simp [orbitsOf]

lemma conj_zpow_apply {α β : Type*} (e : α ≃ β) (φ : Equiv.Perm β) (k : ℤ) (x : α) :
    ((e.trans (φ.trans e.symm)) ^ k) x = e.symm ((φ ^ k) (e x)) := by
  let ψ : Equiv.Perm α := e.trans (φ.trans e.symm)
  have h1 : ∀ y, ψ y = e.symm (φ (e y)) := fun _ => rfl
  have hm1 : ∀ y, ψ⁻¹ y = e.symm (φ⁻¹ (e y)) := by
    intro y; apply ψ.injective
    change ψ (ψ.symm y) = ψ (e.symm (φ.symm (e y)))
    rw [Equiv.apply_symm_apply, h1, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih, Equiv.apply_symm_apply,
      zpow_add, zpow_one, Equiv.Perm.mul_apply]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hm1, ih, Equiv.apply_symm_apply,
      zpow_sub, zpow_one, Equiv.Perm.mul_apply]

lemma orbitCount_conj {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (φ : Equiv.Perm β) :
    orbitCount (e.trans (φ.trans e.symm)) = orbitCount φ := by
  rw [orbitCount_eq_card_orbitsOf, orbitCount_eq_card_orbitsOf]
  let ψ : Equiv.Perm α := e.trans (φ.trans e.symm)
  have hsc : ∀ x y : α, ψ.SameCycle x y ↔ φ.SameCycle (e x) (e y) := by
    intro x y
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow_apply] at hk
      exact e.symm.injective (hk.trans (Equiv.symm_apply_apply e y).symm)
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [conj_zpow_apply, hk, Equiv.symm_apply_apply]⟩
  refine Finset.card_bij (fun O _ => Finset.univ.filter (fun y : β => e.symm y ∈ O)) ?_ ?_ ?_
  · intro O hO
    obtain ⟨x, rfl⟩ := (mem_orbitsOf_iff ψ).mp hO
    have heq : Finset.univ.filter (fun y : β => e.symm y ∈ orbitOf ψ x) = orbitOf φ (e x) := by
      ext y; simp [orbitOf, hsc]
    rw [heq]; exact (mem_orbitsOf_iff φ).mpr ⟨e x, rfl⟩
  · intro O1 _ O2 _ heq
    ext x
    have h1 : e x ∈ Finset.univ.filter (fun y : β => e.symm y ∈ O1) ↔ x ∈ O1 := by simp
    have h2 : e x ∈ Finset.univ.filter (fun y : β => e.symm y ∈ O2) ↔ x ∈ O2 := by simp
    rw [← h1, heq, h2]
  · intro O2 hO2
    obtain ⟨y, rfl⟩ := (mem_orbitsOf_iff φ).mp hO2
    refine ⟨orbitOf ψ (e.symm y), (mem_orbitsOf_iff ψ).mpr ⟨e.symm y, rfl⟩, ?_⟩
    ext z; simp [orbitOf, hsc]

lemma orbitsOf_disjoint {α : Type*} [Fintype α] (φ : Equiv.Perm α) :
    ((orbitsOf φ : Set (Finset α)).PairwiseDisjoint id) := by
  intro O1 hO1 O2 hO2 hne
  obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hO1
  obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hO2
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz1 hz2
  dsimp only [id] at hz1 hz2
  rw [mem_orbitOf_iff] at hz1 hz2
  exact hne ((orbitOf_eq_iff φ).mpr (hz1.trans hz2.symm))

lemma sum_orbitsOf {α β : Type*} [Fintype α] [AddCommMonoid β]
    (φ : Equiv.Perm α) (g : α → β) :
    ∑ O ∈ orbitsOf φ, ∑ x ∈ O, g x = ∑ x : α, g x := by
  have hbi : ∑ x ∈ (orbitsOf φ).biUnion id, g x = ∑ O ∈ orbitsOf φ, ∑ x ∈ O, g x :=
    Finset.sum_biUnion (orbitsOf_disjoint φ)
  rw [← hbi]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
  exact ⟨orbitOf φ x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
    (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩

lemma swap_mul_merge_orbits {α : Type*} [Fintype α] (φ : Equiv.Perm α) {a b : α}
    (hdiff : ¬ φ.SameCycle a b) :
    let ψ : Equiv.Perm α := Equiv.swap (φ a) (φ b) * φ
    (∀ x, ¬ φ.SameCycle a x → ¬ φ.SameCycle b x → orbitOf ψ x = orbitOf φ x) ∧
    orbitOf ψ a = orbitOf φ a ∪ orbitOf φ b ∧
    orbitCount ψ + 1 = orbitCount φ := by
  classical
  intro ψ
  have hab : a ≠ b := fun h => hdiff (h ▸ Equiv.Perm.SameCycle.rfl)
  have hψ_a : ψ a = φ b := by simp [ψ]
  have hψ_b : ψ b = φ a := by simp [ψ]
  have hψ_other : ∀ x, x ≠ a → x ≠ b → ψ x = φ x := by
    intro x hxa hxb
    simp only [ψ, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hxa (φ.injective h)) (fun h => hxb (φ.injective h))
  have hpow_other : ∀ x, ¬ φ.SameCycle a x → ¬ φ.SameCycle b x →
      ∀ n : ℕ, (ψ ^ n) x = (φ ^ n) x := by
    intro x hax hbx n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      have hna : (φ ^ n) x ≠ a := fun h => hax (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by simpa using h⟩)
      have hnb : (φ ^ n) x ≠ b := fun h => hbx (Equiv.Perm.SameCycle.symm ⟨(n : ℤ), by simpa using h⟩)
      exact hψ_other _ hna hnb
  have hsame_other : ∀ x, ¬ φ.SameCycle a x → ¬ φ.SameCycle b x →
      ∀ y, ψ.SameCycle x y ↔ φ.SameCycle x y := by
    intro x hax hbx y
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      rw [hpow_other x hax hbx n]
      exact ⟨(n : ℤ), by simp⟩
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      rw [← hpow_other x hax hbx n]
      exact ⟨(n : ℤ), by simp⟩
  have horb_other : ∀ x, ¬ φ.SameCycle a x → ¬ φ.SameCycle b x → orbitOf ψ x = orbitOf φ x := by
    intro x hax hbx
    ext y
    simp only [mem_orbitOf_iff, hsame_other x hax hbx y]
  have hreach_from_φb : ∀ n : ℕ, (∀ k < n, (φ ^ k) (φ b) ≠ b) →
      (ψ ^ n) (φ b) = (φ ^ n) (φ b) := by
    intro n hnb
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (fun k hk => hnb k (Nat.lt_succ_of_lt hk)),
        pow_succ', Equiv.Perm.mul_apply]
      have hne_b : (φ ^ n) (φ b) ≠ b := hnb n (Nat.lt_succ_self n)
      have hne_a : (φ ^ n) (φ b) ≠ a := by
        intro h
        apply hdiff
        have hsc : φ.SameCycle b ((φ ^ n) (φ b)) :=
          ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply]⟩
        rw [h] at hsc; exact hsc.symm
      exact hψ_other _ hne_a hne_b
  have hreach_from_φa : ∀ n : ℕ, (∀ k < n, (φ ^ k) (φ a) ≠ a) →
      (ψ ^ n) (φ a) = (φ ^ n) (φ a) := by
    intro n hna
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (fun k hk => hna k (Nat.lt_succ_of_lt hk)),
        pow_succ', Equiv.Perm.mul_apply]
      have hne_a : (φ ^ n) (φ a) ≠ a := hna n (Nat.lt_succ_self n)
      have hne_b : (φ ^ n) (φ a) ≠ b := by
        intro h
        apply hdiff
        have hsc : φ.SameCycle a ((φ ^ n) (φ a)) :=
          ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply]⟩
        rwa [h] at hsc
      exact hψ_other _ hne_a hne_b
  have hsc_b : ∀ y, φ.SameCycle b y → ψ.SameCycle a y := by
    intro y hby
    have hby' : φ.SameCycle (φ b) y := (Equiv.Perm.sameCycle_apply_left (f := φ)).mpr hby
    have hex : ∃ n : ℕ, (φ ^ n) (φ b) = y := hby'.exists_nat_pow_eq
    let m := Nat.find hex
    have hm : (φ ^ m) (φ b) = y := Nat.find_spec hex
    by_cases hhit : ∃ k < m, (φ ^ k) (φ b) = b
    · exfalso
      obtain ⟨k, hkm, hk⟩ := hhit
      have hper : (φ ^ (k + 1)) b = b := by rw [pow_succ, Equiv.Perm.mul_apply]; exact hk
      have hlt : m - (k + 1) < m := by omega
      have hcomm : φ ((φ ^ (k + 1)) b) = (φ ^ (k + 1)) (φ b) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
      have hhit' : (φ ^ (m - (k + 1))) (φ b) = y := by
        have hsum : m - (k + 1) + (k + 1) = m := by omega
        calc (φ ^ (m - (k + 1))) (φ b)
            = (φ ^ (m - (k + 1))) (φ ((φ ^ (k + 1)) b)) := by rw [hper]
          _ = (φ ^ (m - (k + 1))) ((φ ^ (k + 1)) (φ b)) := by rw [hcomm]
          _ = (φ ^ (m - (k + 1) + (k + 1))) (φ b) := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (φ ^ m) (φ b) := by rw [hsum]
          _ = y := hm
      exact Nat.find_min hex hlt hhit'
    · push Not at hhit
      have hψm : (ψ ^ m) (φ b) = y := (hreach_from_φb m hhit).trans hm
      have h1 : ψ.SameCycle a (φ b) := by rw [← hψ_a]; exact ⟨1, by simp⟩
      exact h1.trans ⟨(m : ℤ), by simpa using hψm⟩
  have hψ_ab : ψ.SameCycle a b := hsc_b b Equiv.Perm.SameCycle.rfl
  have hsc_a : ∀ y, φ.SameCycle a y → ψ.SameCycle a y := by
    intro y hay
    have hay' : φ.SameCycle (φ a) y := (Equiv.Perm.sameCycle_apply_left (f := φ)).mpr hay
    have hex : ∃ n : ℕ, (φ ^ n) (φ a) = y := hay'.exists_nat_pow_eq
    let m := Nat.find hex
    have hm : (φ ^ m) (φ a) = y := Nat.find_spec hex
    by_cases hhit : ∃ k < m, (φ ^ k) (φ a) = a
    · exfalso
      obtain ⟨k, hkm, hk⟩ := hhit
      have hper : (φ ^ (k + 1)) a = a := by rw [pow_succ, Equiv.Perm.mul_apply]; exact hk
      have hlt : m - (k + 1) < m := by omega
      have hcomm : φ ((φ ^ (k + 1)) a) = (φ ^ (k + 1)) (φ a) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
      have hhit' : (φ ^ (m - (k + 1))) (φ a) = y := by
        have hsum : m - (k + 1) + (k + 1) = m := by omega
        calc (φ ^ (m - (k + 1))) (φ a)
            = (φ ^ (m - (k + 1))) (φ ((φ ^ (k + 1)) a)) := by rw [hper]
          _ = (φ ^ (m - (k + 1))) ((φ ^ (k + 1)) (φ a)) := by rw [hcomm]
          _ = (φ ^ (m - (k + 1) + (k + 1))) (φ a) := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (φ ^ m) (φ a) := by rw [hsum]
          _ = y := hm
      exact Nat.find_min hex hlt hhit'
    · push Not at hhit
      have hψm : (ψ ^ m) (φ a) = y := (hreach_from_φa m hhit).trans hm
      have h1 : ψ.SameCycle b (φ a) := by rw [← hψ_b]; exact ⟨1, by simp⟩
      exact hψ_ab.trans (h1.trans ⟨(m : ℤ), by simpa using hψm⟩)
  have horb_ab : orbitOf ψ a = orbitOf φ a ∪ orbitOf φ b := by
    ext y
    simp only [mem_orbitOf_iff, Finset.mem_union]
    constructor
    · intro hψy
      by_contra hnot
      push Not at hnot
      have hback : φ.SameCycle y a := (hsame_other y hnot.1 hnot.2 a).mp hψy.symm
      exact hnot.1 hback.symm
    · rintro (ha | hb)
      · exact hsc_a y ha
      · exact hsc_b y hb
  have hOa_mem : orbitOf φ a ∈ orbitsOf φ := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hOb_mem : orbitOf φ b ∈ orbitsOf φ := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hOab_ne : orbitOf φ a ≠ orbitOf φ b := fun h => hdiff ((orbitOf_eq_iff φ).mp h)
  let rest := ((orbitsOf φ).erase (orbitOf φ a)).erase (orbitOf φ b)
  have hrest_card : rest.card + 2 = (orbitsOf φ).card := by
    have hOb_mem' : orbitOf φ b ∈ (orbitsOf φ).erase (orbitOf φ a) :=
      Finset.mem_erase.mpr ⟨hOab_ne.symm, hOb_mem⟩
    have h1 := Finset.card_erase_add_one hOb_mem'
    have h2 := Finset.card_erase_add_one hOa_mem
    dsimp only [rest]; omega
  have horbits_eq : orbitsOf ψ = insert (orbitOf φ a ∪ orbitOf φ b) rest := by
    ext O
    simp only [Finset.mem_insert, orbitsOf, Finset.mem_image, Finset.mem_univ, true_and, rest,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hax : φ.SameCycle a x
      · left; rw [← horb_ab]; exact ((orbitOf_eq_iff ψ).mpr (hsc_a x hax)).symm
      · by_cases hbx : φ.SameCycle b x
        · left; rw [← horb_ab]; exact ((orbitOf_eq_iff ψ).mpr (hsc_b x hbx)).symm
        · right
          rw [horb_other x hax hbx]
          exact ⟨fun h => hbx ((orbitOf_eq_iff φ).mp h.symm),
            fun h => hax ((orbitOf_eq_iff φ).mp h.symm), x, rfl⟩
    · rintro (rfl | ⟨hnb, hna, x, rfl⟩)
      · exact ⟨a, horb_ab⟩
      · have hax : ¬ φ.SameCycle a x := fun h => hna ((orbitOf_eq_iff φ).mpr h.symm)
        have hbx : ¬ φ.SameCycle b x := fun h => hnb ((orbitOf_eq_iff φ).mpr h.symm)
        exact ⟨x, horb_other x hax hbx⟩
  have hnot_mem_rest : orbitOf φ a ∪ orbitOf φ b ∉ rest := by
    intro hmem
    obtain ⟨_, h1⟩ := Finset.mem_erase.mp hmem
    obtain ⟨hna, h2⟩ := Finset.mem_erase.mp h1
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h2
    have ha_in : a ∈ orbitOf φ x := by
      rw [hx]; exact Finset.mem_union_left _ ((mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl)
    exact hna (hx.symm.trans ((orbitOf_eq_iff φ).mpr ((mem_orbitOf_iff φ).mp ha_in)))
  have hcount : orbitCount ψ + 1 = orbitCount φ := by
    rw [orbitCount_eq_card_orbitsOf, orbitCount_eq_card_orbitsOf]
    have hψ_card : (orbitsOf ψ).card = rest.card + 1 := by
      rw [horbits_eq, Finset.card_insert_of_notMem hnot_mem_rest]
    omega
  exact ⟨horb_other, horb_ab, hcount⟩

lemma orbitCount_swap_mul {α : Type*} [Fintype α] (φ : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    let ψ : Equiv.Perm α := Equiv.swap (φ a) (φ b) * φ
    (φ.SameCycle a b → orbitCount ψ = orbitCount φ + 1) ∧
    (¬ φ.SameCycle a b → orbitCount ψ + 1 = orbitCount φ) := by
  intro ψ
  refine ⟨?_, fun hdiff => (swap_mul_merge_orbits φ hdiff).2.2⟩
  intro hsame
  have hψ_diff : ¬ ψ.SameCycle a b := by
    have hex : ∃ n : ℕ, (φ ^ n) (φ a) = b :=
      ((Equiv.Perm.sameCycle_apply_left (f := φ)).mpr hsame).exists_nat_pow_eq
    let m := Nat.find hex
    have hm : (φ ^ m) (φ a) = b := Nat.find_spec hex
    have hno_a : ∀ k ≤ m, (φ ^ k) (φ a) ≠ a := by
      intro k hkm hka
      by_cases hlt : k < m
      · have hper : (φ ^ (k + 1)) a = a := by rw [pow_succ, Equiv.Perm.mul_apply]; exact hka
        have hlt' : m - (k + 1) < m := by omega
        have hcomm : φ ((φ ^ (k + 1)) a) = (φ ^ (k + 1)) (φ a) := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]
        have hhit : (φ ^ (m - (k + 1))) (φ a) = b := by
          have hsum : m - (k + 1) + (k + 1) = m := by omega
          calc (φ ^ (m - (k + 1))) (φ a)
              = (φ ^ (m - (k + 1))) (φ ((φ ^ (k + 1)) a)) := by rw [hper]
            _ = (φ ^ (m - (k + 1))) ((φ ^ (k + 1)) (φ a)) := by rw [hcomm]
            _ = (φ ^ (m - (k + 1) + (k + 1))) (φ a) := by rw [← Equiv.Perm.mul_apply, ← pow_add]
            _ = (φ ^ m) (φ a) := by rw [hsum]
            _ = b := hm
        exact Nat.find_min hex hlt' hhit
      · have heq : k = m := by omega
        rw [heq, hm] at hka
        exact hab hka.symm
    have hno_b : ∀ k < m, (φ ^ k) (φ a) ≠ b := fun k hk => Nat.find_min hex hk
    have hψ_step : ∀ k ≤ m, (ψ ^ k) (φ a) = (φ ^ k) (φ a) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hk), pow_succ', Equiv.Perm.mul_apply]
        have hne_a := hno_a k (Nat.le_of_succ_le hk)
        have hne_b := hno_b k (Nat.lt_of_succ_le hk)
        simp only [ψ, Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hne_a (φ.injective h)) (fun h => hne_b (φ.injective h))
    have hψ_per : (ψ ^ (m + 1)) b = b := by
      rw [pow_succ, Equiv.Perm.mul_apply, show ψ b = φ a by simp [ψ], hψ_step m le_rfl, hm]
    have hψ_mod : ∀ n : ℕ, (ψ ^ n) b = (ψ ^ (n % (m + 1))) b := by
      intro n
      have hdiv : n = (m + 1) * (n / (m + 1)) + n % (m + 1) := (Nat.div_add_mod n (m + 1)).symm
      conv_lhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply]
      have hmul : ∀ q : ℕ, (ψ ^ ((m + 1) * q)) b = b := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hψ_per, ih]
      rw [hmul]
    intro hψ_ab
    obtain ⟨n, hn⟩ := hψ_ab.symm.exists_nat_pow_eq
    rw [hψ_mod n] at hn
    let r := n % (m + 1)
    change (ψ ^ r) b = a at hn
    have hr_lt : r < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
    by_cases hr0 : r = 0
    · rw [hr0] at hn; exact hab hn.symm
    · have hr1 : r - 1 < m := by omega
      have hr_eq : r = (r - 1) + 1 := by omega
      have heq : (ψ ^ r) b = (φ ^ (r - 1)) (φ a) := by
        conv_lhs => rw [hr_eq]
        rw [pow_succ, Equiv.Perm.mul_apply, show ψ b = φ a by simp [ψ],
          hψ_step (r - 1) (le_of_lt hr1)]
      rw [heq] at hn
      exact hno_a (r - 1) (le_of_lt hr1) hn
  have hrev : Equiv.swap (ψ a) (ψ b) * ψ = φ := by
    have ha : ψ a = φ b := by simp [ψ]
    have hb : ψ b = φ a := by simp [ψ]
    rw [ha, hb, Equiv.swap_comm]
    simp [ψ, ← mul_assoc]
  have hres := (swap_mul_merge_orbits ψ hψ_diff).2.2
  rw [hrev] at hres
  exact hres.symm

end H1Planar

namespace H1Planar

/- ### Section B2: Contracting a non-fixed element & Combinatorial Map Euler Inequality -/

/-- Removing a single non-fixed element `d` (`φ d ≠ d`) from a permutation `φ` gives the
first-return permutation on `{x // x ≠ d}`. -/
noncomputable def contractOne {α : Type*} (φ : Equiv.Perm α) (d : α) (hd : φ d ≠ d) :
    Equiv.Perm {x : α // x ≠ d} where
  toFun x := ⟨if φ x.1 = d then φ d else φ x.1, by
    split_ifs with h
    · exact hd
    · exact h⟩
  invFun y := ⟨if φ.symm y.1 = d then φ.symm d else φ.symm y.1, by
    split_ifs with h
    · intro heq; exact hd (by conv_lhs => rw [← heq]; exact Equiv.apply_symm_apply φ d)
    · exact h⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    by_cases h : φ x.1 = d
    · simp only [h, ↓reduceIte, Equiv.symm_apply_apply]
      exact (Equiv.symm_apply_eq φ).mpr h.symm
    · simp only [h, ↓reduceIte, Equiv.symm_apply_apply, x.2]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    by_cases h : φ.symm y.1 = d
    · simp only [h, ↓reduceIte, Equiv.apply_symm_apply]
      exact (Equiv.eq_symm_apply φ).mp h.symm
    · simp only [h, ↓reduceIte, Equiv.apply_symm_apply, y.2]

lemma contractOne_sameCycle_iff {α : Type*} [Fintype α]
    (φ : Equiv.Perm α) (d : α) (hd : φ d ≠ d) (x y : {x : α // x ≠ d}) :
    (contractOne φ d hd).SameCycle x y ↔ φ.SameCycle x.1 y.1 := by
  let ψ := contractOne φ d hd
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    have hstep : ∀ z : {x : α // x ≠ d}, φ.SameCycle z.1 (ψ z).1 := by
      intro z
      change φ.SameCycle z.1 (if φ z.1 = d then φ d else φ z.1)
      split_ifs with hz
      · exact ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, pow_two, Equiv.Perm.mul_apply, hz]⟩
      · exact ⟨1, by simp⟩
    induction n with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hstep ((ψ ^ n) x))
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    suffices hstrong : ∀ m : ℕ, ∀ a : {x : α // x ≠ d}, (φ ^ m) a.1 = y.1 → ψ.SameCycle a y by
      exact hstrong n x hn
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha
      cases m with
      | zero =>
        have : a = y := Subtype.ext ha
        rw [this]
      | succ m =>
        rw [pow_succ, Equiv.Perm.mul_apply] at ha
        by_cases hfa : φ a.1 = d
        · cases m with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at ha
            exact (y.2 (ha.symm.trans hfa)).elim
          | succ m =>
            rw [pow_succ, Equiv.Perm.mul_apply, hfa] at ha
            have hψa : (ψ a).1 = φ d := by simp [ψ, contractOne, hfa]
            rw [← hψa] at ha
            have hrec := ih m (by omega) (ψ a) ha
            have h1 : ψ.SameCycle a (ψ a) := ⟨1, by simp⟩
            exact h1.trans hrec
        · have hψa : (ψ a).1 = φ a.1 := by simp [ψ, contractOne, hfa]
          rw [← hψa] at ha
          have hrec := ih m (by omega) (ψ a) ha
          have h1 : ψ.SameCycle a (ψ a) := ⟨1, by simp⟩
          exact h1.trans hrec

lemma contractOne_of_eq {α : Type*} (φ : Equiv.Perm α) (d : α) (hd : φ d ≠ d)
    (x : {x : α // x ≠ d}) (hx : φ x.1 = d) :
    (contractOne φ d hd x).1 = φ d := by
  change (if φ x.1 = d then φ d else φ x.1) = φ d
  rw [if_pos hx]

lemma contractOne_of_ne {α : Type*} (φ : Equiv.Perm α) (d : α) (hd : φ d ≠ d)
    (x : {x : α // x ≠ d}) (hx : φ x.1 ≠ d) :
    (contractOne φ d hd x).1 = φ x.1 := by
  change (if φ x.1 = d then φ d else φ x.1) = φ x.1
  rw [if_neg hx]

lemma contractOne_orbitCount {α : Type*} [Fintype α]
    (φ : Equiv.Perm α) (d : α) (hd : φ d ≠ d) :
    orbitCount (contractOne φ d hd) = orbitCount φ := by
  rw [orbitCount_eq_card_orbitsOf, orbitCount_eq_card_orbitsOf]
  let ψ := contractOne φ d hd
  refine Finset.card_bij (fun O' _ => Finset.univ.filter (fun z : α => ∃ x ∈ O', φ.SameCycle x.1 z))
    ?_ ?_ ?_
  · intro O' hO'
    obtain ⟨x, rfl⟩ := (mem_orbitsOf_iff ψ).mp hO'
    have heq : Finset.univ.filter (fun z : α => ∃ y ∈ orbitOf ψ x, φ.SameCycle y.1 z) =
        orbitOf φ x.1 := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_orbitOf_iff]
      exact ⟨fun ⟨y, hxy, hyz⟩ => ((contractOne_sameCycle_iff φ d hd x y).mp hxy).trans hyz,
        fun hxz => ⟨x, Equiv.Perm.SameCycle.rfl, hxz⟩⟩
    rw [heq]
    exact (mem_orbitsOf_iff φ).mpr ⟨x.1, rfl⟩
  · intro O1 hO1 O2 hO2 heq
    obtain ⟨x1, rfl⟩ := (mem_orbitsOf_iff ψ).mp hO1
    obtain ⟨x2, rfl⟩ := (mem_orbitsOf_iff ψ).mp hO2
    have h1 : x1.1 ∈ Finset.univ.filter (fun z : α => ∃ y ∈ orbitOf ψ x1, φ.SameCycle y.1 z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x1, (mem_orbitOf_iff ψ).mpr Equiv.Perm.SameCycle.rfl,
        Equiv.Perm.SameCycle.rfl⟩
    rw [heq] at h1
    obtain ⟨y, hy2, hyx1⟩ := (Finset.mem_filter.mp h1).2
    have hsc2 : φ.SameCycle x2.1 y.1 := (contractOne_sameCycle_iff φ d hd x2 y).mp ((mem_orbitOf_iff ψ).mp hy2)
    exact (orbitOf_eq_iff ψ).mpr ((contractOne_sameCycle_iff φ d hd x1 x2).mpr (hsc2.trans hyx1).symm)
  · intro O hO
    obtain ⟨z, rfl⟩ := (mem_orbitsOf_iff φ).mp hO
    have hex : ∃ w : {x : α // x ≠ d}, φ.SameCycle z w.1 := by
      by_cases hzd : z = d
      · exact ⟨⟨φ d, hd⟩, hzd ▸ ⟨1, by simp⟩⟩
      · exact ⟨⟨z, hzd⟩, Equiv.Perm.SameCycle.rfl⟩
    obtain ⟨w, hzw⟩ := hex
    refine ⟨orbitOf ψ w, (mem_orbitsOf_iff ψ).mpr ⟨w, rfl⟩, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_orbitOf_iff]
    exact ⟨fun ⟨y, hwy, hyu⟩ => hzw.trans (((contractOne_sameCycle_iff φ d hd w y).mp hwy).trans hyu),
      fun hzu => ⟨w, Equiv.Perm.SameCycle.rfl, hzw.symm.trans hzu⟩⟩

/- ### Section B3: Finite Combinatorial Maps & `v - e + f <= 2` -/

/-- A combinatorial map on a finite vertex set `V` and symmetric irreflexive dart set `E ⊆ V ×ˢ V`:
`σ` permutes outgoing darts at each vertex transitively around each star, `α` reverses darts,
and `φ = σ * α` is the face-walk permutation. -/
structure CombMap (V : Finset P2) (E : Finset (P2 × P2)) where
  mem_V : ∀ z ∈ E, z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2
  symm : ∀ z ∈ E, (z.2, z.1) ∈ E
  sigma : Equiv.Perm {z // z ∈ E}
  sigma_fst : ∀ d : {z // z ∈ E}, (sigma d).1.1 = d.1.1
  sigma_trans : ∀ d1 d2 : {z // z ∈ E}, d1.1.1 = d2.1.1 → sigma.SameCycle d1 d2

def CombMap.alpha {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E) :
    Equiv.Perm {z // z ∈ E} where
  toFun d := ⟨(d.1.2, d.1.1), M.symm d.1 d.2⟩
  invFun d := ⟨(d.1.2, d.1.1), M.symm d.1 d.2⟩
  left_inv d := by apply Subtype.ext; simp
  right_inv d := by apply Subtype.ext; simp

def CombMap.phi {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E) :
    Equiv.Perm {z // z ∈ E} :=
  M.sigma * M.alpha

lemma CombMap.alpha_ne_self {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E)
    (d : {z // z ∈ E}) : M.alpha d ≠ d := by
  intro h
  have h1 := congrArg (fun x : {z // z ∈ E} => x.1.1) h
  exact (M.mem_V d.1 d.2).2.2 h1.symm

lemma CombMap.phi_ne_self {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E)
    (d : {z // z ∈ E}) : M.phi d ≠ d := by
  intro h
  have h1 := congrArg (fun x : {z // z ∈ E} => x.1.1) h
  dsimp only [CombMap.phi, Equiv.Perm.mul_apply] at h1
  rw [M.sigma_fst] at h1
  exact (M.mem_V d.1 d.2).2.2 h1.symm

/-- Deleting a non-leaf edge `{u, w}` (`d1 = (u, w), d2 = (w, u)` with `sigma d1 ≠ d1` and
`sigma d2 ≠ d2`) from a `CombMap V E` produces a `CombMap V (E \ {d1, d2})` whose face-walk
orbit count changes by `+1` (if `d1, d2` shared a `phi`-orbit) or `-1` (if different orbits). -/
lemma contractTwo_orbitCount {α β : Type*} [Fintype α] [Fintype β]
    (φ : Equiv.Perm α) (d1 d2 : α) (hd1 : φ d1 ≠ d1) (h21 : d2 ≠ d1)
    (hd2 : contractOne φ d1 hd1 ⟨d2, h21⟩ ≠ ⟨d2, h21⟩)
    (e : β ≃ {y : {x : α // x ≠ d1} // y ≠ ⟨d2, h21⟩})
    (ψ : Equiv.Perm β)
    (heq : ψ = e.trans ((contractOne (contractOne φ d1 hd1) ⟨d2, h21⟩ hd2).trans e.symm)) :
    orbitCount ψ = orbitCount φ := by
  rw [heq, orbitCount_conj, contractOne_orbitCount, contractOne_orbitCount]

lemma CombMap.deleteEdge_orbitCount {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E)
    (d1 : {z // z ∈ E}) (hdeg1 : M.sigma d1 ≠ d1) (hdeg2 : M.sigma (M.alpha d1) ≠ M.alpha d1) :
    let d2 := M.alpha d1
    let E' : Finset (P2 × P2) := (E.erase d1.1).erase d2.1
    ∃ M' : CombMap V E',
      E'.card + 2 = E.card ∧
      (M.phi.SameCycle d1 d2 → orbitCount M'.phi = orbitCount M.phi + 1) ∧
      (¬ M.phi.SameCycle d1 d2 → orbitCount M'.phi + 1 = orbitCount M.phi) ∧
      (∀ d : {z // z ∈ E'},
        let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
        (M'.sigma d).1 = if M.sigma dE = d1 then (M.sigma d1).1
          else if M.sigma dE = d2 then (M.sigma d2).1 else (M.sigma dE).1) ∧
      (¬ M.phi.SameCycle d1 d2 → ∀ a b : {z // z ∈ E'},
        let aE : {z // z ∈ E} := ⟨a.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
        let bE : {z // z ∈ E} := ⟨b.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
        M.phi.SameCycle aE bE → M'.phi.SameCycle a b) := by
  intro d2 E'
  have hd12 : d1 ≠ d2 := (M.alpha_ne_self d1).symm
  have hd12_val : d1.1 ≠ d2.1 := fun h => hd12 (Subtype.ext h)
  have hE'_card : E'.card + 2 = E.card := by
    have hd2_mem : d2.1 ∈ E.erase d1.1 := Finset.mem_erase.mpr ⟨hd12_val.symm, d2.2⟩
    have h1 := Finset.card_erase_add_one hd2_mem
    have h2 := Finset.card_erase_add_one d1.2
    dsimp only [E']; omega
  -- Build `sigma'` via two `contractOne` calls on `M.sigma`!
  let s1 := contractOne M.sigma d1 hdeg1
  have hd2_ne_d1 : d2 ≠ d1 := hd12.symm
  let d2_sub : {x : {z // z ∈ E} // x ≠ d1} := ⟨d2, hd2_ne_d1⟩
  have hs1_d2_ne : s1 d2_sub ≠ d2_sub := by
    intro h
    have hmd2 : M.sigma d2 ≠ d1 := by
      intro heq; have hf := M.sigma_fst d2; rw [heq] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf
    have hv : (s1 d2_sub).1 = M.sigma d2 := contractOne_of_ne M.sigma d1 hdeg1 d2_sub hmd2
    exact hdeg2 (hv.symm.trans (congrArg Subtype.val h))
  let s2 := contractOne s1 d2_sub hs1_d2_ne
  -- Identify `{x : {z // z ∈ E'} // ...}` with `{{x : {z // z ∈ E} // x ≠ d1} // x ≠ d2_sub}`!
  let eqv : {z // z ∈ E'} ≃ {y : {x : {z // z ∈ E} // x ≠ d1} // y ≠ d2_sub} :=
    { toFun := fun z =>
        ⟨⟨⟨z.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase z.2)⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase z.2)).1 (congrArg Subtype.val h)⟩,
          fun h => (Finset.mem_erase.mp z.2).1 (congrArg (fun w => w.1.1) h)⟩
      invFun := fun w =>
        ⟨w.1.1.1, Finset.mem_erase.mpr ⟨fun h => w.2 (Subtype.ext (Subtype.ext h)),
          Finset.mem_erase.mpr ⟨fun h => w.1.2 (Subtype.ext h), w.1.1.2⟩⟩⟩
      left_inv := fun z => by apply Subtype.ext; rfl
      right_inv := fun w => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl }
  let sigma' : Equiv.Perm {z // z ∈ E'} := eqv.trans (s2.trans eqv.symm)
  have hsigma'_val : ∀ d : {z // z ∈ E'},
      let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
      (sigma' d).1 = if M.sigma dE = d1 then (M.sigma d1).1
        else if M.sigma dE = d2 then (M.sigma d2).1 else (M.sigma dE).1 := by
    intro d dE
    have hsd1_ne_d2 : M.sigma d1 ≠ d2 := by
      intro h; have hf := M.sigma_fst d1; rw [h] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf.symm
    have hsd2_ne_d1 : M.sigma d2 ≠ d1 := by
      intro h; have hf := M.sigma_fst d2; rw [h] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf
    have hs1_d2_val : (s1 d2_sub).1 = M.sigma d2 :=
      contractOne_of_ne M.sigma d1 hdeg1 d2_sub hsd2_ne_d1
    change ((s2 (eqv d)).1.1).1 = _
    by_cases h1 : M.sigma dE = d1
    · have hs1 : (s1 (eqv d).1).1 = M.sigma d1 := contractOne_of_eq M.sigma d1 hdeg1 (eqv d).1 h1
      have hne : s1 (eqv d).1 ≠ d2_sub := fun h => hsd1_ne_d2 (hs1.symm.trans (congrArg Subtype.val h))
      have hs2 : (s2 (eqv d)).1 = s1 (eqv d).1 := contractOne_of_ne s1 d2_sub hs1_d2_ne (eqv d) hne
      rw [if_pos h1, hs2, hs1]
    · have hs1 : (s1 (eqv d).1).1 = M.sigma dE := contractOne_of_ne M.sigma d1 hdeg1 (eqv d).1 h1
      by_cases h2 : M.sigma dE = d2
      · have heq : s1 (eqv d).1 = d2_sub := Subtype.ext (hs1.trans h2)
        have hs2 : (s2 (eqv d)).1 = s1 d2_sub := contractOne_of_eq s1 d2_sub hs1_d2_ne (eqv d) heq
        rw [if_neg h1, if_pos h2, hs2, hs1_d2_val]
      · have hne : s1 (eqv d).1 ≠ d2_sub := fun h => h2 (hs1.symm.trans (congrArg Subtype.val h))
        have hs2 : (s2 (eqv d)).1 = s1 (eqv d).1 := contractOne_of_ne s1 d2_sub hs1_d2_ne (eqv d) hne
        rw [if_neg h1, if_neg h2, hs2, hs1]
  let M' : CombMap V E' :=
    { mem_V := fun z hz => M.mem_V z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
      symm := fun z hz => by
        have hne2 : z ≠ d2.1 := (Finset.mem_erase.mp hz).1
        have hne1 : z ≠ d1.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        have hmem : z ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        refine Finset.mem_erase.mpr ⟨fun h => hne1 ?_, Finset.mem_erase.mpr ⟨fun h => hne2 ?_, M.symm z hmem⟩⟩
        · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      sigma := sigma'
      sigma_fst := fun d => by
        let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
        have hv := hsigma'_val d
        dsimp only at hv
        rw [hv]
        split_ifs with h1 h2
        · rw [M.sigma_fst, ← h1, M.sigma_fst]
        · rw [M.sigma_fst, ← h2, M.sigma_fst]
        · exact M.sigma_fst dE
      sigma_trans := fun x y hxy => by
        have hsc : M.sigma.SameCycle (eqv x).1.1 (eqv y).1.1 := M.sigma_trans _ _ hxy
        have hsc1 : s1.SameCycle (eqv x).1 (eqv y).1 := (contractOne_sameCycle_iff M.sigma d1 hdeg1 _ _).mpr hsc
        have hsc2 : s2.SameCycle (eqv x) (eqv y) := (contractOne_sameCycle_iff s1 d2_sub hs1_d2_ne _ _).mpr hsc1
        obtain ⟨k, hk⟩ := hsc2
        exact ⟨k, by rw [conj_zpow_apply, hk, Equiv.symm_apply_apply]⟩ }
  -- Now relate `M'.phi` to `φ₁ := Equiv.swap (M.phi p1) (M.phi d2) * M.phi` where `p1 = M.phi⁻¹ d1`!
  let p1 : {z // z ∈ E} := M.phi⁻¹ d1
  have hp1_ne_d2 : p1 ≠ d2 := by
    intro h
    have h1 : M.phi d2 = d1 := by rw [← h]; simp [p1]
    dsimp only [CombMap.phi, Equiv.Perm.mul_apply] at h1
    have ha : M.alpha d2 = d1 := by apply Subtype.ext; simp [CombMap.alpha, d2]
    rw [ha] at h1
    exact hdeg1 h1
  let φ₁ : Equiv.Perm {z // z ∈ E} := Equiv.swap (M.phi p1) (M.phi d2) * M.phi
  have hφ₁_d2 : φ₁ d2 = d1 := by
    simp [φ₁, p1]
  have hφ₁_d1 : φ₁ d1 = M.phi d1 := by
    have hd1_ne_p1 : d1 ≠ p1 := fun h =>
      M.phi_ne_self d1 ((Equiv.eq_symm_apply M.phi).mp h)
    simp only [φ₁, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hd1_ne_p1 (M.phi.injective h)) (fun h => hd12 (M.phi.injective h))
  have hφ₁_d1_ne : φ₁ d1 ≠ d1 := by rw [hφ₁_d1]; exact M.phi_ne_self d1
  have hφ₁_d2_ne_d2 : φ₁ d2 ≠ d2 := by rw [hφ₁_d2]; exact hd12
  let ψ1 := contractOne φ₁ d1 hφ₁_d1_ne
  have hψ1_d2_ne : ψ1 d2_sub ≠ d2_sub := by
    intro h
    have hv : (ψ1 d2_sub).1 = φ₁ d1 := contractOne_of_eq φ₁ d1 hφ₁_d1_ne d2_sub hφ₁_d2
    have h2 : M.phi d1 = d2 := by rw [← hφ₁_d1, ← hv]; exact congrArg Subtype.val h
    dsimp only [CombMap.phi, Equiv.Perm.mul_apply] at h2
    exact hdeg2 h2
  let ψ2 := contractOne ψ1 d2_sub hψ1_d2_ne
  have hphi_eq : M'.phi = eqv.trans (ψ2.trans eqv.symm) := by
    apply Equiv.ext
    intro d
    apply Subtype.ext
    dsimp only [CombMap.phi, Equiv.Perm.mul_apply, M', Equiv.trans_apply]
    let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
    have hdE_ne1 : dE ≠ d1 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase d.2)).1 (congrArg Subtype.val h)
    have hdE_ne2 : dE ≠ d2 := fun h => (Finset.mem_erase.mp d.2).1 (congrArg Subtype.val h)
    have hα_eq : (⟨(M'.alpha d).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (M'.alpha d).2)⟩ : {z // z ∈ E}) = M.alpha dE := by
      apply Subtype.ext; rfl
    have hlhs := hsigma'_val (M'.alpha d)
    dsimp only at hlhs
    rw [hα_eq] at hlhs
    have hψ1_d2_val : (ψ1 d2_sub).1 = M.sigma d2 :=
      (contractOne_of_eq φ₁ d1 hφ₁_d1_ne d2_sub hφ₁_d2).trans hφ₁_d1
    change (sigma' (M'.alpha d)).1 = (ψ2 (eqv d)).1.1.1
    rw [hlhs]
    have hφdE : M.phi dE = M.sigma (M.alpha dE) := rfl
    by_cases h1 : M.sigma (M.alpha dE) = d1
    · have hdE_p1 : dE = p1 := by apply M.phi.injective; rw [hφdE, h1]; simp [p1]
      have hφ₁_val : φ₁ dE = M.sigma d1 := by
        rw [hdE_p1]; simp only [φ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        dsimp only [CombMap.phi, Equiv.Perm.mul_apply]
        congr 1
      have hne1 : φ₁ dE ≠ d1 := by rw [hφ₁_val]; exact hdeg1
      have hψ1 : (ψ1 (eqv d).1).1 = M.sigma d1 :=
        (contractOne_of_ne φ₁ d1 hφ₁_d1_ne (eqv d).1 hne1).trans hφ₁_val
      have hne2 : ψ1 (eqv d).1 ≠ d2_sub := by
        intro h; have hv := hψ1.symm.trans (congrArg Subtype.val h)
        have hf := M.sigma_fst d1; rw [hv] at hf; exact (M.mem_V d1.1 d1.2).2.2 hf.symm
      have hψ2 : (ψ2 (eqv d)).1 = ψ1 (eqv d).1 := contractOne_of_ne ψ1 d2_sub hψ1_d2_ne (eqv d) hne2
      rw [if_pos h1, hψ2, hψ1]
    · have hdE_nep1 : dE ≠ p1 := fun h => h1 (by rw [← hφdE, h]; simp [p1])
      have hφ₁_val : φ₁ dE = M.sigma (M.alpha dE) := by
        simp only [φ₁, Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hdE_nep1 (M.phi.injective h)) (fun h => hdE_ne2 (M.phi.injective h))
      have hne1 : φ₁ dE ≠ d1 := by rw [hφ₁_val]; exact h1
      have hψ1 : (ψ1 (eqv d).1).1 = M.sigma (M.alpha dE) :=
        (contractOne_of_ne φ₁ d1 hφ₁_d1_ne (eqv d).1 hne1).trans hφ₁_val
      by_cases h2 : M.sigma (M.alpha dE) = d2
      · have heq2 : ψ1 (eqv d).1 = d2_sub := Subtype.ext (hψ1.trans h2)
        have hψ2 : (ψ2 (eqv d)).1 = ψ1 d2_sub := contractOne_of_eq ψ1 d2_sub hψ1_d2_ne (eqv d) heq2
        rw [if_neg h1, if_pos h2, hψ2, hψ1_d2_val]
      · have hne2 : ψ1 (eqv d).1 ≠ d2_sub := fun h => h2 (hψ1.symm.trans (congrArg Subtype.val h))
        have hψ2 : (ψ2 (eqv d)).1 = ψ1 (eqv d).1 := contractOne_of_ne ψ1 d2_sub hψ1_d2_ne (eqv d) hne2
        rw [if_neg h1, if_neg h2, hψ2, hψ1]
  have horb_c : orbitCount M'.phi = orbitCount φ₁ :=
    contractTwo_orbitCount φ₁ d1 d2 hφ₁_d1_ne hd2_ne_d1 hψ1_d2_ne eqv M'.phi hphi_eq
  have hsc_equiv : M.phi.SameCycle p1 d2 ↔ M.phi.SameCycle d1 d2 := by
    have : M.phi p1 = d1 := by simp [p1]
    rw [← this, Equiv.Perm.sameCycle_apply_left]
  have hsw := orbitCount_swap_mul M.phi hp1_ne_d2
  have hφ₁_eq : φ₁ = @Equiv.swap _ (fun a b => Classical.propDecidable (a = b)) (M.phi p1) (M.phi d2) * M.phi := by
    apply Equiv.ext; intro x; simp [φ₁, Equiv.swap_apply_def]
  refine ⟨M', hE'_card, ?_, ?_, hsigma'_val, ?_⟩
  · intro hsame
    have h := hsw.1 (hsc_equiv.mpr hsame)
    rw [horb_c, hφ₁_eq]; exact h
  · intro hdiff
    have h := hsw.2 (fun hc => hdiff (hsc_equiv.mp hc))
    rw [horb_c, hφ₁_eq]; exact h
  · intro hdiff a b aE bE hab
    let : DecidableEq {z // z ∈ E} := fun a b => Classical.propDecidable (a = b)
    obtain ⟨hother,hjoin,_⟩ := swap_mul_merge_orbits M.phi
      (fun h => hdiff (hsc_equiv.mp h))
    rw [← hφ₁_eq] at hother hjoin
    have hnew : φ₁.SameCycle aE bE := by
      by_cases ha : M.phi.SameCycle p1 aE
      · have h₁ : aE ∈ orbitOf φ₁ p1 := by
          rw [hjoin]
          exact Finset.mem_union.mpr (Or.inl ((mem_orbitOf_iff _).mpr ha))
        have h₂ : bE ∈ orbitOf φ₁ p1 := by
          rw [hjoin]
          exact Finset.mem_union.mpr (Or.inl ((mem_orbitOf_iff _).mpr (ha.trans hab)))
        exact ((mem_orbitOf_iff _).mp h₁).symm.trans ((mem_orbitOf_iff _).mp h₂)
      · by_cases hb : M.phi.SameCycle d2 aE
        · have h₁ : aE ∈ orbitOf φ₁ p1 := by
            rw [hjoin]
            exact Finset.mem_union.mpr (Or.inr ((mem_orbitOf_iff _).mpr hb))
          have h₂ : bE ∈ orbitOf φ₁ p1 := by
            rw [hjoin]
            exact Finset.mem_union.mpr (Or.inr ((mem_orbitOf_iff _).mpr (hb.trans hab)))
          exact ((mem_orbitOf_iff _).mp h₁).symm.trans ((mem_orbitOf_iff _).mp h₂)
        · apply (mem_orbitOf_iff _).mp
          rw [hother aE ha hb]
          exact (mem_orbitOf_iff _).mpr hab
    have h₁ := (contractOne_sameCycle_iff φ₁ d1 hφ₁_d1_ne (eqv a).1 (eqv b).1).mpr hnew
    have h₂ := (contractOne_sameCycle_iff ψ1 d2_sub hψ1_d2_ne (eqv a) (eqv b)).mpr h₁
    obtain ⟨n,hn⟩ := h₂
    exact ⟨n, by rw [hphi_eq, conj_zpow_apply, hn, Equiv.symm_apply_apply]⟩

end H1Planar

namespace H1Planar

/- ### Section B4: Leaf Deletion & Combinatorial Euler Inequality `2v + 2f <= 2e + 4` -/

def GraphConnected (V : Finset P2) (E : Finset (P2 × P2)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (fun x y => (x, y) ∈ E) u v

lemma CombMap.deleteLeaf_orbitCount {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E)
    (d1 : {z // z ∈ E}) (hleaf : M.sigma d1 = d1) (hdeg2 : M.sigma (M.alpha d1) ≠ M.alpha d1) :
    let u := d1.1.1
    let d2 := M.alpha d1
    let V' : Finset P2 := V.erase u
    let E' : Finset (P2 × P2) := (E.erase d1.1).erase d2.1
    ∃ M' : CombMap V' E',
      V'.card + 1 = V.card ∧ E'.card + 2 = E.card ∧ orbitCount M'.phi = orbitCount M.phi := by
  intro u d2 V' E'
  have huV : u ∈ V := (M.mem_V d1.1 d1.2).1
  have hV'_card : V'.card + 1 = V.card := Finset.card_erase_add_one huV
  have hd12 : d1 ≠ d2 := (M.alpha_ne_self d1).symm
  have hd12_val : d1.1 ≠ d2.1 := fun h => hd12 (Subtype.ext h)
  have hE'_card : E'.card + 2 = E.card := by
    have hd2_mem : d2.1 ∈ E.erase d1.1 := Finset.mem_erase.mpr ⟨hd12_val.symm, d2.2⟩
    have h1 := Finset.card_erase_add_one hd2_mem
    have h2 := Finset.card_erase_add_one d1.2
    dsimp only [E']; omega
  -- Every dart in `E` with `.1 = u` equals `d1` (since `M.sigma d1 = d1` and `sigma_trans`!).
  have honly_u : ∀ d : {z // z ∈ E}, d.1.1 = u → d = d1 := by
    intro d hd
    have hsc : M.sigma.SameCycle d1 d := M.sigma_trans d1 d hd.symm
    exact (Equiv.Perm.SameCycle.eq_of_left hsc hleaf).symm
  have honly_u_snd : ∀ d : {z // z ∈ E}, d.1.2 = u → d = d2 := by
    intro d hd
    have h1 : M.alpha d = d1 := honly_u (M.alpha d) hd
    apply M.alpha.injective
    rw [h1]; apply Subtype.ext; simp [CombMap.alpha, d2]
  have hd2_ne_d1 : d2 ≠ d1 := hd12.symm
  -- Build `sigma'` by contracting `d2` out of `M.sigma` (and skipping `d1` which is fixed by `M.sigma`!).
  let d2_sub : {x : {z // z ∈ E} // x ≠ d1} := ⟨d2, hd2_ne_d1⟩
  let eqv : {z // z ∈ E'} ≃ {y : {x : {z // z ∈ E} // x ≠ d1} // y ≠ d2_sub} :=
    { toFun := fun z =>
        ⟨⟨⟨z.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase z.2)⟩,
          fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase z.2)).1 (congrArg Subtype.val h)⟩,
          fun h => (Finset.mem_erase.mp z.2).1 (congrArg (fun w => w.1.1) h)⟩
      invFun := fun w =>
        ⟨w.1.1.1, Finset.mem_erase.mpr ⟨fun h => w.2 (Subtype.ext (Subtype.ext h)),
          Finset.mem_erase.mpr ⟨fun h => w.1.2 (Subtype.ext h), w.1.1.2⟩⟩⟩
      left_inv := fun z => by apply Subtype.ext; rfl
      right_inv := fun w => by apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; rfl }
  -- Restrict `M.sigma` to `{x // x ≠ d1}` (since `M.sigma d1 = d1`!), then contract `d2_sub`!
  let s1 : Equiv.Perm {x : {z // z ∈ E} // x ≠ d1} :=
    { toFun := fun x => ⟨M.sigma x.1, fun h => x.2 (M.sigma.injective (h.trans hleaf.symm))⟩
      invFun := fun y => ⟨M.sigma.symm y.1, fun h =>
        y.2 (((Equiv.symm_apply_eq M.sigma).mp h).trans hleaf)⟩
      left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply M.sigma x.1)
      right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply M.sigma y.1) }
  have hs1_d2_ne : s1 d2_sub ≠ d2_sub := fun h => hdeg2 (congrArg Subtype.val h)
  let s2 := contractOne s1 d2_sub hs1_d2_ne
  let sigma' : Equiv.Perm {z // z ∈ E'} := eqv.trans (s2.trans eqv.symm)
  have hsigma'_val : ∀ d : {z // z ∈ E'},
      let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
      (sigma' d).1 = if M.sigma dE = d2 then (M.sigma d2).1 else (M.sigma dE).1 := by
    intro d dE
    change ((s2 (eqv d)).1.1).1 = _
    by_cases h2 : M.sigma dE = d2
    · have heq : s1 (eqv d).1 = d2_sub := Subtype.ext h2
      have hs2 := contractOne_of_eq s1 d2_sub hs1_d2_ne (eqv d) heq
      rw [if_pos h2, hs2]; rfl
    · have hne : s1 (eqv d).1 ≠ d2_sub := fun h => h2 (congrArg Subtype.val h)
      have hs2 := contractOne_of_ne s1 d2_sub hs1_d2_ne (eqv d) hne
      rw [if_neg h2, hs2]; rfl
  let M' : CombMap V' E' :=
    { mem_V := fun z hz => by
        have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have hmV := M.mem_V z hmem
        have hne1 : z ≠ d1.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        have hne2 : z ≠ d2.1 := (Finset.mem_erase.mp hz).1
        refine ⟨Finset.mem_erase.mpr ⟨fun h => hne1 (congrArg Subtype.val (honly_u ⟨z, hmem⟩ h)), hmV.1⟩,
          Finset.mem_erase.mpr ⟨fun h => hne2 (congrArg Subtype.val (honly_u_snd ⟨z, hmem⟩ h)), hmV.2.1⟩, hmV.2.2⟩
      symm := fun z hz => by
        have hne2 : z ≠ d2.1 := (Finset.mem_erase.mp hz).1
        have hne1 : z ≠ d1.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
        have hmem : z ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        refine Finset.mem_erase.mpr ⟨fun h => hne1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
          Finset.mem_erase.mpr ⟨fun h => hne2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), M.symm z hmem⟩⟩
      sigma := sigma'
      sigma_fst := fun d => by
        let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
        have hv := hsigma'_val d; dsimp only at hv; rw [hv]
        split_ifs with h2
        · rw [M.sigma_fst, ← h2, M.sigma_fst]
        · exact M.sigma_fst dE
      sigma_trans := fun x y hxy => by
        have hsc : M.sigma.SameCycle (eqv x).1.1 (eqv y).1.1 := M.sigma_trans _ _ hxy
        have hsc1 : s1.SameCycle (eqv x).1 (eqv y).1 := by
          obtain ⟨k, hk⟩ := hsc
          refine ⟨k, Subtype.ext ?_⟩
          have hs1_pow : ∀ (m : ℤ) (a : {z : {z // z ∈ E} // z ≠ d1}), ((s1 ^ m) a).1 = (M.sigma ^ m) a.1 := by
            intro m a
            induction m using Int.induction_on generalizing a with
            | zero => simp
            | succ n ih =>
              rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              exact ih (s1 a)
            | pred n ih =>
              rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, zpow_sub, zpow_one, Equiv.Perm.mul_apply]
              exact ih (s1⁻¹ a)
          rw [hs1_pow, hk]
        have hsc2 : s2.SameCycle (eqv x) (eqv y) :=
          (contractOne_sameCycle_iff s1 d2_sub hs1_d2_ne _ _).mpr hsc1
        obtain ⟨k, hk⟩ := hsc2
        exact ⟨k, by rw [conj_zpow_apply, hk, Equiv.symm_apply_apply]⟩ }
  -- Now `M'.phi` is literally `contractTwo` of `M.phi` on `d1, d2` (since `M.phi d2 = d1` and `M.phi d1 = M.sigma d2 ≠ d2`!)
  have hphi_d2 : M.phi d2 = d1 := by
    dsimp only [CombMap.phi, Equiv.Perm.mul_apply]
    have ha : M.alpha d2 = d1 := by apply Subtype.ext; simp [CombMap.alpha, d2]
    rw [ha, hleaf]
  have hphi_d1_ne : M.phi d1 ≠ d1 := M.phi_ne_self d1
  let ψ1 := contractOne M.phi d1 hphi_d1_ne
  have hψ1_d2_ne : ψ1 d2_sub ≠ d2_sub := by
    intro h
    have hv := (contractOne_of_eq M.phi d1 hphi_d1_ne d2_sub hphi_d2).symm.trans (congrArg Subtype.val h)
    exact hdeg2 hv
  let ψ2 := contractOne ψ1 d2_sub hψ1_d2_ne
  have hphi_eq : M'.phi = eqv.trans (ψ2.trans eqv.symm) := by
    apply Equiv.ext; intro d; apply Subtype.ext
    dsimp only [CombMap.phi, Equiv.Perm.mul_apply, M', Equiv.trans_apply]
    let dE : {z // z ∈ E} := ⟨d.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase d.2)⟩
    have hα_eq : (⟨(M'.alpha d).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (M'.alpha d).2)⟩ : {z // z ∈ E}) = M.alpha dE := by
      apply Subtype.ext; rfl
    have hlhs := hsigma'_val (M'.alpha d); dsimp only at hlhs; rw [hα_eq] at hlhs
    have hmd_ne1 : M.phi dE ≠ d1 := by
      intro h
      have hdeq : dE = d2 := M.phi.injective (h.trans hphi_d2.symm)
      exact (Finset.mem_erase.mp d.2).1 (congrArg Subtype.val hdeq)
    have hψ1 : (ψ1 (eqv d).1).1 = M.sigma (M.alpha dE) :=
      contractOne_of_ne M.phi d1 hphi_d1_ne (eqv d).1 hmd_ne1
    have hψ1_d2 : (ψ1 d2_sub).1 = M.sigma d2 :=
      contractOne_of_eq M.phi d1 hphi_d1_ne d2_sub hphi_d2
    change (sigma' (M'.alpha d)).1 = (ψ2 (eqv d)).1.1.1
    rw [hlhs]
    by_cases h2 : M.sigma (M.alpha dE) = d2
    · have heq : ψ1 (eqv d).1 = d2_sub := Subtype.ext (hψ1.trans h2)
      have hψ2 := contractOne_of_eq ψ1 d2_sub hψ1_d2_ne (eqv d) heq
      rw [if_pos h2, hψ2, hψ1_d2]
    · have hne : ψ1 (eqv d).1 ≠ d2_sub := fun h => h2 (hψ1.symm.trans (congrArg Subtype.val h))
      have hψ2 := contractOne_of_ne ψ1 d2_sub hψ1_d2_ne (eqv d) hne
      rw [if_neg h2, hψ2, hψ1]
  have horb : orbitCount M'.phi = orbitCount M.phi :=
    contractTwo_orbitCount M.phi d1 d2 hphi_d1_ne hd2_ne_d1 hψ1_d2_ne eqv M'.phi hphi_eq
  exact ⟨M', hV'_card, hE'_card, horb⟩

/-- Every connected finite graph with `>= 3` vertices in which every edge is a bridge has a leaf
(a vertex with a unique incident edge) whose neighbor has degree `>= 2`. -/
lemma exists_leaf_of_all_bridges {V : Finset P2} {E : Finset (P2 × P2)}
    (hmem : ∀ z ∈ E, z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2)
    (hsymm : ∀ z ∈ E, (z.2, z.1) ∈ E)
    (hconn : GraphConnected V E) (hV3 : 3 ≤ V.card)
    (hbridge : ∀ z ∈ E, ¬ GraphConnected V ((E.erase z).erase (z.2, z.1))) :
    ∃ u w : P2, (u, w) ∈ E ∧
      (∀ q, (u, q) ∈ E → q = w) ∧ (∃ r, (w, r) ∈ E ∧ r ≠ u) := by
  -- A path `p : List P2` is a nodup list in `V` with consecutive pairs in `E`.
  let IsSimplePath (l : List P2) : Prop :=
    l ≠ [] ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ V) ∧ l.IsChain (fun a b => (a, b) ∈ E)
  -- Since `l.Nodup` and `∀ x ∈ l, x ∈ V`, `l.length ≤ V.card`.
  have hlen_le : ∀ l, IsSimplePath l → l.length ≤ V.card := by
    intro l ⟨_, hnd, hsub, _⟩
    have h1 : l.toFinset ⊆ V := fun x hx => hsub x (List.mem_toFinset.mp hx)
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ V.card := Finset.card_le_card h1
  have hex_k : ∃ k : ℕ, ∃ l : List P2, IsSimplePath l ∧ l.length = k := by
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    exact ⟨1, [v0], ⟨by simp, by simp, by simp [hv0], by simp⟩, rfl⟩
  let S : Finset ℕ := (Finset.range (V.card + 1)).filter (fun k => ∃ l, IsSimplePath l ∧ l.length = k)
  have hSne : S.Nonempty := by
    obtain ⟨k, l, hl, hlk⟩ := hex_k
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hlen_le l hl; omega), l, hl, hlk⟩⟩
  obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Finset.exists_max_image S id hSne
  obtain ⟨l, ⟨hl_ne, hl_nd, hl_sub, hl_ch⟩, hllen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  -- Show `kmax ≥ 2` (since `V.card ≥ 3` and connected, any singleton can extend by an edge!).
  have hk2 : 2 ≤ kmax := by
    by_contra hlt
    have hk1 : kmax = 1 := by
      have : 0 < l.length := List.length_pos_of_ne_nil hl_ne; omega
    obtain ⟨v0, rfl⟩ : ∃ v0, l = [v0] := by
      cases l with
      | nil => exact (hl_ne rfl).elim
      | cons a t =>
        cases t with
        | nil => exact ⟨a, rfl⟩
        | cons b t' => simp at hllen; omega
    have hv0 : v0 ∈ V := hl_sub v0 (by simp)
    obtain ⟨v1, hv1, hv10⟩ : ∃ v1 ∈ V, v1 ≠ v0 := by
      by_contra! hall
      have hsub : V ⊆ {v0} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub; simp at this; omega
    have hreach := hconn v0 hv0 v1 hv1
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨b, hstep, _⟩
    · exact hv10 rfl
    · have hbV := (hmem _ hstep).2.1
      have hne := (hmem _ hstep).2.2
      have hp2 : IsSimplePath [v0, b] :=
        ⟨by simp, by simp [hne], by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption,
         by simp [hstep]⟩
      have hmem2 : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), [v0, b], hp2, rfl⟩
      have := hkmax_ge 2 hmem2
      dsimp only [id] at this; omega
  -- Reverse `l` so the endpoint `u = l.head` has `w = l[1]`!
  let r := l.reverse
  have hr_len : r.length = kmax := by simp [r, hllen]
  have hr_nd : r.Nodup := List.nodup_reverse.mpr hl_nd
  have hr_sub : ∀ x ∈ r, x ∈ V := fun x hx => hl_sub x (List.mem_reverse.mp hx)
  have hr_ch : r.IsChain (fun a b => (a, b) ∈ E) :=
    List.isChain_reverse.mpr (hl_ch.imp fun _ _ h => hsymm _ h)
  cases hr_eq : r with
  | nil => simp [hr_eq] at hr_len; omega
  | cons u rest =>
    cases hrest : rest with
    | nil => simp [hr_eq, hrest] at hr_len; omega
    | cons w tail =>
      rw [hr_eq, hrest] at hr_ch hr_nd hr_sub hr_len
      have huw : (u, w) ∈ E := List.isChain_cons_cons.mp hr_ch |>.1
      have hu_not_rest : u ∉ w :: tail := (List.nodup_cons.mp hr_nd).1
      -- Every neighbor `q` of `u` must equal `w`!
      have honly : ∀ q, (u, q) ∈ E → q = w := by
        intro q huq
        by_contra hqw
        have hqV : q ∈ V := (hmem _ huq).2.1
        have hqu : q ≠ u := (hmem _ huq).2.2.symm
        by_cases hq_mem : q ∈ u :: w :: tail
        · -- Then `q ∈ tail`! So `u → w → ... → q` is a path in `(E.erase (u,q)).erase (q,u)`!
          have hq_tail : q ∈ tail := by
            simp only [List.mem_cons] at hq_mem
            rcases hq_mem with rfl | rfl | ht
            · exact (hqu rfl).elim
            · exact (hqw rfl).elim
            · exact ht
          -- Thus deleting `{(u, q), (q, u)}` STILL connects `u` and `q`, hence keeps `V` connected!
          let E' := (E.erase (u, q)).erase (q, u)
          have hchain_E' : (u :: w :: tail).IsChain (fun a b => (a, b) ∈ E') := by
            have hnodup_u : ∀ x ∈ w :: tail, x ≠ u := fun x hx hxu => hu_not_rest (hxu ▸ hx)
            have htail_ch : (w :: tail).IsChain (fun a b => (a, b) ∈ E') := by
              suffices ∀ lst : List P2, lst.IsChain (fun a b => (a, b) ∈ E) →
                  (∀ x ∈ lst, x ≠ u) → lst.IsChain (fun a b => (a, b) ∈ E') from
                this (w :: tail) (List.isChain_cons_cons.mp hr_ch).2 hnodup_u
              intro lst
              induction lst with
              | nil => intro _ _; simp
              | cons a t ih =>
                intro hch2 hnu
                cases t with
                | nil => simp
                | cons b t' =>
                  rw [List.isChain_cons_cons] at hch2 ⊢
                  refine ⟨?_, ih hch2.2 (fun x hx => hnu x (List.mem_cons_of_mem a hx))⟩
                  have ha_ne : a ≠ u := hnu a (by simp)
                  have hb_ne : b ≠ u := hnu b (by simp)
                  exact Finset.mem_erase.mpr ⟨fun h => hb_ne (congrArg Prod.snd h),
                    Finset.mem_erase.mpr ⟨fun h => ha_ne (congrArg Prod.fst h), hch2.1⟩⟩
            rw [List.isChain_cons_cons]
            refine ⟨?_, htail_ch⟩
            exact Finset.mem_erase.mpr ⟨fun h => hqu (congrArg Prod.fst h).symm,
              Finset.mem_erase.mpr ⟨fun h => hqw (congrArg Prod.snd h).symm, huw⟩⟩
          -- From `hchain_E'`, `u` reaches `q` in `E'`!
          have hreach_uq : Relation.ReflTransGen (fun x y => (x, y) ∈ E') u q := by
            have hgen : ∀ (lst : List P2) (a : P2), (a :: lst).IsChain (fun x y => (x, y) ∈ E') →
                ∀ x ∈ a :: lst, Relation.ReflTransGen (fun x y => (x, y) ∈ E') a x := by
              intro lst
              induction lst with
              | nil => intro a _ x hx; simp at hx; rw [hx]
              | cons b t ih =>
                intro a hc x hx
                rw [List.isChain_cons_cons] at hc
                rcases List.mem_cons.mp hx with rfl | hbt
                · exact Relation.ReflTransGen.refl
                · exact Relation.ReflTransGen.head hc.1 (ih b hc.2 x hbt)
            exact hgen (w :: tail) u hchain_E' q (by simp [hq_tail])
          have hsymm' : ∀ a b, (a, b) ∈ E' → (b, a) ∈ E' := by
            intro a b hab
            have h1 := (Finset.mem_erase.mp hab).1
            have h2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hab)).1
            have h3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hab)
            exact Finset.mem_erase.mpr ⟨fun h => h2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
              Finset.mem_erase.mpr ⟨fun h => h1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), hsymm _ h3⟩⟩
          have hreach_qu : Relation.ReflTransGen (fun x y => (x, y) ∈ E') q u := by
            suffices ∀ p, Relation.ReflTransGen (fun x y => (x, y) ∈ E') u p →
                Relation.ReflTransGen (fun x y => (x, y) ∈ E') p u from this q hreach_uq
            intro p hp
            induction hp with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih => exact Relation.ReflTransGen.head (hsymm' _ _ hstep) ih
          apply hbridge (u, q) huq
          intro x hx y hy
          have hxy := hconn x hx y hy
          clear hy
          induction hxy with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hstep ih =>
            by_cases h1 : (a, b) = (u, q)
            · have ha : a = u := congrArg Prod.fst h1
              have hb : b = q := congrArg Prod.snd h1
              subst ha; subst hb; exact ih.trans hreach_uq
            · by_cases h2 : (a, b) = (q, u)
              · have ha : a = q := congrArg Prod.fst h2
                have hb : b = u := congrArg Prod.snd h2
                subst ha; subst hb; exact ih.trans hreach_qu
              · exact Relation.ReflTransGen.tail ih
                  (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hstep⟩⟩)
        · -- `q ∉ u :: w :: tail`: prepend `q` to get a strictly longer simple path!
          have hp_ext : IsSimplePath (q :: u :: w :: tail) := by
            refine ⟨by simp, List.nodup_cons.mpr ⟨hq_mem, hr_nd⟩, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hrest'
              · exact hqV
              · exact hr_sub x hrest'
            · exact List.isChain_cons_cons.mpr ⟨hsymm _ huq, hr_ch⟩
          have hlen_ext : (q :: u :: w :: tail).length = kmax + 1 := by simp [hr_len]
          have hle_V := hlen_le _ hp_ext
          have hmem_ext : kmax + 1 ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, hp_ext, hlen_ext⟩
          have := hkmax_ge (kmax + 1) hmem_ext
          dsimp only [id] at this; omega
      -- Also `w` has another neighbor `r ≠ u` since `V.card ≥ 3` and `(V, E)` is connected!
      have hex_r : ∃ r, (w, r) ∈ E ∧ r ≠ u := by
        obtain ⟨z, hzV, hzu, hzw⟩ : ∃ z ∈ V, z ≠ u ∧ z ≠ w := by
          by_contra! hall
          have hsub : V ⊆ {u, w} := fun x hx => by
            by_cases hxu : x = u
            · simp [hxu]
            · simp [hall x hx hxu]
          have := Finset.card_le_card hsub
          have h2 : ({u, w} : Finset P2).card ≤ 2 := Finset.card_le_two
          omega
        have hreach := hconn w (hr_sub w (by simp)) z hzV
        -- Follow first step away from `w`; if it goes to `u`, `u`'s only neighbor is `w`, loop!
        suffices ∀ y, Relation.ReflTransGen (fun a b => (a, b) ∈ E) w y → y ≠ w → y ≠ u →
            ∃ r, (w, r) ∈ E ∧ r ≠ u from this z hreach hzw hzu
        intro y hy
        induction hy with
        | refl => intro h; exact (h rfl).elim
        | @tail a b _ hstep ih =>
          intro hbw hbu
          by_cases haw : a = w
          · rw [haw] at hstep; exact ⟨b, hstep, hbu⟩
          · by_cases hau : a = u
            · rw [hau] at hstep; exact (hbw (honly b hstep)).elim
            · exact ih haw hau
      exact ⟨u, w, huw, honly, hex_r⟩

/-- **Combinatorial Euler Inequality:** For EVERY connected finite combinatorial map `(V, E)` with
`2 ≤ V.card`, `2 * V.card + 2 * orbitCount M.phi ≤ E.card + 4` (i.e. `v - e + f ≤ 2`). -/
theorem CombMap.euler_le_two {V : Finset P2} {E : Finset (P2 × P2)} (M : CombMap V E)
    (hV2 : 2 ≤ V.card) (hconn : GraphConnected V E) :
    2 * V.card + 2 * orbitCount M.phi ≤ E.card + 4 := by
  suffices h : ∀ k : ℕ, ∀ (V : Finset P2) (E : Finset (P2 × P2)) (M : CombMap V E),
      E.card = k → 2 ≤ V.card → GraphConnected V E →
      2 * V.card + 2 * orbitCount M.phi ≤ E.card + 4 from h E.card V E M rfl hV2 hconn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V E M hk hV2 hconn
    by_cases hnonbridge : ∃ z ∈ E, GraphConnected V ((E.erase z).erase (z.2, z.1))
    · obtain ⟨z, hzE, hconn'⟩ := hnonbridge
      let d1 : {w // w ∈ E} := ⟨z, hzE⟩
      let d2 := M.alpha d1
      let E' := (E.erase d1.1).erase d2.1
      have hdeg1 : M.sigma d1 ≠ d1 := by
        intro hfix
        -- If `sigma d1 = d1`, `z.1` has NO outgoing edge in `E'`, contradicting `GraphConnected V E'`!
        obtain ⟨v, hvV, hvne⟩ : ∃ v ∈ V, v ≠ z.1 := by
          by_contra! hall
          have hsub : V ⊆ {z.1} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card hsub; simp at this; omega
        have hr := hconn' z.1 (M.mem_V z hzE).1 v hvV
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b, hstep, _⟩
        · exact hvne rfl
        · have hbE : (z.1, b) ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hstep)
          have hsc := M.sigma_trans d1 ⟨(z.1, b), hbE⟩ rfl
          have heq : (z.1, b) = d1.1 := congrArg Subtype.val (Equiv.Perm.SameCycle.eq_of_left hsc hfix).symm
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hstep)).1 heq
      have hdeg2 : M.sigma d2 ≠ d2 := by
        intro hfix
        obtain ⟨v, hvV, hvne⟩ : ∃ v ∈ V, v ≠ z.2 := by
          by_contra! hall
          have hsub : V ⊆ {z.2} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card hsub; simp at this; omega
        have hr := hconn' z.2 (M.mem_V z hzE).2.1 v hvV
        rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨b, hstep, _⟩
        · exact hvne rfl
        · have hbE : (z.2, b) ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hstep)
          have hsc := M.sigma_trans d2 ⟨(z.2, b), hbE⟩ rfl
          have heq : (z.2, b) = d2.1 := congrArg Subtype.val (Equiv.Perm.SameCycle.eq_of_left hsc hfix).symm
          exact (Finset.mem_erase.mp hstep).1 heq
      obtain ⟨M', hE'_card, hsame, hdiff, _, _⟩ := M.deleteEdge_orbitCount d1 hdeg1 hdeg2
      have hrec := ih ((E.erase d1.1).erase (M.alpha d1).1).card (by omega)
        V ((E.erase d1.1).erase (M.alpha d1).1) M' rfl hV2 hconn'
      by_cases hsc : M.phi.SameCycle d1 d2
      · have := hsame hsc; omega
      · have := hdiff hsc; omega
    · push Not at hnonbridge
      by_cases hV3 : 3 ≤ V.card
      · obtain ⟨u, w, huw, honly, r, hwr, hru⟩ :=
          exists_leaf_of_all_bridges M.mem_V M.symm hconn hV3 hnonbridge
        let d1 : {z // z ∈ E} := ⟨(u, w), huw⟩
        have hleaf : M.sigma d1 = d1 := by
          have hf : (M.sigma d1).1.1 = u := M.sigma_fst d1
          apply Subtype.ext
          have h2 := honly (M.sigma d1).1.2 (by rw [← hf]; exact (M.sigma d1).2)
          exact Prod.ext hf h2
        have hdeg2 : M.sigma (M.alpha d1) ≠ M.alpha d1 := by
          intro hfix
          have hsc := M.sigma_trans (M.alpha d1) ⟨(w, r), hwr⟩ rfl
          have heq := congrArg (fun x : {z // z ∈ E} => x.1.2) (Equiv.Perm.SameCycle.eq_of_left hsc hfix)
          exact hru heq.symm
        obtain ⟨M', hV'_card, hE'_card, horb⟩ := M.deleteLeaf_orbitCount d1 hleaf hdeg2
        have hconn' : GraphConnected (V.erase u) ((E.erase (u, w)).erase (w, u)) := by
          intro x hx y hy
          have hxV := Finset.mem_of_mem_erase hx
          have hyV := Finset.mem_of_mem_erase hy
          have hxu := (Finset.mem_erase.mp hx).1
          have hyu := (Finset.mem_erase.mp hy).1
          -- Any path from `x` to `y` in `E` can skip detours `w → u → w`!
          have hxy := hconn x hxV y hyV
          -- Induct on `hxy` tracking either `a ≠ u` (reached in `E'`) or `a = u` (came from `w`, reached `w` in `E'`)!
          suffices ∀ b, Relation.ReflTransGen (fun a c => (a, c) ∈ E) x b →
              (b ≠ u → Relation.ReflTransGen (fun a c => (a, c) ∈ (E.erase (u, w)).erase (w, u)) x b) ∧
              (b = u → Relation.ReflTransGen (fun a c => (a, c) ∈ (E.erase (u, w)).erase (w, u)) x w) from
            (this y hxy).1 hyu
          intro b hb
          induction hb with
          | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => (hxu h).elim⟩
          | @tail a c _ hstep ih =>
            constructor
            · intro hcu
              by_cases hau : a = u
              · rw [hau] at hstep
                have hcw : c = w := honly c hstep
                rw [hcw]; exact ih.2 hau
              · have h1 : (a, c) ≠ (u, w) := fun h => hau (congrArg Prod.fst h)
                have h2 : (a, c) ≠ (w, u) := fun h => hcu (congrArg Prod.snd h)
                exact Relation.ReflTransGen.tail (ih.1 hau)
                  (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hstep⟩⟩)
            · intro hcu
              rw [hcu] at hstep
              have haw : a = w := honly a (M.symm _ hstep)
              exact haw ▸ ih.1 (by rw [haw]; exact (M.mem_V _ huw).2.2.symm)
        have hV'_card' : (V.erase u).card + 1 = V.card := hV'_card
        have hE'_card' : ((E.erase (u, w)).erase (w, u)).card + 2 = E.card := hE'_card
        have hrec := ih ((E.erase d1.1).erase (M.alpha d1).1).card (by omega)
          (V.erase d1.1.1) ((E.erase d1.1).erase (M.alpha d1).1) M' rfl (by omega) hconn'
        rw [horb] at hrec
        omega
      · -- Base case: `V.card = 2`, so `E.card = 2` and `orbitCount M.phi = 1`!
        have hVeq2 : V.card = 2 := by omega
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hVeq2
        have habE : (a, b) ∈ E := by
          have hr := hconn a (by simp) b (by simp)
          rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, hstep, _⟩
          · exact (hab rfl).elim
          · have hcV := (M.mem_V _ hstep).2.1
            have hca := (M.mem_V _ hstep).2.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcV
            rcases hcV with rfl | rfl
            · exact (hca rfl).elim
            · exact hstep
        have hbaE : (b, a) ∈ E := M.symm (a, b) habE
        have hE_eq : E = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · intro hxy
            obtain ⟨hx, hy, hne⟩ := M.mem_V (x, y) hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hne rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hne rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
        have hE2 : E.card = 2 := by
          rw [hE_eq, Finset.card_pair (fun h => hab (congrArg Prod.fst h))]
        have hE_mem : ∀ z ∈ E, z = (a, b) ∨ z = (b, a) := fun z hz => by
          rw [hE_eq] at hz; simpa using hz
        have horb1 : orbitCount M.phi = 1 := by
          rw [orbitCount_eq_card_orbitsOf]
          have hsc : ∀ x y : {z // z ∈ E}, M.phi.SameCycle x y := by
            intro x y
            have hx_cases : x = ⟨(a, b), habE⟩ ∨ x = ⟨(b, a), hbaE⟩ := by
              rcases hE_mem x.1 x.2 with h | h <;> [left; right] <;> exact Subtype.ext h
            have hy_cases : y = ⟨(a, b), habE⟩ ∨ y = ⟨(b, a), hbaE⟩ := by
              rcases hE_mem y.1 y.2 with h | h <;> [left; right] <;> exact Subtype.ext h
            have hstep1 : M.phi ⟨(a, b), habE⟩ = ⟨(b, a), hbaE⟩ := by
              have hf : (M.phi ⟨(a, b), habE⟩).1.1 = b := M.sigma_fst (M.alpha ⟨(a, b), habE⟩)
              apply Subtype.ext
              rcases hE_mem (M.phi ⟨(a, b), habE⟩).1 (M.phi ⟨(a, b), habE⟩).2 with h | h
              · exfalso; have h1 : (M.phi ⟨(a, b), habE⟩).1.1 = a := congrArg Prod.fst h
                exact hab (h1.symm.trans hf)
              · exact h
            have hpair : M.phi.SameCycle ⟨(a, b), habE⟩ ⟨(b, a), hbaE⟩ := ⟨1, by simp [hstep1]⟩
            rcases hx_cases with rfl | rfl <;> rcases hy_cases with rfl | rfl
            · exact Equiv.Perm.SameCycle.rfl
            · exact hpair
            · exact hpair.symm
            · exact Equiv.Perm.SameCycle.rfl
          have hEq : orbitsOf M.phi = {orbitOf M.phi ⟨(a, b), habE⟩} := by
            ext O
            simp only [mem_orbitsOf_iff, Finset.mem_singleton]
            exact ⟨fun ⟨x, hx⟩ => hx.symm.trans ((orbitOf_eq_iff M.phi).mpr (hsc x _)),
              fun h => ⟨⟨(a, b), habE⟩, h.symm⟩⟩
          rw [hEq, Finset.card_singleton]
        rw [hE2, horb1, Finset.card_pair hab]

end H1Planar

namespace H1Planar

/- ### Phase C: The rotation system of a straight-line drawing -/

/-- The darts are symmetric, with no vertex inside an edge and no intersections
between the open segments of different unoriented edges. -/
structure NonCrossing (V : Finset P2) (E : Finset (P2 × P2)) : Prop where
  mem_V : ∀ z ∈ E, z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ≠ z.2
  symm : ∀ z ∈ E, (z.2, z.1) ∈ E
  vertex_clear : ∀ z ∈ E, ∀ p ∈ V, p ∉ openSegment ℝ z.1 z.2
  edge_clear : ∀ z ∈ E, ∀ w ∈ E, w ≠ z → w ≠ (z.2, z.1) →
    Disjoint (openSegment ℝ z.1 z.2) (openSegment ℝ w.1 w.2)

private def asComplex (p : P2) : ℂ := ⟨p 0, p 1⟩

private lemma asComplex_ne_zero {p : P2} (hp : p ≠ 0) : asComplex p ≠ 0 := by
  intro h
  apply hp
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- Argument of the outgoing direction in the fixed oriented coordinate plane. -/
noncomputable def dartArg (z : P2 × P2) : ℝ := (asComplex (z.2 - z.1)).arg

private lemma NonCrossing.no_same_ray {V : Finset P2} {E : Finset (P2 × P2)}
    (h : NonCrossing V E) {p q r : P2} (hq : (p,q) ∈ E) (hr : (p,r) ∈ E)
    {t : ℝ} (ht : 0 < t) (heq : r - p = t • (q - p)) : q = r := by
  have inside (a b : P2) (s : ℝ) (hs : 0 < s) (hs' : s < 1)
      (x : P2) (hx : x - a = s • (b - a)) : x ∈ openSegment ℝ a b := by
    have hm := lineMap_mem_openSegment ℝ a b ⟨hs, hs'⟩
    rwa [AffineMap.lineMap_apply_module', ← hx, sub_add_cancel] at hm
  rcases lt_trichotomy t 1 with hlt | he | hgt
  · exact (h.vertex_clear _ hq r (h.mem_V _ hr).2.1 (inside p q t ht hlt r heq)).elim
  · simpa [he, eq_comm] using heq
  · have hinv : q - p = t⁻¹ • (r - p) := by
      rw [heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact (h.vertex_clear _ hr q (h.mem_V _ hq).2.1
      (inside p r t⁻¹ (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ hgt) q hinv)).elim

lemma NonCrossing.dartArg_inj {V : Finset P2} {E : Finset (P2 × P2)}
    (h : NonCrossing V E) {p q r : P2} (hq : (p,q) ∈ E) (hr : (p,r) ∈ E)
    (ha : dartArg (p,q) = dartArg (p,r)) : q = r := by
  let x := asComplex (q - p)
  let y := asComplex (r - p)
  have hx : x ≠ 0 := asComplex_ne_zero (sub_ne_zero.mpr (h.mem_V _ hq).2.2.symm)
  have hy : y ≠ 0 := asComplex_ne_zero (sub_ne_zero.mpr (h.mem_V _ hr).2.2.symm)
  let t : ℝ := ‖y‖ / ‖x‖
  have ht : 0 < t := div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)
  have he : (t : ℂ) * x = y := by
    simpa [t] using (Complex.arg_eq_arg_iff hx hy).mp ha
  apply h.no_same_ray hq hr ht
  ext i
  fin_cases i
  · simpa [x, y, asComplex, Complex.mul_re] using (congrArg Complex.re he).symm
  · simpa [x, y, asComplex, Complex.mul_im] using (congrArg Complex.im he).symm

/-- The outgoing darts at a vertex, in order of increasing argument. -/
noncomputable def angularStar (E : Finset (P2 × P2)) (p : P2) : List {z // z ∈ E} :=
  ((Finset.univ.filter fun d : {z // z ∈ E} => d.1.1 = p).toList).mergeSort
    (fun d e => decide (dartArg d.1 ≤ dartArg e.1))

@[simp] lemma mem_angularStar {E : Finset (P2 × P2)} {p : P2} {d : {z // z ∈ E}} :
    d ∈ angularStar E p ↔ d.1.1 = p := by
  simp [angularStar]

lemma angularStar_nodup (E : Finset (P2 × P2)) (p : P2) :
    (angularStar E p).Nodup := by
  unfold angularStar
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

lemma angularStar_sorted (E : Finset (P2 × P2)) (p : P2) :
    (angularStar E p).Pairwise (fun d e => dartArg d.1 ≤ dartArg e.1) := by
  unfold angularStar
  simpa using List.pairwise_mergeSort
    (le := fun (d e : {z // z ∈ E}) => decide (dartArg d.1 ≤ dartArg e.1))
    (fun _ _ _ h₁ h₂ => by simpa using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
    (fun a b => by simpa using le_total (dartArg a.1) (dartArg b.1)) _

private noncomputable def starPerm {E : Finset (P2 × P2)} (p : P2) :
    Equiv.Perm {z // z ∈ E} := (angularStar E p).formPerm

private lemma starPerm_fst {E : Finset (P2 × P2)} (p : P2) (d : {z // z ∈ E}) :
    (starPerm p d).1.1 = d.1.1 := by
  by_cases hd : d ∈ angularStar E p
  · exact (mem_angularStar.mp (List.formPerm_apply_mem_of_mem hd)).trans
      (mem_angularStar.mp hd).symm
  · rw [starPerm, List.formPerm_apply_of_notMem hd]

private lemma starPerm_symm_fst {E : Finset (P2 × P2)} (p : P2) (d : {z // z ∈ E}) :
    ((starPerm p).symm d).1.1 = d.1.1 := by
  simpa using (starPerm_fst p ((starPerm p).symm d)).symm

private noncomputable def geometricSigma (E : Finset (P2 × P2)) : Equiv.Perm {z // z ∈ E} where
  toFun d := starPerm d.1.1 d
  invFun d := (starPerm d.1.1).symm d
  left_inv d := by dsimp; rw [starPerm_fst, Equiv.symm_apply_apply]
  right_inv d := by dsimp; rw [starPerm_symm_fst, Equiv.apply_symm_apply]

private lemma geometricSigma_pow {E : Finset (P2 × P2)} (d : {z // z ∈ E}) (n : ℕ) :
    (geometricSigma E ^ n) d = (starPerm d.1.1 ^ n) d := by
  suffices (geometricSigma E ^ n) d = (starPerm d.1.1 ^ n) d ∧
      ((starPerm d.1.1 ^ n) d).1.1 = d.1.1 from this.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
    exact ⟨by simp only [geometricSigma, Equiv.coe_fn_mk, ih.2],
      (starPerm_fst _ _).trans ih.2⟩

/-- Rotate to the next outgoing dart, wrapping at the argument cut. -/
noncomputable def NonCrossing.toCombMap {V : Finset P2} {E : Finset (P2 × P2)}
    (h : NonCrossing V E) : CombMap V E where
  mem_V := h.mem_V
  symm := h.symm
  sigma := geometricSigma E
  sigma_fst d := starPerm_fst d.1.1 d
  sigma_trans d e he := by
    have hd : d ∈ angularStar E d.1.1 := mem_angularStar.mpr rfl
    have he' : e ∈ angularStar E d.1.1 := mem_angularStar.mpr he.symm
    have hc : (starPerm d.1.1).SameCycle d e :=
      (angularStar_nodup E d.1.1).isCycleOn_formPerm.2 hd he'
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    exact ⟨n, by simpa only [zpow_natCast] using (geometricSigma_pow d n).trans hn⟩

lemma NonCrossing.sigma_eq_angularStar {V : Finset P2} {E : Finset (P2 × P2)}
    (h : NonCrossing V E) (d : {z // z ∈ E}) :
    h.toCombMap.sigma d = (angularStar E d.1.1).formPerm d := rfl

end H1Planar

namespace H1Planar

noncomputable def contactDarts (C : Finset P2) : Finset (P2 × P2) :=
  (C ×ˢ C).filter fun z => dist z.1 z.2 = 1

@[simp] lemma mem_contactDarts {C : Finset P2} {p q : P2} :
    (p,q) ∈ contactDarts C ↔ p ∈ C ∧ q ∈ C ∧ dist p q = 1 := by
  simp [contactDarts, and_assoc]

private lemma dist_sq_lineMap (p a b : P2) (t : ℝ) :
    dist p (AffineMap.lineMap a b t) ^ 2 =
      (1 - t) * dist p a ^ 2 + t * dist p b ^ 2 - t * (1 - t) * dist a b ^ 2 := by
  rw [AffineMap.lineMap_apply_module']
  have he : p - (t • (b - a) + a) = (p - a) - t • (b - a) := by abel
  have hb : p - b = (p - a) - (b - a) := by abel
  rw [dist_comm a b]
  simp only [dist_eq_norm, he, hb, norm_sub_sq_real (p - a), norm_smul,
    real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma unit_openSegment_near {a b x : P2} (hab : dist a b = 1)
    (hx : x ∈ openSegment ℝ a b) :
    dist x a ≤ 1 / 2 ∨ dist x b ≤ 1 / 2 := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [dist_lineMap_left, dist_lineMap_right, hab, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ht.1.le, abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
  by_cases h : t ≤ 1 / 2
  · exact Or.inl h
  · exact Or.inr (by linarith)

private lemma not_mem_unit_openSegment {a b p : P2} (hab : dist a b = 1)
    (hpa : p ≠ a → 1 ≤ dist p a) (hpb : p ≠ b → 1 ≤ dist p b) :
    p ∉ openSegment ℝ a b := by
  intro hp
  have hn : a ≠ b := by intro h; simp [h] at hab
  have hpa' : p ≠ a := fun h => hn (left_mem_openSegment_iff.mp (h ▸ hp))
  have hpb' : p ≠ b := fun h => hn (right_mem_openSegment_iff.mp (h ▸ hp))
  rcases unit_openSegment_near hab hp with h | h
  · linarith [hpa hpa']
  · linarith [hpb hpb']

private lemma shared_unit_openSegment {a b c x : P2} (hab : dist a b = 1)
    (hac : dist a c = 1) (hx : x ∈ openSegment ℝ a b) (hy : x ∈ openSegment ℝ a c) :
    b = c := by
  rw [openSegment_eq_image_lineMap] at hx hy
  obtain ⟨t, ht, htx⟩ := hx
  obtain ⟨s, hs, hsx⟩ := hy
  have hd := congrArg (fun y : P2 => dist y a) (htx.trans hsx.symm)
  simp only [dist_lineMap_left, hab, hac, mul_one, Real.norm_eq_abs,
    abs_of_nonneg ht.1.le, abs_of_nonneg hs.1.le] at hd
  subst s
  rw [AffineMap.lineMap_apply_module'] at htx hsx
  have hsc := add_right_cancel (htx.trans hsx.symm)
  have hh : b - a = c - a := smul_right_injective P2 ht.1.ne' hsc
  simpa only [sub_add_cancel] using congrArg (fun y : P2 => y + a) hh

lemma contactDarts_nonCrossing {C : Finset P2}
    (hsep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q) :
    NonCrossing C (contactDarts C) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hab⟩ := mem_contactDarts.mp h
    exact ⟨ha,hb,fun h => by change a = b at h; subst b; exact zero_ne_one ((dist_self a).symm.trans hab)⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hab⟩ := mem_contactDarts.mp h
    exact mem_contactDarts.mpr ⟨hb,ha,(dist_comm b a).trans hab⟩
  · rintro ⟨a,b⟩ h p hp
    obtain ⟨ha,hb,hab⟩ := mem_contactDarts.mp h
    exact not_mem_unit_openSegment hab (hsep p hp a ha) (hsep p hp b hb)
  · rintro ⟨a,b⟩ hz ⟨c,d⟩ hw hn hn'
    obtain ⟨ha,hb,hab⟩ := mem_contactDarts.mp hz
    obtain ⟨hc,hd,hcd⟩ := mem_contactDarts.mp hw
    rw [Set.disjoint_left]
    intro x hx hy
    change x ∈ openSegment ℝ a b at hx
    change x ∈ openSegment ℝ c d at hy
    have hba := (dist_comm b a).trans hab
    have hdc := (dist_comm d c).trans hcd
    have hx' : x ∈ openSegment ℝ b a := openSegment_symm ℝ a b ▸ hx
    have hy' : x ∈ openSegment ℝ d c := openSegment_symm ℝ c d ▸ hy
    have hac : a ≠ c := by
      rintro rfl
      obtain rfl := shared_unit_openSegment hab hcd hx hy
      exact hn rfl
    have had : a ≠ d := by
      rintro rfl
      obtain rfl := shared_unit_openSegment hab hdc hx hy'
      exact hn' rfl
    have hbc : b ≠ c := by
      rintro rfl
      obtain rfl := shared_unit_openSegment hba hcd hx' hy
      exact hn' rfl
    have hbd : b ≠ d := by
      rintro rfl
      obtain rfl := shared_unit_openSegment hba hdc hx' hy'
      exact hn rfl
    have impossible (p : P2) (hpc : 1 ≤ dist p c) (hpd : 1 ≤ dist p d)
        (hpx : dist x p ≤ 1 / 2) : False := by
      rw [openSegment_eq_image_lineMap] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rw [dist_comm] at hpx
      have h := dist_sq_lineMap p c d t
      rw [hcd] at h
      have h1 : 0 ≤ dist p c ^ 2 - 1 := by nlinarith
      have h2 : 0 ≤ dist p d ^ 2 - 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) h1, mul_nonneg ht.1.le h2,
        sq_nonneg (t - 1 / 2), dist_nonneg (x := p) (y := AffineMap.lineMap c d t)]
    rcases unit_openSegment_near hab hx with h | h
    · exact impossible a (hsep a ha c hc hac) (hsep a ha d hd had) h
    · exact impossible b (hsep b hb c hc hbc) (hsep b hb d hd hbd) h

/- ### Phase D: Maximal straight-line extension on a fixed vertex set -/

/-- A large enough homothety of a full-dimensional hull encloses every
point of a prescribed finite set, and retains the number of hull generators. -/
lemma exists_enclosing_homothety (C B : Finset P2) (o : P2)
    (ho : o ∈ interior (convexHull ℝ (B : Set P2))) :
    ∃ (R : ℝ) (Q : Finset P2), 1 < R ∧
      Q = B.image (AffineMap.homothety o R) ∧ Q.card = B.card ∧
      (C : Set P2) ⊆ interior (convexHull ℝ (Q : Set P2)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  obtain ⟨r, hr⟩ := C.finite_toSet.isBounded.subset_ball o
  let R : ℝ := 2 + |r| / ε
  have hR : 1 < R := by
    dsimp [R]
    linarith [div_nonneg (abs_nonneg r) hε.le]
  have hR₀ : 0 < R := by linarith
  have hrR : r ≤ R * ε := by
    dsimp [R]
    rw [add_mul, div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self r]
  let Q := B.image (AffineMap.homothety o R)
  have hinj := AffineMap.homothety_injective o hR₀.ne'
  refine ⟨R, Q, hR, rfl, Finset.card_image_of_injective _ hinj, ?_⟩
  have hballQ : Metric.ball o (R * ε) ⊆ convexHull ℝ (Q : Set P2) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    have hy : AffineMap.homothety o R⁻¹ x ∈ Metric.ball o ε := by
      rw [Metric.mem_ball, dist_homothety_center, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR₀), ← div_eq_inv_mul, div_lt_iff₀ hR₀]
      simpa only [mul_comm, dist_comm] using hx
    have hQ : (Q : Set P2) = AffineMap.homothety o R '' (B : Set P2) :=
      Finset.coe_image
    rw [hQ, ← AffineMap.image_convexHull]
    refine ⟨_, hball hy, ?_⟩
    rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ hR₀.ne', AffineMap.homothety_one]
    rfl
  exact fun x hx => interior_maximal hballQ Metric.isOpen_ball
    (Metric.ball_subset_ball hrR (hr hx))

/-- A finite non-crossing drawing can be saturated by adding edges on the same vertices. -/
theorem NonCrossing.exists_maximal_extension {V : Finset P2} {G : Finset (P2 × P2)}
    (hG : NonCrossing V G) :
    ∃ T : Finset (P2 × P2), NonCrossing V T ∧ G ⊆ T ∧
      ∀ T', NonCrossing V T' → T ⊆ T' → T' = T := by
  classical
  have hsubset {E : Finset (P2 × P2)} (hE : NonCrossing V E) : E ⊆ V ×ˢ V := by
    intro z hz
    exact Finset.mem_product.mpr ⟨(hE.mem_V _ hz).1, (hE.mem_V _ hz).2.1⟩
  let candidates := (V ×ˢ V).powerset.filter fun E => NonCrossing V E ∧ G ⊆ E
  have hmem {E : Finset (P2 × P2)} : E ∈ candidates ↔ NonCrossing V E ∧ G ⊆ E := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨hsubset h.1, h⟩⟩
  obtain ⟨T, hT, hmax⟩ :=
    Finset.exists_max_image candidates Finset.card ⟨G, hmem.mpr ⟨hG, Finset.Subset.rfl⟩⟩
  refine ⟨T, (hmem.mp hT).1, (hmem.mp hT).2, ?_⟩
  intro T' hT' hTT'
  exact ((Finset.eq_iff_card_le_of_subset hTT').mp
    (hmax _ (hmem.mpr ⟨hT', (hmem.mp hT).2.trans hTT'⟩))).symm

end H1Planar

namespace H1Planar

/- ### Phase E: Euler equality and the outer boundary estimate -/

/-- A deletion that keeps the drawing connected preserves Euler equality.
The split case is excluded by the Euler upper bound on the smaller map. -/
lemma CombMap.deleteEdge_preserves_euler_eq {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) (hV : 2 ≤ V.card)
    (hdeg₁ : M.sigma d ≠ d) (hdeg₂ : M.sigma (M.alpha d) ≠ M.alpha d)
    (he : 2 * V.card + 2 * orbitCount M.phi = E.card + 4)
    (hc : GraphConnected V ((E.erase d.1).erase (M.alpha d).1)) :
    let E' := (E.erase d.1).erase (M.alpha d).1
    ∃ M' : CombMap V E',
      2 * V.card + 2 * orbitCount M'.phi = E'.card + 4 ∧
      ¬ M.phi.SameCycle d (M.alpha d) ∧
      (∀ a : {z // z ∈ E'},
        let aE : {z // z ∈ E} := ⟨a.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
        (M'.sigma a).1 = if M.sigma aE = d then (M.sigma d).1
          else if M.sigma aE = M.alpha d then (M.sigma (M.alpha d)).1 else (M.sigma aE).1) ∧
      (∀ a b : {z // z ∈ E'},
        let aE : {z // z ∈ E} := ⟨a.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
        let bE : {z // z ∈ E} := ⟨b.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
        M.phi.SameCycle aE bE → M'.phi.SameCycle a b) := by
  obtain ⟨M', hcard, hsplit, hmerge, hσ, hsc⟩ := M.deleteEdge_orbitCount d hdeg₁ hdeg₂
  have he' := M'.euler_le_two hV hc
  have hns : ¬ M.phi.SameCycle d (M.alpha d) := by
    intro hs
    have := hsplit hs
    omega
  have := hmerge hns
  exact ⟨M', by omega, hns, hσ, hsc hns⟩

/-- Delete all excess edges while keeping a connected spanning drawing.
This transports Euler equality to the resulting combinatorial map. -/
theorem CombMap.restrict_preserves_euler_eq {V : Finset P2} {T G : Finset (P2 × P2)}
    (M : CombMap V T) (hV : 2 ≤ V.card) (hGT : G ⊆ T)
    (hGsym : ∀ z ∈ G, (z.2, z.1) ∈ G) (hGconn : GraphConnected V G)
    (he : 2 * V.card + 2 * orbitCount M.phi = T.card + 4) :
    ∃ M' : CombMap V G, 2 * V.card + 2 * orbitCount M'.phi = G.card + 4 := by
  classical
  suffices H : ∀ n : ℕ, ∀ T : Finset (P2 × P2), T.card = n →
      ∀ M : CombMap V T, G ⊆ T →
      2 * V.card + 2 * orbitCount M.phi = T.card + 4 →
      ∃ M' : CombMap V G, 2 * V.card + 2 * orbitCount M'.phi = G.card + 4 from
    H T.card T rfl M hGT he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hn M hGT he
    by_cases hTG : T ⊆ G
    · obtain rfl := Finset.Subset.antisymm hTG hGT
      exact ⟨M, he⟩
    · obtain ⟨z, hz, hzG⟩ := Finset.not_subset.mp hTG
      let d : {z // z ∈ T} := ⟨z, hz⟩
      let T' := (T.erase d.1).erase (M.alpha d).1
      have hrev : (M.alpha d).1 ∉ G := by
        intro h
        exact hzG (hGsym _ h)
      have hGT' : G ⊆ T' := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hrev (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hzG (show d.1 ∈ G from h ▸ hx), hGT hx⟩⟩
      have hd' (a : {z // z ∈ T}) (ha : a.1 ∉ G) : M.sigma a ≠ a := by
        intro hfix
        have hpath := hGconn a.1.1 (M.mem_V _ a.2).1 a.1.2 (M.mem_V _ a.2).2.1
        rcases Relation.ReflTransGen.cases_head hpath with h | ⟨w, hw, _⟩
        · exact (M.mem_V _ a.2).2.2 h
        · let e : {z // z ∈ T} := ⟨(a.1.1, w), hGT hw⟩
          have hae : a = e := (M.sigma_trans a e rfl).eq_of_left hfix
          exact ha (congrArg Subtype.val hae ▸ hw)
      have hc' : GraphConnected V T' := by
        intro u hu v hv
        exact Relation.ReflTransGen.mono (fun _ _ h => hGT' h) u v (hGconn u hu v hv)
      obtain ⟨M', he', _, _, _⟩ := M.deleteEdge_preserves_euler_eq d hV
        (hd' d hzG) (hd' (M.alpha d) hrev) he hc'
      have hlt : T'.card < n := by
        rw [← hn]
        exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt (Finset.card_erase_lt_of_mem hz)
      exact ih T'.card hlt T' rfl M' hGT' he'

lemma sum_orbit_cards {α : Type*} [Fintype α] (φ : Equiv.Perm α) :
    ∑ O ∈ orbitsOf φ, O.card = Fintype.card α := by
  classical
  have hc : (orbitsOf φ).biUnion id = (Finset.univ : Finset α) := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orbitOf φ x, (mem_orbitsOf_iff φ).mpr ⟨x, rfl⟩,
      (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
  have hd : (↑(orbitsOf φ) : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨a, rfl⟩ := (mem_orbitsOf_iff φ).mp hA
    obtain ⟨b, rfl⟩ := (mem_orbitsOf_iff φ).mp hB
    refine Finset.disjoint_left.mpr fun x ha hb => hne ?_
    exact (orbitOf_eq_iff φ).mpr (((mem_orbitOf_iff φ).mp ha).trans ((mem_orbitOf_iff φ).mp hb).symm)
  simpa only [hc, Finset.card_univ, id_eq] using (Finset.card_biUnion hd).symm

/-- The dart count bounds the outer face length once the inner faces have
length at least four and Euler equality is known. -/
lemma CombMap.outer_length_le {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (b : ℕ) {O : Finset {z // z ∈ E}}
    (hO : O ∈ orbitsOf M.phi) (hfaces : ∀ F ∈ (orbitsOf M.phi).erase O, 4 ≤ F.card)
    (he : 2 * V.card + 2 * orbitCount M.phi = E.card + 4)
    (hrank : 4 * (V.card - b) ≤ E.card) :
    O.card ≤ 4 * b - 4 := by
  classical
  let Fs := (orbitsOf M.phi).erase O
  have hf : 4 * Fs.card ≤ ∑ F ∈ Fs, F.card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := Fs) (f := fun _ => 4) hfaces
  have hsum : (∑ F ∈ Fs, F.card) + O.card = E.card := by
    rw [Finset.sum_erase_add _ _ hO, sum_orbit_cards, Fintype.card_coe]
  have hcard : Fs.card + 1 = orbitCount M.phi := by
    rw [orbitCount_eq_card_orbitsOf]
    exact Finset.card_erase_add_one hO
  omega

end H1Planar

namespace H1Planar

private lemma CombMap.phi_fst {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) : (M.phi d).1.1 = d.1.2 :=
  M.sigma_fst (M.alpha d)

private lemma CombMap.phi_two_ne {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (hV : 3 ≤ V.card) (hconn : GraphConnected V E)
    (d : {z // z ∈ E}) : M.phi (M.phi d) ≠ d := by
  intro h
  have he : M.phi d = M.alpha d := by
    apply Subtype.ext
    apply Prod.ext
    · exact M.phi_fst d
    · rw [← M.phi_fst (M.phi d), h]
      rfl
  have hσe : M.sigma (M.alpha d) = M.alpha d := he
  have hσd : M.sigma d = d := by
    rw [he] at h
    exact h
  have hout (z : {z // z ∈ E}) (hz : z.1.1 = d.1.1 ∨ z.1.1 = d.1.2) :
      z.1.2 = d.1.1 ∨ z.1.2 = d.1.2 := by
    rcases hz with hz | hz
    · have hdz := (M.sigma_trans d z hz.symm).eq_of_left hσd
      exact Or.inr (congrArg (fun a : {z // z ∈ E} => a.1.2) hdz.symm)
    · have hdz := (M.sigma_trans (M.alpha d) z hz.symm).eq_of_left hσe
      exact Or.inl (congrArg (fun a : {z // z ∈ E} => a.1.2) hdz.symm)
  have hsub : V ⊆ {d.1.1, d.1.2} := by
    intro v hv
    have path := hconn d.1.1 (M.mem_V _ d.2).1 v hv
    suffices v = d.1.1 ∨ v = d.1.2 by simpa using this
    clear hv
    induction path with
    | refl => exact Or.inl rfl
    | tail _ hxy ih => exact hout ⟨_, hxy⟩ ih
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (M.mem_V _ d.2).2.2] at this
  omega

/-- All face orbits have at least four darts in a connected triangle-free
unit-contact graph on at least three vertices. -/
lemma contact_face_card_ge_four {C : Finset P2} (M : CombMap C (contactDarts C))
    (hC : 3 ≤ C.card) (hconn : GraphConnected C (contactDarts C))
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {F : Finset {z // z ∈ contactDarts C}} (hF : F ∈ orbitsOf M.phi) : 4 ≤ F.card := by
  obtain ⟨d, rfl⟩ := (mem_orbitsOf_iff M.phi).mp hF
  let e := M.phi d
  let f := M.phi e
  let g := M.phi f
  have hde : d ≠ e := (M.phi_ne_self d).symm
  have hef : e ≠ f := (M.phi_ne_self e).symm
  have hfg : f ≠ g := (M.phi_ne_self f).symm
  have hdf : d ≠ f := (M.phi_two_ne hC hconn d).symm
  have heg : e ≠ g := (M.phi_two_ne hC hconn e).symm
  have hdg : d ≠ g := by
    intro h
    have h₁ : e.1.1 = d.1.2 := M.phi_fst d
    have h₂ : f.1.1 = e.1.2 := M.phi_fst e
    have h₃ : d.1.1 = f.1.2 := h ▸ M.phi_fst f
    obtain ⟨hp, hq, hpq⟩ := mem_contactDarts.mp d.2
    obtain ⟨_, hr, hqr⟩ := mem_contactDarts.mp e.2
    obtain ⟨_, _, hrp⟩ := mem_contactDarts.mp f.2
    rw [h₁] at hqr
    rw [h₂, ← h₃, dist_comm] at hrp
    exact htri ⟨_, hp, _, hq, _, hr, hpq, hqr, hrp⟩
  have hs (x : {z // z ∈ contactDarts C}) : M.phi.SameCycle x (M.phi x) :=
    ⟨1, by simp⟩
  have hsub : ({d,e,f,g} : Finset {z // z ∈ contactDarts C}) ⊆ orbitOf M.phi d := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_orbitOf_iff]
    exact ⟨Equiv.Perm.SameCycle.rfl, hs d, (hs d).trans (hs e), ((hs d).trans (hs e)).trans (hs f)⟩
  simpa [hde, hdf, hdg, hef, heg, hfg] using Finset.card_le_card hsub

/-- Perimeter and turning data read from a marked outer face. The two
successive gaps at index `i` are represented by a unit-step walk. -/
structure OuterBoundaryData (C B : Finset P2) (L : ℕ) where
  p : Fin B.card → P2
  mem_B : ∀ i, p i ∈ B
  steps : Fin B.card → ℕ
  steps_pos : ∀ i, 1 ≤ steps i
  steps_sum : ∑ i, steps i = L
  turn : Fin B.card → ℝ
  turn_pos : ∀ i, 0 < turn i
  turn_sum : ∑ i, turn i = 2 * π
  diameter_le : ∀ a ∈ B, ∀ b ∈ B, 2 * dist a b ≤ L
  two_gaps : ∀ i,
    let j := finRotate B.card i
    let m := steps i + steps j
    ∃ (k : Fin (m + 1)) (w : Fin (m + 1) → P2),
      0 < k.1 ∧ k.1 < m ∧
      (∀ l, w l ∈ C) ∧ (∀ l : Fin m, dist (w l.castSucc) (w l.succ) = 1) ∧
      w ⟨0, Nat.zero_lt_succ m⟩ = p i ∧ w k = p j ∧
      w ⟨m, Nat.lt_succ_self m⟩ = p (finRotate B.card j)
  chord_ne : ∀ i,
    p (finRotate B.card i) - p i ≠ 0 ∧
      p (finRotate B.card (finRotate B.card i)) - p (finRotate B.card i) ≠ 0
  turn_chords : ∀ i,
    let u := p (finRotate B.card i) - p i
    let v := p (finRotate B.card (finRotate B.card i)) - p (finRotate B.card i)
    |det2 u v| = Real.sin (turn i) * ‖u‖ * ‖v‖ ∧
      ⟪u, v⟫_ℝ = Real.cos (turn i) * ‖u‖ * ‖v‖

/-- The shared leaf statement of the two reductions. -/
def H1 : Prop :=
  ∀ (C B : Finset P2) (D : ℝ), 200 ≤ D →
    (∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen
      (fun x y => x ∈ C ∧ y ∈ C ∧ dist x y = 1) p q) →
    B ⊆ C →
    (∀ p ∈ B, ∃ u : P2, ‖u‖ = 1 ∧ ∀ x ∈ C, x ≠ p → ⟪x - p, u⟫_ℝ < 0) →
    4 * (C \ B).card ≤ (contactDarts C).card →
    (∃ p0 ∈ B, ∃ p1 ∈ B, (Real.sqrt 2 - 1) * D ≤ dist p0 p1) →
    ((Real.sqrt 2 - 1) / 2 * D + 1 ≤ (B.card : ℝ)) ∧
    ∃ (a b0 c : P2) (m : ℕ) (k : Fin (m + 1)) (w : Fin (m + 1) → P2),
      a ∈ B ∧ b0 ∈ B ∧ c ∈ B ∧ 2 ≤ m ∧ m ≤ 8 ∧ 0 < k.1 ∧ k.1 < m ∧
      (∀ i : Fin (m + 1), w i ∈ C) ∧
      (∀ i : Fin m, dist (w i.castSucc) (w i.succ) = 1) ∧
      w ⟨0, Nat.zero_lt_succ m⟩ = a ∧ w k = b0 ∧ w ⟨m, Nat.lt_succ_self m⟩ = c ∧
      let u := b0 - a; let v := c - b0
      0 < |det2 u v| ∧ 0 < ⟪u, v⟫_ℝ ∧
      |det2 u v| ≤ (14 * Real.pi / ((B.card : ℝ) + 8)) * ‖u‖ * ‖v‖

/-- The pending geometric inputs for H1. The equality belongs to the geometric
rotation, so an arbitrary map obtained by deletion does not suffice. -/
def ContactEulerInput : Prop :=
  ∀ (C : Finset P2)
    (hsep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q),
    2 ≤ C.card → GraphConnected C (contactDarts C) →
    let M := (contactDarts_nonCrossing hsep).toCombMap
    2 * C.card + 2 * orbitCount M.phi = (contactDarts C).card + 4

def ContactBoundaryInput : Prop :=
  ∀ (C B : Finset P2)
    (hsep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q),
    3 ≤ C.card → 2 ≤ B.card → GraphConnected C (contactDarts C) → B ⊆ C →
    (¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∀ p ∈ B, ∃ u : P2, ‖u‖ = 1 ∧ ∀ x ∈ C, x ≠ p → ⟪x - p, u⟫_ℝ < 0) →
    let M := (contactDarts_nonCrossing hsep).toCombMap
    ∃ O ∈ orbitsOf M.phi, Nonempty (OuterBoundaryData C B O.card)

theorem H1_of_geometric_inputs (hEuler : ContactEulerInput) (hBoundary : ContactBoundaryInput) :
    H1 := by
  intro C B D hD hsep htri hconn₀ hBC hsupp hrank hfar
  have hconn : GraphConnected C (contactDarts C) := by
    intro p hp q hq
    exact Relation.ReflTransGen.mono (fun _ _ h => mem_contactDarts.mpr h) p q
      (hconn₀ p hp q hq)
  obtain ⟨a, ha, b, hb, hab⟩ := hfar
  have hsqrt : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hfar' : 82 ≤ dist a b := by
    calc 82 = (141 / 100 - 1) * (200 : ℝ) := by norm_num
      _ ≤ (Real.sqrt 2 - 1) * D := by
        exact mul_le_mul (sub_le_sub_right hsqrt 1) hD (by norm_num) (by linarith)
      _ ≤ dist a b := hab
  have hne : a ≠ b := by intro h; rw [h, dist_self] at hfar'; norm_num at hfar'
  have hB : 2 ≤ B.card := by
    have hsub : ({a,b} : Finset P2) ⊆ B := by simp [Finset.insert_subset_iff, ha, hb]
    simpa [hne] using Finset.card_le_card hsub
  have hC : 3 ≤ C.card := by
    have hstep := hconn a (hBC ha) b (hBC hb)
    rcases Relation.ReflTransGen.cases_head hstep with h | ⟨c, hc, _⟩
    · exact (hne h).elim
    · obtain ⟨_, hcC, hac⟩ := mem_contactDarts.mp hc
      have hac' : a ≠ c := by intro h; rw [h, dist_self] at hac; norm_num at hac
      have hbc' : b ≠ c := by intro h; rw [h, hac] at hfar'; norm_num at hfar'
      have hsub : ({a,b,c} : Finset P2) ⊆ C := by
        simp [Finset.insert_subset_iff, hBC ha, hBC hb, hcC]
      simpa [hne, hac', hbc'] using Finset.card_le_card hsub
  let M := (contactDarts_nonCrossing hsep).toCombMap
  obtain ⟨O, hO, ⟨A⟩⟩ := hBoundary C B hsep hC hB hconn hBC htri hsupp
  have he := hEuler C hsep (by omega) hconn
  rw [Finset.card_sdiff_of_subset hBC] at hrank
  have hL := M.outer_length_le B.card hO
    (fun _ hF => contact_face_card_ge_four M hC hconn htri (Finset.mem_of_mem_erase hF))
    he hrank
  have hL' : (O.card : ℝ) + 4 ≤ 4 * (B.card : ℝ) := by
    have hdist := A.diameter_le a ha b hb
    have hb' : 1 ≤ B.card := Finset.card_pos.mpr ⟨a, ha⟩
    have hh : O.card + 4 ≤ 4 * B.card := by omega
    exact_mod_cast hh
  have hbD : (Real.sqrt 2 - 1) / 2 * D + 1 ≤ (B.card : ℝ) := by
    linarith [A.diameter_le a ha b hb]
  have hb42 : 42 ≤ B.card := by
    have hbr : (42 : ℝ) ≤ B.card := by linarith [A.diameter_le a ha b hb]
    exact_mod_cast hbr
  obtain ⟨i, hi, hpos, hsmall, hhalf⟩ := exists_short_arc_min_turn hb42 A.steps A.turn
    A.steps_pos (A.steps_sum.trans_le hL) A.turn_pos A.turn_sum
  let j := finRotate B.card i
  let m := A.steps i + A.steps j
  obtain ⟨k, w, hk, hkm, hw, hunit, h0, hmid, hend⟩ := A.two_gaps i
  refine ⟨hbD, A.p i, A.p j, A.p (finRotate B.card j), m, k, w,
    A.mem_B i, A.mem_B j, A.mem_B _, ?_, hi, hk, hkm, hw, hunit, h0, hmid, hend, ?_⟩
  · have := A.steps_pos i
    have := A.steps_pos j
    dsimp [m]
    omega
  · have hch := A.turn_chords i
    have hne := A.chord_ne i
    dsimp only at hch hne ⊢
    rw [hch.1, hch.2]
    have hnu := norm_pos_iff.mpr hne.1
    have hnv := norm_pos_iff.mpr hne.2
    exact ⟨mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])) hnu) hnv,
      mul_pos (mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩) hnu) hnv,
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Real.sin_le hpos.le).trans hsmall) hnu.le) hnv.le⟩

end H1Planar

namespace H1Planar

private lemma formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) :
    (l.map f).formPerm (f x) = f (l.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hm := hl.map hf
  have hi' : i < (l.map f).length := by simpa using hi
  rw [← List.getElem_map (h := hi'), List.formPerm_apply_getElem _ hm,
    List.formPerm_apply_getElem _ hl]
  simp

private lemma formPerm_filter_ne {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) {d a : α} (ha : a ≠ d) :
    (l.filter fun x => decide (x ≠ d)).formPerm a =
      if l.formPerm a = d then l.formPerm d else l.formPerm a := by
  by_cases hd : d ∈ l
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
    have hu : d ∉ u := by
      exact fun h => (List.nodup_append.mp hl).2.2 _ h _ (by simp) rfl
    have hv : d ∉ v := (List.nodup_append.mp hl).2.1.notMem
    have hfilter : ((u ++ d :: v).filter fun x => decide (x ≠ d)) = u ++ v := by
      simp only [List.filter_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_eq_self.mpr, List.filter_eq_self.mpr]
      · intro x hx; exact decide_eq_true (fun h => hv (h ▸ hx))
      · intro x hx; exact decide_eq_true (fun h => hu (h ▸ hx))
    have hr : (d :: (v ++ u)).formPerm = (u ++ d :: v).formPerm := by
      change ((d :: v) ++ u).formPerm = _
      rw [← List.rotate_append_length_eq u (d :: v), List.formPerm_rotate _ hl]
    have hn : (u ++ v).Nodup := by
      rw [← hfilter]
      exact hl.filter _
    have hr' : (v ++ u).formPerm = (u ++ v).formPerm := by
      rw [← List.rotate_append_length_eq u v, List.formPerm_rotate _ hn]
    rw [hfilter, ← hr, ← hr']
    have hdu : d ∉ v ++ u := by simp [hv, hu]
    generalize htail : v ++ u = w at hdu ⊢
    cases w with
    | nil => simp [ha]
    | cons b w =>
      have hna : (b :: w).formPerm a ≠ d := by
        intro h
        have hmem : a ∈ b :: w :=
          List.mem_of_formPerm_apply_ne (h.trans_ne ha.symm)
        exact hdu (h ▸ List.formPerm_apply_mem_of_mem hmem)
      rw [List.formPerm_cons_cons]
      simp only [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem hdu, Equiv.swap_apply_left]
      by_cases h : (b :: w).formPerm a = b
      · simp [h]
      · simp [Equiv.swap_apply_of_ne_of_ne hna h, hna]
  · have hf : (l.filter fun x => decide (x ≠ d)) = l :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (fun h => hd (h ▸ hx))
    rw [hf]
    have hn : l.formPerm a ≠ d := by
      intro h
      exact hd (h ▸ List.formPerm_apply_mem_of_mem
        (List.mem_of_formPerm_apply_ne (h.trans_ne ha.symm)))
    simp [hn]

private noncomputable def rawStar (E : Finset (P2 × P2)) (p : P2) : List (P2 × P2) :=
  (angularStar E p).map Subtype.val

private lemma mem_rawStar {E : Finset (P2 × P2)} {p : P2} {z : P2 × P2} :
    z ∈ rawStar E p ↔ z ∈ E ∧ z.1 = p := by
  simp only [rawStar, List.mem_map, mem_angularStar]
  exact ⟨fun ⟨d, h, hd⟩ => hd ▸ ⟨d.2, h⟩, fun ⟨hz, hp⟩ => ⟨⟨z, hz⟩, hp, rfl⟩⟩

private lemma rawStar_strict {V : Finset P2} {E : Finset (P2 × P2)}
    (h : NonCrossing V E) (p : P2) :
    (rawStar E p).Pairwise (fun a b => dartArg a < dartArg b) := by
  have hn := (angularStar_nodup E p).map Subtype.val_injective
  have hs : (rawStar E p).Pairwise (fun a b => dartArg a ≤ dartArg b) :=
    List.pairwise_map.mpr (angularStar_sorted E p)
  apply (hs.and hn).imp_of_mem
  intro a b ha hb ⟨hle, hne⟩
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨haE, haP⟩ := mem_rawStar.mp ha
  obtain ⟨hbE, hbP⟩ := mem_rawStar.mp hb
  apply hne
  rcases a with ⟨a, x⟩
  rcases b with ⟨b, y⟩
  change a = p at haP
  change b = p at hbP
  subst a b
  exact congrArg (Prod.mk p) (h.dartArg_inj haE hbE he)

private lemma rawStar_of_subset {V : Finset P2} {E F : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hF : NonCrossing V F) (hFE : F ⊆ E) (p : P2) :
    rawStar F p = (rawStar E p).filter (fun z => decide (z ∈ F)) := by
  let r := fun a b : P2 × P2 => dartArg a < dartArg b
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff (r := r) (rawStar_strict hF p)
    ((rawStar_strict hE p).filter _)
  intro z
  simp only [mem_rawStar, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hz, hp⟩ => ⟨⟨hFE hz, hp⟩, hz⟩, fun ⟨⟨_, hp⟩, hz⟩ => ⟨hz, hp⟩⟩

private lemma sigma_val {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : {z // z ∈ E}) :
    (hE.toCombMap.sigma d).1 = (rawStar E d.1.1).formPerm d.1 := by
  exact (formPerm_map_apply Subtype.val_injective (angularStar_nodup E d.1.1)
    (mem_angularStar.mpr rfl : d ∈ angularStar E d.1.1)).symm

private lemma NonCrossing.erase_pair {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : P2 × P2) :
    NonCrossing V ((E.erase d).erase (d.2, d.1)) := by
  let F := (E.erase d).erase (d.2, d.1)
  have hFE : F ⊆ E := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  refine ⟨fun z hz => hE.mem_V z (hFE hz), ?_,
    fun z hz => hE.vertex_clear z (hFE hz),
    fun z hz w hw => hE.edge_clear z (hFE hz) w (hFE hw)⟩
  intro z hz
  have hn := Finset.mem_erase.mp hz
  have hn' := Finset.mem_erase.mp hn.2
  exact Finset.mem_erase.mpr ⟨fun h => hn'.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
    Finset.mem_erase.mpr ⟨fun h => hn.1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
      hE.symm z (hFE hz)⟩⟩

private lemma rawStar_erase_skip {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : P2 × P2) (hd : d ∈ E)
    {a : P2 × P2} (ha : a ∈ (E.erase d).erase (d.2, d.1)) :
    (rawStar ((E.erase d).erase (d.2, d.1)) a.1).formPerm a =
      if (rawStar E a.1).formPerm a = d then (rawStar E d.1).formPerm d
      else if (rawStar E a.1).formPerm a = (d.2, d.1) then
        (rawStar E d.2).formPerm (d.2, d.1) else (rawStar E a.1).formPerm a := by
  let r := (d.2, d.1)
  let F := (E.erase d).erase r
  let l := rawStar E a.1
  have hFE : F ⊆ E := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hn : l.Nodup := (angularStar_nodup E a.1).map Subtype.val_injective
  have hm : l.formPerm a ∈ l := List.formPerm_apply_mem_of_mem (mem_rawStar.mpr ⟨hFE ha, rfl⟩)
  have hp := (mem_rawStar.mp hm).2
  have hne := (hE.mem_V d hd).2.2
  have ha₁ : a ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  have ha₂ : a ≠ r := (Finset.mem_erase.mp ha).1
  change (rawStar F a.1).formPerm a = if l.formPerm a = d then
    (rawStar E d.1).formPerm d else if l.formPerm a = r then
      (rawStar E d.2).formPerm r else l.formPerm a
  rw [rawStar_of_subset hE (hE.erase_pair d) hFE]
  by_cases h₁ : a.1 = d.1
  · have hr : r ∉ l := fun h => hne (h₁.symm.trans (mem_rawStar.mp h).2.symm)
    have hf : (l.filter fun z => decide (z ∈ F)) = l.filter (fun z => decide (z ≠ d)) := by
      apply List.filter_congr
      intro z hz
      have he := (mem_rawStar.mp hz).1
      have hn' : z ≠ r := fun h => hr (h ▸ hz)
      simp [F, he, hn']
    rw [hf, formPerm_filter_ne l hn ha₁, ← h₁]
    by_cases h : l.formPerm a = d
    · simp [h, l]
    · simp [h, show l.formPerm a ≠ r from fun e => hr (e ▸ hm)]
  · have hd' : d ∉ l := fun h => h₁ (mem_rawStar.mp h).2.symm
    rw [if_neg (show l.formPerm a ≠ d from fun e => hd' (e ▸ hm))]
    have hf : (l.filter fun z => decide (z ∈ F)) = l.filter (fun z => decide (z ≠ r)) := by
      apply List.filter_congr
      intro z hz
      have he := (mem_rawStar.mp hz).1
      have hn' : z ≠ d := fun h => hd' (h ▸ hz)
      simp [F, he, hn']
    rw [hf, formPerm_filter_ne l hn ha₂]
    split_ifs with h
    · have h₂ : a.1 = d.2 := hp.symm.trans (congrArg Prod.fst h)
      simp only [l, h₂]
    · rfl

/-- Erasing an unoriented edge skips exactly its two outgoing darts in the
angular rotations, each in its own star. -/
lemma NonCrossing.erase_pair_sigma {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : {z // z ∈ E}) :
    let M := hE.toCombMap
    let r := M.alpha d
    let F := (E.erase d.1).erase r.1
    ∀ a : {z // z ∈ F},
      let aE : {z // z ∈ E} := ⟨a.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
      ((hE.erase_pair d.1).toCombMap.sigma a).1 =
        if M.sigma aE = d then (M.sigma d).1
        else if M.sigma aE = r then (M.sigma r).1 else (M.sigma aE).1 := by
  intro M r F a aE
  have hd : M.sigma aE = d ↔ (M.sigma aE).1 = d.1 := Subtype.ext_iff
  have hr : M.sigma aE = r ↔ (M.sigma aE).1 = r.1 := Subtype.ext_iff
  rw [if_congr hd rfl (if_congr hr rfl rfl)]
  rw [@sigma_val V ((E.erase d.1).erase (d.1.2, d.1.1)) (hE.erase_pair d.1) a]
  simpa only [M, r, aE, CombMap.alpha, Equiv.coe_fn_mk, sigma_val] using
    rawStar_erase_skip hE d.1 d.2 a.2

private lemma CombMap.orbit_cover_of_erase {V : Finset P2} {T : Finset (P2 × P2)}
    (M : CombMap V T) (d : {z // z ∈ T})
    (hsep : ¬ M.phi.SameCycle d (M.alpha d))
    (M' : CombMap V ((T.erase d.1).erase (M.alpha d).1))
    (hsc : ∀ a b : {z // z ∈ (T.erase d.1).erase (M.alpha d).1},
      let aT : {z // z ∈ T} := ⟨a.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
      let bT : {z // z ∈ T} := ⟨b.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)⟩
      M.phi.SameCycle aT bT → M'.phi.SameCycle a b)
    (O : Finset {z // z ∈ T}) (hO : O ∈ orbitsOf M.phi) :
    ∃ O' ∈ orbitsOf M'.phi, ∀ a ∈ O, ∃ b ∈ O', b.1.1 = a.1.1 := by
  let r := M.alpha d
  let F := (T.erase d.1).erase r.1
  let lift (a : {z // z ∈ F}) : {z // z ∈ T} :=
    ⟨a.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)⟩
  have hm (u : {z // z ∈ T}) (hu : u ≠ d) (hu' : u ≠ r) : u.1 ∈ F :=
    Finset.mem_erase.mpr ⟨fun h => hu' (Subtype.ext h),
      Finset.mem_erase.mpr ⟨fun h => hu (Subtype.ext h),u.2⟩⟩
  have hforward (u : {z // z ∈ T}) : M.phi.SameCycle u (M.phi u) :=
    ⟨1,by simp⟩
  have hlift (u : {z // z ∈ T}) : ∃ a : {z // z ∈ F},
      M.phi.SameCycle u (lift a) ∧ (a.1.1 = u.1.1 ∨ a.1.2 = u.1.1) := by
    by_cases h : u = d ∨ u = r
    · let v := M.phi.symm u
      have hv : M.phi v = u := M.phi.apply_symm_apply u
      have hvsc : M.phi.SameCycle u v := hv ▸ (hforward v).symm
      have hvu : v ≠ u := fun h => M.phi_ne_self u (h ▸ hv)
      have hd' : v ≠ d := by
        intro h'
        rcases h with h | h
        · exact hvu (h'.trans h.symm)
        · apply hsep
          change M.phi.SameCycle d r
          rw [← h', ← h]
          exact hvsc.symm
      have hr' : v ≠ r := by
        intro h'
        rcases h with h | h
        · apply hsep
          change M.phi.SameCycle d r
          rw [← h', ← h]
          exact hvsc
        · exact hvu (h'.trans h.symm)
      refine ⟨⟨v.1,hm v hd' hr'⟩,hvsc,Or.inr ?_⟩
      have hf : (M.phi v).1.1 = v.1.2 := M.sigma_fst (M.alpha v)
      rw [hv] at hf
      exact hf.symm
    · exact ⟨⟨u.1,hm u (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))⟩,
        Equiv.Perm.SameCycle.rfl,Or.inl rfl⟩
  obtain ⟨a,rfl⟩ := (mem_orbitsOf_iff M.phi).mp hO
  obtain ⟨e,he,_⟩ := hlift a
  refine ⟨orbitOf M'.phi e, (mem_orbitsOf_iff M'.phi).mpr ⟨e,rfl⟩, ?_⟩
  intro u hu
  obtain ⟨v,hv,hvsrc⟩ := hlift u
  have huv := ((mem_orbitOf_iff M.phi).mp hu).trans hv
  have he' : M'.phi.SameCycle e v := hsc e v (he.symm.trans huv)
  rcases hvsrc with h | h
  · exact ⟨v,(mem_orbitOf_iff M'.phi).mpr he',h⟩
  · exact ⟨M'.phi v,(mem_orbitOf_iff M'.phi).mpr he'.apply_right,
      (M'.sigma_fst (M'.alpha v)).trans h⟩

/-- Euler equality passes to the geometric rotation of any connected
spanning subdrawing. -/
private theorem NonCrossing.restrict_euler_eq_and_orbit_cover {V : Finset P2} {G T : Finset (P2 × P2)}
    (hG : NonCrossing V G) (hT : NonCrossing V T) (hGT : G ⊆ T)
    (hV : 2 ≤ V.card) (hc : GraphConnected V G)
    (he : 2 * V.card + 2 * orbitCount hT.toCombMap.phi = T.card + 4) :
    (2 * V.card + 2 * orbitCount hG.toCombMap.phi = G.card + 4) ∧
    (∀ O ∈ orbitsOf hT.toCombMap.phi, ∃ O' ∈ orbitsOf hG.toCombMap.phi,
      ∀ a ∈ O, ∃ b ∈ O', b.1.1 = a.1.1) := by
  classical
  revert hT hGT he
  refine Finset.strongInductionOn T ?_
  intro T ih hT hGT he
  by_cases hTG : T ⊆ G
  · obtain rfl := Finset.Subset.antisymm hTG hGT
    exact ⟨he, fun O hO => ⟨O,hO,fun a ha => ⟨a,ha,rfl⟩⟩⟩
  · obtain ⟨z, hz, hzG⟩ := Finset.not_subset.mp hTG
    let d : {z // z ∈ T} := ⟨z, hz⟩
    let M := hT.toCombMap
    let r := M.alpha d
    let F := (T.erase d.1).erase r.1
    have hrG : r.1 ∉ G := fun h => hzG (hG.symm _ h)
    have hGF : G ⊆ F := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => hrG (h ▸ ha),
        Finset.mem_erase.mpr ⟨fun h => hzG (show d.1 ∈ G from h ▸ ha), hGT ha⟩⟩
    have hdeg (a : {z // z ∈ T}) (ha : a.1 ∉ G) : M.sigma a ≠ a := by
      intro hfix
      have hmem := M.mem_V a.1 a.2
      rcases Relation.ReflTransGen.cases_head (hc a.1.1 hmem.1 a.1.2 hmem.2.1) with
        h | ⟨w, hw, _⟩
      · exact hmem.2.2 h
      · let e : {z // z ∈ T} := ⟨(a.1.1, w), hGT hw⟩
        have hae : a = e := (M.sigma_trans a e rfl).eq_of_left hfix
        exact ha (congrArg Subtype.val hae ▸ hw)
    have hcF : GraphConnected V F := fun u hu v hv =>
      Relation.ReflTransGen.mono (fun _ _ h => hGF h) u v (hc u hu v hv)
    obtain ⟨M', he', hsep, hs, hsc⟩ :=
      M.deleteEdge_preserves_euler_eq d hV (hdeg d hzG) (hdeg r hrG) he hcF
    let hF := hT.erase_pair z
    have hs' : M'.sigma = hF.toCombMap.sigma := by
      apply Equiv.ext
      intro a
      exact Subtype.ext ((hs a).trans (hT.erase_pair_sigma d a).symm)
    have hp : M'.phi = hF.toCombMap.phi := by
      rw [CombMap.phi, CombMap.phi, hs']
      rfl
    rw [hp] at he'
    have hFT : F ⊂ T :=
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).ssubset_of_ne
        (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (h.symm ▸ hz))).1 rfl)
    obtain ⟨heG, hcover⟩ := ih F hFT hF hGF he'
    refine ⟨heG, ?_⟩
    intro O hO
    obtain ⟨O₁,hO₁,h₁⟩ := M.orbit_cover_of_erase d hsep M' hsc O hO
    rw [hp] at hO₁
    obtain ⟨O₂,hO₂,h₂⟩ := hcover O₁ hO₁
    refine ⟨O₂,hO₂,?_⟩
    intro a ha
    obtain ⟨b,hb,hb'⟩ := h₁ a ha
    obtain ⟨c,hc,hc'⟩ := h₂ b hb
    exact ⟨c,hc,hc'.trans hb'⟩

theorem NonCrossing.restrict_euler_eq {V : Finset P2} {G T : Finset (P2 × P2)}
    (hG : NonCrossing V G) (hT : NonCrossing V T) (hGT : G ⊆ T)
    (hV : 2 ≤ V.card) (hc : GraphConnected V G)
    (he : 2 * V.card + 2 * orbitCount hT.toCombMap.phi = T.card + 4) :
    2 * V.card + 2 * orbitCount hG.toCombMap.phi = G.card + 4 :=
  (hG.restrict_euler_eq_and_orbit_cover hT hGT hV hc he).1



/-- A vertex-free segment disjoint from all open edges is inserted by
maximality. This is the visibility condition for a candidate diagonal. -/
lemma NonCrossing.mem_of_visible {V : Finset P2} {T : Finset (P2 × P2)}
    (hT : NonCrossing V T)
    (hmax : ∀ T', NonCrossing V T' → T ⊆ T' → T' = T)
    {a b : P2} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hvertices : ∀ p ∈ V, p ∉ openSegment ℝ a b)
    (hedges : ∀ z ∈ T, Disjoint (openSegment ℝ a b) (openSegment ℝ z.1 z.2)) :
    (a,b) ∈ T := by
  let d := (a,b)
  let r := (b,a)
  let T' := insert d (insert r T)
  have hsub : T ⊆ T' := fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have hcases {z : P2 × P2} (hz : z ∈ T') : z = d ∨ z = r ∨ z ∈ T := by
    simpa only [T', Finset.mem_insert] using hz
  have hT' : NonCrossing V T' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases hcases hz with rfl | rfl | hz
      · exact ⟨ha,hb,hab⟩
      · exact ⟨hb,ha,hab.symm⟩
      · exact hT.mem_V _ hz
    · intro z hz
      rcases hcases hz with rfl | rfl | hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · exact hsub (hT.symm _ hz)
    · intro z hz p hp
      rcases hcases hz with rfl | rfl | hz
      · exact hvertices p hp
      · simpa only [r, openSegment_symm ℝ b a] using hvertices p hp
      · exact hT.vertex_clear _ hz p hp
    · intro z hz w hw hne hrev
      rcases hcases hz with rfl | rfl | hz <;> rcases hcases hw with rfl | rfl | hw
      · exact (hne rfl).elim
      · exact (hrev rfl).elim
      · exact hedges _ hw
      · exact (hrev rfl).elim
      · exact (hne rfl).elim
      · simpa only [r, openSegment_symm ℝ b a] using hedges _ hw
      · exact (hedges _ hz).symm
      · simpa only [r, openSegment_symm ℝ b a] using (hedges _ hz).symm
      · exact hT.edge_clear _ hz _ hw hne hrev
  exact hmax T' hT' hsub ▸ Finset.mem_insert_self d (insert r T)

private lemma dartArg_reverse {a b : P2} (hab : a ≠ b) :
    dartArg (b,a) = dartArg (a,b) + π - 2 * π * (if 0 < dartArg (a,b) then 1 else 0) := by
  let z := asComplex (b - a)
  have hz : z ≠ 0 := asComplex_ne_zero (sub_ne_zero.mpr hab.symm)
  have he : asComplex (a - b) = -z := by
    have hv : a - b = -(b - a) := by abel
    rw [hv]
    rfl
  change (asComplex (a - b)).arg = z.arg + π -
    2 * π * (if 0 < z.arg then 1 else 0)
  rw [he]
  have hpos : 0 < z.im → 0 < z.arg := fun hi =>
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hi.le)
      (fun h => hi.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi,
      if_neg (Complex.arg_neg_iff.mpr hi).not_gt]
    ring
  · have hreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    rcases lt_trichotomy z.re 0 with hr | hr | hr
    · rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inr ⟨hi,hr⟩),
        if_pos ((Complex.arg_eq_pi_iff.mpr ⟨hr,hi⟩).symm ▸ pi_pos)]
      ring
    · exact (hz (by rw [hreal, hr]; simp)).elim
    · rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inr ⟨hi,hr⟩),
        if_neg (by rw [Complex.arg_eq_zero_iff.mpr ⟨hr.le,hi⟩]; exact lt_irrefl _)]
      ring
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi, if_pos (hpos hi)]
    ring

private lemma NonCrossing.arg_alpha {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : {z // z ∈ E}) :
    dartArg (hE.toCombMap.alpha d).1 =
      dartArg d.1 + π - 2 * π * (if 0 < dartArg d.1 then 1 else 0) :=
  dartArg_reverse (hE.mem_V _ d.2).2.2

private lemma rawStar_wrap_iff {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) {p : P2} {d : P2 × P2} (hd : d ∈ rawStar E p) :
    dartArg ((rawStar E p).formPerm d) ≤ dartArg d ↔
      d = (rawStar E p).getLast (List.ne_nil_of_mem hd) := by
  let l := rawStar E p
  have hn : l.Nodup := (angularStar_nodup E p).map Subtype.val_injective
  have hs : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i < j → dartArg l[i] < dartArg l[j] :=
    List.pairwise_iff_getElem.mp (rawStar_strict hE p)
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
  change i < l.length at hi
  change l[i] = d at he
  have hl : l ≠ [] := List.ne_nil_of_mem hd
  change dartArg (l.formPerm d) ≤ dartArg d ↔ d = l.getLast hl
  rw [← he, List.formPerm_apply_getElem _ hn]
  by_cases h : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt h, List.getLast_eq_getElem]
    refine iff_of_false (not_le.mpr (hs _ _ hi h (by omega))) ?_
    intro heq
    have hh := hs i (l.length - 1) hi (by omega) (by omega)
    rw [heq] at hh
    exact (lt_irrefl _ hh)
  · have hlen : i + 1 = l.length := by omega
    have hlast : l.getLast hl = l[i] := by
      simp only [List.getLast_eq_getElem]
      congr 1
      omega
    simp only [hlast, hlen, Nat.mod_self, iff_true]
    by_cases hzero : i = 0
    · subst i
      exact le_rfl
    · exact (hs 0 i (by omega) hi (by omega)).le

/-- The angular successor wraps at exactly one outgoing dart of every
nonempty star, counting a one-dart star as a full rotation. -/
lemma NonCrossing.card_angular_wraps {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 2 ≤ V.card) (hc : GraphConnected V E) :
    (Finset.univ.filter fun d : {z // z ∈ E} =>
      dartArg (hE.toCombMap.sigma d).1 ≤ dartArg d.1).card = V.card := by
  classical
  apply Finset.card_bij (fun d _ => d.1.1)
  · intro d _
    exact (hE.mem_V _ d.2).1
  · intro d hd e he hp
    apply Subtype.ext
    have hd' : d.1 ∈ rawStar E d.1.1 := mem_rawStar.mpr ⟨d.2,rfl⟩
    have he' : e.1 ∈ rawStar E d.1.1 := mem_rawStar.mpr ⟨e.2,hp.symm⟩
    have hda := (Finset.mem_filter.mp hd).2
    have hea := (Finset.mem_filter.mp he).2
    rw [sigma_val] at hda hea
    rw [← hp] at hea
    exact ((rawStar_wrap_iff hE hd').mp hda).trans ((rawStar_wrap_iff hE he').mp hea).symm
  · intro p hp
    have hne : (V.erase p).Nonempty := Finset.card_pos.mp (by
      have hh := Finset.card_erase_add_one hp
      omega)
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hqp,hqV⟩ := Finset.mem_erase.mp hq
    have hstar : rawStar E p ≠ [] := by
      rcases Relation.ReflTransGen.cases_head (hc p hp q hqV) with h | ⟨a,ha,_⟩
      · exact (hqp h.symm).elim
      · exact List.ne_nil_of_mem (mem_rawStar.mpr ⟨ha,rfl⟩)
    let z := (rawStar E p).getLast hstar
    have hz : z ∈ rawStar E p := List.getLast_mem hstar
    obtain ⟨hzE,hzp⟩ := mem_rawStar.mp hz
    refine ⟨⟨z,hzE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hzp⟩
    rw [sigma_val]
    change dartArg ((rawStar E z.1).formPerm z) ≤ dartArg z
    rw [hzp]
    exact (rawStar_wrap_iff hE hz).mpr rfl

private noncomputable def CombMap.cornerIndex {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) : ℤ :=
  (if dartArg (M.phi d).1 ≤ dartArg (M.alpha d).1 then 1 else 0) +
    (if 0 < dartArg d.1 then 1 else 0) - 1

/-- Signed total turn in units of a full revolution, read by counting
crossings of the argument cut along the face walk. -/
noncomputable def CombMap.faceTurn {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (O : Finset {z // z ∈ E}) : ℤ :=
  ∑ d ∈ O, M.cornerIndex d

private lemma sum_orbits {α : Type*} [Fintype α] (φ : Equiv.Perm α) (f : α → ℤ) :
    ∑ O ∈ orbitsOf φ, ∑ d ∈ O, f d = ∑ d, f d := by
  classical
  have hc : (orbitsOf φ).biUnion id = (Finset.univ : Finset α) := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orbitOf φ x, (mem_orbitsOf_iff φ).mpr ⟨x, rfl⟩,
      (mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
  have hd : (↑(orbitsOf φ) : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨a, rfl⟩ := (mem_orbitsOf_iff φ).mp hA
    obtain ⟨b, rfl⟩ := (mem_orbitsOf_iff φ).mp hB
    refine Finset.disjoint_left.mpr fun x ha hb => hne ?_
    exact (orbitOf_eq_iff φ).mpr (((mem_orbitOf_iff φ).mp ha).trans
      ((mem_orbitOf_iff φ).mp hb).symm)
  simpa only [hc, id_eq] using (Finset.sum_biUnion (f := f) hd).symm

/-- All signed turns sum to the vertex count minus the unoriented edge
count. Each star contributes one wrap and each edge one half-turn cut. -/
lemma NonCrossing.sum_faceTurn {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 2 ≤ V.card) (hc : GraphConnected V E) :
    let M := hE.toCombMap
    2 * (∑ O ∈ orbitsOf M.phi, M.faceTurn O) = 2 * (V.card : ℤ) - E.card := by
  classical
  intro M
  let W (d : {z // z ∈ E}) : ℤ := if dartArg (M.sigma d).1 ≤ dartArg d.1 then 1 else 0
  let P (d : {z // z ∈ E}) : ℤ := if 0 < dartArg d.1 then 1 else 0
  have hW : ∑ d, W d = V.card := by
    simpa only [W, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (congrArg (fun n : ℕ => (n : ℤ)) (hE.card_angular_wraps hV hc))
  have hP (d : {z // z ∈ E}) : P d + P (M.alpha d) = 1 := by
    have ha := hE.arg_alpha d
    have hlo := Complex.neg_pi_lt_arg (asComplex (d.1.2 - d.1.1))
    have hhi := Complex.arg_le_pi (asComplex (d.1.2 - d.1.1))
    change -π < dartArg d.1 at hlo
    change dartArg d.1 ≤ π at hhi
    by_cases h : 0 < dartArg d.1
    · simp only [if_pos h] at ha
      have hh : ¬ 0 < dartArg (M.alpha d).1 := by change ¬ 0 < dartArg (hE.toCombMap.alpha d).1; linarith
      simp [P, h, hh]
    · simp only [if_neg h] at ha
      have hh : 0 < dartArg (M.alpha d).1 := by change 0 < dartArg (hE.toCombMap.alpha d).1; linarith
      simp [P, h, hh]
  have h₂P : 2 * ∑ d, P d = (E.card : ℤ) := by
    have hsum : ∑ d, (P d + P (M.alpha d)) = ∑ _ : {z // z ∈ E}, (1 : ℤ) :=
      Finset.sum_congr rfl fun d _ => hP d
    rw [Finset.sum_add_distrib, Equiv.sum_comp M.alpha P] at hsum
    simpa [two_mul] using hsum
  change 2 * (∑ O ∈ orbitsOf M.phi, ∑ d ∈ O, M.cornerIndex d) = _
  rw [sum_orbits]
  change 2 * (∑ d, (W (M.alpha d) + P d - 1)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp M.alpha W, hW]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
  omega

/-- The gap at the head of a dart is positive, including the full turn
at a vertex with a single outgoing dart. -/
private lemma NonCrossing.corner_pos {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : {z // z ∈ E}) :
    let M := hE.toCombMap
    0 < (π + 2 * π * (M.cornerIndex d : ℝ)) +
      (dartArg (M.phi d).1 - dartArg d.1) := by
  intro M
  have ha := hE.arg_alpha d
  change dartArg (M.alpha d).1 = _ at ha
  have hl := Complex.neg_pi_lt_arg (asComplex ((M.phi d).1.2 - (M.phi d).1.1))
  have hu := Complex.arg_le_pi (asComplex ((M.alpha d).1.2 - (M.alpha d).1.1))
  change -π < dartArg (M.phi d).1 at hl
  change dartArg (M.alpha d).1 ≤ π at hu
  unfold CombMap.cornerIndex
  by_cases hw : dartArg (M.phi d).1 ≤ dartArg (M.alpha d).1 <;>
    by_cases hp : 0 < dartArg d.1 <;>
    simp only [hw, hp, ↓reduceIte, Int.reduceAdd, Int.reduceSub, Int.cast_zero, Int.cast_one,
      Int.cast_neg, mul_zero, mul_one] at ha ⊢ <;> linarith

/-- The angular gap at the head of a dart, minus the straight angle. -/
noncomputable def CombMap.cornerExcess {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) : ℝ :=
  2 * π * (M.cornerIndex d : ℝ) + (dartArg (M.phi d).1 - dartArg d.1)

private lemma CombMap.sum_cornerExcess {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) {O : Finset {z // z ∈ E}} (hO : O ∈ orbitsOf M.phi) :
    ∑ d ∈ O, M.cornerExcess d = 2 * π * (M.faceTurn O : ℝ) := by
  obtain ⟨a, rfl⟩ := (mem_orbitsOf_iff M.phi).mp hO
  let O := orbitOf M.phi a
  change ∑ d ∈ O, M.cornerExcess d = _
  let arg (d : {z // z ∈ E}) := dartArg d.1
  have harg : ∑ d ∈ O, arg (M.phi d) = ∑ d ∈ O, arg d := by
    refine Finset.sum_equiv M.phi ?_ (fun _ _ => rfl)
    intro d
    have hs : M.phi.SameCycle d (M.phi d) := ⟨1, by simp⟩
    change d ∈ orbitOf M.phi a ↔ M.phi d ∈ orbitOf M.phi a
    rw [mem_orbitOf_iff, mem_orbitOf_iff]
    exact ⟨fun h => h.trans hs, fun h => h.trans hs.symm⟩
  change (∑ d ∈ O, (2 * π * (M.cornerIndex d : ℝ) + (arg (M.phi d) - arg d))) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, harg, sub_self,
    add_zero, ← Finset.mul_sum]
  simp [CombMap.faceTurn, O]

/-- An orbit with all gaps at least straight and one strictly larger gap
makes at least one full positive turn. -/
lemma CombMap.faceTurn_pos_of_cornerExcess {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) {O : Finset {z // z ∈ E}} (hO : O ∈ orbitsOf M.phi)
    (hn : ∀ d ∈ O, 0 ≤ M.cornerExcess d) (hp : ∃ d ∈ O, 0 < M.cornerExcess d) :
    1 ≤ M.faceTurn O := by
  have he := Finset.sum_pos' hn hp
  rw [M.sum_cornerExcess hO] at he
  have ht := pos_of_mul_pos_right he (show 0 ≤ 2 * π by positivity)
  have ht' : 0 < M.faceTurn O := by exact_mod_cast ht
  omega

private lemma NonCrossing.cornerExcess_eq_gap {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d : {z // z ∈ E}) :
    let M := hE.toCombMap
    M.cornerExcess d =
      dartArg (M.phi d).1 - dartArg (M.alpha d).1 +
        (if dartArg (M.phi d).1 ≤ dartArg (M.alpha d).1 then 2 * π else 0) - π := by
  intro M
  have ha := hE.arg_alpha d
  change dartArg (M.alpha d).1 = _ at ha
  unfold CombMap.cornerExcess CombMap.cornerIndex
  by_cases hw : dartArg (M.phi d).1 ≤ dartArg (M.alpha d).1 <;>
    by_cases hp : 0 < dartArg d.1 <;>
    simp only [hw, hp, ↓reduceIte, Int.reduceAdd, Int.reduceSub, Int.cast_zero, Int.cast_one,
      Int.cast_neg, mul_zero, mul_one] at ha ⊢ <;> linarith

/-- At the leftmost of the bottommost vertices all directions are in
`[0, π)`, so the wrap around its angular star is strictly larger than π. -/
lemma NonCrossing.exists_pos_cornerExcess {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 2 ≤ V.card) (hc : GraphConnected V E) :
    ∃ d : {z // z ∈ E}, 0 < hE.toCombMap.cornerExcess d := by
  obtain ⟨p₀, hp₀, hp₀min⟩ :=
    Finset.exists_min_image V (fun p => p 1) (Finset.card_pos.mp (by omega))
  let bottom := V.filter fun p => p 1 = p₀ 1
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image bottom (fun p => p 0)
    ⟨p₀, Finset.mem_filter.mpr ⟨hp₀,rfl⟩⟩
  have hpV := (Finset.mem_filter.mp hp).1
  have hpy := (Finset.mem_filter.mp hp).2
  have harg (d : {z // z ∈ E}) (hd : d.1.1 = p) :
      0 ≤ dartArg d.1 ∧ dartArg d.1 < π := by
    have hq := (hE.mem_V _ d.2).2.1
    let x := asComplex (d.1.2 - d.1.1)
    have hxim : x.im = d.1.2 1 - p 1 := by
      change d.1.2 1 - d.1.1 1 = _
      rw [hd]
    have hxre : x.re = d.1.2 0 - p 0 := by
      change d.1.2 0 - d.1.1 0 = _
      rw [hd]
    change 0 ≤ x.arg ∧ x.arg < π
    refine ⟨Complex.arg_nonneg_iff.mpr (by rw [hxim,hpy]; exact sub_nonneg.mpr (hp₀min _ hq)), ?_⟩
    apply Complex.arg_lt_pi_iff.mpr
    by_cases h : x.im = 0
    · left
      rw [hxre]
      have hqbottom : d.1.2 ∈ bottom := by
        rw [hxim, sub_eq_zero] at h
        exact Finset.mem_filter.mpr ⟨hq,h.trans hpy⟩
      exact sub_nonneg.mpr (hpmin _ hqbottom)
    · exact Or.inr h
  have hstar : rawStar E p ≠ [] := by
    have hne : (V.erase p).Nonempty := Finset.card_pos.mp (by
      have hh := Finset.card_erase_add_one hpV
      omega)
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hqp,hqV⟩ := Finset.mem_erase.mp hq
    rcases Relation.ReflTransGen.cases_head (hc p hpV q hqV) with h | ⟨a,ha,_⟩
    · exact (hqp h.symm).elim
    · exact List.ne_nil_of_mem (mem_rawStar.mpr ⟨ha,rfl⟩)
  let z := (rawStar E p).getLast hstar
  have hz : z ∈ rawStar E p := List.getLast_mem hstar
  obtain ⟨hzE,hzp⟩ := mem_rawStar.mp hz
  let e : {z // z ∈ E} := ⟨z,hzE⟩
  let M := hE.toCombMap
  let d := M.alpha e
  have hr : M.alpha d = e := rfl
  have hf : M.phi d = M.sigma e := by
    change M.sigma (M.alpha d) = M.sigma e
    rw [hr]
  have hw : dartArg (M.sigma e).1 ≤ dartArg e.1 := by
    change dartArg (hE.toCombMap.sigma e).1 ≤ _
    rw [sigma_val]
    change dartArg ((rawStar E z.1).formPerm z) ≤ dartArg z
    rw [hzp]
    exact (rawStar_wrap_iff hE hz).mpr rfl
  refine ⟨d, ?_⟩
  change 0 < M.cornerExcess d
  rw [hE.cornerExcess_eq_gap d, hf, hr, if_pos hw]
  have h₁ := (harg e hzp).2
  have h₂ := (harg (M.sigma e) ((M.sigma_fst e).trans hzp)).1
  linarith

/-- The counterclockwise gap between directions, taking values in
`(0, 2π]`. Equal directions give a full turn. -/
noncomputable def dartGap (a b : P2 × P2) : ℝ :=
  dartArg b - dartArg a + if dartArg b ≤ dartArg a then 2 * π else 0

/-- The next dart in the angular star minimizes the positive angular gap
from the starting dart. Thus the open angular sector has no incident edge. -/
lemma NonCrossing.sigma_minimizes_dartGap {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (d z : {z // z ∈ E}) (hz : z.1.1 = d.1.1) :
    dartGap d.1 (hE.toCombMap.sigma d).1 ≤ dartGap d.1 z.1 := by
  let l := rawStar E d.1.1
  have hn : l.Nodup := (angularStar_nodup E d.1.1).map Subtype.val_injective
  have hs : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i < j → dartArg l[i] < dartArg l[j] :=
    List.pairwise_iff_getElem.mp (rawStar_strict hE d.1.1)
  have hd : d.1 ∈ l := mem_rawStar.mpr ⟨d.2,rfl⟩
  have hz' : z.1 ∈ l := mem_rawStar.mpr ⟨z.2,hz⟩
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hd
  obtain ⟨j,hj,hzj⟩ := List.getElem_of_mem hz'
  rw [sigma_val]
  change dartGap d.1 (l.formPerm d.1) ≤ dartGap d.1 z.1
  rw [← he, ← hzj, List.formPerm_apply_getElem _ hn]
  by_cases hnxt : i + 1 < l.length
  · have hlt := hs i (i+1) hi hnxt (by omega)
    simp only [Nat.mod_eq_of_lt hnxt, dartGap, if_neg hlt.not_ge, add_zero]
    by_cases hjgt : i < j
    · have hlt' := hs i j hi hj hjgt
      rw [if_neg hlt'.not_ge, add_zero]
      by_cases h : i + 1 = j
      · subst j
        exact le_rfl
      · linarith [hs (i+1) j hnxt hj (by omega)]
    · have hle : dartArg l[j] ≤ dartArg l[i] := by
        rcases lt_or_eq_of_le (Nat.le_of_not_gt hjgt) with h | rfl
        · exact (hs j i hj hi h).le
        · exact le_rfl
      rw [if_pos hle]
      have hhi := Complex.arg_le_pi (asComplex (l[i+1].2 - l[i+1].1))
      have hlo := Complex.neg_pi_lt_arg (asComplex (l[j].2 - l[j].1))
      change dartArg l[i+1] ≤ π at hhi
      change -π < dartArg l[j] at hlo
      linarith
  · have hend : i + 1 = l.length := by omega
    have hle (k : ℕ) (hk : k < l.length) : dartArg l[k] ≤ dartArg l[i] := by
      rcases lt_or_eq_of_le (show k ≤ i by omega) with h | rfl
      · exact (hs k i hk hi h).le
      · exact le_rfl
    simp only [hend, Nat.mod_self, dartGap, if_pos (hle 0 (by omega)), if_pos (hle j hj)]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact le_rfl
    · linarith [hs 0 j (by omega) hj hjpos]

private lemma dartGap_bounds (a b : P2 × P2) : 0 < dartGap a b ∧ dartGap a b ≤ 2 * π := by
  have ha := Complex.neg_pi_lt_arg (asComplex (a.2 - a.1))
  have hb := Complex.neg_pi_lt_arg (asComplex (b.2 - b.1))
  have hc := Complex.arg_le_pi (asComplex (a.2 - a.1))
  have hd := Complex.arg_le_pi (asComplex (b.2 - b.1))
  change -π < dartArg a at ha
  change -π < dartArg b at hb
  change dartArg a ≤ π at hc
  change dartArg b ≤ π at hd
  unfold dartGap
  split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [lt_of_not_ge h], by linarith⟩

private lemma dartGap_add (a b c : P2 × P2) (h : dartGap a b + dartGap b c ≤ 2 * π) :
    dartGap a c = dartGap a b + dartGap b c := by
  obtain ⟨ha, ha'⟩ := dartGap_bounds a c
  have hb := (dartGap_bounds a b).1
  have hc := (dartGap_bounds b c).1
  unfold dartGap at *
  split_ifs at * <;> linarith

private lemma dartGap_sub (a b c : P2 × P2) (h : dartGap a b < dartGap a c) :
    dartGap b c = dartGap a c - dartGap a b := by
  have ha := (dartGap_bounds a c).2
  have hb := (dartGap_bounds a b).1
  have hc := dartGap_bounds b c
  unfold dartGap at *
  split_ifs at * <;> linarith

private lemma dartArg_eq_of_gap_eq {a b c : P2 × P2}
    (h : dartGap a b = dartGap a c) : dartArg b = dartArg c := by
  have hb₁ := Complex.neg_pi_lt_arg (asComplex (b.2 - b.1))
  have hc₁ := Complex.neg_pi_lt_arg (asComplex (c.2 - c.1))
  have hb₂ := Complex.arg_le_pi (asComplex (b.2 - b.1))
  have hc₂ := Complex.arg_le_pi (asComplex (c.2 - c.1))
  change -π < dartArg b at hb₁
  change -π < dartArg c at hc₁
  change dartArg b ≤ π at hb₂
  change dartArg c ≤ π at hc₂
  unfold dartGap at h
  split_ifs at h <;> linarith

private lemma dartGap_lt_pi_iff_det (a b : P2 × P2) (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) :
    dartGap a b < π ↔ 0 < det2 (a.2 - a.1) (b.2 - b.1) := by
  let x := asComplex (a.2 - a.1)
  let y := asComplex (b.2 - b.1)
  let θ := dartGap a b
  have hx : x ≠ 0 := asComplex_ne_zero (sub_ne_zero.mpr ha.symm)
  have hy : y ≠ 0 := asComplex_ne_zero (sub_ne_zero.mpr hb.symm)
  have hθ : θ = y.arg - x.arg + (if y.arg ≤ x.arg then 2 * π else 0) := rfl
  obtain ⟨hθpos, hθle⟩ := dartGap_bounds a b
  have hsin : Real.sin θ = Real.sin (y.arg - x.arg) := by
    rw [hθ]
    split_ifs <;> simp only [Real.sin_add_two_pi, add_zero]
  have hdet : det2 (a.2 - a.1) (b.2 - b.1) = (‖x‖ * ‖y‖) * Real.sin θ := by
    change x.re * y.im - x.im * y.re = _
    rw [hsin, Real.sin_sub, ← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x,
      ← Complex.norm_mul_cos_arg y, ← Complex.norm_mul_sin_arg y]
    ring
  have hnorm := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [hdet]
  constructor
  · intro h
    exact mul_pos hnorm (Real.sin_pos_of_pos_of_lt_pi hθpos h)
  · intro h
    have hs := pos_of_mul_pos_right h hnorm.le
    by_contra! hno
    have hnon : Real.sin (θ - 2 * π) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at hnon
    exact (not_lt_of_ge hnon) hs

private lemma NonCrossing.cornerExcess_neg_iff_det {V : Finset P2}
    {E : Finset (P2 × P2)} (hE : NonCrossing V E) (d : {z // z ∈ E}) :
    let M := hE.toCombMap
    M.cornerExcess d < 0 ↔
      0 < det2 (d.1.1 - d.1.2) ((M.phi d).1.2 - d.1.2) := by
  intro M
  have he := hE.cornerExcess_eq_gap d
  change M.cornerExcess d = dartGap (M.alpha d).1 (M.phi d).1 - π at he
  rw [he, sub_neg]
  have h := dartGap_lt_pi_iff_det (M.alpha d).1 (M.phi d).1
    (M.mem_V _ (M.alpha d).2).2.2 (M.mem_V _ (M.phi d).2).2.2
  rw [M.phi_fst d] at h
  exact h

private lemma NonCrossing.triangle_corners_neg {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 3 ≤ V.card) (hc : GraphConnected V E)
    {O : Finset {z // z ∈ E}} (hO : O ∈ orbitsOf hE.toCombMap.phi) (hcard : O.card = 3)
    {d : {z // z ∈ E}} (hd : d ∈ O) (hneg : hE.toCombMap.cornerExcess d < 0) :
    ∀ a ∈ O, hE.toCombMap.cornerExcess a < 0 := by
  let M := hE.toCombMap
  obtain ⟨a, rfl⟩ := (mem_orbitsOf_iff M.phi).mp hO
  have heq : orbitOf M.phi a = orbitOf M.phi d :=
    (orbitOf_eq_iff M.phi).mpr ((mem_orbitOf_iff M.phi).mp hd)
  rw [heq] at hcard ⊢
  let e := M.phi d
  let f := M.phi e
  have hde : d ≠ e := (M.phi_ne_self d).symm
  have hdf : d ≠ f := (M.phi_two_ne hV hc d).symm
  have hef : e ≠ f := (M.phi_ne_self e).symm
  have ho : orbitOf M.phi d = {d,e,f} := by
    have hs : ({d,e,f} : Finset {z // z ∈ E}) ⊆ orbitOf M.phi d := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
        mem_orbitOf_iff, e, f, Equiv.Perm.sameCycle_apply_right, Equiv.Perm.SameCycle.rfl,
        and_self]
    have hle : (orbitOf M.phi d).card ≤ ({d,e,f} : Finset {z // z ∈ E}).card := by
      rw [hcard]
      simp [hde,hdf,hef]
    exact ((Finset.eq_iff_card_le_of_subset hs).mp hle).symm
  have hfd : M.phi f = d := by
    have hm : M.phi f ∈ orbitOf M.phi d := by
      rw [mem_orbitOf_iff, Equiv.Perm.sameCycle_apply_right]
      exact Equiv.Perm.SameCycle.rfl.apply_right.apply_right
    rw [ho] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exact (hdf (M.phi.injective h).symm).elim
    · exact (M.phi_ne_self f h).elim
  have h₁ : e.1.1 = d.1.2 := M.phi_fst d
  have h₂ : f.1.1 = e.1.2 := M.phi_fst e
  have h₃ : d.1.1 = f.1.2 := hfd ▸ M.phi_fst f
  have hdpos := (hE.cornerExcess_neg_iff_det d).mp hneg
  change 0 < det2 (d.1.1 - d.1.2) (e.1.2 - d.1.2) at hdpos
  rw [ho]
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hneg
  · apply (hE.cornerExcess_neg_iff_det e).mpr
    change 0 < det2 (e.1.1 - e.1.2) (f.1.2 - e.1.2)
    rw [h₁, ← h₃]
    convert hdpos using 1
    simp only [det2, PiLp.sub_apply]
    ring
  · apply (hE.cornerExcess_neg_iff_det f).mpr
    change 0 < det2 (f.1.1 - f.1.2) ((M.phi f).1.2 - f.1.2)
    rw [hfd,h₂,← h₃]
    convert hdpos using 1
    simp only [det2, PiLp.sub_apply]
    ring

/-- A face with at most three darts has turn at least minus one. Its
positive angular gaps sum to its length times π plus its total turn. -/
lemma NonCrossing.faceTurn_ge_neg_one_of_card_le_three {V : Finset P2}
    {E : Finset (P2 × P2)} (hE : NonCrossing V E)
    {O : Finset {z // z ∈ E}} (hO : O ∈ orbitsOf hE.toCombMap.phi) (hcard : O.card ≤ 3) :
    -1 ≤ hE.toCombMap.faceTurn O := by
  let M := hE.toCombMap
  have hne : O.Nonempty := by
    obtain ⟨a, rfl⟩ := (mem_orbitsOf_iff M.phi).mp hO
    exact ⟨a, (mem_orbitOf_iff M.phi).mpr Equiv.Perm.SameCycle.rfl⟩
  have hpos : 0 < ∑ d ∈ O, (π + M.cornerExcess d) := by
    refine Finset.sum_pos (fun d _ => ?_) hne
    have h := hE.corner_pos d
    change 0 < (π + 2 * π * (M.cornerIndex d : ℝ)) +
      (dartArg (M.phi d).1 - dartArg d.1) at h
    simpa only [CombMap.cornerExcess, add_assoc] using h
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, M.sum_cornerExcess hO] at hpos
  change -1 ≤ M.faceTurn O
  by_contra! h
  have hn : (M.faceTurn O : ℝ) ≤ -2 := by exact_mod_cast (show M.faceTurn O ≤ -2 by omega)
  have hc : (O.card : ℝ) ≤ 3 := by exact_mod_cast hcard
  have h₁ := mul_le_mul_of_nonneg_right hc pi_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * π by positivity)
  linarith [pi_pos]

/-- If the exterior orbit has turn at least one and all remaining orbits
have turn at least minus one, the combinatorial Euler bound is sharp. -/
theorem NonCrossing.euler_eq_of_faceTurn_bounds {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 2 ≤ V.card) (hc : GraphConnected V E)
    (O : Finset {z // z ∈ E}) (hO : O ∈ orbitsOf hE.toCombMap.phi)
    (hout : 1 ≤ hE.toCombMap.faceTurn O)
    (hin : ∀ F ∈ (orbitsOf hE.toCombMap.phi).erase O, -1 ≤ hE.toCombMap.faceTurn F) :
    2 * V.card + 2 * orbitCount hE.toCombMap.phi = E.card + 4 := by
  let M := hE.toCombMap
  let Fs := (orbitsOf M.phi).erase O
  change 1 ≤ M.faceTurn O at hout
  have hmin : -(Fs.card : ℤ) ≤ ∑ F ∈ Fs, M.faceTurn F := by
    simpa using Finset.sum_le_sum (s := Fs) (f := fun _ => (-1 : ℤ)) hin
  have hs : (∑ F ∈ Fs, M.faceTurn F) + M.faceTurn O = ∑ F ∈ orbitsOf M.phi, M.faceTurn F :=
    Finset.sum_erase_add _ _ hO
  have hcard : Fs.card + 1 = orbitCount M.phi := by
    rw [orbitCount_eq_card_orbitsOf]
    exact Finset.card_erase_add_one hO
  have hi : (Fs.card : ℤ) + 1 = orbitCount M.phi := by exact_mod_cast hcard
  have he : 2 * (∑ F ∈ orbitsOf M.phi, M.faceTurn F) = 2 * (V.card : ℤ) - E.card :=
    hE.sum_faceTurn hV hc
  change 2 * V.card + 2 * orbitCount M.phi = E.card + 4
  have hu := M.euler_le_two hV hc
  omega

/-- The angular count proves Euler equality for a triangulation once
its exterior orbit and the triangular interior orbits are identified. -/
theorem NonCrossing.euler_eq_of_triangular_faces {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 2 ≤ V.card) (hc : GraphConnected V E)
    (O : Finset {z // z ∈ E}) (hO : O ∈ orbitsOf hE.toCombMap.phi)
    (hout : 1 ≤ hE.toCombMap.faceTurn O)
    (hin : ∀ F ∈ (orbitsOf hE.toCombMap.phi).erase O, F.card ≤ 3) :
    2 * V.card + 2 * orbitCount hE.toCombMap.phi = E.card + 4 :=
  hE.euler_eq_of_faceTurn_bounds hV hc O hO hout fun F hF =>
    hE.faceTurn_ge_neg_one_of_card_le_three (Finset.mem_of_mem_erase hF) (hin F hF)

/-- The only geometric input needed here is that a strictly convex corner
belongs to a three-dart face. A positive corner identifies the exterior
orbit, and Euler's inequality rules out a second orbit with only large gaps. -/
theorem NonCrossing.faces_of_small_corners {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 3 ≤ V.card) (hc : GraphConnected V E)
    (hsmall : ∀ F ∈ orbitsOf hE.toCombMap.phi,
      (∃ d ∈ F, hE.toCombMap.cornerExcess d < 0) → F.card = 3) :
    ∃ O ∈ orbitsOf hE.toCombMap.phi, 1 ≤ hE.toCombMap.faceTurn O ∧
      (∀ F ∈ (orbitsOf hE.toCombMap.phi).erase O, F.card ≤ 3) ∧
      (∀ d ∈ O, 0 ≤ hE.toCombMap.cornerExcess d) ∧
      (∀ d, 0 < hE.toCombMap.cornerExcess d → d ∈ O) := by
  classical
  let M := hE.toCombMap
  obtain ⟨d,hd⟩ := hE.exists_pos_cornerExcess (by omega) hc
  change 0 < M.cornerExcess d at hd
  let O := orbitOf M.phi d
  have hO : O ∈ orbitsOf M.phi := (mem_orbitsOf_iff M.phi).mpr ⟨d,rfl⟩
  have hdO : d ∈ O := (mem_orbitOf_iff M.phi).mpr Equiv.Perm.SameCycle.rfl
  have hn : ∀ e ∈ O, 0 ≤ M.cornerExcess e := by
    intro e he
    by_contra! hne
    have hcO := hsmall O hO ⟨e,he,hne⟩
    exact (not_lt_of_ge hd.le) (hE.triangle_corners_neg hV hc hO hcO he hne d hdO)
  have hout := M.faceTurn_pos_of_cornerExcess hO hn ⟨d,hdO,hd⟩
  let Fs := (orbitsOf M.phi).erase O
  let w (F : Finset {z // z ∈ E}) := M.faceTurn F + 1
  have hw (F : Finset {z // z ∈ E}) (hF : F ∈ Fs) : 0 ≤ w F := by
    have hF' := Finset.mem_of_mem_erase hF
    by_cases h : ∃ a ∈ F, M.cornerExcess a < 0
    · have h₃ := hsmall F hF' h
      have hh := hE.faceTurn_ge_neg_one_of_card_le_three hF' h₃.le
      change -1 ≤ M.faceTurn F at hh
      dsimp [w]
      omega
    · push Not at h
      have hsum : 0 ≤ ∑ a ∈ F, M.cornerExcess a := Finset.sum_nonneg h
      rw [M.sum_cornerExcess hF'] at hsum
      have hh := nonneg_of_mul_nonneg_right hsum (show 0 < 2 * π by positivity)
      have hh' : 0 ≤ M.faceTurn F := by exact_mod_cast hh
      dsimp [w]
      omega
  have hcard : (Fs.card : ℤ) + 1 = orbitCount M.phi := by
    exact_mod_cast (show Fs.card + 1 = orbitCount M.phi by
      rw [orbitCount_eq_card_orbitsOf]
      exact Finset.card_erase_add_one hO)
  have hsum := hE.sum_faceTurn (by omega) hc
  change 2 * (∑ F ∈ orbitsOf M.phi, M.faceTurn F) = 2 * (V.card : ℤ) - E.card at hsum
  rw [← Finset.sum_erase_add _ _ hO] at hsum
  have hu := M.euler_le_two (by omega) hc
  have hweights : ∑ F ∈ Fs, w F ≤ 0 := by
    change 2 * ((∑ F ∈ Fs, M.faceTurn F) + M.faceTurn O) =
      2 * (V.card : ℤ) - E.card at hsum
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    omega
  have hnegative (F : Finset {z // z ∈ E}) (hF : F ∈ Fs) :
      ∃ a ∈ F, M.cornerExcess a < 0 := by
    have hz : w F ≤ 0 := (Finset.single_le_sum hw hF).trans hweights
    by_contra! hnon
    have hsumF : 0 ≤ ∑ a ∈ F, M.cornerExcess a := Finset.sum_nonneg hnon
    rw [M.sum_cornerExcess (Finset.mem_of_mem_erase hF)] at hsumF
    have hh := nonneg_of_mul_nonneg_right hsumF (show 0 < 2 * π by positivity)
    have hh' : 0 ≤ M.faceTurn F := by exact_mod_cast hh
    dsimp [w] at hz
    omega
  refine ⟨O,hO,hout,fun F hF => (hsmall F (Finset.mem_of_mem_erase hF) (hnegative F hF)).le,
    hn, ?_⟩
  intro e he
  by_contra hne
  let F := orbitOf M.phi e
  have heF : e ∈ F := (mem_orbitOf_iff M.phi).mpr Equiv.Perm.SameCycle.rfl
  have hF : F ∈ orbitsOf M.phi := (mem_orbitsOf_iff M.phi).mpr ⟨e,rfl⟩
  have hF' : F ∈ Fs := Finset.mem_erase.mpr ⟨fun h => hne (h ▸ heF),hF⟩
  obtain ⟨a,ha,hneg⟩ := hnegative F hF'
  exact (not_lt_of_ge he.le)
    (hE.triangle_corners_neg hV hc hF (hsmall F hF ⟨a,ha,hneg⟩) ha hneg e heF)

private lemma CombMap.three_le_vertices_of_three_le_darts {V : Finset P2}
    {E : Finset (P2 × P2)} (M : CombMap V E) (hV : 2 ≤ V.card) (hE : 3 ≤ E.card) :
    3 ≤ V.card := by
  by_contra! h
  have h₂ : V.card = 2 := by omega
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h₂
  have hs : E ⊆ {(a,b), (b,a)} := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hne⟩ := M.mem_V _ hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  have hle := Finset.card_le_card hs
  rw [Finset.card_pair (fun e => hab (congrArg Prod.fst e))] at hle
  omega

private structure TriangleFrame (p u w : P2) where
  x : P2 →ᵃ[ℝ] ℝ
  y : P2 →ᵃ[ℝ] ℝ
  injective : Function.Injective fun q => (x q, y q)
  at_p : (x p, y p) = (0, 0)
  at_u : (x u, y u) = (1, 0)
  at_w : (x w, y w) = (0, 1)

private lemma affine_lineMap_real (f : P2 →ᵃ[ℝ] ℝ) (a b : P2) (t : ℝ) :
    f (AffineMap.lineMap a b t) = (1 - t) * f a + t * f b := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  rfl

private noncomputable def detWith (u : P2) : P2 →ₗ[ℝ] ℝ where
  toFun v := det2 u v
  map_add' v w := by simp only [det2, PiLp.add_apply]; ring
  map_smul' t v := by simp only [det2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def triangleFrame {p u w : P2} (h : det2 (u - p) (w - p) ≠ 0) :
    TriangleFrame p u w := by
  let D := det2 (u - p) (w - p)
  let A : P2 →ᵃ[ℝ] P2 := AffineMap.id ℝ P2 -ᵥ AffineMap.const ℝ P2 p
  let x := ((-D⁻¹) • detWith (w - p)).toAffineMap.comp A
  let y := (D⁻¹ • detWith (u - p)).toAffineMap.comp A
  have hx (q : P2) : x q = -D⁻¹ * det2 (w - p) (q - p) := rfl
  have hy (q : P2) : y q = D⁻¹ * det2 (u - p) (q - p) := rfl
  have hD : D ≠ 0 := h
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hxa := congrArg Prod.fst hab
    have hya := congrArg Prod.snd hab
    change x a = x b at hxa
    change y a = y b at hya
    rw [hx, hx, mul_right_inj' (neg_ne_zero.mpr (inv_ne_zero hD))] at hxa
    rw [hy, hy, mul_right_inj' (inv_ne_zero hD)] at hya
    have heq (j : Fin 2) : D * (a j - b j) = 0 := by
      fin_cases j
      · change D * (a 0 - b 0) = 0
        simp only [D, det2, PiLp.sub_apply] at hxa hya ⊢
        linear_combination (w 0 - p 0) * hya - (u 0 - p 0) * hxa
      · change D * (a 1 - b 1) = 0
        simp only [D, det2, PiLp.sub_apply] at hxa hya ⊢
        linear_combination (w 1 - p 1) * hya - (u 1 - p 1) * hxa
    apply PiLp.ext
    intro j
    exact sub_eq_zero.mp ((mul_eq_zero.mp (heq j)).resolve_left hD)
  · simp [hx, hy, det2, sub_self]
  · simp only [hx, hy, det2_skew (u - p) (w - p), det2_self, mul_zero, neg_mul_neg,
      inv_mul_cancel₀ hD, D]
  · simp only [hx, hy, det2_self, mul_zero, inv_mul_cancel₀ hD, D]

private lemma openSegment_nested {a b q z : P2} (hq : q ∈ openSegment ℝ a b)
    (hz : z ∈ openSegment ℝ q a) : z ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap] at hq hz ⊢
  obtain ⟨r, hr, rfl⟩ := hq
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨(1 - s) * r, ⟨mul_pos (sub_pos.mpr hs.2) hr.1, ?_⟩, ?_⟩
  · calc
      (1 - s) * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith [hs.1]) hr.1.le
      _ < 1 := by simpa using hr.2
  · simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul]
    module

/-- Starting with two positive coordinates, a segment toward a point
with a negative coordinate first meets an axis in the closed quadrant. -/
private lemma quadrant_exit {p u w a q : P2} (K : TriangleFrame p u w)
    (hqx : 0 < K.x q) (hqy : 0 < K.y q) (ha : K.x a < 0 ∨ K.y a < 0) :
    ∃ z ∈ openSegment ℝ q a, 0 ≤ K.x z ∧ 0 ≤ K.y z ∧ (K.x z = 0 ∨ K.y z = 0) := by
  let crossing (c d : ℝ) := if d < 0 then c / (c - d) else 1
  have hcross {c d : ℝ} (hc : 0 < c) : 0 < crossing c d ∧ crossing c d ≤ 1 := by
    unfold crossing
    split_ifs with h
    · exact ⟨div_pos hc (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  have hcross_lt {c d : ℝ} (hc : 0 < c) (hd : d < 0) : crossing c d < 1 := by
    rw [show crossing c d = c / (c - d) from if_pos hd]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hnonneg {c d t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ crossing c d) :
      0 ≤ (1 - t) * c + t * d := by
    by_cases hd : d < 0
    · have h := (le_div_iff₀ (show 0 < c - d by linarith)).mp
        (show t ≤ c / (c - d) by simpa [crossing, hd] using ht')
      linarith
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (by simpa [crossing, hd] using ht')) hc.le)
        (mul_nonneg ht (le_of_not_gt hd))
  have hzero {c d : ℝ} (hc : 0 < c) (hd : d < 0) :
      (1 - crossing c d) * c + crossing c d * d = 0 := by
    dsimp [crossing]
    rw [if_pos hd]
    field_simp [show c - d ≠ 0 by linarith]
    ring
  let tx := crossing (K.x q) (K.x a)
  let ty := crossing (K.y q) (K.y a)
  let t := min tx ty
  have ht : 0 < t := lt_min (hcross hqx).1 (hcross hqy).1
  have ht' : t < 1 := ha.elim (fun h => (min_le_left _ _).trans_lt (hcross_lt hqx h))
    (fun h => (min_le_right _ _).trans_lt (hcross_lt hqy h))
  refine ⟨AffineMap.lineMap q a t, lineMap_mem_openSegment ℝ q a ⟨ht, ht'⟩, ?_⟩
  rw [affine_lineMap_real, affine_lineMap_real]
  refine ⟨hnonneg hqx ht.le (min_le_left _ _), hnonneg hqy ht.le (min_le_right _ _), ?_⟩
  rcases min_choice tx ty with he | he
  · change t = tx at he
    left
    have hh : K.x a < 0 := by
      by_contra! h
      have hh' : tx = 1 := by simp [tx,crossing,h.not_gt]
      rw [he, hh'] at ht'
      exact (lt_irrefl _ ht')
    rw [he]
    exact hzero hqx hh
  · change t = ty at he
    right
    have hh : K.y a < 0 := by
      by_contra! h
      have hh' : ty = 1 := by simp [ty,crossing,h.not_gt]
      rw [he, hh'] at ht'
      exact (lt_irrefl _ ht')
    rw [he]
    exact hzero hqy hh

private lemma TriangleFrame.axis_classify {p u w z : P2} (K : TriangleFrame p u w)
    (hx : 0 ≤ K.x z) (hy : 0 ≤ K.y z) (hh : K.x z + K.y z ≤ 1)
    (haxis : K.x z = 0 ∨ K.y z = 0) :
    z = p ∨ z = u ∨ z = w ∨ z ∈ openSegment ℝ p u ∨ z ∈ openSegment ℝ p w := by
  have xp : K.x p = 0 := congrArg Prod.fst K.at_p
  have yp : K.y p = 0 := congrArg Prod.snd K.at_p
  have xu : K.x u = 1 := congrArg Prod.fst K.at_u
  have yu : K.y u = 0 := congrArg Prod.snd K.at_u
  have xw : K.x w = 0 := congrArg Prod.fst K.at_w
  have yw : K.y w = 1 := congrArg Prod.snd K.at_w
  rcases haxis with h | h
  · rcases hy.eq_or_lt with hy₀ | hy₀
    · exact Or.inl (K.injective (by change (K.x z, K.y z) = (K.x p, K.y p); rw [K.at_p]; exact Prod.ext h hy₀.symm))
    · have hle : K.y z ≤ 1 := by linarith
      rcases hle.eq_or_lt with ht | ht
      · exact Or.inr (Or.inr (Or.inl (K.injective (by change (K.x z, K.y z) = (K.x w, K.y w); rw [K.at_w]; exact Prod.ext h ht))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [openSegment_eq_image_lineMap]
        refine ⟨K.y z, ⟨hy₀, ht⟩, K.injective (Prod.ext ?_ ?_)⟩
        · change K.x (AffineMap.lineMap p w (K.y z)) = K.x z
          rw [affine_lineMap_real, xp, xw, h]
          ring
        · change K.y (AffineMap.lineMap p w (K.y z)) = K.y z
          rw [affine_lineMap_real, yp, yw]
          ring
  · rcases hx.eq_or_lt with hx₀ | hx₀
    · exact Or.inl (K.injective (by change (K.x z, K.y z) = (K.x p, K.y p); rw [K.at_p]; exact Prod.ext hx₀.symm h))
    · have hle : K.x z ≤ 1 := by linarith
      rcases hle.eq_or_lt with ht | ht
      · exact Or.inr (Or.inl (K.injective (by change (K.x z, K.y z) = (K.x u, K.y u); rw [K.at_u]; exact Prod.ext ht h)))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        rw [openSegment_eq_image_lineMap]
        refine ⟨K.x z, ⟨hx₀, ht⟩, K.injective (Prod.ext ?_ ?_)⟩
        · change K.x (AffineMap.lineMap p u (K.x z)) = K.x z
          rw [affine_lineMap_real, xp, xu]
          ring
        · change K.y (AffineMap.lineMap p u (K.x z)) = K.y z
          rw [affine_lineMap_real, yp, yu, h]
          ring

private lemma TriangleFrame.endpoint_in_quadrant {V : Finset P2} {T : Finset (P2 × P2)}
    {p u w a b q : P2} (K : TriangleFrame p u w) (hT : NonCrossing V T)
    (hu : (p,u) ∈ T) (hw : (p,w) ∈ T) (hab : (a,b) ∈ T)
    (hq : q ∈ openSegment ℝ a b) (hqx : 0 < K.x q) (hqy : 0 < K.y q)
    (hhq : K.x q + K.y q ≤ 1) (hha : K.x a + K.y a ≤ K.x q + K.y q) :
    0 ≤ K.x a ∧ 0 ≤ K.y a := by
  have hpV := (hT.mem_V _ hu).1
  have huV := (hT.mem_V _ hu).2.1
  have hwV := (hT.mem_V _ hw).2.1
  by_contra h
  have hn : K.x a < 0 ∨ K.y a < 0 := by
    by_cases hxa : 0 ≤ K.x a
    · exact Or.inr (lt_of_not_ge (fun hya => h ⟨hxa,hya⟩))
    · exact Or.inl (lt_of_not_ge hxa)
  obtain ⟨z, hz, hx, hy, haxis⟩ := quadrant_exit K hqx hqy hn
  have hzab := openSegment_nested hq hz
  have hhz : K.x z + K.y z ≤ 1 := by
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [affine_lineMap_real, affine_lineMap_real]
    have h₁ := mul_le_mul_of_nonneg_left hhq (sub_nonneg.mpr ht.2.le)
    have h₂ := mul_le_mul_of_nonneg_left (hha.trans hhq) ht.1.le
    linarith
  rcases K.axis_classify hx hy hhz haxis with rfl | rfl | rfl | hzu | hzw
  · exact hT.vertex_clear _ hab _ hpV hzab
  · exact hT.vertex_clear _ hab _ huV hzab
  · exact hT.vertex_clear _ hab _ hwV hzab
  · have ha₁ : a ≠ p := by
      intro he
      subst a
      rcases hn with h | h
      · exact (ne_of_lt h) (congrArg Prod.fst K.at_p)
      · exact (ne_of_lt h) (congrArg Prod.snd K.at_p)
    have ha₂ : a ≠ u := by
      intro he
      subst a
      rcases hn with h | h
      · have hv : K.x u = 1 := congrArg Prod.fst K.at_u
        linarith
      · exact (ne_of_lt h) (congrArg Prod.snd K.at_u)
    exact Set.disjoint_left.mp (hT.edge_clear _ hu _ hab
      (fun he => ha₁ (congrArg Prod.fst he)) (fun he => ha₂ (congrArg Prod.fst he))) hzu hzab
  · have ha₁ : a ≠ p := by
      intro he
      subst a
      rcases hn with h | h
      · exact (ne_of_lt h) (congrArg Prod.fst K.at_p)
      · exact (ne_of_lt h) (congrArg Prod.snd K.at_p)
    have ha₂ : a ≠ w := by
      intro he
      subst a
      rcases hn with h | h
      · exact (ne_of_lt h) (congrArg Prod.fst K.at_w)
      · have hv : K.y w = 1 := congrArg Prod.snd K.at_w
        linarith
    exact Set.disjoint_left.mp (hT.edge_clear _ hw _ hab
      (fun he => ha₁ (congrArg Prod.fst he)) (fun he => ha₂ (congrArg Prod.fst he))) hzw hzab

private noncomputable def TriangleFrame.height {p u w : P2} (K : TriangleFrame p u w)
    (a : P2) : ℝ := K.x a + K.y a

private lemma TriangleFrame.lower_endpoint {p u w a b q : P2} (K : TriangleFrame p u w)
    (hq : q ∈ openSegment ℝ a b) : K.height a ≤ K.height q ∨ K.height b ≤ K.height q := by
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  rw [openSegment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  simp only [TriangleFrame.height, affine_lineMap_real] at ha hb
  have h₁ := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ha)
  have h₂ := mul_pos ht.1 (sub_pos.mpr hb)
  linarith

/-- If the open sector has no incident edge, its closest vertex at or
below the base of the triangle would be visible, contradicting maximality. -/
private lemma TriangleFrame.no_low_vertex {V : Finset P2} {T : Finset (P2 × P2)}
    {p u w : P2} (K : TriangleFrame p u w) (hT : NonCrossing V T)
    (hmax : ∀ T', NonCrossing V T' → T ⊆ T' → T' = T)
    (hu : (p,u) ∈ T) (hw : (p,w) ∈ T)
    (hno : ∀ b, 0 < K.x b → 0 < K.y b → (p,b) ∉ T) :
    ∀ a ∈ V, 0 < K.x a → 0 < K.y a → K.height a ≤ 1 → False := by
  let candidates := V.filter fun a => 0 < K.x a ∧ 0 < K.y a ∧ K.height a ≤ 1
  intro a ha hax hay hah
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image candidates K.height
    ⟨a, Finset.mem_filter.mpr ⟨ha,hax,hay,hah⟩⟩
  obtain ⟨hbV,hbx,hby,hbh⟩ := Finset.mem_filter.mp hb
  have hpV := (hT.mem_V _ hu).1
  have xp : K.x p = 0 := congrArg Prod.fst K.at_p
  have yp : K.y p = 0 := congrArg Prod.snd K.at_p
  have hpb : p ≠ b := fun h => (ne_of_gt hbx) (h ▸ xp)
  have hqprops (q : P2) (hq : q ∈ openSegment ℝ p b) :
      0 < K.x q ∧ 0 < K.y q ∧ K.height q < K.height b := by
    rw [openSegment_eq_image_lineMap] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    simp only [TriangleFrame.height, affine_lineMap_real, xp, yp, mul_zero, zero_add]
    refine ⟨mul_pos ht.1 hbx, mul_pos ht.1 hby, ?_⟩
    linarith [mul_pos (sub_pos.mpr ht.2) hbx, mul_pos (sub_pos.mpr ht.2) hby]
  have hmin' (q : P2) (hqV : q ∈ V) (hqx : 0 < K.x q) (hqy : 0 < K.y q)
      (hqh : K.height q < K.height b) : False :=
    (not_lt_of_ge (hmin q (Finset.mem_filter.mpr ⟨hqV,hqx,hqy,hqh.le.trans hbh⟩))) hqh
  have hcross (c e q : P2) (hce : (c,e) ∈ T) (hq : q ∈ openSegment ℝ c e)
      (hqx : 0 < K.x q) (hqy : 0 < K.y q) (hqh : K.height q < K.height b)
      (hlow : K.height c ≤ K.height q) : False := by
    obtain ⟨hcx,hcy⟩ := K.endpoint_in_quadrant hT hu hw hce hq hqx hqy
      (hqh.le.trans hbh) hlow
    have hcV := (hT.mem_V _ hce).1
    have hch := hlow.trans_lt hqh
    by_cases h : 0 < K.x c ∧ 0 < K.y c
    · exact hmin' c hcV h.1 h.2 hch
    · have haxis : K.x c = 0 ∨ K.y c = 0 := by
        rcases hcx.eq_or_lt with h₁ | h₁
        · exact Or.inl h₁.symm
        · exact Or.inr (le_antisymm (le_of_not_gt (fun h₂ => h ⟨h₁,h₂⟩)) hcy)
      rcases K.axis_classify hcx hcy (hch.le.trans hbh) haxis with rfl | rfl | rfl | hcu | hcw
      · rw [openSegment_eq_image_lineMap] at hq
        obtain ⟨t, ht, rfl⟩ := hq
        simp only [affine_lineMap_real, xp, yp, mul_zero, zero_add] at hqx hqy
        exact hno e (pos_of_mul_pos_right hqx ht.1.le) (pos_of_mul_pos_right hqy ht.1.le) hce
      · have hh : K.height c = 1 := by
          unfold TriangleFrame.height
          rw [show K.x c = 1 from congrArg Prod.fst K.at_u,
            show K.y c = 0 from congrArg Prod.snd K.at_u, add_zero]
        exact (not_lt_of_ge hbh) (hh ▸ hch)
      · have hh : K.height c = 1 := by
          unfold TriangleFrame.height
          rw [show K.x c = 0 from congrArg Prod.fst K.at_w,
            show K.y c = 1 from congrArg Prod.snd K.at_w, zero_add]
        exact (not_lt_of_ge hbh) (hh ▸ hch)
      · exact hT.vertex_clear _ hu _ hcV hcu
      · exact hT.vertex_clear _ hw _ hcV hcw
  apply hno b hbx hby
  apply hT.mem_of_visible hmax hpV hbV hpb
  · intro q hqV hq
    obtain ⟨hqx,hqy,hqh⟩ := hqprops q hq
    exact hmin' q hqV hqx hqy hqh
  · rintro ⟨c,e⟩ hce
    apply Set.disjoint_left.mpr
    intro q hqp hq
    obtain ⟨hqx,hqy,hqh⟩ := hqprops q hqp
    have hq' : q ∈ openSegment ℝ c e := hq
    rcases K.lower_endpoint hq' with h | h
    · exact hcross c e q hce hq' hqx hqy hqh h
    · exact hcross e c q (hT.symm _ hce) (openSegment_symm ℝ c e ▸ hq') hqx hqy hqh h

private lemma shared_openSegments_compare {a b c q : P2}
    (hb : q ∈ openSegment ℝ a b) (hc : q ∈ openSegment ℝ a c) :
    b = c ∨ c ∈ openSegment ℝ a b ∨ b ∈ openSegment ℝ a c := by
  rw [openSegment_eq_image_lineMap] at hb hc
  obtain ⟨r, hr, hq⟩ := hb
  obtain ⟨s, hs, hq'⟩ := hc
  rw [AffineMap.lineMap_apply_module'] at hq hq'
  have he := add_right_cancel (hq'.trans hq.symm)
  let t := r / s
  have ht : 0 < t := div_pos hr.1 hs.1
  have ht' : s * t = r := by dsimp [t]; field_simp [hs.1.ne']
  have hca : c - a = t • (b - a) := by
    apply smul_right_injective P2 hs.1.ne'
    change s • (c - a) = s • (t • (b - a))
    rw [smul_smul, ht', he]
  rcases lt_trichotomy t 1 with h | h | h
  · right
    left
    have hm := lineMap_mem_openSegment ℝ a b ⟨ht,h⟩
    rwa [AffineMap.lineMap_apply_module', ← hca, sub_add_cancel] at hm
  · exact Or.inl (by simpa [h,eq_comm] using hca)
  · right
    right
    have hba : b - a = t⁻¹ • (c - a) := by
      rw [hca, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hm := lineMap_mem_openSegment ℝ a c ⟨inv_pos.mpr ht,inv_lt_one_of_one_lt₀ h⟩
    rwa [AffineMap.lineMap_apply_module', ← hba, sub_add_cancel] at hm

/-- After the nearest-vertex argument, the base of the triangle is forced.
An edge meeting its interior would have a lower endpoint in the closed
quadrant, hence at a corner of the triangle. -/
private lemma TriangleFrame.base_edge {V : Finset P2} {T : Finset (P2 × P2)}
    {p u w : P2} (K : TriangleFrame p u w) (hT : NonCrossing V T)
    (hmax : ∀ T', NonCrossing V T' → T ⊆ T' → T' = T)
    (hu : (p,u) ∈ T) (hw : (p,w) ∈ T)
    (hno : ∀ b, 0 < K.x b → 0 < K.y b → (p,b) ∉ T)
    (hvert : ∀ a ∈ V, 0 < K.x a → 0 < K.y a → K.height a ≤ 1 → False) :
    (u,w) ∈ T := by
  have huV := (hT.mem_V _ hu).2.1
  have hwV := (hT.mem_V _ hw).2.1
  have hne : u ≠ w := by
    intro he
    have h₁ : K.x u = 1 := congrArg Prod.fst K.at_u
    have h₂ : K.x w = 0 := congrArg Prod.fst K.at_w
    linarith [congrArg K.x he]
  have hbase (q : P2) (hq : q ∈ openSegment ℝ u w) :
      0 < K.x q ∧ 0 < K.y q ∧ K.height q = 1 := by
    rw [openSegment_eq_image_lineMap] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    simp only [TriangleFrame.height, affine_lineMap_real,
      show K.x u = 1 from congrArg Prod.fst K.at_u, show K.y u = 0 from congrArg Prod.snd K.at_u,
      show K.x w = 0 from congrArg Prod.fst K.at_w, show K.y w = 1 from congrArg Prod.snd K.at_w,
      mul_zero, mul_one, add_zero, zero_add]
    exact ⟨sub_pos.mpr ht.2,ht.1,by ring⟩
  have hclear : ∀ q ∈ V, q ∉ openSegment ℝ u w := by
    intro q hqV hq
    obtain ⟨hx,hy,hh⟩ := hbase q hq
    exact hvert q hqV hx hy hh.le
  by_contra hmissing
  have hblock (a b q : P2) (hab : (a,b) ∈ T) (hqab : q ∈ openSegment ℝ a b)
      (hqbase : q ∈ openSegment ℝ u w) (hlow : K.height a ≤ K.height q) : False := by
    obtain ⟨hqx,hqy,hqh⟩ := hbase q hqbase
    obtain ⟨hax,hay⟩ := K.endpoint_in_quadrant hT hu hw hab hqab hqx hqy hqh.le hlow
    have hha : K.height a ≤ 1 := hlow.trans hqh.le
    have haV := (hT.mem_V _ hab).1
    have hbV := (hT.mem_V _ hab).2.1
    have haxis : K.x a = 0 ∨ K.y a = 0 := by
      rcases hax.eq_or_lt with h₁ | h₁
      · exact Or.inl h₁.symm
      · exact Or.inr (hay.antisymm' (le_of_not_gt (fun h₂ => hvert a haV h₁ h₂ hha)))
    rcases K.axis_classify hax hay hha haxis with rfl | rfl | rfl | hau | haw
    · rw [openSegment_eq_image_lineMap] at hqab
      obtain ⟨t, ht, rfl⟩ := hqab
      simp only [affine_lineMap_real, show K.x a = 0 from congrArg Prod.fst K.at_p,
        show K.y a = 0 from congrArg Prod.snd K.at_p, mul_zero, zero_add] at hqx hqy
      exact hno b (pos_of_mul_pos_right hqx ht.1.le) (pos_of_mul_pos_right hqy ht.1.le) hab
    · rcases shared_openSegments_compare hqbase hqab with rfl | h | h
      · exact hmissing hab
      · exact hclear _ hbV h
      · exact hT.vertex_clear _ hab _ hwV h
    · rcases shared_openSegments_compare (openSegment_symm ℝ u a ▸ hqbase) hqab with rfl | h | h
      · exact hmissing (hT.symm _ hab)
      · exact hclear _ hbV (openSegment_symm ℝ a u ▸ h)
      · exact hT.vertex_clear _ hab _ huV h
    · exact hT.vertex_clear _ hu _ haV hau
    · exact hT.vertex_clear _ hw _ haV haw
  apply hmissing
  apply hT.mem_of_visible hmax huV hwV hne hclear
  rintro ⟨a,b⟩ hab
  apply Set.disjoint_left.mpr
  intro q hqbase hqab
  have hq : q ∈ openSegment ℝ a b := hqab
  rcases K.lower_endpoint hq with h | h
  · exact hblock a b q hab hq hqbase h
  · exact hblock b a q (hT.symm _ hab) (openSegment_symm ℝ a b ▸ hq) hqbase h

private lemma TriangleFrame.reconstruct {p u w : P2} (K : TriangleFrame p u w) (q : P2) :
    q - p = K.x q • (u - p) + K.y q • (w - p) := by
  let z := K.x q • (u - p) + K.y q • (w - p)
  have he : z + p = q := by
    apply K.injective
    refine Prod.ext ?_ ?_
    · change K.x (z +ᵥ p) = K.x q
      rw [AffineMap.map_vadd]
      dsimp [z]
      rw [map_add, map_smul, map_smul]
      change K.x q * K.x.linear (u -ᵥ p) + K.y q * K.x.linear (w -ᵥ p) + K.x p = _
      rw [AffineMap.linearMap_vsub, AffineMap.linearMap_vsub]
      simp only [show K.x p = 0 from congrArg Prod.fst K.at_p,
        show K.x u = 1 from congrArg Prod.fst K.at_u, show K.x w = 0 from congrArg Prod.fst K.at_w]
      change K.x q * (1 - 0) + K.y q * (0 - 0) + 0 = _
      ring
    · change K.y (z +ᵥ p) = K.y q
      rw [AffineMap.map_vadd]
      dsimp [z]
      rw [map_add, map_smul, map_smul]
      change K.x q * K.y.linear (u -ᵥ p) + K.y q * K.y.linear (w -ᵥ p) + K.y p = _
      rw [AffineMap.linearMap_vsub, AffineMap.linearMap_vsub]
      simp only [show K.y p = 0 from congrArg Prod.snd K.at_p,
        show K.y u = 0 from congrArg Prod.snd K.at_u, show K.y w = 1 from congrArg Prod.snd K.at_w]
      change K.x q * (0 - 0) + K.y q * (1 - 0) + 0 = _
      ring
  exact eq_sub_iff_add_eq.mpr he |>.symm

private lemma TriangleFrame.det_left {p u w : P2} (K : TriangleFrame p u w) (q : P2) :
    det2 (u - p) (q - p) = K.y q * det2 (u - p) (w - p) := by
  change detWith (u - p) (q - p) = _
  rw [K.reconstruct q, map_add, map_smul, map_smul]
  simp [detWith, det2_self, smul_eq_mul]

private lemma TriangleFrame.det_right {p u w : P2} (K : TriangleFrame p u w) (q : P2) :
    det2 (q - p) (w - p) = K.x q * det2 (u - p) (w - p) := by
  have he : det2 (q - p) (w - p) = -detWith (w - p) (q - p) :=
    det2_skew _ _
  rw [he, K.reconstruct q, map_add, map_smul, map_smul]
  simp only [detWith, LinearMap.coe_mk, AddHom.coe_mk, det2_self, smul_eq_mul,
    mul_zero, add_zero, det2_skew (u - p) (w - p), mul_neg, neg_neg]

private lemma TriangleFrame.no_ray_of_successor {V : Finset P2} {T : Finset (P2 × P2)}
    {p u w : P2} (K : TriangleFrame p u w) (hD : 0 < det2 (u - p) (w - p))
    (hT : NonCrossing V T) (hu : (p,u) ∈ T) (hw : (p,w) ∈ T)
    (hs : hT.toCombMap.sigma ⟨(p,u),hu⟩ = ⟨(p,w),hw⟩) :
    ∀ b, 0 < K.x b → 0 < K.y b → (p,b) ∉ T := by
  intro b hx hy hb
  have h₁ := (dartGap_lt_pi_iff_det (p,u) (p,b)
    (hT.mem_V _ hu).2.2 (hT.mem_V _ hb).2.2).mpr
      (by change 0 < det2 (u - p) (b - p); rw [K.det_left]; exact mul_pos hy hD)
  have h₂ := (dartGap_lt_pi_iff_det (p,b) (p,w)
    (hT.mem_V _ hb).2.2 (hT.mem_V _ hw).2.2).mpr
      (by change 0 < det2 (b - p) (w - p); rw [K.det_right]; exact mul_pos hx hD)
  have h := hT.sigma_minimizes_dartGap ⟨(p,u),hu⟩ ⟨(p,b),hb⟩ rfl
  rw [hs] at h
  change dartGap (p,u) (p,w) ≤ dartGap (p,u) (p,b) at h
  rw [dartGap_add _ (p,b) _ (by linarith)] at h
  linarith [(dartGap_bounds (p,b) (p,w)).1]

private lemma TriangleFrame.successor_of_no_ray {V : Finset P2} {T : Finset (P2 × P2)}
    {p u w : P2} (K : TriangleFrame p u w) (hD : 0 < det2 (u - p) (w - p))
    (hT : NonCrossing V T) (hu : (p,u) ∈ T) (hw : (p,w) ∈ T)
    (hno : ∀ b, 0 < K.x b → 0 < K.y b → (p,b) ∉ T) :
    hT.toCombMap.sigma ⟨(p,u),hu⟩ = ⟨(p,w),hw⟩ := by
  let d : {z // z ∈ T} := ⟨(p,u),hu⟩
  let e := hT.toCombMap.sigma d
  let b := e.1.2
  have hp : e.1.1 = p := hT.toCombMap.sigma_fst d
  have he : e.1 = (p,b) := Prod.ext hp rfl
  have hb : (p,b) ∈ T := he ▸ e.2
  have hmin := hT.sigma_minimizes_dartGap d ⟨(p,w),hw⟩ rfl
  change dartGap (p,u) e.1 ≤ dartGap (p,u) (p,w) at hmin
  rw [he] at hmin
  rcases hmin.eq_or_lt with heq | hlt
  · have hb' := hT.dartArg_inj hb hw (dartArg_eq_of_gap_eq heq)
    exact Subtype.ext (he.trans (congrArg (Prod.mk p) hb'))
  · have hg := (dartGap_lt_pi_iff_det (p,u) (p,w)
      (hT.mem_V _ hu).2.2 (hT.mem_V _ hw).2.2).mpr hD
    have hg' := dartGap_sub (p,u) (p,b) (p,w) hlt
    have h₁ := (dartGap_lt_pi_iff_det (p,u) (p,b)
      (hT.mem_V _ hu).2.2 (hT.mem_V _ hb).2.2).mp (hlt.trans hg)
    have h₂ := (dartGap_lt_pi_iff_det (p,b) (p,w)
      (hT.mem_V _ hb).2.2 (hT.mem_V _ hw).2.2).mp
        (by linarith [(dartGap_bounds (p,u) (p,b)).1])
    change 0 < det2 (u - p) (b - p) at h₁
    change 0 < det2 (b - p) (w - p) at h₂
    rw [K.det_left] at h₁
    rw [K.det_right] at h₂
    exact (hno b (pos_of_mul_pos_left h₂ hD.le) (pos_of_mul_pos_left h₁ hD.le) hb).elim

private noncomputable def TriangleFrame.rotate {p u w : P2} (K : TriangleFrame p u w) :
    TriangleFrame w p u := by
  let f := AffineMap.const ℝ P2 (1 : ℝ) - K.x - K.y
  have hf (a : P2) : f a = 1 - K.x a - K.y a := rfl
  refine ⟨f,K.x,?_,?_,?_,?_⟩
  · intro a b h
    have hh₁ : f a = f b := congrArg Prod.fst h
    have hh₂ : K.x a = K.x b := congrArg Prod.snd h
    rw [hf,hf] at hh₁
    exact K.injective (Prod.ext hh₂ (by change K.y a = K.y b; linarith))
  · rw [hf, show K.x w = 0 from congrArg Prod.fst K.at_w,
      show K.y w = 1 from congrArg Prod.snd K.at_w]
    norm_num
  · rw [hf, show K.x p = 0 from congrArg Prod.fst K.at_p,
      show K.y p = 0 from congrArg Prod.snd K.at_p]
    norm_num
  · rw [hf, show K.x u = 1 from congrArg Prod.fst K.at_u,
      show K.y u = 0 from congrArg Prod.snd K.at_u]
    norm_num

private lemma TriangleFrame.closed_vertices_rotate {V : Finset P2} {p u w : P2}
    (K : TriangleFrame p u w)
    (h : ∀ a ∈ V, 0 ≤ K.x a → 0 ≤ K.y a → K.height a ≤ 1 → a = p ∨ a = u ∨ a = w) :
    ∀ a ∈ V, 0 ≤ K.rotate.x a → 0 ≤ K.rotate.y a → K.rotate.height a ≤ 1 →
      a = w ∨ a = p ∨ a = u := by
  intro a ha hx hy hh
  change 0 ≤ 1 - K.x a - K.y a at hx
  change 0 ≤ K.x a at hy
  change 1 - K.x a - K.y a + K.x a ≤ 1 at hh
  rcases h a ha hy (by linarith) (by change K.x a + K.y a ≤ 1; linarith) with hp | hu | hw
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr hu)
  · exact Or.inl hw

private lemma TriangleFrame.no_ray_of_closed_vertices {V : Finset P2} {T : Finset (P2 × P2)}
    {p u w : P2} (K : TriangleFrame p u w)
    (hT : NonCrossing V T) (huw : (u,w) ∈ T)
    (h : ∀ a ∈ V, 0 ≤ K.x a → 0 ≤ K.y a → K.height a ≤ 1 → a = p ∨ a = u ∨ a = w) :
    ∀ b, 0 < K.x b → 0 < K.y b → (p,b) ∉ T := by
  intro b hx hy hb
  have xp : K.x p = 0 := congrArg Prod.fst K.at_p
  have yp : K.y p = 0 := congrArg Prod.snd K.at_p
  have xu : K.x u = 1 := congrArg Prod.fst K.at_u
  have yu : K.y u = 0 := congrArg Prod.snd K.at_u
  have xw : K.x w = 0 := congrArg Prod.fst K.at_w
  have yw : K.y w = 1 := congrArg Prod.snd K.at_w
  have hbV := (hT.mem_V _ hb).2.1
  have hh : 1 < K.height b := by
    by_contra! hle
    rcases h b hbV hx.le hy.le hle with he | he | he
    · exact (ne_of_gt hx) (he.symm ▸ xp)
    · exact (ne_of_gt hy) (he.symm ▸ yu)
    · exact (ne_of_gt hx) (he.symm ▸ xw)
  let t := (K.height b)⁻¹
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hh⟩
  let q := AffineMap.lineMap p b t
  have hqp : q ∈ openSegment ℝ p b := lineMap_mem_openSegment ℝ p b ht
  have hqx : K.x q = t * K.x b := by
    change K.x (AffineMap.lineMap p b t) = _
    rw [affine_lineMap_real, xp, mul_zero, zero_add]
  have hqy : K.y q = t * K.y b := by
    change K.y (AffineMap.lineMap p b t) = _
    rw [affine_lineMap_real, yp, mul_zero, zero_add]
  have hqh : K.x q + K.y q = 1 := by
    rw [hqx,hqy,← mul_add]
    change (K.height b)⁻¹ * K.height b = 1
    exact inv_mul_cancel₀ (by linarith)
  have hqy' : K.y q ∈ Set.Ioo (0 : ℝ) 1 := by
    have hpos := mul_pos ht.1 hx
    rw [← hqx] at hpos
    exact ⟨hqy ▸ mul_pos ht.1 hy, by linarith⟩
  have hquw : q ∈ openSegment ℝ u w := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨K.y q,hqy',K.injective (Prod.ext ?_ ?_)⟩
    · change K.x (AffineMap.lineMap u w (K.y q)) = K.x q
      rw [affine_lineMap_real,xu,xw]
      linarith
    · change K.y (AffineMap.lineMap u w (K.y q)) = K.y q
      rw [affine_lineMap_real,yu,yw]
      ring
  have hne : (p,b) ≠ (u,w) := fun he => by linarith [congrArg K.x (congrArg Prod.fst he)]
  have hrev : (p,b) ≠ (w,u) := fun he => by linarith [congrArg K.y (congrArg Prod.fst he)]
  exact Set.disjoint_left.mp (hT.edge_clear _ huw _ hb hne hrev) hquw hqp

private lemma CombMap.orbit_card_three_of_steps {V : Finset P2} {T : Finset (P2 × P2)}
    (M : CombMap V T) (hV : 3 ≤ V.card) (hc : GraphConnected V T)
    (d e f : {z // z ∈ T}) (hde : M.phi d = e) (hef : M.phi e = f) (hfd : M.phi f = d) :
    (orbitOf M.phi d).card = 3 := by
  have h₁ : d ≠ e := hde ▸ (M.phi_ne_self d).symm
  have h₂ : e ≠ f := hef ▸ (M.phi_ne_self e).symm
  have h₃ : d ≠ f := by
    intro he
    exact M.phi_two_ne hV hc d (hde.trans rfl ▸ hef.trans he.symm)
  have heq : orbitOf M.phi d = {d,e,f} := by
    ext a
    simp only [mem_orbitOf_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h | h | h <;> simp [h,hde,hef,hfd]
    · rintro (rfl | rfl | rfl)
      · exact Equiv.Perm.SameCycle.rfl
      · rw [← hde]
        exact Equiv.Perm.SameCycle.rfl.apply_right
      · rw [← hef, ← hde]
        exact Equiv.Perm.SameCycle.rfl.apply_right.apply_right
  rw [heq]
  simp [h₁,h₂,h₃]

/-- Every convex corner in a maximal straight-line drawing is part of a
triangle. The shortest-height obstruction forces the sector triangle to
be empty, after which all three angular successors are forced. -/
private theorem NonCrossing.small_corner_triangle {V : Finset P2} {T : Finset (P2 × P2)}
    (hT : NonCrossing V T) (hV : 3 ≤ V.card) (hc : GraphConnected V T)
    (hmax : ∀ T', NonCrossing V T' → T ⊆ T' → T' = T)
    (d : {z // z ∈ T}) (hneg : hT.toCombMap.cornerExcess d < 0) :
    (orbitOf hT.toCombMap.phi d).card = 3 := by
  let M := hT.toCombMap
  let e := M.phi d
  let u := d.1.1
  let p := d.1.2
  let w := e.1.2
  have he : e.1 = (p,w) := Prod.ext (M.phi_fst d) rfl
  have hd' : d.1 = (u,p) := rfl
  have hu : (p,u) ∈ T := M.symm _ d.2
  have hw : (p,w) ∈ T := he ▸ e.2
  have hD : 0 < det2 (u - p) (w - p) := (hT.cornerExcess_neg_iff_det d).mp hneg
  let K := triangleFrame hD.ne'
  have hs : M.sigma ⟨(p,u),hu⟩ = ⟨(p,w),hw⟩ :=
    show e = ⟨(p,w),hw⟩ from Subtype.ext he
  have hno := K.no_ray_of_successor hD hT hu hw hs
  have hvert := K.no_low_vertex hT hmax hu hw hno
  have huw := K.base_edge hT hmax hu hw hno hvert
  have hclosed (a : P2) (ha : a ∈ V) (hx : 0 ≤ K.x a) (hy : 0 ≤ K.y a)
      (hh : K.height a ≤ 1) : a = p ∨ a = u ∨ a = w := by
    have haxis : K.x a = 0 ∨ K.y a = 0 := by
      rcases hx.eq_or_lt with heq | hlt
      · exact Or.inl heq.symm
      · exact Or.inr (le_antisymm (le_of_not_gt (fun h => hvert a ha hlt h hh)) hy)
    rcases K.axis_classify hx hy hh haxis with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hT.vertex_clear _ hu _ ha h).elim
    · exact (hT.vertex_clear _ hw _ ha h).elim
  have hD₁ : 0 < det2 (p - w) (u - w) := by
    convert hD using 1
    simp only [det2, PiLp.sub_apply]
    ring
  have hD₂ : 0 < det2 (w - u) (p - u) := by
    convert hD using 1
    simp only [det2, PiLp.sub_apply]
    ring
  have hwp := M.symm _ hw
  have hwu := M.symm _ huw
  have hpu := hu
  have hup : (u,p) ∈ T := hd' ▸ d.2
  have hclosed₁ := K.closed_vertices_rotate hclosed
  have hclosed₂ := K.rotate.closed_vertices_rotate hclosed₁
  have hs₁ := K.rotate.successor_of_no_ray hD₁ hT hwp hwu
    (K.rotate.no_ray_of_closed_vertices hT hpu hclosed₁)
  have hs₂ := K.rotate.rotate.successor_of_no_ray hD₂ hT huw hup
    (K.rotate.rotate.no_ray_of_closed_vertices hT hwp hclosed₂)
  let f : {z // z ∈ T} := ⟨(w,u),hwu⟩
  have hαe : M.alpha e = ⟨(w,p),hwp⟩ := by
    apply Subtype.ext
    exact Prod.ext rfl (M.phi_fst d)
  have hef : M.phi e = f := by
    change M.sigma (M.alpha e) = f
    rw [hαe]
    exact hs₁
  have hfd : M.phi f = d := by
    change M.sigma ⟨(u,w),huw⟩ = d
    exact hs₂.trans (Subtype.ext hd'.symm)
  exact M.orbit_card_three_of_steps hV hc d e f rfl hef hfd

/-- Euler equality for the contact drawing follows from the convex corners
of its maximal straight-line extension. -/
lemma contact_euler_input : ContactEulerInput := by
  intro C hsep hC hconn
  let G := contactDarts C
  let hG := contactDarts_nonCrossing hsep
  by_cases hsparse : G.card + 2 ≤ 2 * C.card
  · have hupper : 2 * C.card + 2 * orbitCount hG.toCombMap.phi ≤ G.card + 4 :=
      hG.toCombMap.euler_le_two hC hconn
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hC
    have hex : ∃ z, z ∈ G := by
      rcases Relation.ReflTransGen.cases_head (hconn a ha b hb) with h | ⟨w, hw, _⟩
      · exact (hab h).elim
      · exact ⟨(a, w), hw⟩
    obtain ⟨z, hz⟩ := hex
    have hpos : 0 < orbitCount hG.toCombMap.phi := by
      rw [orbitCount_eq_card_orbitsOf]
      exact Finset.card_pos.mpr ⟨_, (mem_orbitsOf_iff _).mpr ⟨⟨z, hz⟩, rfl⟩⟩
    change 2 * C.card + 2 * orbitCount hG.toCombMap.phi = G.card + 4
    omega
  · obtain ⟨T, hT, hGT, hmax⟩ := hG.exists_maximal_extension
    have hcT : GraphConnected C T := fun a ha b hb =>
      Relation.ReflTransGen.mono (fun _ _ h => hGT h) a b (hconn a ha b hb)
    have h₃ : 3 ≤ G.card := by omega
    have hC₃ := hG.toCombMap.three_le_vertices_of_three_le_darts hC h₃
    have hsmall : ∀ F ∈ orbitsOf hT.toCombMap.phi,
        (∃ d ∈ F, hT.toCombMap.cornerExcess d < 0) → F.card = 3 := by
      intro F hF ⟨d,hd,hneg⟩
      obtain ⟨e, rfl⟩ := (mem_orbitsOf_iff _).mp hF
      rw [(orbitOf_eq_iff _).mpr ((mem_orbitOf_iff _).mp hd)]
      exact hT.small_corner_triangle hC₃ hcT hmax d hneg
    obtain ⟨O, hO, hout, hin, _, _⟩ := hT.faces_of_small_corners hC₃ hcT hsmall
    exact hG.restrict_euler_eq hT hGT hC hconn
      (hT.euler_eq_of_triangular_faces hC hcT O hO hout hin)

private noncomputable def CombMap.orbitVertex {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) (n : ℕ) : P2 :=
  ((M.phi ^ n) d).1.1

set_option maxHeartbeats 1000000 in
private lemma orbit_period {α : Type*} [Fintype α] (φ : Equiv.Perm α)
    (d : α) (hd : φ d ≠ d) :
    (φ ^ (orbitOf φ d).card) d = d := by
  let : DecidableRel φ.SameCycle := φ.instDecidableRelSameCycle
  have hsupport : (φ.cycleOf d).support = orbitOf φ d := by
    ext a
    exact (Equiv.Perm.mem_support_cycleOf_iff' (f := φ) (x := d) (y := a) hd).trans
      (mem_orbitOf_iff φ).symm
  have hper := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply φ (orbitOf φ d).card d
  rw [hsupport, Nat.mod_self, pow_zero] at hper
  exact hper.symm

private lemma CombMap.orbitVertex_period {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) (n : ℕ) :
    M.orbitVertex d (n + (orbitOf M.phi d).card) = M.orbitVertex d n := by
  unfold CombMap.orbitVertex
  rw [pow_add, Equiv.Perm.mul_apply, orbit_period _ _ (M.phi_ne_self d)]

private lemma CombMap.orbitVertex_mem {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d : {z // z ∈ E}) (n : ℕ) : M.orbitVertex d n ∈ V :=
  (M.mem_V _ ((M.phi ^ n) d).2).1

private lemma contact_orbitVertex_unit {C : Finset P2}
    (M : CombMap C (contactDarts C)) (d : {z // z ∈ contactDarts C}) (n : ℕ) :
    dist (M.orbitVertex d n) (M.orbitVertex d (n + 1)) = 1 := by
  simp only [CombMap.orbitVertex, pow_succ', Equiv.Perm.mul_apply, M.phi_fst]
  exact (mem_contactDarts.mp ((M.phi ^ n) d).2).2.2

private lemma contact_orbitVertex_dist_le {C : Finset P2}
    (M : CombMap C (contactDarts C)) (d : {z // z ∈ contactDarts C}) (n k : ℕ) :
    dist (M.orbitVertex d n) (M.orbitVertex d (n + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.add_succ]
    exact (dist_triangle _ (M.orbitVertex d (n + k)) _).trans
      (add_le_add ih (contact_orbitVertex_unit M d (n + k)).le)

private lemma contact_orbitVertex_diameter {C : Finset P2}
    (M : CombMap C (contactDarts C)) (d : {z // z ∈ contactDarts C})
    (i j : Fin (orbitOf M.phi d).card) :
    2 * dist (M.orbitVertex d i) (M.orbitVertex d j) ≤ (orbitOf M.phi d).card := by
  let L := (orbitOf M.phi d).card
  have h (a b : Fin L) (hab : a.val ≤ b.val) :
      2 * dist (M.orbitVertex d a) (M.orbitVertex d b) ≤ L := by
    have h₁ := contact_orbitVertex_dist_le M d a (b.val - a.val)
    have h₂ := contact_orbitVertex_dist_le M d b (a.val + L - b.val)
    rw [Nat.add_sub_of_le hab] at h₁
    rw [Nat.add_sub_of_le (show b.val ≤ a.val + L by omega),
      M.orbitVertex_period d a, dist_comm] at h₂
    have hs : (b.val - a.val) + (a.val + L - b.val) = L := by omega
    have hs' : ((b.val - a.val : ℕ) : ℝ) + ((a.val + L - b.val : ℕ) : ℝ) = L := by
      exact_mod_cast hs
    linarith
  rcases le_total i.val j.val with hle | hle
  · exact h i j hle
  · rw [dist_comm]
    exact h j i hle

private noncomputable def markedSteps {b L : ℕ} (ix : Fin b → Fin L) (i : Fin b) : ℕ :=
  (ix (finRotate b i)).val + (if (finRotate b i).val = 0 then L else 0) - (ix i).val

private lemma markedSteps_lt {b L : ℕ} (ix : Fin b → Fin L) (hs : StrictMono ix) (i : Fin b) :
    (ix i).val < (ix (finRotate b i)).val + (if (finRotate b i).val = 0 then L else 0) := by
  cases b with
  | zero => exact Fin.elim0 i
  | succ b =>
    by_cases h : i = Fin.last b
    · have hzero : (finRotate (b + 1) i).val = 0 := by simp [h]
      rw [if_pos hzero]
      exact (ix i).isLt.trans_le (Nat.le_add_left _ _)
    · have hj : (finRotate (b + 1) i).val = i.val + 1 := coe_finRotate_of_ne_last h
      rw [if_neg (by omega), add_zero]
      exact hs (show i < finRotate (b + 1) i by change i.val < _; omega)

private lemma markedSteps_pos {b L : ℕ} (ix : Fin b → Fin L) (hs : StrictMono ix) (i : Fin b) :
    1 ≤ markedSteps ix i := by
  have ht := markedSteps_lt ix hs i
  unfold markedSteps
  omega

private lemma markedSteps_add {b L : ℕ} (ix : Fin b → Fin L) (hs : StrictMono ix) (i : Fin b) :
    (ix i).val + markedSteps ix i =
      (ix (finRotate b i)).val + (if (finRotate b i).val = 0 then L else 0) :=
  Nat.add_sub_of_le (markedSteps_lt ix hs i).le

private lemma markedSteps_sum {b L : ℕ} (hb : 0 < b) (ix : Fin b → Fin L) (hs : StrictMono ix) :
    ∑ i, markedSteps ix i = L := by
  let z : Fin b := ⟨0,hb⟩
  have hwrap : ∑ i : Fin b, (if (finRotate b i).val = 0 then L else 0) = L := by
    calc
      _ = ∑ i : Fin b, (if i.val = 0 then L else 0) :=
        Equiv.sum_comp (finRotate b) fun i => if i.val = 0 then L else 0
      _ = ∑ i : Fin b, (if i = z then L else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        exact if_congr (show i.val = 0 ↔ i = z from ⟨fun h => Fin.ext (show i.val = z.val from h), fun h => congrArg Fin.val h⟩) rfl rfl
      _ = L := by simp
  have hadd := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin b))) =>
    markedSteps_add ix hs i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hwrap,
    Equiv.sum_comp (finRotate b) (fun i => (ix i).val)] at hadd
  omega

private lemma markedSteps_endpoint {C : Finset P2} (M : CombMap C (contactDarts C))
    (d : {z // z ∈ contactDarts C}) {b : ℕ}
    (ix : Fin b → Fin (orbitOf M.phi d).card) (hs : StrictMono ix) (i : Fin b) :
    M.orbitVertex d ((ix i).val + markedSteps ix i) = M.orbitVertex d (ix (finRotate b i)) := by
  rw [markedSteps_add ix hs i]
  split_ifs
  · exact M.orbitVertex_period d _
  · rw [add_zero]

private lemma asComplex_norm (u : P2) : ‖asComplex u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    Fin.sum_univ_two, Complex.normSq_apply]
  rfl

private lemma chord_gap_trig (a b c : P2) (h : dartGap (a,b) (b,c) ≤ π) :
    |det2 (b - a) (c - b)| = Real.sin (dartGap (a,b) (b,c)) * ‖b - a‖ * ‖c - b‖ ∧
    ⟪b - a, c - b⟫_ℝ = Real.cos (dartGap (a,b) (b,c)) * ‖b - a‖ * ‖c - b‖ := by
  let u := b - a
  let v := c - b
  let x := asComplex u
  let y := asComplex v
  let θ := dartGap (a,b) (b,c)
  have hθ : θ = y.arg - x.arg + (if y.arg ≤ x.arg then 2 * π else 0) := rfl
  have hs : Real.sin θ = Real.sin (y.arg - x.arg) := by
    rw [hθ]
    split_ifs <;> simp only [Real.sin_add_two_pi, add_zero]
  have hc : Real.cos θ = Real.cos (y.arg - x.arg) := by
    rw [hθ]
    split_ifs <;> simp only [Real.cos_add_two_pi, add_zero]
  have hs₀ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (dartGap_bounds (a,b) (b,c)).1.le h
  have hdet : det2 u v = Real.sin θ * ‖u‖ * ‖v‖ := by
    change x.re * y.im - x.im * y.re = _
    rw [hs, Real.sin_sub, ← asComplex_norm u, ← asComplex_norm v]
    change _ = _ * ‖x‖ * ‖y‖
    rw [← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x,
      ← Complex.norm_mul_cos_arg y, ← Complex.norm_mul_sin_arg y]
    ring
  change |det2 u v| = Real.sin θ * ‖u‖ * ‖v‖ ∧
    ⟪u, v⟫_ℝ = Real.cos θ * ‖u‖ * ‖v‖
  refine ⟨by rw [hdet, abs_of_nonneg (by positivity)], ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two, hc, Real.cos_sub,
    ← asComplex_norm u, ← asComplex_norm v]
  simp only [RCLike.inner_apply]
  change y.re * x.re + y.im * x.im = _ * ‖x‖ * ‖y‖
  rw [← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_sin_arg x,
    ← Complex.norm_mul_cos_arg y, ← Complex.norm_mul_sin_arg y]
  ring

/-- Reading marks in increasing orbit order gives the perimeter lengths
and unit walks. The angular hypotheses refer only to the chords of the marks. -/
private noncomputable def outerBoundaryData_of_markedOrbit {C B : Finset P2}
    (M : CombMap C (contactDarts C)) (d : {z // z ∈ contactDarts C}) (hb : 2 ≤ B.card)
    (ix : Fin B.card → Fin (orbitOf M.phi d).card) (hix : StrictMono ix)
    (p : Fin B.card ≃ B)
    (hp : ∀ i, M.orbitVertex d (ix i) = (p i).1)
    (τ : Fin B.card → ℝ) (hpos : ∀ i, 0 < τ i) (hsum : ∑ i, τ i = 2 * π)
    (hturn : ∀ i,
      let u := (p (finRotate B.card i)).1 - (p i).1
      let v := (p (finRotate B.card (finRotate B.card i))).1 - (p (finRotate B.card i)).1
      |det2 u v| = Real.sin (τ i) * ‖u‖ * ‖v‖ ∧
        ⟪u, v⟫_ℝ = Real.cos (τ i) * ‖u‖ * ‖v‖) :
    OuterBoundaryData C B (orbitOf M.phi d).card := by
  have hrot (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
    cases n with
    | zero => omega
    | succ n =>
      intro he
      have hh := congrArg Fin.val he
      rw [coe_finRotate] at hh
      split_ifs at hh with hl
      · have hv : i.val = n := by simp [hl]
        omega
      · omega
  have hrotate := hrot B.card hb
  refine ⟨fun i => (p i).1, fun i => (p i).2, markedSteps ix, markedSteps_pos ix hix,
    markedSteps_sum (by omega) ix hix, τ, hpos, hsum, ?_, ?_, ?_, hturn⟩
  · intro a ha b hb
    let i := p.symm ⟨a,ha⟩
    let j := p.symm ⟨b,hb⟩
    have hai : M.orbitVertex d (ix i) = a := by rw [hp i]; exact congrArg Subtype.val (p.apply_symm_apply ⟨a,ha⟩)
    have hbj : M.orbitVertex d (ix j) = b := by rw [hp j]; exact congrArg Subtype.val (p.apply_symm_apply ⟨b,hb⟩)
    simpa only [hai,hbj] using contact_orbitVertex_diameter M d (ix i) (ix j)
  · intro i j m
    let k : Fin (m + 1) := ⟨markedSteps ix i, by
      have hh := markedSteps_pos ix hix j
      dsimp [m]
      omega⟩
    let w (a : Fin (m + 1)) := M.orbitVertex d ((ix i).val + a.val)
    have hmidindex := markedSteps_add ix hix i
    have hmid : w k = (p j).1 := (markedSteps_endpoint M d ix hix i).trans (hp j)
    have hend : w ⟨m, Nat.lt_succ_self m⟩ = (p (finRotate B.card j)).1 := by
      change M.orbitVertex d ((ix i).val + (markedSteps ix i + markedSteps ix j)) = _
      rw [← Nat.add_assoc, hmidindex]
      change M.orbitVertex d (((ix j).val + (if j.val = 0 then (orbitOf M.phi d).card else 0)) +
        markedSteps ix j) = _
      rw [Nat.add_right_comm]
      split_ifs
      · rw [M.orbitVertex_period]
        exact (markedSteps_endpoint M d ix hix j).trans (hp _)
      · rw [add_zero]
        exact (markedSteps_endpoint M d ix hix j).trans (hp _)
    refine ⟨k,w,markedSteps_pos ix hix i, ?_, fun l => M.orbitVertex_mem d _, ?_,
      ?_, hmid, hend⟩
    · have hpos := markedSteps_pos ix hix j
      dsimp [k,m]
      omega
    · intro l
      change dist (M.orbitVertex d ((ix i).val + l.val))
        (M.orbitVertex d ((ix i).val + (l.val + 1))) = 1
      rw [← Nat.add_assoc]
      exact contact_orbitVertex_unit M d _
    · change M.orbitVertex d ((ix i).val + 0) = _
      rw [add_zero]
      exact hp i
  · intro i
    exact ⟨sub_ne_zero.mpr (fun he => hrotate i (p.injective (Subtype.ext he))),
      sub_ne_zero.mpr (fun he => hrotate _ (p.injective (Subtype.ext he)))⟩

private lemma dartGap_add_reverse {a b : P2 × P2} (h : dartArg a ≠ dartArg b) :
    dartGap a b + dartGap b a = 2 * π := by
  unfold dartGap
  rcases h.lt_or_gt with h | h
  · rw [if_neg h.not_ge, if_pos h.le]
    ring
  · rw [if_pos h.le, if_neg h.not_ge]
    ring

/-- At every strictly exposed vertex the incoming dart opposite the
last ray in the supporting half-plane has a gap larger than π. -/
private lemma NonCrossing.pos_corner_at_exposed {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 2 ≤ V.card) (hc : GraphConnected V E)
    {p : P2} (hp : p ∈ V) (n : P2) (hn : ∀ x ∈ V, x ≠ p → ⟪x - p, n⟫_ℝ < 0) :
    ∃ d : {z // z ∈ E}, d.1.2 = p ∧ 0 < hE.toCombMap.cornerExcess d := by
  let M := hE.toCombMap
  let S := Finset.univ.filter fun d : {z // z ∈ E} => d.1.1 = p
  have hS : S.Nonempty := by
    have hne : (V.erase p).Nonempty := Finset.card_pos.mp (by
      have hh := Finset.card_erase_add_one hp
      omega)
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hqp,hqV⟩ := Finset.mem_erase.mp hq
    rcases Relation.ReflTransGen.cases_head (hc p hp q hqV) with h | ⟨a,ha,_⟩
    · exact (hqp h.symm).elim
    · exact ⟨⟨(p,a),ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let t : P2 := WithLp.toLp 2 (fun i => if i = 0 then -n 1 else n 0)
  let a := (p,p + t)
  have ht₀ : t 0 = -n 1 := by simp [t]
  have ht₁ : t 1 = n 0 := by simp [t]
  have hdet (d : {z // z ∈ E}) (hd : d ∈ S) : 0 < det2 t (d.1.2 - d.1.1) := by
    have hsrc := (Finset.mem_filter.mp hd).2
    have hm := hE.mem_V _ d.2
    have hs := hn d.1.2 hm.2.1 (hsrc ▸ hm.2.2.symm)
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hs
    simp only [RCLike.inner_apply] at hs
    change n 0 * (d.1.2 - p) 0 + n 1 * (d.1.2 - p) 1 < 0 at hs
    rw [hsrc]
    unfold det2
    rw [ht₀, ht₁]
    nlinarith
  have hane : a.1 ≠ a.2 := by
    intro he
    have ht : t = 0 := by
      change p = p + t at he
      exact add_left_cancel (he.symm.trans (add_zero p).symm)
    obtain ⟨d,hd⟩ := hS
    have hh := hdet d hd
    rw [ht] at hh
    simp [det2] at hh
  have hgap (d : {z // z ∈ E}) (hd : d ∈ S) : dartGap a d.1 < π := by
    apply (dartGap_lt_pi_iff_det _ _ hane (hE.mem_V _ d.2).2.2).mpr
    change 0 < det2 (p + t - p) (d.1.2 - d.1.1)
    rw [add_sub_cancel_left]
    exact hdet d hd
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S (fun z => dartGap a z.1) hS
  have hep := (Finset.mem_filter.mp he).2
  let f := M.sigma e
  have hfp : f.1.1 = p := (M.sigma_fst e).trans hep
  have hf : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfp⟩
  have hsep : π < dartGap e.1 f.1 := by
    rcases (hmax f hf).eq_or_lt with heq | hlt
    · have harg := dartArg_eq_of_gap_eq heq
      simp [dartGap,harg,pi_pos]
    · have hne : dartArg e.1 ≠ dartArg f.1 := by
        intro heq
        unfold dartGap at hlt
        rw [heq] at hlt
        exact (lt_irrefl _ hlt)
      have hadd := dartGap_add_reverse hne
      have hsub := dartGap_sub a f.1 e.1 hlt
      linarith [hgap e he, (dartGap_bounds a f.1).1]
  let d := M.alpha e
  have hr : M.alpha d = e := rfl
  have hn' := hE.cornerExcess_eq_gap d
  change M.cornerExcess d = dartGap (M.alpha d).1 (M.phi d).1 - π at hn'
  have hφ : M.phi d = f := by
    change M.sigma (M.alpha d) = f
    rw [hr]
  rw [hr,hφ] at hn'
  exact ⟨d,hep,by change 0 < M.cornerExcess d; linarith⟩

private theorem maximal_exposed_vertices_one_orbit {V : Finset P2} {E : Finset (P2 × P2)}
    (hE : NonCrossing V E) (hV : 3 ≤ V.card) (hc : GraphConnected V E)
    (hmax : ∀ T', NonCrossing V T' → E ⊆ T' → T' = E) :
    ∃ O ∈ orbitsOf hE.toCombMap.phi,
      (2 * V.card + 2 * orbitCount hE.toCombMap.phi = E.card + 4) ∧
      ∀ p ∈ V, (∃ n : P2, ∀ x ∈ V, x ≠ p → ⟪x - p, n⟫_ℝ < 0) →
        ∃ d ∈ O, d.1.1 = p := by
  let M := hE.toCombMap
  have hsmall : ∀ F ∈ orbitsOf M.phi, (∃ d ∈ F, M.cornerExcess d < 0) → F.card = 3 := by
    intro F hF ⟨d,hd,hneg⟩
    obtain ⟨e,rfl⟩ := (mem_orbitsOf_iff M.phi).mp hF
    rw [(orbitOf_eq_iff M.phi).mpr ((mem_orbitOf_iff M.phi).mp hd)]
    exact hE.small_corner_triangle hV hc hmax d hneg
  obtain ⟨O,hO,hout,hin,_,hpos⟩ := hE.faces_of_small_corners hV hc hsmall
  have he := hE.euler_eq_of_triangular_faces (by omega) hc O hO hout hin
  refine ⟨O,hO,he,?_⟩
  intro p hp ⟨n,hs⟩
  obtain ⟨d,hd,hd'⟩ := hE.pos_corner_at_exposed (by omega) hc hp n hs
  have hdO := hpos d hd'
  obtain ⟨e,rfl⟩ := (mem_orbitsOf_iff M.phi).mp hO
  refine ⟨M.phi d, ?_, (M.phi_fst d).trans hd⟩
  rw [mem_orbitOf_iff, Equiv.Perm.sameCycle_apply_right]
  exact (mem_orbitOf_iff M.phi).mp hdO

private theorem contact_exposed_vertices_one_orbit {C B : Finset P2}
    (hsep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q) (hC : 3 ≤ C.card)
    (hc : GraphConnected C (contactDarts C)) (hBC : B ⊆ C)
    (hs : ∀ p ∈ B, ∃ n : P2, ∀ x ∈ C, x ≠ p → ⟪x - p, n⟫_ℝ < 0) :
    let M := (contactDarts_nonCrossing hsep).toCombMap
    ∃ O ∈ orbitsOf M.phi, ∀ p ∈ B, ∃ d ∈ O, d.1.1 = p := by
  intro M
  let G := contactDarts C
  let hG := contactDarts_nonCrossing hsep
  obtain ⟨T,hT,hGT,hmax⟩ := hG.exists_maximal_extension
  have hcT : GraphConnected C T := fun a ha b hb =>
    Relation.ReflTransGen.mono (fun _ _ h => hGT h) a b (hc a ha b hb)
  obtain ⟨O,hO,he,houtside⟩ := maximal_exposed_vertices_one_orbit hT hC hcT hmax
  obtain ⟨O',hO',hcover⟩ := (hG.restrict_euler_eq_and_orbit_cover hT hGT
    (by omega) hc he).2 O hO
  refine ⟨O',hO',?_⟩
  intro p hp
  obtain ⟨a,ha,ha'⟩ := houtside p (hBC hp) (hs p hp)
  obtain ⟨b,hb,hb'⟩ := hcover _ ha
  exact ⟨b,hb,hb'.trans ha'⟩

private lemma CombMap.orbitVertex_position {V : Finset P2} {E : Finset (P2 × P2)}
    (M : CombMap V E) (d a : {z // z ∈ E}) (ha : a ∈ orbitOf M.phi d) :
    ∃ i : Fin (orbitOf M.phi d).card, M.orbitVertex d i = a.1.1 := by
  obtain ⟨n,hn⟩ := ((mem_orbitOf_iff M.phi).mp ha).exists_nat_pow_eq
  let L := (orbitOf M.phi d).card
  have hL : 0 < L := Finset.card_pos.mpr
    ⟨d,(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl⟩
  have hp (k : ℕ) : M.orbitVertex d (k % L) = M.orbitVertex d k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < L
      · rw [Nat.mod_eq_of_lt hk]
      · have hk' : L ≤ k := by omega
        have hkl : k - L < k := by omega
        have hsum : k - L + L = k := Nat.sub_add_cancel hk'
        have hh := M.orbitVertex_period d (k - L)
        change M.orbitVertex d (k - L + L) = _ at hh
        rw [hsum] at hh
        have hmod : (k - L) % L = k % L := calc
          _ = (k - L + L) % L := by simp
          _ = k % L := congrArg (fun m => m % L) hsum
        rw [hh, ← ih (k - L) hkl, hmod]
  refine ⟨⟨n % L,Nat.mod_lt _ hL⟩, ?_⟩
  change M.orbitVertex d (n % L) = _
  rw [hp]
  exact congrArg (fun z : {z // z ∈ E} => z.1.1) hn

private theorem contact_markedOrbit_positions {C B : Finset P2}
    (M : CombMap C (contactDarts C)) (d : {z // z ∈ contactDarts C})
    (hcover : ∀ p ∈ B, ∃ a ∈ orbitOf M.phi d, a.1.1 = p) :
    ∃ ix : Fin B.card → Fin (orbitOf M.phi d).card, StrictMono ix ∧
      ∃ p : Fin B.card ≃ B, ∀ i, M.orbitVertex d (ix i) = (p i).1 := by
  classical
  have hex (p : B) : ∃ i : Fin (orbitOf M.phi d).card, M.orbitVertex d i = p.1 := by
    obtain ⟨a,ha,ha'⟩ := hcover p.1 p.2
    obtain ⟨i,hi⟩ := M.orbitVertex_position d a ha
    exact ⟨i,hi.trans ha'⟩
  choose ix hix using hex
  have hinj : Function.Injective ix := by
    intro a b hab
    apply Subtype.ext
    rw [← hix a, ← hix b, hab]
  let S := Finset.univ.image ix
  have hS : S.card = B.card := by
    simp [S, Finset.card_image_of_injective _ hinj]
  let e : B ≃ S := Equiv.ofBijective
    (fun p => ⟨ix p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩) (by
      constructor
      · intro a b h
        exact hinj (congrArg Subtype.val h)
      · intro a
        obtain ⟨b,_,h⟩ := Finset.mem_image.mp a.2
        exact ⟨b,Subtype.ext h⟩)
  let f := S.orderIsoOfFin hS
  refine ⟨fun i => (f i).1, f.strictMono, f.toEquiv.trans e.symm, ?_⟩
  intro i
  have he := congrArg Subtype.val (e.apply_symm_apply (f i))
  change ix (e.symm (f i)) = (f i).1 at he
  change M.orbitVertex d (f i).1 = (e.symm (f i)).1
  rw [← he]
  exact hix _

/-- Construction of the enclosing polygon and marked supporting rays. -/
private lemma det2_mul_det2 (a b u v : P2) :
    det2 a b * det2 u v = ⟪a, u⟫_ℝ * ⟪b, v⟫_ℝ - ⟪a, v⟫_ℝ * ⟪b, u⟫_ℝ := by
  simp [det2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma asComplex_normSq (u : P2) : Complex.normSq (asComplex u) = ‖u‖ ^ 2 := by
  rw [Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
  simp [asComplex, Fin.sum_univ_two, pow_two]

private lemma norm_asComplex (u : P2) : ‖asComplex u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, asComplex_normSq]

private lemma asComplex_div_re (u v : P2) :
    (asComplex v / asComplex u).re = ⟪u, v⟫_ℝ / ‖u‖ ^ 2 := by
  rw [Complex.div_re, asComplex_normSq]
  simp [asComplex, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma asComplex_div_im (u v : P2) :
    (asComplex v / asComplex u).im = det2 u v / ‖u‖ ^ 2 := by
  rw [Complex.div_im, asComplex_normSq]
  simp [asComplex, det2]
  ring

private lemma det2_eq_sin_mul_norms {u v : P2} (hu : u ≠ 0) (hv : v ≠ 0) :
    det2 u v = Real.sin (asComplex v / asComplex u).arg * ‖u‖ * ‖v‖ := by
  have hzu : asComplex u ≠ 0 := asComplex_ne_zero hu
  have hzv : asComplex v ≠ 0 := asComplex_ne_zero hv
  have hdiv : asComplex v / asComplex u ≠ 0 := div_ne_zero hzv hzu
  have hsin := Complex.sin_arg (asComplex v / asComplex u)
  rw [asComplex_div_im, norm_div, norm_asComplex, norm_asComplex] at hsin
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [hsin]
  field_simp [hnu, hnv]

private lemma inner_eq_cos_mul_norms {u v : P2} (hu : u ≠ 0) (hv : v ≠ 0) :
    ⟪u, v⟫_ℝ = Real.cos (asComplex v / asComplex u).arg * ‖u‖ * ‖v‖ := by
  have hzu : asComplex u ≠ 0 := asComplex_ne_zero hu
  have hzv : asComplex v ≠ 0 := asComplex_ne_zero hv
  have hcos := Complex.cos_arg (div_ne_zero hzv hzu)
  rw [asComplex_div_re, norm_div, norm_asComplex, norm_asComplex] at hcos
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [hcos]
  field_simp [hnu, hnv]

private lemma arg_pos_of_det2_pos {u v : P2} (h : 0 < det2 u v) :
    0 < (asComplex v / asComplex u).arg ∧ (asComplex v / asComplex u).arg < π := by
  have hu : u ≠ 0 := by intro h0; subst h0; simp [det2] at h
  have hv : v ≠ 0 := by intro h0; subst h0; simp [det2] at h
  let z := asComplex v / asComplex u
  have hz : z ≠ 0 := div_ne_zero (asComplex_ne_zero hv) (asComplex_ne_zero hu)
  have him : 0 < z.im := by
    dsimp [z]; rw [asComplex_div_im]; exact div_pos h (sq_pos_of_pos (norm_pos_iff.mpr hu))
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]; exact div_pos him (norm_pos_iff.mpr hz)
  have hlo := Complex.neg_pi_lt_arg z
  have hhi := Complex.arg_le_pi z
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hns : Real.sin z.arg ≤ 0 := by
      have : 0 ≤ Real.sin (-z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    linarith
  · refine lt_of_le_of_ne hhi ?_
    intro hpi; rw [hpi, Real.sin_pi] at hsin; linarith

private lemma det2_unit_eq_sin_sub {α β : P2} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    det2 α β = Real.sin ((asComplex β).arg - (asComplex α).arg) := by
  have hα0 : asComplex α ≠ 0 := asComplex_ne_zero (by intro h; simp [h] at hα)
  have hβ0 : asComplex β ≠ 0 := asComplex_ne_zero (by intro h; simp [h] at hβ)
  have hαc : α 0 = Real.cos (asComplex α).arg := by
    have := Complex.cos_arg hα0; rw [norm_asComplex, hα, div_one] at this; exact this.symm
  have hαs : α 1 = Real.sin (asComplex α).arg := by
    have := Complex.sin_arg (asComplex α); rw [norm_asComplex, hα, div_one] at this; exact this.symm
  have hβc : β 0 = Real.cos (asComplex β).arg := by
    have := Complex.cos_arg hβ0; rw [norm_asComplex, hβ, div_one] at this; exact this.symm
  have hβs : β 1 = Real.sin (asComplex β).arg := by
    have := Complex.sin_arg (asComplex β); rw [norm_asComplex, hβ, div_one] at this; exact this.symm
  rw [det2, hαc, hαs, hβc, hβs, Real.sin_sub]
  ring

private lemma det2_pos_of_exposed_triple_core {a b c α β γ : P2}
    (hab_α : ⟪b - a, α⟫_ℝ < 0) (hac_α : ⟪c - a, α⟫_ℝ < 0)
    (hba_β : ⟪a - b, β⟫_ℝ < 0) (hbc_β : ⟪c - b, β⟫_ℝ < 0)
    (hca_γ : ⟪a - c, γ⟫_ℝ < 0) (hcb_γ : ⟪b - c, γ⟫_ℝ < 0)
    (hαβ : 0 < det2 α β) (hβγ : 0 < det2 β γ) :
    0 < det2 (b - a) (c - b) := by
  have h1 : ⟪α, b - a⟫_ℝ < 0 := by rwa [real_inner_comm]
  have h2 : 0 < ⟪β, b - a⟫_ℝ := by
    rw [real_inner_comm, show b - a = -(a - b) by abel, inner_neg_left]; linarith
  have h3 : ⟪β, c - b⟫_ℝ < 0 := by rwa [real_inner_comm]
  have h4 : 0 < ⟪γ, c - b⟫_ℝ := by
    rw [real_inner_comm, show c - b = -(b - c) by abel, inner_neg_left]; linarith
  have h5 : ⟪α, c - a⟫_ℝ < 0 := by rwa [real_inner_comm]
  have h6 : 0 < ⟪γ, c - a⟫_ℝ := by
    rw [real_inner_comm, show c - a = -(a - c) by abel, inner_neg_left]; linarith
  by_cases hγba : 0 ≤ ⟪γ, b - a⟫_ℝ
  · have hm := det2_mul_det2 β γ (b - a) (c - b)
    have hpos : 0 < det2 β γ * det2 (b - a) (c - b) := by nlinarith
    exact pos_of_mul_pos_right hpos hβγ.le
  · push Not at hγba
    by_cases hαcb : ⟪α, c - b⟫_ℝ ≤ 0
    · have hm := det2_mul_det2 α β (b - a) (c - b)
      have hpos : 0 < det2 α β * det2 (b - a) (c - b) := by nlinarith
      exact pos_of_mul_pos_right hpos hαβ.le
    · push Not at hαcb
      -- Then `det2 γ α` cannot be `≤ 0` (otherwise `β = s α + t γ` gives contradiction),
      -- and for `det2 γ α > 0`, `det2 γ α * det2 (b-a) (c-b) > 0`!
      have hγα_pos : 0 < det2 γ α := by
        by_contra hle
        push Not at hle
        -- Vector identity: `det2 α γ • β = det2 β γ • α + det2 α β • γ`
        have hlin : det2 α γ • β = det2 β γ • α + det2 α β • γ := by
          ext i; fin_cases i <;> simp [det2] <;> ring
        have hin := congrArg (fun z : P2 => ⟪z, b - a⟫_ℝ) hlin
        rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left] at hin
        simp only [conj_trivial] at hin
        have hαγ : 0 ≤ det2 α γ := by rw [det2_skew] at hle; linarith
        nlinarith
      have hca_split : c - a = (b - a) + (c - b) := by abel
      have hα_sum : ⟪α, b - a⟫_ℝ + ⟪α, c - b⟫_ℝ < 0 := by
        rw [← inner_add_right, ← hca_split]; exact h5
      have hγ_sum : 0 < ⟪γ, b - a⟫_ℝ + ⟪γ, c - b⟫_ℝ := by
        rw [← inner_add_right, ← hca_split]; exact h6
      have hm := det2_mul_det2 γ α (b - a) (c - b)
      have hpos : 0 < det2 γ α * det2 (b - a) (c - b) := by nlinarith
      exact pos_of_mul_pos_right hpos hγα_pos.le

private lemma det2_pos_of_exposed_triple {a b c α β γ : P2}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    (hab_α : ⟪b - a, α⟫_ℝ < 0) (hac_α : ⟪c - a, α⟫_ℝ < 0)
    (hba_β : ⟪a - b, β⟫_ℝ < 0) (hbc_β : ⟪c - b, β⟫_ℝ < 0)
    (hca_γ : ⟪a - c, γ⟫_ℝ < 0) (hcb_γ : ⟪b - c, γ⟫_ℝ < 0)
    (h12 : (asComplex α).arg < (asComplex β).arg)
    (h23 : (asComplex β).arg < (asComplex γ).arg) :
    0 < det2 (b - a) (c - b) := by
  have hα_lo := Complex.neg_pi_lt_arg (asComplex α)
  have hγ_hi := Complex.arg_le_pi (asComplex γ)
  have hd1_pos : 0 < (asComplex β).arg - (asComplex α).arg := by linarith
  have hd2_pos : 0 < (asComplex γ).arg - (asComplex β).arg := by linarith
  have hd3_pos : 0 < 2 * π - ((asComplex γ).arg - (asComplex α).arg) := by linarith
  have hdet_αβ : det2 α β = Real.sin ((asComplex β).arg - (asComplex α).arg) :=
    det2_unit_eq_sin_sub hα hβ
  have hdet_βγ : det2 β γ = Real.sin ((asComplex γ).arg - (asComplex β).arg) :=
    det2_unit_eq_sin_sub hβ hγ
  have hdet_γα : det2 γ α = Real.sin (2 * π - ((asComplex γ).arg - (asComplex α).arg)) := by
    rw [det2_unit_eq_sin_sub hγ hα]
    have : (asComplex α).arg - (asComplex γ).arg =
        (2 * π - ((asComplex γ).arg - (asComplex α).arg)) - 2 * π := by ring
    rw [this, Real.sin_sub_two_pi]
  have hcyc1 : det2 (b - a) (c - b) = det2 (c - b) (a - c) := by simp [det2]; ring
  have hcyc2 : det2 (b - a) (c - b) = det2 (a - c) (b - a) := by simp [det2]; ring
  by_cases h1 : (asComplex β).arg - (asComplex α).arg < π
  · by_cases h2 : (asComplex γ).arg - (asComplex β).arg < π
    · exact det2_pos_of_exposed_triple_core hab_α hac_α hba_β hbc_β hca_γ hcb_γ
        (hdet_αβ ▸ Real.sin_pos_of_pos_of_lt_pi hd1_pos h1)
        (hdet_βγ ▸ Real.sin_pos_of_pos_of_lt_pi hd2_pos h2)
    · have h3 : 2 * π - ((asComplex γ).arg - (asComplex α).arg) < π := by linarith
      rw [hcyc2]
      exact det2_pos_of_exposed_triple_core hca_γ hcb_γ hac_α hab_α hbc_β hba_β
        (hdet_γα ▸ Real.sin_pos_of_pos_of_lt_pi hd3_pos h3)
        (hdet_αβ ▸ Real.sin_pos_of_pos_of_lt_pi hd1_pos h1)
  · have h2 : (asComplex γ).arg - (asComplex β).arg < π := by linarith
    have h3 : 2 * π - ((asComplex γ).arg - (asComplex α).arg) < π := by linarith
    rw [hcyc1]
    exact det2_pos_of_exposed_triple_core hbc_β hba_β hcb_γ hca_γ hab_α hac_α
      (hdet_βγ ▸ Real.sin_pos_of_pos_of_lt_pi hd2_pos h2)
      (hdet_γα ▸ Real.sin_pos_of_pos_of_lt_pi hd3_pos h3)

private lemma finRotate_val {b : ℕ} (hb : 2 ≤ b) (i : Fin b) :
    (finRotate b i).1 = (i.1 + 1) % b := by
  cases b with
  | zero => omega
  | succ n =>
    rw [finRotate_apply, Fin.val_add]
    have h1 : (1 : Fin (n + 1)).1 = 1 := by
      show 1 % (n + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]

private lemma arg_neg_inv_of_pos {z : ℂ} (hz : 0 < z.arg) (hzlt : z.arg < π) :
    (-(z⁻¹)).arg = π - z.arg := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hinv_arg : (z⁻¹).arg = -z.arg := by
    rw [Complex.arg_inv]; exact if_neg hzlt.ne
  have hneg_im : (z⁻¹).im < 0 := by
    have hsin : Real.sin (z⁻¹).arg < 0 := by
      rw [hinv_arg, Real.sin_neg]; linarith [Real.sin_pos_of_pos_of_lt_pi hz hzlt]
    rw [Complex.sin_arg] at hsin
    have hn : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz0)
    have := mul_neg_of_neg_of_pos hsin hn
    rwa [div_mul_cancel₀ _ hn.ne'] at this
  have := Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inl hneg_im)
  linarith

private lemma arg_mul_eq_add_of_pos_args {z w : ℂ}
    (hz : 0 < z.arg) (hzlt : z.arg < π) (hw : 0 < w.arg) (hwlt : w.arg < π)
    (hmul : 0 < (z * w).arg) :
    (z * w).arg = z.arg + w.arg := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  by_cases hle : z.arg + w.arg ≤ π
  · exact Complex.arg_mul hz0 hw0 ⟨by linarith, hle⟩
  · push Not at hle
    exfalso
    have hz_im : 0 < z.im := by
      have hsin : 0 < Real.sin z.arg := Real.sin_pos_of_pos_of_lt_pi hz hzlt
      rw [Complex.sin_arg] at hsin
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have := mul_pos hsin hn
      rwa [div_mul_cancel₀ _ hn.ne'] at this
    have hneg_z : (-z).arg = z.arg - π :=
      Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inl hz_im)
    have harg := Complex.arg_mul (neg_ne_zero.mpr hz0) hw0 ⟨by linarith, by linarith⟩
    have hzw_im : 0 < ((-z) * w).im := by
      have h1 : 0 < ((-z) * w).arg := by linarith
      have h2 : ((-z) * w).arg < π := by linarith
      have hsin : 0 < Real.sin ((-z) * w).arg := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Complex.sin_arg] at hsin
      have hn : 0 < ‖(-z) * w‖ := norm_pos_iff.mpr (mul_ne_zero (neg_ne_zero.mpr hz0) hw0)
      have := mul_pos hsin hn
      rwa [div_mul_cancel₀ _ hn.ne'] at this
    have hneg_mul : (z * w).arg = ((-z) * w).arg - π := by
      have : z * w = -((-z) * w) := by ring
      rw [this]
      exact Complex.arg_neg_eq_arg_sub_pi_iff.mpr (Or.inl hzw_im)
    linarith

private lemma triangle_interior_angles_sum {a b c : P2} (h : 0 < det2 (b - a) (c - b)) :
    (asComplex (c - a) / asComplex (b - a)).arg +
    (asComplex (a - b) / asComplex (c - b)).arg +
    (asComplex (b - c) / asComplex (a - c)).arg = π := by
  have h1 : 0 < det2 (b - a) (c - a) := by
    have : det2 (b - a) (c - a) = det2 (b - a) (c - b) := by simp [det2]; ring
    rwa [this]
  have h2 : 0 < det2 (c - b) (a - b) := by
    have : det2 (c - b) (a - b) = det2 (b - a) (c - b) := by simp [det2]; ring
    rwa [this]
  have h3 : 0 < det2 (a - c) (b - c) := by
    have : det2 (a - c) (b - c) = det2 (b - a) (c - b) := by simp [det2]; ring
    rwa [this]
  obtain ⟨ha_pos, ha_lt⟩ := arg_pos_of_det2_pos h1
  obtain ⟨hb_pos, hb_lt⟩ := arg_pos_of_det2_pos h2
  obtain ⟨hc_pos, hc_lt⟩ := arg_pos_of_det2_pos h3
  have hab_ne : asComplex (b - a) ≠ 0 := asComplex_ne_zero (by intro he; simp [he, det2] at h)
  have hbc_ne : asComplex (c - b) ≠ 0 := asComplex_ne_zero (by intro he; simp [he, det2] at h)
  have hca_ne : asComplex (a - c) ≠ 0 := asComplex_ne_zero (by intro he; simp [he, det2] at h3)
  have hneg : ∀ x : P2, asComplex (-x) = -asComplex x := fun x => by
    apply Complex.ext <;> simp [asComplex]
  have hprod :
      (asComplex (c - a) / asComplex (b - a)) *
      (asComplex (a - b) / asComplex (c - b)) *
      (asComplex (b - c) / asComplex (a - c)) = -1 := by
    have hca : asComplex (c - a) = -asComplex (a - c) := by
      rw [show c - a = -(a - c) by abel, hneg]
    have hab : asComplex (a - b) = -asComplex (b - a) := by
      rw [show a - b = -(b - a) by abel, hneg]
    have hbc : asComplex (b - c) = -asComplex (c - b) := by
      rw [show b - c = -(c - b) by abel, hneg]
    rw [hca, hab, hbc]
    field_simp [hab_ne, hbc_ne, hca_ne]
  let z1 := asComplex (c - a) / asComplex (b - a)
  let z2 := asComplex (a - b) / asComplex (c - b)
  let z3 := asComplex (b - c) / asComplex (a - c)
  have hz3 : z3 ≠ 0 := div_ne_zero (by rw [show b - c = -(c - b) by abel, hneg]; exact neg_ne_zero.mpr hbc_ne) hca_ne
  have hmul12 : z1 * z2 = -(z3⁻¹) := by
    have : (z1 * z2) * z3 = -1 := hprod
    calc z1 * z2 = (z1 * z2) * z3 * z3⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz3, mul_one]
      _ = -1 * z3⁻¹ := by rw [this]
      _ = -(z3⁻¹) := by ring
  have hneg_arg : (-(z3⁻¹)).arg = π - z3.arg := arg_neg_inv_of_pos hc_pos hc_lt
  have hmul_pos : 0 < (z1 * z2).arg := by rw [hmul12, hneg_arg]; linarith
  have harg := arg_mul_eq_add_of_pos_args ha_pos ha_lt hb_pos hb_lt hmul_pos
  rw [hmul12, hneg_arg] at harg
  linarith

private lemma convex_polygon_turn_sum {b : ℕ} (hb : 3 ≤ b) (p : Fin b → P2)
    (hdet : ∀ i j k : Fin b, i < j → j < k → 0 < det2 (p j - p i) (p k - p j)) :
    let turn : Fin b → ℝ := fun i =>
      (asComplex (p (finRotate b (finRotate b i)) - p (finRotate b i)) /
        asComplex (p (finRotate b i) - p i)).arg
    (∀ i, 0 < turn i ∧ turn i < π) ∧ (∑ i : Fin b, turn i = 2 * π) := by
  intro turn
  have hneg : ∀ x : P2, asComplex (-x) = -asComplex x := fun x => by
    apply Complex.ext <;> simp [asComplex]
  have hdet_cyc : ∀ i : Fin b,
      0 < det2 (p (finRotate b i) - p i) (p (finRotate b (finRotate b i)) - p (finRotate b i)) := by
    intro i
    let j := finRotate b i
    let k := finRotate b j
    have hij_val : j.1 = (i.1 + 1) % b := finRotate_val (by omega) i
    have hjk_val : k.1 = (j.1 + 1) % b := finRotate_val (by omega) j
    by_cases h1 : i.1 + 2 < b
    · have hij : i < j := by show i.1 < j.1; rw [hij_val, Nat.mod_eq_of_lt (by omega)]; omega
      have hjk : j < k := by show j.1 < k.1; rw [hjk_val, hij_val, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact hdet i j k hij hjk
    · by_cases h2 : i.1 + 1 < b
      · have hi_eq : i.1 = b - 2 := by omega
        have hj_eq : j.1 = b - 1 := by rw [hij_val, hi_eq, Nat.mod_eq_of_lt (by omega)]; omega
        have hk_eq : k.1 = 0 := by rw [hjk_val, hj_eq]; simp [show b - 1 + 1 = b by omega]
        have hki : k < i := by show k.1 < i.1; omega
        have hij : i < j := by show i.1 < j.1; omega
        have h := hdet k i j hki hij
        have heq : det2 (p j - p i) (p k - p j) = det2 (p i - p k) (p j - p i) := by simp [det2]; ring
        rwa [heq]
      · have hi_eq : i.1 = b - 1 := by omega
        have hj_eq : j.1 = 0 := by rw [hij_val, hi_eq]; simp [show b - 1 + 1 = b by omega]
        have hk_eq : k.1 = 1 := by rw [hjk_val, hj_eq, Nat.mod_eq_of_lt (by omega)]
        have hjk : j < k := by show j.1 < k.1; omega
        have hki : k < i := by show k.1 < i.1; omega
        have h := hdet j k i hjk hki
        have heq : det2 (p j - p i) (p k - p j) = det2 (p k - p j) (p i - p k) := by simp [det2]; ring
        rwa [heq]
  have hturn_ioo : ∀ i, 0 < turn i ∧ turn i < π := fun i => arg_pos_of_det2_pos (hdet_cyc i)
  refine ⟨hturn_ioo, ?_⟩
  -- Fan triangulation from `p ⟨0, _⟩`!
  let p0 := p ⟨0, by omega⟩
  have hdet0 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < b),
      0 < det2 (p ⟨k, by omega⟩ - p0) (p ⟨k + 1, hk2⟩ - p ⟨k, by omega⟩) := fun k hk1 hk2 =>
    hdet ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk2⟩ (by show 0 < k; omega) (by show k < k + 1; omega)
  let A : Fin (b - 2) → ℝ := fun k =>
    (asComplex (p ⟨k.1 + 2, by omega⟩ - p0) / asComplex (p ⟨k.1 + 1, by omega⟩ - p0)).arg
  let B : Fin (b - 2) → ℝ := fun k =>
    (asComplex (p0 - p ⟨k.1 + 1, by omega⟩) / asComplex (p ⟨k.1 + 2, by omega⟩ - p ⟨k.1 + 1, by omega⟩)).arg
  let C : Fin (b - 2) → ℝ := fun k =>
    (asComplex (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1 + 2, by omega⟩) / asComplex (p0 - p ⟨k.1 + 2, by omega⟩)).arg
  have htri_sum : ∀ k : Fin (b - 2), A k + B k + C k = π := fun k =>
    triangle_interior_angles_sum (hdet0 (k.1 + 1) (by omega) (by omega))
  have hsum_ABC : (∑ k : Fin (b - 2), A k) + (∑ k : Fin (b - 2), B k) + (∑ k : Fin (b - 2), C k) =
      ((b - 2 : ℕ) : ℝ) * π := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp [htri_sum]
  -- 1. `∑ k, A k = π - turn ⟨b - 1, _⟩`
  have hsum_A : ∑ k : Fin (b - 2), A k = π - turn ⟨b - 1, by omega⟩ := by
    suffices hpart : ∀ (m : ℕ) (hm : m ≤ b - 2),
        ∑ k ∈ Finset.range m,
          (if hk : k < b - 2 then A ⟨k, hk⟩ else 0) =
          if m = 0 then 0 else (asComplex (p ⟨m + 1, by omega⟩ - p0) / asComplex (p ⟨1, by omega⟩ - p0)).arg by
      have h1 := hpart (b - 2) le_rfl
      rw [if_neg (by omega)] at h1
      have hfin : ∑ k : Fin (b - 2), A k = ∑ k ∈ Finset.range (b - 2), (if hk : k < b - 2 then A ⟨k, hk⟩ else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < b - 2 then A ⟨k, hk⟩ else 0)]
        refine Finset.sum_congr rfl fun k _ => ?_; simp [k.2]
      rw [hfin, h1]
      have hidx : (⟨b - 2 + 1, by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      have hrot1 : finRotate b ⟨b - 1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; rw [show b - 1 + 1 = b by omega, Nat.mod_self]
      have hrot2 : finRotate b (finRotate b ⟨b - 1, by omega⟩) = ⟨1, by omega⟩ := by
        rw [hrot1]; apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; exact Nat.mod_eq_of_lt (by omega)
      have ht : turn ⟨b - 1, by omega⟩ =
          (asComplex (p ⟨1, by omega⟩ - p0) / asComplex (p0 - p ⟨b - 1, by omega⟩)).arg := by
        dsimp only [turn, p0]; rw [hrot2, hrot1]
      have hdet_end : 0 < det2 (p ⟨1, by omega⟩ - p0) (p ⟨b - 1, by omega⟩ - p0) := by
        have h := hdet ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨b - 1, by omega⟩ (by show 0 < 1; omega) (by show 1 < b - 1; omega)
        have : det2 (p ⟨1, by omega⟩ - p0) (p ⟨b - 1, by omega⟩ - p0) =
            det2 (p ⟨1, by omega⟩ - p0) (p ⟨b - 1, by omega⟩ - p ⟨1, by omega⟩) := by simp [det2]; ring
        rwa [this]
      obtain ⟨hpos, hlt⟩ := arg_pos_of_det2_pos hdet_end
      have hni := arg_neg_inv_of_pos hpos hlt
      have heq_z : -((asComplex (p ⟨b - 1, by omega⟩ - p0) / asComplex (p ⟨1, by omega⟩ - p0))⁻¹) =
          asComplex (p ⟨1, by omega⟩ - p0) / asComplex (p0 - p ⟨b - 1, by omega⟩) := by
        rw [inv_div, show p0 - p ⟨b - 1, by omega⟩ = -(p ⟨b - 1, by omega⟩ - p0) by abel, hneg, div_neg]
      rw [heq_z, ← ht] at hni
      linarith
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega), if_neg (Nat.succ_ne_zero m)]
      by_cases hm0 : m = 0
      · subst hm0; simp [A]
      · rw [if_neg hm0]
        have hdet1 : 0 < det2 (p ⟨1, by omega⟩ - p0) (p ⟨m + 1, by omega⟩ - p0) := by
          have h := hdet ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m + 1, by omega⟩ (by show 0 < 1; omega) (by show 1 < m + 1; omega)
          have : det2 (p ⟨1, by omega⟩ - p0) (p ⟨m + 1, by omega⟩ - p0) =
              det2 (p ⟨1, by omega⟩ - p0) (p ⟨m + 1, by omega⟩ - p ⟨1, by omega⟩) := by simp [det2]; ring
          rwa [this]
        have hdet2 : 0 < det2 (p ⟨m + 1, by omega⟩ - p0) (p ⟨m + 2, by omega⟩ - p0) := by
          have h := hdet0 (m + 1) (by omega) (by omega)
          have : det2 (p ⟨m + 1, by omega⟩ - p0) (p ⟨m + 2, by omega⟩ - p0) =
              det2 (p ⟨m + 1, by omega⟩ - p0) (p ⟨m + 2, by omega⟩ - p ⟨m + 1, by omega⟩) := by simp [det2]; ring
          rwa [this]
        have hdet3 : 0 < det2 (p ⟨1, by omega⟩ - p0) (p ⟨m + 2, by omega⟩ - p0) := by
          have h := hdet ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m + 2, by omega⟩ (by show 0 < 1; omega) (by show 1 < m + 2; omega)
          have : det2 (p ⟨1, by omega⟩ - p0) (p ⟨m + 2, by omega⟩ - p0) =
              det2 (p ⟨1, by omega⟩ - p0) (p ⟨m + 2, by omega⟩ - p ⟨1, by omega⟩) := by simp [det2]; ring
          rwa [this]
        obtain ⟨h1p, h1l⟩ := arg_pos_of_det2_pos hdet1
        obtain ⟨h2p, h2l⟩ := arg_pos_of_det2_pos hdet2
        obtain ⟨h3p, _⟩ := arg_pos_of_det2_pos hdet3
        have hne : asComplex (p ⟨m + 1, by omega⟩ - p0) ≠ 0 :=
          asComplex_ne_zero (by intro h; simp [h, det2] at hdet2)
        have hmul : (asComplex (p ⟨m + 1, by omega⟩ - p0) / asComplex (p ⟨1, by omega⟩ - p0)) *
            (asComplex (p ⟨m + 2, by omega⟩ - p0) / asComplex (p ⟨m + 1, by omega⟩ - p0)) =
            asComplex (p ⟨m + 2, by omega⟩ - p0) / asComplex (p ⟨1, by omega⟩ - p0) := by
          field_simp [hne]
        have hadd := arg_mul_eq_add_of_pos_args h1p h1l h2p h2l (by rw [hmul]; exact h3p)
        rw [hmul] at hadd
        dsimp [A]
        linarith
  -- 2. Relate `B` and `C` to `turn 0, ..., turn (b - 2)`!
  have hB0 : B ⟨0, by omega⟩ = π - turn ⟨0, by omega⟩ := by
    have hrot1 : finRotate b ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hrot2 : finRotate b (finRotate b ⟨0, by omega⟩) = ⟨2, by omega⟩ := by
      rw [hrot1]; apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have ht : turn ⟨0, by omega⟩ =
        (asComplex (p ⟨2, by omega⟩ - p ⟨1, by omega⟩) / asComplex (p ⟨1, by omega⟩ - p0)).arg := by
      dsimp only [turn, p0]; rw [hrot2, hrot1]
    have hdet_0 : 0 < det2 (p ⟨2, by omega⟩ - p ⟨1, by omega⟩) (p0 - p ⟨1, by omega⟩) := by
      have h := hdet0 1 (by omega) (by omega)
      have : det2 (p ⟨2, by omega⟩ - p ⟨1, by omega⟩) (p0 - p ⟨1, by omega⟩) =
          det2 (p ⟨1, by omega⟩ - p0) (p ⟨2, by omega⟩ - p ⟨1, by omega⟩) := by simp [det2]; ring
      rwa [this]
    obtain ⟨hp, hl⟩ := arg_pos_of_det2_pos hdet_0
    have hni := arg_neg_inv_of_pos hp hl
    have heq_z : -((asComplex (p0 - p ⟨1, by omega⟩) / asComplex (p ⟨2, by omega⟩ - p ⟨1, by omega⟩))⁻¹) =
        asComplex (p ⟨2, by omega⟩ - p ⟨1, by omega⟩) / asComplex (p ⟨1, by omega⟩ - p0) := by
      rw [inv_div, show p ⟨1, by omega⟩ - p0 = -(p0 - p ⟨1, by omega⟩) by abel, hneg, div_neg]
    rw [heq_z, ← ht] at hni
    dsimp [B]; linarith
  have hClast : C ⟨b - 3, by omega⟩ = π - turn ⟨b - 2, by omega⟩ := by
    have hrot1 : finRotate b ⟨b - 2, by omega⟩ = ⟨b - 1, by omega⟩ := by
      apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hrot2 : finRotate b (finRotate b ⟨b - 2, by omega⟩) = ⟨0, by omega⟩ := by
      rw [hrot1]; apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; rw [show b - 1 + 1 = b by omega, Nat.mod_self]
    have ht : turn ⟨b - 2, by omega⟩ =
        (asComplex (p0 - p ⟨b - 1, by omega⟩) / asComplex (p ⟨b - 1, by omega⟩ - p ⟨b - 2, by omega⟩)).arg := by
      dsimp only [turn, p0]; rw [hrot2, hrot1]
    have hdet_last : 0 < det2 (p0 - p ⟨b - 1, by omega⟩) (p ⟨b - 2, by omega⟩ - p ⟨b - 1, by omega⟩) := by
      have h := hdet0 (b - 2) (by omega) (by omega)
      have h1 : (⟨b - 2 + 1, by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1] at h
      have : det2 (p0 - p ⟨b - 1, by omega⟩) (p ⟨b - 2, by omega⟩ - p ⟨b - 1, by omega⟩) =
          det2 (p ⟨b - 2, by omega⟩ - p0) (p ⟨b - 1, by omega⟩ - p ⟨b - 2, by omega⟩) := by simp [det2]; ring
      rwa [this]
    obtain ⟨hp, hl⟩ := arg_pos_of_det2_pos hdet_last
    have hni := arg_neg_inv_of_pos hp hl
    have heq_z : -((asComplex (p ⟨b - 2, by omega⟩ - p ⟨b - 1, by omega⟩) /
          asComplex (p0 - p ⟨b - 1, by omega⟩))⁻¹) =
        asComplex (p0 - p ⟨b - 1, by omega⟩) / asComplex (p ⟨b - 1, by omega⟩ - p ⟨b - 2, by omega⟩) := by
      rw [inv_div, show p ⟨b - 1, by omega⟩ - p ⟨b - 2, by omega⟩ =
          -(p ⟨b - 2, by omega⟩ - p ⟨b - 1, by omega⟩) by abel, hneg, div_neg]
    rw [heq_z, ← ht] at hni
    have hidx1 : (⟨b - 3 + 1, by omega⟩ : Fin b) = ⟨b - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨b - 3 + 2, by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp [C]; rw [hidx1, hidx2]; linarith
  have hmid : ∀ (k : ℕ) (hk : k < b - 3),
      C ⟨k, by omega⟩ + B ⟨k + 1, by omega⟩ = π - turn ⟨k + 1, by omega⟩ := by
    intro k hk
    have hrot1 : finRotate b ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩ := by
      apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hrot2 : finRotate b (finRotate b ⟨k + 1, by omega⟩) = ⟨k + 3, by omega⟩ := by
      rw [hrot1]; apply Fin.ext; rw [finRotate_val (by omega)]; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have ht : turn ⟨k + 1, by omega⟩ =
        (asComplex (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) /
          asComplex (p ⟨k + 2, by omega⟩ - p ⟨k + 1, by omega⟩)).arg := by
      dsimp only [turn]; rw [hrot2, hrot1]
    have hd1 : 0 < det2 (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) (p0 - p ⟨k + 2, by omega⟩) := by
      have h := hdet0 (k + 2) (by omega) (by omega)
      have : det2 (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) (p0 - p ⟨k + 2, by omega⟩) =
          det2 (p ⟨k + 2, by omega⟩ - p0) (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) := by simp [det2]; ring
      rwa [this]
    have hd2 : 0 < det2 (p0 - p ⟨k + 2, by omega⟩) (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) := by
      have h := hdet0 (k + 1) (by omega) (by omega)
      have : det2 (p0 - p ⟨k + 2, by omega⟩) (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) =
          det2 (p ⟨k + 1, by omega⟩ - p0) (p ⟨k + 2, by omega⟩ - p ⟨k + 1, by omega⟩) := by simp [det2]; ring
      rwa [this]
    have hd3 : 0 < det2 (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) := by
      have h := hdet ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩ (by show k + 1 < k + 2; omega) (by show k + 2 < k + 3; omega)
      have : det2 (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) =
          det2 (p ⟨k + 2, by omega⟩ - p ⟨k + 1, by omega⟩) (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) := by simp [det2]; ring
      rwa [this]
    obtain ⟨h1p, h1l⟩ := arg_pos_of_det2_pos hd1
    obtain ⟨h2p, h2l⟩ := arg_pos_of_det2_pos hd2
    obtain ⟨h3p, h3l⟩ := arg_pos_of_det2_pos hd3
    have hne : asComplex (p0 - p ⟨k + 2, by omega⟩) ≠ 0 :=
      asComplex_ne_zero (by intro h; simp [h, det2] at hd2)
    have hmul : (asComplex (p0 - p ⟨k + 2, by omega⟩) / asComplex (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩)) *
        (asComplex (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) / asComplex (p0 - p ⟨k + 2, by omega⟩)) =
        asComplex (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) / asComplex (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) := by
      field_simp [hne]
    have hadd := arg_mul_eq_add_of_pos_args h1p h1l h2p h2l (by rw [hmul]; exact h3p)
    rw [hmul] at hadd
    have hni := arg_neg_inv_of_pos h3p h3l
    have heq_z : -((asComplex (p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) /
          asComplex (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩))⁻¹) =
        asComplex (p ⟨k + 3, by omega⟩ - p ⟨k + 2, by omega⟩) /
          asComplex (p ⟨k + 2, by omega⟩ - p ⟨k + 1, by omega⟩) := by
      rw [inv_div, show p ⟨k + 2, by omega⟩ - p ⟨k + 1, by omega⟩ =
          -(p ⟨k + 1, by omega⟩ - p ⟨k + 2, by omega⟩) by abel, hneg, div_neg]
    rw [heq_z, ← ht] at hni
    dsimp [B, C]
    linarith
  -- Now reindex `∑ B + ∑ C = ∑_{i=0}^{b-2} (π - turn i)`!
  let fB : ℕ → ℝ := fun k => if hk : k < b - 2 then B ⟨k, hk⟩ else 0
  let fC : ℕ → ℝ := fun k => if hk : k < b - 2 then C ⟨k, hk⟩ else 0
  let fT : ℕ → ℝ := fun i => if hi : i < b then π - turn ⟨i, hi⟩ else 0
  have hsum_BC : (∑ k : Fin (b - 2), B k) + (∑ k : Fin (b - 2), C k) =
      ∑ i ∈ Finset.range (b - 1), fT i := by
    have hB_split : ∑ k : Fin (b - 2), B k =
        B ⟨0, by omega⟩ + ∑ k ∈ Finset.range (b - 3), fB (k + 1) := by
      have heq : ∑ k : Fin (b - 2), B k = ∑ k ∈ Finset.range (b - 2), fB k := by
        rw [← Fin.sum_univ_eq_sum_range fB]
        exact Finset.sum_congr rfl fun k _ => by simp only [fB, k.2, ↓reduceDIte]
      rw [heq]
      conv_lhs => rw [show b - 2 = (b - 3) + 1 by omega, Finset.sum_range_succ']
      simp only [fB, show 0 < b - 2 by omega, ↓reduceDIte]
      ring
    have hC_split : ∑ k : Fin (b - 2), C k =
        (∑ k ∈ Finset.range (b - 3), fC k) + C ⟨b - 3, by omega⟩ := by
      have heq : ∑ k : Fin (b - 2), C k = ∑ k ∈ Finset.range (b - 2), fC k := by
        rw [← Fin.sum_univ_eq_sum_range fC]
        exact Finset.sum_congr rfl fun k _ => by simp only [fC, k.2, ↓reduceDIte]
      rw [heq]
      conv_lhs => rw [show b - 2 = (b - 3) + 1 by omega, Finset.sum_range_succ]
      simp only [fC, show b - 3 < b - 2 by omega, ↓reduceDIte]
    have hmid_sum : ∑ k ∈ Finset.range (b - 3), (fC k + fB (k + 1)) =
        ∑ k ∈ Finset.range (b - 3), fT (k + 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp only [fC, fB, fT, dif_pos (show k < b - 2 by omega),
        dif_pos (show k + 1 < b - 2 by omega), dif_pos (show k + 1 < b by omega)]
      exact hmid k hk
    have hrhs : ∑ i ∈ Finset.range (b - 1), fT i =
        fT 0 + (∑ k ∈ Finset.range (b - 3), fT (k + 1)) + fT (b - 2) := by
      conv_lhs => rw [show b - 1 = (b - 2) + 1 by omega, Finset.sum_range_succ,
        show b - 2 = (b - 3) + 1 by omega, Finset.sum_range_succ']
      have h1 : ∑ x ∈ Finset.range (b - 3), fT (x + 1) = ∑ x ∈ Finset.range (b - 3), fT (1 + x) :=
        Finset.sum_congr rfl fun x _ => by rw [add_comm]
      rw [h1, show b - 3 + 1 = b - 2 by omega]
      ring
    have hfT0 : fT 0 = π - turn ⟨0, by omega⟩ := dif_pos (by omega)
    have hfTlast : fT (b - 2) = π - turn ⟨b - 2, by omega⟩ := dif_pos (by omega)
    rw [hB_split, hC_split, hrhs, hfT0, hfTlast, hB0, hClast, ← hmid_sum, Finset.sum_add_distrib]
    ring
  have hsum_all : ∑ i : Fin b, (π - turn i) =
      (∑ i ∈ Finset.range (b - 1), fT i) + (π - turn ⟨b - 1, by omega⟩) := by
    have heq : ∑ i : Fin b, (π - turn i) = ∑ i ∈ Finset.range b, fT i := by
      rw [← Fin.sum_univ_eq_sum_range fT]
      exact Finset.sum_congr rfl fun i _ => by simp only [fT, i.2, ↓reduceDIte]
    rw [heq]
    conv_lhs => rw [show b = (b - 1) + 1 by omega, Finset.sum_range_succ]
    simp only [fT, show b - 1 < b by omega, ↓reduceDIte]
  have hsum_pi : ∑ i : Fin b, (π - turn i) = (b : ℝ) * π - ∑ i : Fin b, turn i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb_cast : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ b)]; norm_num
  rw [hb_cast] at hsum_ABC
  linarith

private lemma unit_vec_eq_of_arg_eq {u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (harg : (asComplex u).arg = (asComplex v).arg) : u = v := by
  have hu0 : asComplex u ≠ 0 := asComplex_ne_zero (by intro h; simp [h] at hu)
  have hv0 : asComplex v ≠ 0 := asComplex_ne_zero (by intro h; simp [h] at hv)
  have hc : u 0 = v 0 := by
    have h1 := Complex.cos_arg hu0
    have h2 := Complex.cos_arg hv0
    rw [norm_asComplex, hu, div_one] at h1
    rw [norm_asComplex, hv, div_one] at h2
    rw [harg] at h1
    exact h1.symm.trans h2
  have hs : u 1 = v 1 := by
    have h1 := Complex.sin_arg (asComplex u)
    have h2 := Complex.sin_arg (asComplex v)
    rw [norm_asComplex, hu, div_one] at h1
    rw [norm_asComplex, hv, div_one] at h2
    rw [harg] at h1
    exact h1.symm.trans h2
  ext i; fin_cases i
  · exact hc
  · exact hs

private lemma det2_unit_circle_pos {α β γ : P2} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    (h12 : (asComplex α).arg < (asComplex β).arg)
    (h23 : (asComplex β).arg < (asComplex γ).arg) :
    0 < det2 (β - α) (γ - α) := by
  have hα_lo := Complex.neg_pi_lt_arg (asComplex α)
  have hγ_hi := Complex.arg_le_pi (asComplex γ)
  have hsplit : det2 (β - α) (γ - α) = det2 α β + det2 β γ + det2 γ α := by
    simp [det2]; ring
  rw [hsplit, det2_unit_eq_sin_sub hα hβ, det2_unit_eq_sin_sub hβ hγ, det2_unit_eq_sin_sub hγ hα]
  let a := ((asComplex β).arg - (asComplex α).arg) / 2
  let b := ((asComplex γ).arg - (asComplex β).arg) / 2
  have ha : 0 < a ∧ a < π := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb : 0 < b ∧ b < π := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hab : 0 < a + b ∧ a + b < π := ⟨by linarith, by dsimp [a, b]; linarith⟩
  have htrig : Real.sin ((asComplex β).arg - (asComplex α).arg) +
      Real.sin ((asComplex γ).arg - (asComplex β).arg) +
      Real.sin ((asComplex α).arg - (asComplex γ).arg) =
      4 * Real.sin a * Real.sin b * Real.sin (a + b) := by
    have h1 : (asComplex β).arg - (asComplex α).arg = 2 * a := by dsimp [a]; ring
    have h2 : (asComplex γ).arg - (asComplex β).arg = 2 * b := by dsimp [b]; ring
    have h3 : (asComplex α).arg - (asComplex γ).arg = -(2 * (a + b)) := by dsimp [a, b]; ring
    rw [h1, h2, h3, Real.sin_neg, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_add, Real.cos_add]
    have h0a : 1 - Real.cos a ^ 2 - Real.sin a ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq a]
    have h0b : 1 - Real.cos b ^ 2 - Real.sin b ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq b]
    have h4 : 2 * Real.sin a * Real.cos a + 2 * Real.sin b * Real.cos b +
        -(2 * (Real.sin a * Real.cos b + Real.cos a * Real.sin b) *
          (Real.cos a * Real.cos b - Real.sin a * Real.sin b)) -
        4 * Real.sin a * Real.sin b * (Real.sin a * Real.cos b + Real.cos a * Real.sin b) =
        2 * Real.sin a * Real.cos a * (1 - Real.cos b ^ 2 - Real.sin b ^ 2) +
        2 * Real.sin b * Real.cos b * (1 - Real.cos a ^ 2 - Real.sin a ^ 2) := by ring
    rw [h0a, h0b] at h4
    linarith
  rw [htrig]
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hsb := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hsab := Real.sin_pos_of_pos_of_lt_pi hab.1 hab.2
  positivity

private lemma exists_generic_ray_in_Ioo (C : Finset P2) (hC : C.Nonempty)
    (F : Finset ℝ) {a b : ℝ} (ha : -π < a) (hab : a < b) (hb : b ≤ π) :
    ∃ (θ : ℝ) (p u : P2), θ ∈ Set.Ioo a b ∧ θ ∉ F ∧
      p ∈ C ∧ ‖u‖ = 1 ∧ (asComplex u).arg = θ ∧
      ∀ x ∈ C, x ≠ p → ⟪x - p, u⟫_ℝ < 0 := by
  classical
  let perp : P2 → P2 := fun z => WithLp.toLp 2 ![-z 1, z 0]
  let badPairs : Finset ℝ :=
    ((C ×ˢ C).image (fun z => (asComplex (perp (z.1 - z.2))).arg)) ∪
    ((C ×ˢ C).image (fun z => (asComplex (-perp (z.1 - z.2))).arg))
  let bad : Finset ℝ := F ∪ badPairs
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨θ, hθ_mem, hθ_not_bad⟩ := (hinf.sdiff bad.finite_toSet).nonempty
  have hθF : θ ∉ F := fun h => hθ_not_bad (Finset.mem_union_left _ h)
  have hθP : θ ∉ badPairs := fun h => hθ_not_bad (Finset.mem_union_right _ h)
  let u : P2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [u, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hu_arg : (asComplex u).arg = θ := by
    have hce : asComplex u = Complex.cos θ + Complex.sin θ * Complex.I := by
      apply Complex.ext <;>
        simp [asComplex, u, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
          Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [hce]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩
  obtain ⟨p, hpC, hpmax⟩ := Finset.exists_max_image C (fun x => ⟪x, u⟫_ℝ) hC
  refine ⟨θ, p, u, hθ_mem, hθF, hpC, hu_norm, hu_arg, ?_⟩
  intro x hxC hxp
  have hle : ⟪x - p, u⟫_ℝ ≤ 0 := by
    rw [inner_sub_left]; linarith [hpmax x hxC]
  refine lt_of_le_of_ne hle ?_
  intro heq
  let d : P2 := x - p
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have hdot : d 0 * u 0 + d 1 * u 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at heq
    simpa [d, dotProduct, Fin.sum_univ_two, mul_comm] using heq
  have hsq : d 0 ^ 2 + d 1 ^ 2 = ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hdet_sq : det2 d u ^ 2 = ‖d‖ ^ 2 := by
    have h1 : ‖d‖ ^ 2 * ‖u‖ ^ 2 = (d 0 * u 0 + d 1 * u 1) ^ 2 + det2 d u ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [det2, Fin.sum_univ_two]; ring
    rw [hu_norm, one_pow, mul_one, hdot, zero_pow two_ne_zero, zero_add] at h1
    exact h1.symm
  have hdet_cases : det2 d u = ‖d‖ ∨ det2 d u = -‖d‖ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq
  have hmem_xp : (x, p) ∈ C ×ˢ C := Finset.mem_product.mpr ⟨hxC, hpC⟩
  apply hθP
  rcases hdet_cases with hpos | hneg
  · have hpos' : d 0 * u 1 - d 1 * u 0 = ‖d‖ := hpos
    have hu_eq : asComplex (perp d) = (‖d‖ : ℂ) * asComplex u := by
      apply Complex.ext
      · simp only [asComplex, perp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change -(d 1) = ‖d‖ * u 0
        have hcalc : (d 0 ^ 2 + d 1 ^ 2) * u 0 = -(d 1) * ‖d‖ := by
          linear_combination d 0 * hdot - d 1 * hpos'
        rw [hsq] at hcalc
        nlinarith
      · simp only [asComplex, perp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        change d 0 = ‖d‖ * u 1
        have hcalc : (d 0 ^ 2 + d 1 ^ 2) * u 1 = d 0 * ‖d‖ := by
          linear_combination d 1 * hdot + d 0 * hpos'
        rw [hsq] at hcalc
        nlinarith
    have harg_eq : (asComplex (perp (x - p))).arg = θ := by
      change (asComplex (perp d)).arg = θ
      rw [hu_eq, Complex.arg_real_mul _ hnorm_pos, hu_arg]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, p), hmem_xp, harg_eq⟩)
  · have hneg' : d 0 * u 1 - d 1 * u 0 = -‖d‖ := hneg
    have hu_eq : asComplex (-perp d) = (‖d‖ : ℂ) * asComplex u := by
      apply Complex.ext
      · simp only [asComplex, perp, PiLp.neg_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        change -(-(d 1)) = ‖d‖ * u 0
        have hcalc : (d 0 ^ 2 + d 1 ^ 2) * u 0 = d 1 * ‖d‖ := by
          linear_combination d 0 * hdot - d 1 * hneg'
        rw [hsq] at hcalc
        nlinarith
      · simp only [asComplex, perp, PiLp.neg_apply, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        change -(d 0) = ‖d‖ * u 1
        have hcalc : (d 0 ^ 2 + d 1 ^ 2) * u 1 = -(d 0) * ‖d‖ := by
          linear_combination d 1 * hdot + d 0 * hneg'
        rw [hsq] at hcalc
        nlinarith
    have harg_eq : (asComplex (-perp (x - p))).arg = θ := by
      change (asComplex (-perp d)).arg = θ
      rw [hu_eq, Complex.arg_real_mul _ hnorm_pos, hu_arg]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, p), hmem_xp, harg_eq⟩)

private lemma eventually_quad_pos {A B D : ℝ} (hA : 0 < A) :
    ∀ᶠ R : ℝ in Filter.atTop, 0 < A * R ^ 2 + B * R + D := by
  refine Filter.eventually_atTop.mpr ⟨1 + (|B| + |D|) / A, fun R hR => ?_⟩
  have h1 : 1 ≤ R := by linarith [div_nonneg (add_nonneg (abs_nonneg B) (abs_nonneg D)) hA.le]
  have hR_pos : 0 < R := by linarith
  have hAR : |B| + |D| < A * R := by
    have h2 : A + (|B| + |D|) ≤ A * R := by
      have := mul_le_mul_of_nonneg_left hR hA.le
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hA.ne'] at this
    linarith
  have hBR : -|B| * R ≤ B * R := by nlinarith [neg_abs_le B]
  have hDR : -|D| * R ≤ D := by nlinarith [neg_abs_le D, abs_nonneg D]
  nlinarith

private lemma eventually_lin_pos {A B : ℝ} (hA : 0 < A) :
    ∀ᶠ R : ℝ in Filter.atTop, 0 < A * R + B := by
  refine Filter.eventually_atTop.mpr ⟨1 + |B| / A, fun R hR => ?_⟩
  have h2 : A + |B| ≤ A * R := by
    have := mul_le_mul_of_nonneg_left hR hA.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hA.ne'] at this
  linarith [neg_abs_le B]

private lemma finset_sorted_bij {α : Type*} (S : Finset α) (f : α → ℝ)
    (hinj : Set.InjOn f (S : Set α)) :
    ∃ e : Fin S.card → α,
      (∀ i, e i ∈ S) ∧ (∀ x ∈ S, ∃ i, e i = x) ∧ StrictMono (fun i => f (e i)) := by
  classical
  let l := S.toList.mergeSort (fun x y => decide (f x ≤ f y))
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hlen : l.length = S.card := hperm.length_eq.trans S.length_toList
  have hnd : l.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hpw : l.Pairwise (fun x y => f x ≤ f y) := by
    simpa using List.pairwise_mergeSort
      (le := fun x y => decide (f x ≤ f y))
      (fun _ _ _ h1 h2 => by simpa using le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
      (fun a b => by simpa using le_total (f a) (f b)) S.toList
  let e : Fin S.card → α := fun i => l.get (i.cast hlen.symm)
  have hmem : ∀ i, e i ∈ S := fun i =>
    Finset.mem_toList.mp (hperm.subset (List.get_mem l _))
  refine ⟨e, hmem, ?_, ?_⟩
  · intro x hx
    have hxl : x ∈ l := hperm.mem_iff.mpr (Finset.mem_toList.mpr hx)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hxl
    exact ⟨j.cast hlen, by simp [e]⟩
  · intro i j hij
    have hle : f (e i) ≤ f (e j) := List.pairwise_iff_get.mp hpw _ _ hij
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hne : e i ≠ e j := fun h => hij.ne (Fin.ext (by
      simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h)))
    exact hne (hinj (hmem i) (hmem j) heq)

private structure EnclosingPolygonData (C B : Finset P2) where
  pB : Fin B.card → P2
  pB_mem : ∀ i, pB i ∈ B
  pB_inj : Function.Injective pB
  turnB : Fin B.card → ℝ
  turnB_pos : ∀ i, 0 < turnB i
  turnB_sum : ∑ i, turnB i = 2 * π
  chordB_ne : ∀ i,
    pB (finRotate B.card i) - pB i ≠ 0 ∧
    pB (finRotate B.card (finRotate B.card i)) - pB (finRotate B.card i) ≠ 0
  turnB_chords : ∀ i,
    let u := pB (finRotate B.card i) - pB i
    let v := pB (finRotate B.card (finRotate B.card i)) - pB (finRotate B.card i)
    |det2 u v| = Real.sin (turnB i) * ‖u‖ * ‖v‖ ∧
    ⟪u, v⟫_ℝ = Real.cos (turnB i) * ‖u‖ * ‖v‖
  m : ℕ
  hm : 4 ≤ m
  bp : Fin m → P2
  bp_mem : ∀ k, bp k ∈ C
  q : Fin m → P2
  q_inj : Function.Injective q
  q_not_C : ∀ k, q k ∉ C
  idx : Fin B.card → Fin m
  idx_strictMono : StrictMono idx
  bp_idx : ∀ i, bp (idx i) = pB i
  V_Q : Finset P2
  hV_Q : V_Q = C ∪ Finset.univ.image q
  G_rays : Finset (P2 × P2)
  hG_rays : G_rays = contactDarts C ∪ (Finset.univ.image fun k => (bp k, q k)) ∪
    (Finset.univ.image fun k => (q k, bp k))
  G_Q : Finset (P2 × P2)
  hG_Q : G_Q = G_rays ∪ (Finset.univ.image fun k => (q k, q (finRotate m k))) ∪
    (Finset.univ.image fun k => (q (finRotate m k), q k))
  hNC_Q : NonCrossing V_Q G_Q
  hNC_rays : NonCrossing V_Q G_rays
  hConn_rays : GraphConnected V_Q G_rays
  hConn_Q : GraphConnected V_Q G_Q
  hQ_convex : ∀ k : Fin m, ∀ x ∈ V_Q, x ≠ q k → x ≠ q (finRotate m k) →
    0 < det2 (q (finRotate m k) - q k) (x - q k)

private lemma openSegment_det2_pos_of_endpoints {a b x y : P2}
    (hx : 0 ≤ det2 (b - a) (x - a)) (hy : 0 ≤ det2 (b - a) (y - a))
    (hpos : 0 < det2 (b - a) (x - a) ∨ 0 < det2 (b - a) (y - a)) :
    ∀ z ∈ openSegment ℝ x y, 0 < det2 (b - a) (z - a) := by
  intro z hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hlin : det2 (b - a) (AffineMap.lineMap x y t - a) =
      (1 - t) * det2 (b - a) (x - a) + t * det2 (b - a) (y - a) := by
    rw [AffineMap.lineMap_apply_module']
    simp [det2]; ring
  rw [hlin]
  rcases hpos with h1 | h2
  · have : 0 < (1 - t) * det2 (b - a) (x - a) := mul_pos (by linarith [ht.2]) h1
    have : 0 ≤ t * det2 (b - a) (y - a) := mul_nonneg ht.1.le hy
    linarith
  · have : 0 ≤ (1 - t) * det2 (b - a) (x - a) := mul_nonneg (by linarith [ht.2]) hx
    have : 0 < t * det2 (b - a) (y - a) := mul_pos ht.1 h2
    linarith

private lemma openSegment_det2_eq_zero {a b z : P2} (hz : z ∈ openSegment ℝ a b) :
    det2 (b - a) (z - a) = 0 := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, _, rfl⟩ := hz
  rw [AffineMap.lineMap_apply_module']
  simp [det2]; ring

private lemma exists_enclosing_polygon_data (C B : Finset P2)
    (hsep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q)
    (hC : 3 ≤ C.card) (hB : 2 ≤ B.card)
    (hconn : GraphConnected C (contactDarts C)) (hBC : B ⊆ C)
    (hsupp : ∀ p ∈ B, ∃ u : P2, ‖u‖ = 1 ∧ ∀ x ∈ C, x ≠ p → ⟪x - p, u⟫_ℝ < 0) :
    Nonempty (EnclosingPolygonData C B) := by
  classical
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  -- Step 1: Choose unit normal `uB p` for each `p ∈ B`.
  let uB : P2 → P2 := fun p =>
    if h : p ∈ B then Classical.choose (hsupp p h) else 0
  have huB_norm : ∀ p ∈ B, ‖uB p‖ = 1 := fun p hp => by
    simp only [uB, hp, ↓reduceDIte]; exact (Classical.choose_spec (hsupp p hp)).1
  have huB_lt : ∀ p ∈ B, ∀ x ∈ C, x ≠ p → ⟪x - p, uB p⟫_ℝ < 0 := fun p hp => by
    simp only [uB, hp, ↓reduceDIte]; exact (Classical.choose_spec (hsupp p hp)).2
  have huB_arg_inj : Set.InjOn (fun p => (asComplex (uB p)).arg) (B : Set P2) := by
    intro p hp q hq heq
    have hu_eq : uB p = uB q := unit_vec_eq_of_arg_eq (huB_norm p hp) (huB_norm q hq) heq
    by_contra hne
    have h1 := huB_lt p hp q (hBC hq) (Ne.symm hne)
    have h2 := huB_lt q hq p (hBC hp) hne
    rw [← hu_eq, show p - q = -(q - p) by abel, inner_neg_left] at h2
    linarith
  obtain ⟨pB, hpB_mem, hpB_surj, hpB_mono⟩ := finset_sorted_bij B (fun p => (asComplex (uB p)).arg) huB_arg_inj
  have hpB_inj : Function.Injective pB := fun i j h => hpB_mono.injective (by simp [h])
  have hchordB_ne : ∀ i : Fin B.card,
      pB (finRotate B.card i) - pB i ≠ 0 ∧
      pB (finRotate B.card (finRotate B.card i)) - pB (finRotate B.card i) ≠ 0 := by
    intro i
    have hrot_ne : ∀ x : Fin B.card, finRotate B.card x ≠ x := by
      intro x h
      have hv := congrArg Fin.val h
      rw [finRotate_val hB] at hv
      by_cases hx : x.1 + 1 < B.card
      · rw [Nat.mod_eq_of_lt hx] at hv; omega
      · have hxeq : x.1 + 1 = B.card := by omega
        rw [hxeq, Nat.mod_self] at hv; omega
    exact ⟨sub_ne_zero.mpr (fun h => hrot_ne i (hpB_inj h)),
      sub_ne_zero.mpr (fun h => hrot_ne _ (hpB_inj h))⟩
  -- Step 2: Construct `turnB` and prove `turnB_pos`, `turnB_sum`, `turnB_chords`.
  have hturnB_ex : ∃ turnB : Fin B.card → ℝ,
      (∀ i, 0 < turnB i) ∧ (∑ i, turnB i = 2 * π) ∧
      (∀ i,
        let u := pB (finRotate B.card i) - pB i
        let v := pB (finRotate B.card (finRotate B.card i)) - pB (finRotate B.card i)
        |det2 u v| = Real.sin (turnB i) * ‖u‖ * ‖v‖ ∧
        ⟪u, v⟫_ℝ = Real.cos (turnB i) * ‖u‖ * ‖v‖) := by
    by_cases hB3 : 3 ≤ B.card
    · have hdet : ∀ i j k : Fin B.card, i < j → j < k →
          0 < det2 (pB j - pB i) (pB k - pB j) := fun i j k hij hjk =>
        det2_pos_of_exposed_triple
          (huB_norm _ (hpB_mem i)) (huB_norm _ (hpB_mem j)) (huB_norm _ (hpB_mem k))
          (huB_lt _ (hpB_mem i) _ (hBC (hpB_mem j)) (fun h => hij.ne' (hpB_inj h)))
          (huB_lt _ (hpB_mem i) _ (hBC (hpB_mem k)) (fun h => (hij.trans hjk).ne' (hpB_inj h)))
          (huB_lt _ (hpB_mem j) _ (hBC (hpB_mem i)) (fun h => hij.ne (hpB_inj h)))
          (huB_lt _ (hpB_mem j) _ (hBC (hpB_mem k)) (fun h => hjk.ne' (hpB_inj h)))
          (huB_lt _ (hpB_mem k) _ (hBC (hpB_mem i)) (fun h => (hij.trans hjk).ne (hpB_inj h)))
          (huB_lt _ (hpB_mem k) _ (hBC (hpB_mem j)) (fun h => hjk.ne (hpB_inj h)))
          (hpB_mono hij) (hpB_mono hjk)
      obtain ⟨hioo, hsum⟩ := convex_polygon_turn_sum hB3 pB hdet
      refine ⟨_, fun i => (hioo i).1, hsum, fun i => ?_⟩
      dsimp only
      have hne := hchordB_ne i
      have hds := det2_eq_sin_mul_norms hne.1 hne.2
      have hdp := inner_eq_cos_mul_norms hne.1 hne.2
      have hsin_pos : 0 < Real.sin ((asComplex (pB (finRotate B.card (finRotate B.card i)) -
          pB (finRotate B.card i)) / asComplex (pB (finRotate B.card i) - pB i)).arg) :=
        Real.sin_pos_of_pos_of_lt_pi (hioo i).1 (hioo i).2
      have hdet_nn : 0 ≤ det2 (pB (finRotate B.card i) - pB i)
          (pB (finRotate B.card (finRotate B.card i)) - pB (finRotate B.card i)) := by
        rw [hds]; positivity
      exact ⟨by rw [abs_of_nonneg hdet_nn, hds], hdp⟩
    · have hB2 : B.card = 2 := by omega
      refine ⟨fun _ => π, fun _ => pi_pos, ?_, fun i => ?_⟩
      · simp [hB2]
      · dsimp only
        have hrot2 : finRotate B.card (finRotate B.card i) = i := by
          have hi : i.1 < 2 := hB2 ▸ i.2
          apply Fin.ext
          rw [finRotate_val hB, finRotate_val hB]
          simp only [hB2]
          omega
        rw [hrot2]
        have hv : pB i - pB (finRotate B.card i) = -(pB (finRotate B.card i) - pB i) := by abel
        rw [hv, Real.sin_pi, Real.cos_pi]
        constructor
        · simp [det2]; ring
        · rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]; ring
  obtain ⟨turnB, hturnB_pos, hturnB_sum, hturnB_chords⟩ := hturnB_ex
  -- Step 3: Pick 4 generic cardinal rays disjoint from `B`-angles!
  let F0 : Finset ℝ := B.image (fun p => (asComplex (uB p)).arg)
  obtain ⟨θ0, pc0, uc0, hθ0, hθ0F, hpc0, huc0_n, huc0_a, huc0_lt⟩ :=
    exists_generic_ray_in_Ioo C hCne F0 (a := -3 * π / 4) (b := -π / 2)
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  obtain ⟨θ1, pc1, uc1, hθ1, hθ1F, hpc1, huc1_n, huc1_a, huc1_lt⟩ :=
    exists_generic_ray_in_Ioo C hCne (insert θ0 F0) (a := -π / 4) (b := 0)
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  obtain ⟨θ2, pc2, uc2, hθ2, hθ2F, hpc2, huc2_n, huc2_a, huc2_lt⟩ :=
    exists_generic_ray_in_Ioo C hCne (insert θ1 (insert θ0 F0)) (a := π / 4) (b := π / 2)
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  obtain ⟨θ3, pc3, uc3, hθ3, hθ3F, hpc3, huc3_n, huc3_a, huc3_lt⟩ :=
    exists_generic_ray_in_Ioo C hCne (insert θ2 (insert θ1 (insert θ0 F0))) (a := 3 * π / 4) (b := π)
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_pos])
  let U : Finset (P2 × P2) :=
    (B.image fun p => (p, uB p)) ∪ {(pc0, uc0), (pc1, uc1), (pc2, uc2), (pc3, uc3)}
  have hU_props : ∀ r ∈ U, r.1 ∈ C ∧ ‖r.2‖ = 1 ∧ (∀ x ∈ C, x ≠ r.1 → ⟪x - r.1, r.2⟫_ℝ < 0) := by
    intro r hr
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with ⟨p, hpB, rfl⟩ | rfl | rfl | rfl | rfl
    · exact ⟨hBC hpB, huB_norm p hpB, huB_lt p hpB⟩
    · exact ⟨hpc0, huc0_n, huc0_lt⟩
    · exact ⟨hpc1, huc1_n, huc1_lt⟩
    · exact ⟨hpc2, huc2_n, huc2_lt⟩
    · exact ⟨hpc3, huc3_n, huc3_lt⟩
  have hU_arg_inj : Set.InjOn (fun r : P2 × P2 => (asComplex r.2).arg) (U : Set (P2 × P2)) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := hU_props r1 hr1
    have h2 := hU_props r2 hr2
    have hu_eq : r1.2 = r2.2 := unit_vec_eq_of_arg_eq h1.2.1 h2.2.1 heq
    have hp_eq : r1.1 = r2.1 := by
      by_contra hne
      have ha := h1.2.2 r2.1 h2.1 (Ne.symm hne)
      have hb := h2.2.2 r1.1 h1.1 hne
      rw [← hu_eq, show r1.1 - r2.1 = -(r2.1 - r1.1) by abel, inner_neg_left] at hb
      linarith
    exact Prod.ext hp_eq hu_eq
  have hm : 4 ≤ U.card := by
    have hsub : ({(pc0, uc0), (pc1, uc1), (pc2, uc2), (pc3, uc3)} : Finset (P2 × P2)) ⊆ U :=
      Finset.subset_union_right
    have h01 : (pc0, uc0) ≠ (pc1, uc1) := fun h => by
      have := congrArg (fun r : P2 × P2 => (asComplex r.2).arg) h; rw [huc0_a, huc1_a] at this
      linarith [hθ0.2, hθ1.1, pi_pos]
    have h02 : (pc0, uc0) ≠ (pc2, uc2) := fun h => by
      have := congrArg (fun r : P2 × P2 => (asComplex r.2).arg) h; rw [huc0_a, huc2_a] at this
      linarith [hθ0.2, hθ2.1, pi_pos]
    have h03 : (pc0, uc0) ≠ (pc3, uc3) := fun h => by
      have := congrArg (fun r : P2 × P2 => (asComplex r.2).arg) h; rw [huc0_a, huc3_a] at this
      linarith [hθ0.2, hθ3.1, pi_pos]
    have h12 : (pc1, uc1) ≠ (pc2, uc2) := fun h => by
      have := congrArg (fun r : P2 × P2 => (asComplex r.2).arg) h; rw [huc1_a, huc2_a] at this
      linarith [hθ1.2, hθ2.1, pi_pos]
    have h13 : (pc1, uc1) ≠ (pc3, uc3) := fun h => by
      have := congrArg (fun r : P2 × P2 => (asComplex r.2).arg) h; rw [huc1_a, huc3_a] at this
      linarith [hθ1.2, hθ3.1, pi_pos]
    have h23 : (pc2, uc2) ≠ (pc3, uc3) := fun h => by
      have := congrArg (fun r : P2 × P2 => (asComplex r.2).arg) h; rw [huc2_a, huc3_a] at this
      linarith [hθ2.2, hθ3.1, pi_pos]
    simpa [h01, h02, h03, h12, h13, h23] using Finset.card_le_card hsub
  obtain ⟨ray, hray_mem, hray_surj, hray_mono⟩ := finset_sorted_bij U (fun r => (asComplex r.2).arg) hU_arg_inj
  let m := U.card
  let bp : Fin m → P2 := fun k => (ray k).1
  let bu : Fin m → P2 := fun k => (ray k).2
  have hbp_mem : ∀ k, bp k ∈ C := fun k => (hU_props _ (hray_mem k)).1
  have hbu_norm : ∀ k, ‖bu k‖ = 1 := fun k => (hU_props _ (hray_mem k)).2.1
  have hbu_lt : ∀ k, ∀ x ∈ C, x ≠ bp k → ⟪x - bp k, bu k⟫_ℝ < 0 := fun k => (hU_props _ (hray_mem k)).2.2
  have hbu_inj : Function.Injective bu := fun i j h => hray_mono.injective (by simp [bu, h])
  -- Embed `Fin B.card → Fin m` monotonically!
  have hidx_ex : ∀ i : Fin B.card, ∃ k : Fin m, ray k = (pB i, uB (pB i)) := fun i =>
    hray_surj (pB i, uB (pB i)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hpB_mem i)))
  let idx : Fin B.card → Fin m := fun i => Classical.choose (hidx_ex i)
  have hidx_spec : ∀ i, ray (idx i) = (pB i, uB (pB i)) := fun i => Classical.choose_spec (hidx_ex i)
  have hidx_mono : StrictMono idx := by
    intro i j hij
    have harg : (asComplex (ray (idx i)).2).arg < (asComplex (ray (idx j)).2).arg := by
      rw [hidx_spec i, hidx_spec j]; exact hpB_mono hij
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at harg; exact lt_irrefl _ harg
    · exact lt_asymm harg (hray_mono hlt)
  -- Check consecutive `det2 (bu k) (bu (k+1)) > 0` using the 4 cardinal angles!
  obtain ⟨k0, hk0⟩ := hray_surj (pc0, uc0) (by simp [U])
  obtain ⟨k1, hk1⟩ := hray_surj (pc1, uc1) (by simp [U])
  obtain ⟨k2, hk2⟩ := hray_surj (pc2, uc2) (by simp [U])
  obtain ⟨k3, hk3⟩ := hray_surj (pc3, uc3) (by simp [U])
  have harg_k0 : (asComplex (bu k0)).arg = θ0 := by dsimp [bu]; rw [hk0]; exact huc0_a
  have harg_k1 : (asComplex (bu k1)).arg = θ1 := by dsimp [bu]; rw [hk1]; exact huc1_a
  have harg_k2 : (asComplex (bu k2)).arg = θ2 := by dsimp [bu]; rw [hk2]; exact huc2_a
  have harg_k3 : (asComplex (bu k3)).arg = θ3 := by dsimp [bu]; rw [hk3]; exact huc3_a
  have hdet_consec : ∀ k : Fin m, 0 < det2 (bu k) (bu (finRotate m k)) := by
    intro k
    rw [det2_unit_eq_sin_sub (hbu_norm k) (hbu_norm (finRotate m k))]
    by_cases hlast : k.1 + 1 < m
    · have hk_next : (finRotate m k).1 = k.1 + 1 := by
        rw [finRotate_val (by omega)]; exact Nat.mod_eq_of_lt hlast
      have hlt : k < finRotate m k := by show k.1 < (finRotate m k).1; omega
      have hpos : 0 < (asComplex (bu (finRotate m k))).arg - (asComplex (bu k)).arg := by
        linarith [hray_mono hlt]
      have hgap_lt : (asComplex (bu (finRotate m k))).arg - (asComplex (bu k)).arg < π := by
        -- Compare `k` with `k0, k1, k2, k3`:
        have hlo := Complex.neg_pi_lt_arg (asComplex (bu k))
        have hhi := Complex.arg_le_pi (asComplex (bu (finRotate m k)))
        by_cases c0 : k < k0
        · have hle : finRotate m k ≤ k0 := by show (finRotate m k).1 ≤ k0.1; have : k.1 < k0.1 := c0; omega
          have h1 : (asComplex (bu (finRotate m k))).arg ≤ θ0 := by
            rw [← harg_k0]; exact hray_mono.monotone hle
          linarith [hθ0.2, hlo]
        · push Not at c0
          by_cases c1 : k < k1
          · have hle : finRotate m k ≤ k1 := by show (finRotate m k).1 ≤ k1.1; have : k.1 < k1.1 := c1; omega
            have h1 : θ0 ≤ (asComplex (bu k)).arg := by rw [← harg_k0]; exact hray_mono.monotone c0
            have h2 : (asComplex (bu (finRotate m k))).arg ≤ θ1 := by rw [← harg_k1]; exact hray_mono.monotone hle
            linarith [hθ0.1, hθ1.2]
          · push Not at c1
            by_cases c2 : k < k2
            · have hle : finRotate m k ≤ k2 := by show (finRotate m k).1 ≤ k2.1; have : k.1 < k2.1 := c2; omega
              have h1 : θ1 ≤ (asComplex (bu k)).arg := by rw [← harg_k1]; exact hray_mono.monotone c1
              have h2 : (asComplex (bu (finRotate m k))).arg ≤ θ2 := by rw [← harg_k2]; exact hray_mono.monotone hle
              linarith [hθ1.1, hθ2.2]
            · push Not at c2
              by_cases c3 : k < k3
              · have hle : finRotate m k ≤ k3 := by show (finRotate m k).1 ≤ k3.1; have : k.1 < k3.1 := c3; omega
                have h1 : θ2 ≤ (asComplex (bu k)).arg := by rw [← harg_k2]; exact hray_mono.monotone c2
                have h2 : (asComplex (bu (finRotate m k))).arg ≤ θ3 := by rw [← harg_k3]; exact hray_mono.monotone hle
                linarith [hθ2.1, hθ3.2]
              · push Not at c3
                have h1 : θ3 ≤ (asComplex (bu k)).arg := by rw [← harg_k3]; exact hray_mono.monotone c3
                linarith [hθ3.1, hhi]
      exact Real.sin_pos_of_pos_of_lt_pi hpos hgap_lt
    · -- Wrap-around: `k = m - 1`, `finRotate m k = 0`!
      have hk_val : k.1 = m - 1 := by omega
      have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hk_val
      have hnext_eq : finRotate m k = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [finRotate_val (by omega), hk_val]; dsimp
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      have hle0 : (asComplex (bu (finRotate m k))).arg ≤ θ0 := by
        rw [hnext_eq, ← harg_k0]; exact hray_mono.monotone (by show 0 ≤ k0.1; omega)
      have hge3 : θ3 ≤ (asComplex (bu k)).arg := by
        rw [hk_eq, ← harg_k3]; exact hray_mono.monotone (by show k3.1 ≤ m - 1; omega)
      have hlo := Complex.neg_pi_lt_arg (asComplex (bu (finRotate m k)))
      have hhi := Complex.arg_le_pi (asComplex (bu k))
      have hshift : (asComplex (bu (finRotate m k))).arg - (asComplex (bu k)).arg =
          ((asComplex (bu (finRotate m k))).arg - (asComplex (bu k)).arg + 2 * π) - 2 * π := by ring
      rw [hshift, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ0.2, hθ3.1])
  -- Also `0 < det2 (bu (k+1) - bu k) (bu j - bu k)` for `j ≠ k, k+1`!
  have hdet_u3 : ∀ k j : Fin m, j ≠ k → j ≠ finRotate m k →
      0 < det2 (bu (finRotate m k) - bu k) (bu j - bu k) := by
    intro k j hjk hjnext
    have hcyc : ∀ α β γ : P2, det2 (β - α) (γ - α) = det2 (γ - β) (α - β) := fun α β γ => by
      simp [det2]; ring
    by_cases hlast : k.1 + 1 < m
    · have hk_next : (finRotate m k).1 = k.1 + 1 := by
        rw [finRotate_val (by omega)]; exact Nat.mod_eq_of_lt hlast
      have hlt1 : k < finRotate m k := by show k.1 < (finRotate m k).1; omega
      by_cases hj : j < k
      · rw [hcyc, hcyc]
        exact det2_unit_circle_pos (hbu_norm j) (hbu_norm k) (hbu_norm (finRotate m k))
          (hray_mono hj) (hray_mono hlt1)
      · have hjgt : finRotate m k < j := by
          show (finRotate m k).1 < j.1
          have : k.1 < j.1 := lt_of_le_of_ne (not_lt.mp hj) (fun h => hjk (Fin.ext h.symm))
          have : (finRotate m k).1 ≠ j.1 := fun h => hjnext (Fin.ext h.symm)
          omega
        exact det2_unit_circle_pos (hbu_norm k) (hbu_norm (finRotate m k)) (hbu_norm j)
          (hray_mono hlt1) (hray_mono hjgt)
    · have hk_val : k.1 = m - 1 := by omega
      have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hk_val
      have hnext_eq : finRotate m k = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [finRotate_val (by omega), hk_val]; dsimp
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      have h1 : finRotate m k < j := by
        rw [hnext_eq]; show 0 < j.1
        have : j.1 ≠ 0 := fun h => hjnext (Fin.ext (by rw [hnext_eq]; exact h))
        omega
      have h2 : j < k := by
        rw [hk_eq]; show j.1 < m - 1
        have : j.1 ≠ m - 1 := fun h => hjk (Fin.ext (by rw [hk_eq]; exact h))
        omega
      rw [hcyc]
      exact det2_unit_circle_pos (hbu_norm (finRotate m k)) (hbu_norm j) (hbu_norm k)
        (hray_mono h1) (hray_mono h2)
  -- Step 4: Choose `R` huge via `Filter.atTop`!
  have finset_ev : ∀ (S : Finset P2) (P : P2 → ℝ → Prop),
      (∀ x ∈ S, ∀ᶠ R : ℝ in Filter.atTop, P x R) →
      ∀ᶠ R : ℝ in Filter.atTop, ∀ x ∈ S, P x R := by
    intro S P h
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ hx => (Finset.notMem_empty _ hx).elim
    | insert a s _ ih =>
      filter_upwards [h a (Finset.mem_insert_self a s), ih (fun x hx => h x (Finset.mem_insert_of_mem hx))] with R ha hs x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact ha
      · exact hs x hxs
  have hev_Rpos : ∀ᶠ R : ℝ in Filter.atTop, 1 < R := Filter.eventually_atTop.mpr ⟨2, fun R hR => by linarith⟩
  have hev_q_not_C : ∀ᶠ R : ℝ in Filter.atTop, ∀ k : Fin m, ∀ x ∈ C, bp k + R • bu k ≠ x := by
    rw [Filter.eventually_all]
    intro k
    refine finset_ev C _ fun x _ => ?_
    filter_upwards [eventually_lin_pos (A := 1) (B := -‖bp k - x‖) zero_lt_one] with R hR heq
    have h1 : R = ‖bp k - x‖ := by
      have hdiff : R • bu k = x - bp k := by
        calc R • bu k = (bp k + R • bu k) - bp k := by abel
          _ = x - bp k := by rw [heq]
      have hn := congrArg norm hdiff
      rw [norm_smul, Real.norm_of_nonneg (by linarith [norm_nonneg (bp k - x)]), hbu_norm k,
        mul_one, norm_sub_rev] at hn
      exact hn
    linarith
  have hev_q_inj : ∀ᶠ R : ℝ in Filter.atTop, ∀ k j : Fin m, k ≠ j → bp k + R • bu k ≠ bp j + R • bu j := by
    rw [Filter.eventually_all]; intro k
    rw [Filter.eventually_all]; intro j
    by_cases hkj : k = j
    · exact Filter.Eventually.of_forall fun _ h => (h hkj).elim
    · have hne_u : 0 < ‖bu k - bu j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hkj (hbu_inj h)))
      filter_upwards [eventually_lin_pos (A := ‖bu k - bu j‖) (B := -‖bp j - bp k‖) hne_u, hev_Rpos] with R hR hR1 _ heq
      have hdiff : R • (bu k - bu j) = bp j - bp k := by
        rw [smul_sub]
        calc R • bu k - R • bu j = (bp k + R • bu k) - (bp j + R • bu j) + (bp j - bp k) := by abel
          _ = bp j - bp k := by rw [heq, sub_self, zero_add]
      have hn := congrArg norm hdiff
      rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hn
      linarith
  have hev_det_C : ∀ᶠ R : ℝ in Filter.atTop, ∀ k : Fin m, ∀ x ∈ C,
      0 < det2 ((bp (finRotate m k) + R • bu (finRotate m k)) - (bp k + R • bu k)) (x - (bp k + R • bu k)) := by
    rw [Filter.eventually_all]; intro k
    refine finset_ev C _ fun x _ => ?_
    have hA : 0 < det2 (bu k) (bu (finRotate m k)) := hdet_consec k
    let B0 := det2 (bp (finRotate m k) - bp k) (-bu k) + det2 (bu (finRotate m k) - bu k) (x - bp k)
    let D0 := det2 (bp (finRotate m k) - bp k) (x - bp k)
    filter_upwards [eventually_quad_pos (A := det2 (bu k) (bu (finRotate m k))) (B := B0) (D := D0) hA] with R hR
    have hexp : det2 ((bp (finRotate m k) + R • bu (finRotate m k)) - (bp k + R • bu k)) (x - (bp k + R • bu k)) =
        det2 (bu k) (bu (finRotate m k)) * R ^ 2 + B0 * R + D0 := by
      simp [B0, D0, det2]; ring
    linarith
  have hev_det_Q : ∀ᶠ R : ℝ in Filter.atTop, ∀ k j : Fin m, j ≠ k → j ≠ finRotate m k →
      0 < det2 ((bp (finRotate m k) + R • bu (finRotate m k)) - (bp k + R • bu k))
        ((bp j + R • bu j) - (bp k + R • bu k)) := by
    rw [Filter.eventually_all]; intro k
    rw [Filter.eventually_all]; intro j
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ h => (h hjk).elim
    · by_cases hjnext : j = finRotate m k
      · exact Filter.Eventually.of_forall fun _ _ h => (h hjnext).elim
      · have hA : 0 < det2 (bu (finRotate m k) - bu k) (bu j - bu k) := hdet_u3 k j hjk hjnext
        let B0 := det2 (bp (finRotate m k) - bp k) (bu j - bu k) + det2 (bu (finRotate m k) - bu k) (bp j - bp k)
        let D0 := det2 (bp (finRotate m k) - bp k) (bp j - bp k)
        filter_upwards [eventually_quad_pos (A := det2 (bu (finRotate m k) - bu k) (bu j - bu k))
            (B := B0) (D := D0) hA] with R hR _ _
        have hexp : det2 ((bp (finRotate m k) + R • bu (finRotate m k)) - (bp k + R • bu k))
            ((bp j + R • bu j) - (bp k + R • bu k)) =
            det2 (bu (finRotate m k) - bu k) (bu j - bu k) * R ^ 2 + B0 * R + D0 := by
          simp [B0, D0, det2]; ring
        linarith
  obtain ⟨R, hR1, hq_not_C_raw, hq_inj_raw, hdet_C_raw, hdet_Q_raw⟩ :=
    (hev_Rpos.and (hev_q_not_C.and (hev_q_inj.and (hev_det_C.and hev_det_Q)))).exists
  let q : Fin m → P2 := fun k => bp k + R • bu k
  have hq_not_C : ∀ k, q k ∉ C := fun k hk => hq_not_C_raw k (q k) hk rfl
  have hq_inj : Function.Injective q := fun k j h => by
    by_contra hne; exact hq_inj_raw k j hne h
  let V_Q : Finset P2 := C ∪ Finset.univ.image q
  let G_rays : Finset (P2 × P2) :=
    contactDarts C ∪ (Finset.univ.image fun k => (bp k, q k)) ∪
    (Finset.univ.image fun k => (q k, bp k))
  let G_Q : Finset (P2 × P2) :=
    G_rays ∪ (Finset.univ.image fun k => (q k, q (finRotate m k))) ∪
    (Finset.univ.image fun k => (q (finRotate m k), q k))
  have hQ_convex : ∀ k : Fin m, ∀ x ∈ V_Q, x ≠ q k → x ≠ q (finRotate m k) →
      0 < det2 (q (finRotate m k) - q k) (x - q k) := by
    intro k x hx hxk hxk1
    rcases Finset.mem_union.mp hx with hxC | hxQ
    · exact hdet_C_raw k x hxC
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxQ
      exact hdet_Q_raw k j (fun h => hxk (by rw [h])) (fun h => hxk1 (by rw [h]))
  -- Step 5: Verify `NonCrossing V_Q G_Q`, `NonCrossing V_Q G_rays`, `GraphConnected V_Q G_rays`!
  have hNC_C := contactDarts_nonCrossing hsep
  have hray_inner_pos : ∀ k : Fin m, ∀ z ∈ openSegment ℝ (bp k) (q k), 0 < ⟪z - bp k, bu k⟫_ℝ := by
    intro k z hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module']
    have hdiff : (t • (q k - bp k) + bp k) - bp k = (t * R) • bu k := by
      dsimp [q]; rw [add_sub_cancel_right, add_sub_cancel_left, mul_smul]
    rw [hdiff, inner_smul_left, real_inner_self_eq_norm_sq, hbu_norm k]
    simp only [conj_trivial, one_pow, mul_one]
    exact mul_pos ht.1 (by linarith)
  have hC_inner_nonpos : ∀ k : Fin m, ∀ x ∈ C, ⟪x - bp k, bu k⟫_ℝ ≤ 0 := fun k x hx => by
    by_cases hxp : x = bp k
    · rw [hxp, sub_self, inner_zero_left]
    · exact (hbu_lt k x hx hxp).le
  have hC_seg_inner_neg : ∀ k : Fin m, ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      ∀ z ∈ openSegment ℝ a b, ⟪z - bp k, bu k⟫_ℝ < 0 := by
    intro k a ha b hb hab z hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hsplit : AffineMap.lineMap a b t - bp k = (1 - t) • (a - bp k) + t • (b - bp k) := by
      rw [AffineMap.lineMap_apply_module']; module
    rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    have ha_le := hC_inner_nonpos k a ha
    have hb_le := hC_inner_nonpos k b hb
    by_cases hap : a = bp k
    · have hbp : b ≠ bp k := fun h => hab (hap.trans h.symm)
      have hb_lt := hbu_lt k b hb hbp
      nlinarith [ht.1, ht.2]
    · have ha_lt := hbu_lt k a ha hap
      nlinarith [ht.1, ht.2]
  have hray_disj_ray : ∀ k j : Fin m, k ≠ j →
      Disjoint (openSegment ℝ (bp k) (q k)) (openSegment ℝ (bp j) (q j)) := by
    intro k j hkj
    rw [Set.disjoint_left]
    intro z hzk hzj
    rw [openSegment_eq_image_lineMap] at hzk hzj
    obtain ⟨tk, htk, rfl⟩ := hzk
    obtain ⟨tj, htj, heq⟩ := hzj
    have heq1 : AffineMap.lineMap (bp k) (q k) tk = bp k + (tk * R) • bu k := by
      rw [AffineMap.lineMap_apply_module']; dsimp [q]; rw [add_sub_cancel_left, mul_smul, add_comm]
    have heq2 : AffineMap.lineMap (bp j) (q j) tj = bp j + (tj * R) • bu j := by
      rw [AffineMap.lineMap_apply_module']; dsimp [q]; rw [add_sub_cancel_left, mul_smul, add_comm]
    rw [heq1, heq2] at heq
    by_cases hbp_eq : bp k = bp j
    · rw [hbp_eq] at heq
      have hsc : (tk * R) • bu k = (tj * R) • bu j := add_left_cancel heq.symm
      have hnorm := congrArg norm hsc
      rw [norm_smul, norm_smul, hbu_norm k, hbu_norm j, mul_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg htk.1.le (by linarith)),
        Real.norm_of_nonneg (mul_nonneg htj.1.le (by linarith))] at hnorm
      rw [hnorm] at hsc
      have hu_eq : bu k = bu j := smul_right_injective P2 (mul_pos htj.1 (by linarith)).ne' hsc
      exact hkj (hbu_inj hu_eq)
    · exact supporting_rays_disjoint (hbu_norm k) (hbu_norm j)
        (hbu_lt k (bp j) (hbp_mem j) (Ne.symm hbp_eq))
        (hbu_lt j (bp k) (hbp_mem k) hbp_eq)
        (mul_nonneg htk.1.le (by linarith)) (mul_nonneg htj.1.le (by linarith)) heq.symm
  have hrot_m_ne : ∀ k : Fin m, finRotate m k ≠ k := by
    intro k h
    have hv := congrArg Fin.val h
    rw [finRotate_val (by omega)] at hv
    by_cases hk : k.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hk] at hv; omega
    · rw [show k.1 + 1 = m by omega, Nat.mod_self] at hv; omega
  have hNC_Q : NonCrossing V_Q G_Q := by
    -- Helper: classify darts of `G_Q` into C-darts, rays, or outer edges!
    have hmem_VQ : ∀ z ∈ G_Q, z.1 ∈ V_Q ∧ z.2 ∈ V_Q ∧ z.1 ≠ z.2 := by
      intro z hz
      simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with (((hC_z | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · have h := hNC_C.mem_V z hC_z
        exact ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
      · exact ⟨Finset.mem_union_left _ (hbp_mem k), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
          fun h => hq_not_C k (by rw [← show bp k = q k from h]; exact hbp_mem k)⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)), Finset.mem_union_left _ (hbp_mem k),
          fun h => hq_not_C k (by rw [show q k = bp k from h]; exact hbp_mem k)⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          fun h => hrot_m_ne k (hq_inj h.symm)⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
          fun h => hrot_m_ne k (hq_inj h)⟩
    have hsymm_Q : ∀ z ∈ G_Q, (z.2, z.1) ∈ G_Q := by
      intro z hz
      simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with (((hC_z | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · left; left; left; left; exact hNC_C.symm z hC_z
      · left; left; right; exact ⟨k, rfl⟩
      · left; left; left; right; exact ⟨k, rfl⟩
      · right; exact ⟨k, rfl⟩
      · left; right; exact ⟨k, rfl⟩
    have houter_clear_pt : ∀ k : Fin m, ∀ x ∈ V_Q, x ∉ openSegment ℝ (q k) (q (finRotate m k)) := by
      intro k x hx hmem
      have hne1 : x ≠ q k := by
        intro h; subst h; exact hrot_m_ne k (hq_inj (left_mem_openSegment_iff.mp hmem).symm)
      have hne2 : x ≠ q (finRotate m k) := by
        intro h; subst h; exact hrot_m_ne k (hq_inj (right_mem_openSegment_iff.mp hmem).symm)
      have hpos := hQ_convex k x hx hne1 hne2
      have hz0 := openSegment_det2_eq_zero hmem
      linarith
    have houter_clear_edge : ∀ k : Fin m, ∀ w ∈ G_Q,
        w ≠ (q k, q (finRotate m k)) → w ≠ (q (finRotate m k), q k) →
        Disjoint (openSegment ℝ (q k) (q (finRotate m k))) (openSegment ℝ w.1 w.2) := by
      intro k w hw hne1 hne2
      have hmV := hmem_VQ w hw
      have h1_nn : 0 ≤ det2 (q (finRotate m k) - q k) (w.1 - q k) := by
        by_cases h1 : w.1 = q k
        · rw [h1, sub_self]; simp [det2]
        · by_cases h2 : w.1 = q (finRotate m k)
          · rw [h2, det2_self]
          · exact (hQ_convex k w.1 hmV.1 h1 h2).le
      have h2_nn : 0 ≤ det2 (q (finRotate m k) - q k) (w.2 - q k) := by
        by_cases h1 : w.2 = q k
        · rw [h1, sub_self]; simp [det2]
        · by_cases h2 : w.2 = q (finRotate m k)
          · rw [h2, det2_self]
          · exact (hQ_convex k w.2 hmV.2.1 h1 h2).le
      have hpos : 0 < det2 (q (finRotate m k) - q k) (w.1 - q k) ∨
          0 < det2 (q (finRotate m k) - q k) (w.2 - q k) := by
        by_cases h1 : w.1 = q k
        · right
          have h2a : w.2 ≠ q k := fun h => hmV.2.2 (h1.trans h.symm)
          have h2b : w.2 ≠ q (finRotate m k) := fun h => hne1 (Prod.ext h1 h)
          exact hQ_convex k w.2 hmV.2.1 h2a h2b
        · by_cases h1b : w.1 = q (finRotate m k)
          · right
            have h2a : w.2 ≠ q k := fun h => hne2 (Prod.ext h1b h)
            have h2b : w.2 ≠ q (finRotate m k) := fun h => hmV.2.2 (h1b.trans h.symm)
            exact hQ_convex k w.2 hmV.2.1 h2a h2b
          · left; exact hQ_convex k w.1 hmV.1 h1 h1b
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have h0 := openSegment_det2_eq_zero hz1
      have hp := openSegment_det2_pos_of_endpoints h1_nn h2_nn hpos z hz2
      linarith
    have hray_clear_pt : ∀ k : Fin m, ∀ x ∈ V_Q, x ∉ openSegment ℝ (bp k) (q k) := by
      intro k x hx hmem
      rcases Finset.mem_union.mp hx with hxC | hxQ
      · have h1 := hray_inner_pos k x hmem
        have h2 := hC_inner_nonpos k x hxC
        linarith
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxQ
        by_cases hjk : j = k
        · subst hjk
          exact hq_not_C j ((right_mem_openSegment_iff.mp hmem).symm ▸ hbp_mem j)
        · rw [openSegment_eq_image_lineMap] at hmem
          obtain ⟨t, ht, hteq⟩ := hmem
          have heq1 : AffineMap.lineMap (bp k) (q k) t = bp k + (t * R) • bu k := by
            rw [AffineMap.lineMap_apply_module']; dsimp [q]; rw [add_sub_cancel_left, mul_smul]; abel
          rw [heq1] at hteq
          by_cases hbp_eq : bp k = bp j
          · have hsc : (t * R) • bu k = R • bu j := by
              have : bp k + (t * R) • bu k = bp k + R • bu j := by rw [hteq, hbp_eq]
              exact add_left_cancel this
            have hnorm := congrArg norm hsc
            rw [norm_smul, norm_smul, hbu_norm k, hbu_norm j, mul_one, mul_one,
              Real.norm_of_nonneg (mul_nonneg ht.1.le (by linarith)),
              Real.norm_of_nonneg (by linarith)] at hnorm
            have : t * R < R := by nlinarith [ht.2]
            linarith
          · exact supporting_rays_disjoint (hbu_norm k) (hbu_norm j)
              (hbu_lt k (bp j) (hbp_mem j) (Ne.symm hbp_eq))
              (hbu_lt j (bp k) (hbp_mem k) hbp_eq)
              (mul_nonneg ht.1.le (by linarith)) (by linarith) hteq
    have hC_mem_GQ : ∀ z ∈ contactDarts C, z ∈ G_Q := fun z hz =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
    have hray_mem_GQ : ∀ k : Fin m, (bp k, q k) ∈ G_Q := fun k =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))))
    have hray_ne_outer : ∀ k j : Fin m, (bp k, q k) ≠ (q j, q (finRotate m j)) ∧
        (bp k, q k) ≠ (q (finRotate m j), q j) := fun k j =>
      ⟨fun h => by have h1 : bp k = q j := congrArg Prod.fst h; exact hq_not_C j (h1 ▸ hbp_mem k),
       fun h => by have h1 : bp k = q (finRotate m j) := congrArg Prod.fst h; exact hq_not_C (finRotate m j) (h1 ▸ hbp_mem k)⟩
    have hC_ne_outer : ∀ z ∈ contactDarts C, ∀ j : Fin m,
        z ≠ (q j, q (finRotate m j)) ∧ z ≠ (q (finRotate m j), q j) := fun z hz j =>
      ⟨fun h => by have h1 : z.1 = q j := congrArg Prod.fst h; exact hq_not_C j (h1 ▸ (hNC_C.mem_V z hz).1),
       fun h => by have h1 : z.1 = q (finRotate m j) := congrArg Prod.fst h; exact hq_not_C (finRotate m j) (h1 ▸ (hNC_C.mem_V z hz).1)⟩
    refine ⟨hmem_VQ, hsymm_Q, ?_, ?_⟩
    · intro z hz x hx
      simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with (((hC_z | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · rcases Finset.mem_union.mp hx with hxC | hxQ
        · exact hNC_C.vertex_clear z hC_z x hxC
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxQ
          intro hmem
          have hmC := hNC_C.mem_V z hC_z
          have hneg := hC_seg_inner_neg k z.1 hmC.1 z.2 hmC.2.1 hmC.2.2 (q k) hmem
          have hpos : 0 < ⟪q k - bp k, bu k⟫_ℝ := by
            dsimp [q]; rw [add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, hbu_norm k]
            simp only [conj_trivial, one_pow, mul_one]; linarith
          linarith
      · exact hray_clear_pt k x hx
      · rw [openSegment_symm]; exact hray_clear_pt k x hx
      · exact houter_clear_pt k x hx
      · rw [openSegment_symm]; exact houter_clear_pt k x hx
    · intro z hz w hw hne1 hne2
      simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with (((hC_z | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
        rcases hw with (((hC_w | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
        · exact hNC_C.edge_clear z hC_z w hC_w hne1 hne2
        · rw [Set.disjoint_left]; intro x hx1 hx2
          have hmC := hNC_C.mem_V z hC_z
          linarith [hC_seg_inner_neg k z.1 hmC.1 z.2 hmC.2.1 hmC.2.2 x hx1, hray_inner_pos k x hx2]
        · rw [Set.disjoint_left]; intro x hx1 hx2
          rw [openSegment_symm] at hx2
          have hmC := hNC_C.mem_V z hC_z
          linarith [hC_seg_inner_neg k z.1 hmC.1 z.2 hmC.2.1 hmC.2.2 x hx1, hray_inner_pos k x hx2]
        · exact (houter_clear_edge k z (hC_mem_GQ z hC_z) (hC_ne_outer z hC_z k).1 (hC_ne_outer z hC_z k).2).symm
        · dsimp only; rw [openSegment_symm ℝ (q (finRotate m k)) (q k)]
          exact (houter_clear_edge k z (hC_mem_GQ z hC_z) (hC_ne_outer z hC_z k).1 (hC_ne_outer z hC_z k).2).symm
      · simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
        rcases hw with (((hC_w | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rw [Set.disjoint_left]; intro x hx1 hx2
          have hmC := hNC_C.mem_V w hC_w
          linarith [hC_seg_inner_neg k w.1 hmC.1 w.2 hmC.2.1 hmC.2.2 x hx2, hray_inner_pos k x hx1]
        · exact hray_disj_ray k j (fun h => hne1 (by rw [h]))
        · dsimp only; rw [openSegment_symm ℝ (q j) (bp j)]
          exact hray_disj_ray k j (fun h => hne2 (by rw [h]))
        · exact (houter_clear_edge j (bp k, q k) (hray_mem_GQ k) (hray_ne_outer k j).1 (hray_ne_outer k j).2).symm
        · dsimp only; rw [openSegment_symm ℝ (q (finRotate m j)) (q j)]
          exact (houter_clear_edge j (bp k, q k) (hray_mem_GQ k) (hray_ne_outer k j).1 (hray_ne_outer k j).2).symm
      · dsimp only; rw [openSegment_symm ℝ (q k) (bp k)]
        simp only [G_Q, G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
        rcases hw with (((hC_w | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rw [Set.disjoint_left]; intro x hx1 hx2
          have hmC := hNC_C.mem_V w hC_w
          linarith [hC_seg_inner_neg k w.1 hmC.1 w.2 hmC.2.1 hmC.2.2 x hx2, hray_inner_pos k x hx1]
        · exact hray_disj_ray k j (fun h => hne2 (by rw [h]))
        · dsimp only; rw [openSegment_symm ℝ (q j) (bp j)]
          exact hray_disj_ray k j (fun h => hne1 (by rw [h]))
        · exact (houter_clear_edge j (bp k, q k) (hray_mem_GQ k) (hray_ne_outer k j).1 (hray_ne_outer k j).2).symm
        · dsimp only; rw [openSegment_symm ℝ (q (finRotate m j)) (q j)]
          exact (houter_clear_edge j (bp k, q k) (hray_mem_GQ k) (hray_ne_outer k j).1 (hray_ne_outer k j).2).symm
      · exact houter_clear_edge k w hw hne1 hne2
      · rw [openSegment_symm]
        exact houter_clear_edge k w hw hne2 hne1
  have hGrays_sub_GQ : G_rays ⊆ G_Q :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hNC_rays : NonCrossing V_Q G_rays :=
    ⟨fun z hz => hNC_Q.mem_V z (hGrays_sub_GQ hz),
     fun z hz => by
       simp only [G_rays, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
       rcases hz with (hC_z | ⟨k, rfl⟩) | ⟨k, rfl⟩
       · left; left; exact hNC_C.symm z hC_z
       · right; exact ⟨k, rfl⟩
       · left; right; exact ⟨k, rfl⟩,
     fun z hz x hx => hNC_Q.vertex_clear z (hGrays_sub_GQ hz) x hx,
     fun z hz w hw h1 h2 => hNC_Q.edge_clear z (hGrays_sub_GQ hz) w (hGrays_sub_GQ hw) h1 h2⟩
  have hConn_rays : GraphConnected V_Q G_rays := by
    have hreach_C : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (fun a b => (a, b) ∈ G_rays) x y :=
      fun x hx y hy => Relation.ReflTransGen.mono
        (fun a b hab => Finset.mem_union_left _ (Finset.mem_union_left _ hab)) x y (hconn x hx y hy)
    intro u hu v hv
    have hu_to_C : ∃ u' ∈ C, Relation.ReflTransGen (fun a b => (a, b) ∈ G_rays) u u' := by
      rcases Finset.mem_union.mp hu with huC | huQ
      · exact ⟨u, huC, Relation.ReflTransGen.refl⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huQ
        exact ⟨bp k, hbp_mem k, Relation.ReflTransGen.single
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩
    have hv_from_C : ∃ v' ∈ C, Relation.ReflTransGen (fun a b => (a, b) ∈ G_rays) v' v := by
      rcases Finset.mem_union.mp hv with hvC | hvQ
      · exact ⟨v, hvC, Relation.ReflTransGen.refl⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvQ
        exact ⟨bp k, hbp_mem k, Relation.ReflTransGen.single
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))⟩
    obtain ⟨u', hu'C, h1⟩ := hu_to_C
    obtain ⟨v', hv'C, h2⟩ := hv_from_C
    exact h1.trans ((hreach_C u' hu'C v' hv'C).trans h2)
  have hConn_Q : GraphConnected V_Q G_Q := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun _ _ h => hGrays_sub_GQ h) u v (hConn_rays u hu v hv)
  exact ⟨{
    pB := pB
    pB_mem := hpB_mem
    pB_inj := hpB_inj
    turnB := turnB
    turnB_pos := hturnB_pos
    turnB_sum := hturnB_sum
    chordB_ne := hchordB_ne
    turnB_chords := hturnB_chords
    m := m
    hm := hm
    bp := bp
    bp_mem := hbp_mem
    q := q
    q_inj := hq_inj
    q_not_C := hq_not_C
    idx := idx
    idx_strictMono := hidx_mono
    bp_idx := fun i => by dsimp [bp]; rw [hidx_spec i]
    V_Q := V_Q
    hV_Q := rfl
    G_rays := G_rays
    hG_rays := rfl
    G_Q := G_Q
    hG_Q := rfl
    hNC_Q := hNC_Q
    hNC_rays := hNC_rays
    hConn_rays := hConn_rays
    hConn_Q := hConn_Q
    hQ_convex := hQ_convex
  }⟩

private theorem NonCrossing.euler_eq_of_three_vertices {V : Finset P2}
    {E : Finset (P2 × P2)} (hE : NonCrossing V E) (hV : 3 ≤ V.card)
    (hc : GraphConnected V E) :
    2 * V.card + 2 * orbitCount hE.toCombMap.phi = E.card + 4 := by
  obtain ⟨T,hT,hET,hmax⟩ := hE.exists_maximal_extension
  have hcT : GraphConnected V T := fun a ha b hb =>
    Relation.ReflTransGen.mono (fun _ _ h => hET h) a b (hc a ha b hb)
  obtain ⟨_,_,he,_⟩ := maximal_exposed_vertices_one_orbit hT hV hcT hmax
  exact hE.restrict_euler_eq hT hET (by omega) hc he

private lemma beta_gap_of_inside_sector {p u w z : P2}
    (hu : p ≠ u) (hw : p ≠ w) (hz : p ≠ z)
    (h₁ : 0 < det2 (w - p) (z - p)) (h₂ : 0 < det2 (z - p) (u - p)) :
    dartGap (p,u) (p,w) < dartGap (p,u) (p,z) := by
  have hA := (dartGap_lt_pi_iff_det (p,w) (p,z) hw hz).mpr h₁
  have hB := (dartGap_lt_pi_iff_det (p,z) (p,u) hz hu).mpr h₂
  have hsum := dartGap_add (p,w) (p,z) (p,u) (by linarith)
  have hne₁ : dartArg (p,w) ≠ dartArg (p,u) := by
    intro he
    have hg : dartGap (p,w) (p,u) = 2 * π := by simp [dartGap,he]
    linarith
  have hne₂ : dartArg (p,z) ≠ dartArg (p,u) := by
    intro he
    have hg : dartGap (p,z) (p,u) = 2 * π := by simp [dartGap,he]
    linarith [pi_pos]
  have hcomp := dartGap_add_reverse hne₁
  have hcomp' := dartGap_add_reverse hne₂
  linarith [(dartGap_bounds (p,w) (p,z)).1]

private noncomputable def EnclosingPolygonData.rim {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) : {z // z ∈ Q.G_Q} :=
  ⟨(Q.q i,Q.q (finRotate Q.m i)), by
    rw [Q.hG_Q]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

private lemma EnclosingPolygonData.phi_rim {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) :
    Q.hNC_Q.toCombMap.phi (Q.rim i) = Q.rim (finRotate Q.m i) := by
  let M := Q.hNC_Q.toCombMap
  let j := finRotate Q.m i
  let k := finRotate Q.m j
  let p := Q.q j
  let u := Q.q i
  let w := Q.q k
  let d := M.alpha (Q.rim i)
  let e := M.sigma d
  let z := e.1.2
  have hm := Q.hm
  have hstep (i : Fin Q.m) : (finRotate Q.m i).val = (if i.val + 1 < Q.m then i.val + 1 else 0) := by
    rw [finRotate_val (by omega)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.val + 1 = Q.m by omega, Nat.mod_self]
  have hjval : j.val = _ := hstep i
  have hkval : k.val = _ := hstep j
  have hj : j ≠ i := by
    intro h
    have hh := congrArg Fin.val h
    split_ifs at hjval <;> omega
  have hk : k ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    split_ifs at hkval <;> omega
  have hki : k ≠ i := by
    intro h
    have hh := congrArg Fin.val h
    split_ifs at hjval <;> split_ifs at hkval <;> omega
  have hu : p ≠ u := fun h => hj (Q.q_inj h)
  have hw : p ≠ w := fun h => hk (Q.q_inj h).symm
  have huw : u ≠ w := fun h => hki (Q.q_inj h).symm
  have hp : e.1.1 = p := M.sigma_fst d
  have he : e.1 = (p,z) := Prod.ext hp rfl
  have hz : p ≠ z := by
    have := (M.mem_V _ e.2).2.2
    rwa [he] at this
  have hmin := Q.hNC_Q.sigma_minimizes_dartGap d (Q.rim j) rfl
  change dartGap (p,u) e.1 ≤ dartGap (p,u) (p,w) at hmin
  rw [he] at hmin
  by_cases hzw : z = w
  · exact Subtype.ext (he.trans (congrArg (Prod.mk p) hzw))
  have hzV : z ∈ Q.V_Q := (M.mem_V _ e.2).2.1
  have hpV : p ∈ Q.V_Q := (M.mem_V _ (Q.rim j).2).1
  have hwV : w ∈ Q.V_Q := (M.mem_V _ (Q.rim j).2).2.1
  have hdet : 0 < det2 (w - p) (u - p) :=
    Q.hQ_convex j u (M.mem_V _ (Q.rim i).2).1 hu.symm huw
  by_cases hzu : z = u
  · have hs : dartGap (p,w) (p,u) < π :=
      (dartGap_lt_pi_iff_det _ _ hw hu).mpr hdet
    have harg : dartArg (p,w) ≠ dartArg (p,u) := by
      intro h
      unfold dartGap at hs
      simp [h,pi_pos] at hs
    have hsum := dartGap_add_reverse harg
    rw [hzu] at hmin
    have hself : dartGap (p,u) (p,u) = 2 * π := by simp [dartGap]
    linarith [(dartGap_bounds (p,w) (p,u)).1]
  · have h₁ : 0 < det2 (w - p) (z - p) := Q.hQ_convex j z hzV hz.symm hzw
    have h₂ : 0 < det2 (z - p) (u - p) := by
      have hh := Q.hQ_convex i z hzV hzu hz.symm
      change 0 < det2 (p - u) (z - u) at hh
      convert hh using 1
      simp only [det2, PiLp.sub_apply]
      ring
    exact (not_lt_of_ge hmin (beta_gap_of_inside_sector hu hw hz h₁ h₂)).elim

private lemma EnclosingPolygonData.rim_orbit {C B : Finset P2}
    (Q : EnclosingPolygonData C B) :
    let i₀ : Fin Q.m := ⟨0, by linarith [Q.hm]⟩
    orbitOf Q.hNC_Q.toCombMap.phi (Q.rim i₀) = Finset.univ.image Q.rim := by
  intro i₀
  let M := Q.hNC_Q.toCombMap
  have hpow (k : ℕ) (hk : k < Q.m) :
      (M.phi ^ k) (Q.rim i₀) = Q.rim ⟨k,hk⟩ := by
    induction k with
    | zero => simp [i₀]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), Q.phi_rim]
      congr 1
      apply Fin.ext
      rw [finRotate_val (by linarith [Q.hm])]
      exact Nat.mod_eq_of_lt hk
  ext d
  rw [mem_orbitOf_iff]
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (ih ⟨(k : ℤ),by simp⟩)
      rw [← hi, Q.phi_rim]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(i.val : ℤ), by rw [zpow_natCast]; exact hpow i.val i.isLt⟩

private noncomputable def EnclosingPolygonData.rayIn {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) : {z // z ∈ Q.G_Q} :=
  ⟨(Q.bp i,Q.q i), by
    rw [Q.hG_Q,Q.hG_rays]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))⟩

private lemma EnclosingPolygonData.outgoing_at_rim {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) (d : {z // z ∈ Q.G_Q})
    (hd : d.1.1 = Q.q i) :
    let M := Q.hNC_Q.toCombMap
    d = Q.rim i ∨ d = M.alpha (Q.rayIn i) ∨
      d = M.alpha (Q.rim ((finRotate Q.m).symm i)) := by
  intro M
  let z := d.1
  have hm : z ∈ Q.G_Q := d.2
  rw [Q.hG_Q,Q.hG_rays] at hm
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
  rcases hm with (((hc | ⟨j,hj⟩) | ⟨j,hj⟩) | ⟨j,hj⟩) | ⟨j,hj⟩
  · have hh : d.1.1 ∈ C := by
      have h : d.1 ∈ (C ×ˢ C).filter (fun z => dist z.1 z.2 = 1) := hc
      exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    exact (Q.q_not_C i (hd ▸ hh)).elim
  · exact (Q.q_not_C i ((congrArg Prod.fst hj).trans hd ▸ Q.bp_mem j)).elim
  · have hji := Q.q_inj ((congrArg Prod.fst hj).trans hd)
    subst j
    exact Or.inr (Or.inl (Subtype.ext hj.symm))
  · have hji := Q.q_inj ((congrArg Prod.fst hj).trans hd)
    subst j
    exact Or.inl (Subtype.ext hj.symm)
  · have hji : finRotate Q.m j = i := Q.q_inj ((congrArg Prod.fst hj).trans hd)
    have hji' : j = (finRotate Q.m).symm i := by
      rw [← hji, Equiv.symm_apply_apply]
    subst j
    exact Or.inr (Or.inr (Subtype.ext hj.symm))

/-- At each polygon vertex the forward rim turns into the supporting ray
when entered from the reverse rim, and the supporting ray turns back along
the reverse rim when entered from the interior. -/
private lemma EnclosingPolygonData.phi_ray_and_reverse_rim {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) :
    let M := Q.hNC_Q.toCombMap
    M.phi (M.alpha (Q.rim i)) = M.alpha (Q.rayIn i) ∧
    M.phi (Q.rayIn i) = M.alpha (Q.rim ((finRotate Q.m).symm i)) := by
  intro M
  let a := Q.rim i
  let b := M.alpha (Q.rayIn i)
  let c := M.alpha (Q.rim ((finRotate Q.m).symm i))
  have hap : a.1.1 = Q.q i := rfl
  have hbp : b.1.1 = Q.q i := rfl
  have hcp : c.1.1 = Q.q i := by
    change Q.q (finRotate Q.m ((finRotate Q.m).symm i)) = _
    rw [Equiv.apply_symm_apply]
  have hca : M.sigma c = a := by
    change M.phi (Q.rim ((finRotate Q.m).symm i)) = Q.rim i
    rw [Q.phi_rim, Equiv.apply_symm_apply]
  have hab : a ≠ b := by
    intro he
    have hh : Q.q (finRotate Q.m i) = Q.bp i :=
      congrArg (fun z : {z // z ∈ Q.G_Q} => z.1.2) he
    exact Q.q_not_C _ (hh.symm ▸ Q.bp_mem i)
  have hbc : b ≠ c := by
    intro he
    have hh : Q.bp i = Q.q ((finRotate Q.m).symm i) :=
      congrArg (fun z : {z // z ∈ Q.G_Q} => z.1.2) he
    exact Q.q_not_C _ (hh ▸ Q.bp_mem i)
  have hac : a ≠ c := by
    intro he
    have hh := congrArg (fun z : {z // z ∈ Q.G_Q} => z.1.2) he
    have hi : finRotate Q.m (finRotate Q.m i) = i := by
      have hh' : finRotate Q.m i = (finRotate Q.m).symm i := Q.q_inj hh
      rw [hh', Equiv.apply_symm_apply]
    have hm := Q.hm
    have step (i : Fin Q.m) :
        (finRotate Q.m i).val = (if i.val + 1 < Q.m then i.val + 1 else 0) := by
      rw [finRotate_val (by omega)]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show i.val + 1 = Q.m by omega, Nat.mod_self]
    have hv := congrArg Fin.val hi
    rw [step (finRotate Q.m i), step i] at hv
    split_ifs at hv <;> omega
  have hab' : M.sigma a = b := by
    have hs : (M.sigma a).1.1 = Q.q i := (M.sigma_fst a).trans hap
    rcases Q.outgoing_at_rim i (M.sigma a) hs with h | h | h
    · exact (hac (M.sigma.injective (h.trans hca.symm))).elim
    · exact h
    · exfalso
      have hb' : M.sigma.SameCycle a b := M.sigma_trans a b (hap.trans hbp.symm)
      obtain ⟨n,hn⟩ := hb'.exists_nat_pow_eq
      have hclosed (k : ℕ) : (M.sigma ^ k) a = a ∨ (M.sigma ^ k) a = c := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h' | h'
          · right
            rw [h']
            exact h
          · left
            rw [h']
            exact hca
      rcases hclosed n with h' | h'
      · exact hab (h'.symm.trans hn)
      · exact hbc (hn.symm.trans h')
  have hbc' : M.sigma b = c := by
    have hs : (M.sigma b).1.1 = Q.q i := (M.sigma_fst b).trans hbp
    rcases Q.outgoing_at_rim i (M.sigma b) hs with h | h | h
    · exact (hbc (M.sigma.injective (h.trans hca.symm))).elim
    · exact (hab (M.sigma.injective (hab'.trans h.symm))).elim
    · exact h
  exact ⟨hab',hbc'⟩

private lemma EnclosingPolygonData.rim_darts_card {C B : Finset P2}
    (Q : EnclosingPolygonData C B) : Q.G_Q.card = Q.G_rays.card + 2 * Q.m := by
  let R := Finset.univ.image fun i : Fin Q.m => (Q.q i,Q.q (finRotate Q.m i))
  let S := Finset.univ.image fun i : Fin Q.m => (Q.q (finRotate Q.m i),Q.q i)
  have hno {i j : Fin Q.m} : (Q.q i,Q.q j) ∉ Q.G_rays := by
    intro h
    rw [Q.hG_rays] at h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with (h | ⟨k,hk⟩) | ⟨k,hk⟩
    · exact Q.q_not_C i (mem_contactDarts.mp h).1
    · have he : Q.bp k = Q.q i := congrArg Prod.fst hk
      exact Q.q_not_C i (he ▸ Q.bp_mem k)
    · have he : Q.bp k = Q.q j := congrArg Prod.snd hk
      exact Q.q_not_C j (he ▸ Q.bp_mem k)
  have hR : Disjoint Q.G_rays R := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hR
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hR
    exact hno hz
  have hS : Disjoint (Q.G_rays ∪ R) S := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hno hz
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
      have h₁ : i = finRotate Q.m j := Q.q_inj (congrArg Prod.fst hi)
      have h₂ : finRotate Q.m i = j := Q.q_inj (congrArg Prod.snd hi)
      have hm := Q.hm
      have step (i : Fin Q.m) :
          (finRotate Q.m i).val = (if i.val + 1 < Q.m then i.val + 1 else 0) := by
        rw [finRotate_val (by omega)]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [show i.val + 1 = Q.m by omega, Nat.mod_self]
      have hv := congrArg Fin.val (congrArg (finRotate Q.m) h₁ ▸ h₂)
      change (finRotate Q.m (finRotate Q.m j)).val = j.val at hv
      rw [step (finRotate Q.m j), step j] at hv
      split_ifs at hv <;> omega
  have hRc : R.card = Q.m := by
    unfold R
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j he
      exact Q.q_inj (congrArg Prod.fst he)
  have hSc : S.card = Q.m := by
    unfold S
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j he
      exact Q.q_inj (congrArg Prod.snd he)
  rw [Q.hG_Q]
  change ((Q.G_rays ∪ R) ∪ S).card = _
  rw [Finset.card_union_of_disjoint hS, Finset.card_union_of_disjoint hR, hRc,hSc]
  omega

/-- Adding the rim increases the number of face orbits by its length. -/
private lemma EnclosingPolygonData.rim_orbit_count {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (hC : 3 ≤ C.card) :
    orbitCount Q.hNC_Q.toCombMap.phi = orbitCount Q.hNC_rays.toCombMap.phi + Q.m := by
  have hCV : C ⊆ Q.V_Q := by rw [Q.hV_Q]; exact Finset.subset_union_left
  have hV : 3 ≤ Q.V_Q.card := hC.trans (Finset.card_le_card hCV)
  have hQ := Q.hNC_Q.euler_eq_of_three_vertices hV Q.hConn_Q
  have hR := Q.hNC_rays.euler_eq_of_three_vertices hV Q.hConn_rays
  have hE := Q.rim_darts_card
  omega

/-- Unchanged orbits in an extended permutation inject into the old
orbits. At least one old orbit is excluded if one old dart exits into the cut. -/
private lemma orbits_avoiding_cut_card_le {α β : Type*} [Fintype α] [Fintype β]
    (P : Equiv.Perm α) (R : Equiv.Perm β) (j : α ↪ β) (K : Finset β)
    (hdom : ∀ x ∉ K, ∃ a, j a = x)
    (hstep : ∀ a, R (j a) ∉ K → R (j a) = j (P a))
    (hcut : ∃ a, R (j a) ∈ K) :
    ((orbitsOf R).filter fun O => Disjoint O K).card + 1 ≤ orbitCount P := by
  classical
  obtain ⟨a₀,ha₀⟩ := hcut
  let S := (orbitsOf R).filter fun O => Disjoint O K
  let T := (orbitsOf P).erase (orbitOf P a₀)
  have hc : ∀ O ∈ S, ∃ A ∈ T, A.map j = O := by
    intro O hO
    obtain ⟨hO,hd⟩ := Finset.mem_filter.mp hO
    obtain ⟨x,rfl⟩ := (mem_orbitsOf_iff R).mp hO
    have hx : x ∈ orbitOf R x := (mem_orbitOf_iff R).mpr Equiv.Perm.SameCycle.rfl
    obtain ⟨a,rfl⟩ := hdom x (fun h => Finset.disjoint_left.mp hd hx h)
    have hpow (n : ℕ) : (R ^ n) (j a) = j ((P ^ n) a) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        apply hstep
        rw [← ih, ← Equiv.Perm.mul_apply, ← pow_succ']
        exact fun h => Finset.disjoint_left.mp hd ((mem_orbitOf_iff R).mpr
          ⟨((n + 1 : ℕ) : ℤ),by rw [zpow_natCast]⟩) h
    have hEq : (orbitOf P a).map j = orbitOf R (j a) := by
      ext z
      simp only [Finset.mem_map, mem_orbitOf_iff]
      constructor
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨n,rfl⟩ := hb.exists_nat_pow_eq
        exact ⟨(n : ℤ),by simpa using hpow n⟩
      · intro hz
        obtain ⟨n,rfl⟩ := hz.exists_nat_pow_eq
        exact ⟨(P ^ n) a, ⟨(n : ℤ),by simp⟩,(hpow n).symm⟩
    refine ⟨orbitOf P a,Finset.mem_erase.mpr ⟨?_,(mem_orbitsOf_iff P).mpr ⟨a,rfl⟩⟩,hEq⟩
    intro he
    have ham : a₀ ∈ orbitOf P a := he ▸ (mem_orbitOf_iff P).mpr Equiv.Perm.SameCycle.rfl
    have hmem : j a₀ ∈ orbitOf R (j a) := hEq ▸ Finset.mem_map_of_mem j ham
    exact Finset.disjoint_left.mp hd ((mem_orbitOf_iff R).mpr
      ((mem_orbitOf_iff R).mp hmem).apply_right) ha₀
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun O => if h : O ∈ S then Classical.choose (hc O h) else ∅)
      ?_ ?_
    · intro O hO
      change O ∈ S at hO
      simp only [dif_pos hO]
      exact (Classical.choose_spec (hc O hO)).1
    · intro A hA B hB h
      change A ∈ S at hA
      change B ∈ S at hB
      simp only [dif_pos hA, dif_pos hB] at h
      exact ((Classical.choose_spec (hc A hA)).2).symm.trans
        (h ▸ (Classical.choose_spec (hc B hB)).2)
  have hh : T.card + 1 = orbitCount P := by
    rw [orbitCount_eq_card_orbitsOf]
    exact Finset.card_erase_add_one ((mem_orbitsOf_iff P).mpr ⟨a₀,rfl⟩)
  change S.card + 1 ≤ orbitCount P
  omega

private def EnclosingPolygonData.rayEmbed {C B : Finset P2}
    (Q : EnclosingPolygonData C B) : {z // z ∈ Q.G_rays} ↪ {z // z ∈ Q.G_Q} where
  toFun a := ⟨a.1, by rw [Q.hG_Q]; exact Finset.mem_union_left _ (Finset.mem_union_left _ a.2)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : {z // z ∈ Q.G_Q} => z.1) h)

private lemma EnclosingPolygonData.rayIn_mem_rays {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) : (Q.rayIn i).1 ∈ Q.G_rays := by
  change (Q.bp i,Q.q i) ∈ _
  rw [Q.hG_rays]
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

private lemma EnclosingPolygonData.phi_at_contact_head {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (a : {z // z ∈ Q.G_rays}) (ha : a.1.2 ∈ C) :
    Q.hNC_Q.toCombMap.phi (Q.rayEmbed a) = Q.rayEmbed (Q.hNC_rays.toCombMap.phi a) := by
  let p := a.1.2
  have hsub : Q.G_rays ⊆ Q.G_Q := fun z hz => (Q.rayEmbed ⟨z,hz⟩).2
  have hstar : rawStar Q.G_rays p = rawStar Q.G_Q p := by
    rw [rawStar_of_subset Q.hNC_Q Q.hNC_rays hsub]
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨hzQ, hzp⟩ := mem_rawStar.mp hz
    apply decide_eq_true
    rw [Q.hG_Q] at hzQ
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hzQ
    rcases hzQ with (hz | ⟨i,hi⟩) | ⟨i,hi⟩
    · exact hz
    · have he : Q.q i = p := (congrArg Prod.fst hi).trans hzp
      exact (Q.q_not_C i (he.symm ▸ ha)).elim
    · have he : Q.q (finRotate Q.m i) = p := (congrArg Prod.fst hi).trans hzp
      exact (Q.q_not_C (finRotate Q.m i) (he.symm ▸ ha)).elim
  apply Subtype.ext
  change (Q.hNC_Q.toCombMap.sigma (Q.hNC_Q.toCombMap.alpha (Q.rayEmbed a))).1 =
    (Q.hNC_rays.toCombMap.sigma (Q.hNC_rays.toCombMap.alpha a)).1
  rw [sigma_val,sigma_val]
  change (rawStar Q.G_Q p).formPerm (p,a.1.1) = (rawStar Q.G_rays p).formPerm (p,a.1.1)
  rw [hstar]

/-- Every reversed rim dart belongs to a different face. The forward
rim already uses one face, and the Euler count leaves exactly one
additional face for each of the reversed darts. -/
private theorem EnclosingPolygonData.reverse_rim_orbits_injective {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (hC : 3 ≤ C.card) :
    Function.Injective fun i => orbitOf Q.hNC_Q.toCombMap.phi
      (Q.hNC_Q.toCombMap.alpha (Q.rim i)) := by
  classical
  let MQ := Q.hNC_Q.toCombMap
  let MR := Q.hNC_rays.toCombMap
  let rev (i : Fin Q.m) := MQ.alpha (Q.rim i)
  let K := Finset.univ.image Q.rim ∪ Finset.univ.image rev
  have hm := Q.hm
  let i₀ : Fin Q.m := ⟨0,by omega⟩
  have hdom (x : {z // z ∈ Q.G_Q}) (hx : x ∉ K) : ∃ a, Q.rayEmbed a = x := by
    let z := x.1
    have hz : z ∈ Q.G_Q := x.2
    rw [Q.hG_Q] at hz
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with (hz | ⟨i,hi⟩) | ⟨i,hi⟩
    · exact ⟨⟨z,hz⟩,Subtype.ext rfl⟩
    · have he : Q.rim i = x := Subtype.ext hi
      exact (hx (Finset.mem_union_left _ (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))).elim
    · have he : rev i = x := Subtype.ext hi
      exact (hx (Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))).elim
  have hstep (a : {z // z ∈ Q.G_rays}) (ha : MQ.phi (Q.rayEmbed a) ∉ K) :
      MQ.phi (Q.rayEmbed a) = Q.rayEmbed (MR.phi a) := by
    by_cases h : a.1.2 ∈ C
    · exact Q.phi_at_contact_head a h
    · exfalso
      let z := a.1
      have hz : z ∈ Q.G_rays := a.2
      rw [Q.hG_rays] at hz
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with (hz | ⟨i,hi⟩) | ⟨i,hi⟩
      · have hh : z ∈ (C ×ˢ C).filter (fun z => dist z.1 z.2 = 1) := hz
        exact h (Finset.mem_product.mp (Finset.mem_filter.mp hh).1).2
      · have he : Q.rayEmbed a = Q.rayIn i := Subtype.ext hi.symm
        apply ha
        rw [he, (Q.phi_ray_and_reverse_rim i).2]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem rev (Finset.mem_univ _))
      · have hh : Q.bp i = a.1.2 := congrArg Prod.snd hi
        exact h (hh ▸ Q.bp_mem i)
  have hcut : ∃ a, MQ.phi (Q.rayEmbed a) ∈ K := by
    let a : {z // z ∈ Q.G_rays} := ⟨(Q.rayIn i₀).1, Q.rayIn_mem_rays i₀⟩
    refine ⟨a,?_⟩
    have he : Q.rayEmbed a = Q.rayIn i₀ := Subtype.ext rfl
    rw [he, (Q.phi_ray_and_reverse_rim i₀).2]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem rev (Finset.mem_univ _))
  have havoid := orbits_avoiding_cut_card_le MR.phi MQ.phi Q.rayEmbed K hdom hstep hcut
  let U := (orbitsOf MQ.phi).filter fun O => Disjoint O K
  have hU : U.card + 1 ≤ orbitCount MR.phi := by
    convert havoid using 2
    congr 1
    ext O
    simp [U]
  let F := (orbitsOf MQ.phi).filter fun O => ¬ Disjoint O K
  let g (i : Fin Q.m) := orbitOf MQ.phi (rev i)
  let Exterior := orbitOf MQ.phi (Q.rim i₀)
  have hF : F ⊆ insert Exterior (Finset.univ.image g) := by
    intro O hO
    obtain ⟨hO,hh⟩ := Finset.mem_filter.mp hO
    obtain ⟨x,hxO,hxK⟩ := Finset.not_disjoint_iff.mp hh
    obtain ⟨d,rfl⟩ := (mem_orbitsOf_iff MQ.phi).mp hO
    have he := (orbitOf_eq_iff MQ.phi).mpr ((mem_orbitOf_iff MQ.phi).mp hxO)
    rw [he]
    rcases Finset.mem_union.mp hxK with h | h
    · have hx : x ∈ Exterior := by
        change x ∈ orbitOf Q.hNC_Q.toCombMap.phi (Q.rim i₀)
        rw [Q.rim_orbit]
        exact h
      exact Finset.mem_insert.mpr (Or.inl ((orbitOf_eq_iff MQ.phi).mpr
        ((mem_orbitOf_iff MQ.phi).mp hx).symm))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hcards := Finset.card_filter_add_card_filter_not (s := orbitsOf MQ.phi)
    (p := fun O => Disjoint O K)
  rw [← orbitCount_eq_card_orbitsOf] at hcards
  have hrim := Q.rim_orbit_count hC
  change orbitCount MQ.phi = orbitCount MR.phi + Q.m at hrim
  have hFd : Q.m + 1 ≤ F.card := by
    change U.card + F.card = orbitCount MQ.phi at hcards
    omega
  have hupper := Finset.card_le_card hF
  have hinsert := Finset.card_insert_le Exterior (Finset.univ.image g)
  have himage := Finset.card_image_le (s := (Finset.univ : Finset (Fin Q.m))) (f := g)
  simp only [Finset.card_univ, Fintype.card_fin] at himage
  have heq : (Finset.univ.image g).card = (Finset.univ : Finset (Fin Q.m)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  intro i j hij
  exact Finset.card_image_iff.mp heq (Finset.mem_univ i) (Finset.mem_univ j) hij

private noncomputable def EnclosingPolygonData.inRays {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) : {z // z ∈ Q.G_rays} :=
  ⟨(Q.rayIn i).1, Q.rayIn_mem_rays i⟩

private lemma EnclosingPolygonData.phi_at_ray_leaf {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) :
    Q.hNC_rays.toCombMap.phi (Q.inRays i) =
      Q.hNC_rays.toCombMap.alpha (Q.inRays i) := by
  let R := Q.hNC_rays.toCombMap
  let e := R.alpha (Q.inRays i)
  let a := R.sigma e
  have ha : a.1.1 = Q.q i := R.sigma_fst e
  let z := a.1
  have hz : z ∈ Q.G_rays := a.2
  rw [Q.hG_rays] at hz
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with (hz | ⟨j,hj⟩) | ⟨j,hj⟩
  · have hh : z ∈ (C ×ˢ C).filter (fun z => dist z.1 z.2 = 1) := hz
    exact (Q.q_not_C i (ha ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hh).1).1)).elim
  · have hh : Q.bp j = Q.q i := (congrArg Prod.fst hj).trans ha
    exact (Q.q_not_C i (hh ▸ Q.bp_mem j)).elim
  · have hji : j = i := Q.q_inj ((congrArg Prod.fst hj).trans ha)
    subst j
    exact Subtype.ext hj.symm

private lemma EnclosingPolygonData.head_in_C_of_not_ray {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (a : {z // z ∈ Q.G_rays})
    (ha : ∀ i, a ≠ Q.inRays i) : a.1.2 ∈ C := by
  let z := a.1
  have hz : z ∈ Q.G_rays := a.2
  rw [Q.hG_rays] at hz
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with (hz | ⟨i,hi⟩) | ⟨i,hi⟩
  · have hh : z ∈ (C ×ˢ C).filter (fun z => dist z.1 z.2 = 1) := hz
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hh).1).2
  · exact (ha i (Subtype.ext hi.symm)).elim
  · exact (congrArg Prod.snd hi) ▸ Q.bp_mem i

/-- After entering a ray leaf and turning back, the first incoming ray
visited by the ray-augmented face walk is the next one in rim order. -/
private theorem EnclosingPolygonData.first_ray_after_leaf {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (hC : 3 ≤ C.card) (i : Fin Q.m) :
    let R := Q.hNC_rays.toCombMap
    ∃ k : ℕ, (R.phi ^ k) (R.alpha (Q.inRays i)) = Q.inRays (finRotate Q.m i) ∧
      ∀ t < k, ∀ j, (R.phi ^ t) (R.alpha (Q.inRays i)) ≠ Q.inRays j := by
  intro R
  let M := Q.hNC_Q.toCombMap
  let a := R.alpha (Q.inRays i)
  have he : R.phi (Q.inRays i) = a := Q.phi_at_ray_leaf i
  have hsc : R.phi.SameCycle (Q.inRays i) a := ⟨1,by simpa using he⟩
  obtain ⟨n,hn⟩ := hsc.symm.exists_nat_pow_eq
  have hex : ∃ k : ℕ, ∃ j, (R.phi ^ k) a = Q.inRays j := ⟨n,i,hn⟩
  let k := Nat.find hex
  obtain ⟨j,hj⟩ := Nat.find_spec hex
  have hbefore (t : ℕ) (ht : t < k) (l : Fin Q.m) :
      (R.phi ^ t) a ≠ Q.inRays l := fun h => Nat.find_min hex ht ⟨l,h⟩
  have hpow (t : ℕ) (ht : t ≤ k) :
      (M.phi ^ t) (Q.rayEmbed a) = Q.rayEmbed ((R.phi ^ t) a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
      exact Q.phi_at_contact_head _ (Q.head_in_C_of_not_ray _ (hbefore t (by omega)))
  have hstart : M.phi (M.alpha (Q.rim i)) = Q.rayEmbed a :=
    (Q.phi_ray_and_reverse_rim i).1
  have hreach : (M.phi ^ k) (Q.rayEmbed a) = Q.rayIn j := by
    rw [hpow k le_rfl,hj]
    rfl
  have h₁ : M.phi.SameCycle (M.alpha (Q.rim i)) (Q.rayEmbed a) := ⟨1,by simpa using hstart⟩
  have h₂ : M.phi.SameCycle (Q.rayEmbed a) (Q.rayIn j) := ⟨(k : ℤ),by simpa using hreach⟩
  have h₃ : M.phi.SameCycle (Q.rayIn j) (M.alpha (Q.rim ((finRotate Q.m).symm j))) :=
    ⟨1,by simpa using (Q.phi_ray_and_reverse_rim j).2⟩
  have hj' : i = (finRotate Q.m).symm j :=
    Q.reverse_rim_orbits_injective hC ((orbitOf_eq_iff M.phi).mpr (h₁.trans (h₂.trans h₃)))
  have hji : j = finRotate Q.m i := by
    rw [hj', Equiv.apply_symm_apply]
  exact ⟨k,hj.trans (congrArg Q.inRays hji),hbefore⟩

private theorem ordered_marks_of_first_return {α : Type*} [Fintype α]
    (φ : Equiv.Perm α) {m : ℕ} (hm : 0 < m) (a : Fin m → α) (ha : Function.Injective a)
    (hfix : ∀ i, φ (a i) ≠ a i)
    (hstep : ∀ i, ∃ l : ℕ, 0 < l ∧ (φ ^ l) (a i) = a (finRotate m i) ∧
      ∀ t, 0 < t → t < l → ∀ j, (φ ^ t) (a i) ≠ a j) :
    let i₀ : Fin m := ⟨0,hm⟩
    ∃ ix : Fin m → Fin (orbitOf φ (a i₀)).card, StrictMono ix ∧
      ∀ i, (φ ^ (ix i).val) (a i₀) = a i := by
  classical
  intro i₀
  choose len hlen hnext hbetween using hstep
  let f (k : ℕ) := if h : k < m then len ⟨k,h⟩ else 0
  let s (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have hs (n : ℕ) : s (n + 1) = s n + f n := Finset.sum_range_succ f n
  have hsf (n : ℕ) (hn : n < m) : s (n + 1) = s n + len ⟨n,hn⟩ := by
    rw [hs]
    simp only [f,dif_pos hn]
  have hmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hs]
    omega
  have hp (n : ℕ) (hn : n < m) : (φ ^ s n) (a i₀) = a ⟨n,hn⟩ := by
    induction n with
    | zero => simp [s,i₀]
    | succ n ih =>
      have hn' : n < m := by omega
      rw [hsf n hn', add_comm (s n), pow_add, Equiv.Perm.mul_apply,
        ih hn', hnext ⟨n,hn'⟩]
      congr 1
      cases m with
      | zero => omega
      | succ m =>
        apply Fin.ext
        exact coe_finRotate_of_ne_last (fun h => by
          have hh : n = m := congrArg Fin.val h
          omega)
  have hinterval (N k : ℕ) (hN : N ≤ m) (hk : k < s N) :
      ∃ n < N, s n ≤ k ∧ k < s (n + 1) := by
    induction N with
    | zero => simp [s] at hk
    | succ N ih =>
      by_cases h : s N ≤ k
      · exact ⟨N,by omega,h,hk⟩
      · obtain ⟨n,hn,hsn,hsn'⟩ := ih (by omega) (by omega)
        exact ⟨n,by omega,hsn,hsn'⟩
  let L := (orbitOf φ (a i₀)).card
  have hL : 0 < L := Finset.card_pos.mpr
    ⟨a i₀,(mem_orbitOf_iff φ).mpr Equiv.Perm.SameCycle.rfl⟩
  have htotal : s m ≤ L := by
    by_contra! h
    obtain ⟨n,hn,hle,hlt⟩ := hinterval m L le_rfl h
    have hrepeat : (φ ^ (L - s n)) (a ⟨n,hn⟩) = a i₀ := by
      rw [← hp n hn, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
      exact orbit_period φ (a i₀) (hfix _)
    by_cases hz : L = s n
    · have he : a ⟨n,hn⟩ = a i₀ := by simpa [hz] using hrepeat
      have hn₀ : n = 0 := congrArg Fin.val (ha he)
      have hs₀ : s 0 = 0 := by simp [s]
      rw [hn₀,hs₀] at hz
      exact (Nat.ne_of_gt hL) hz
    · rw [hsf n hn] at hlt
      exact hbetween ⟨n,hn⟩ _ (by omega) (by omega) i₀ hrepeat
  refine ⟨fun i => ⟨s i.val, ?_⟩, ?_, ?_⟩
  · change s i.val < L
    have hs' := hsf i.val i.isLt
    have hh := hmono (show i.val + 1 ≤ m by omega)
    have hpos := hlen ⟨i.val,i.isLt⟩
    omega
  · intro i j hij
    change s i.val < s j.val
    have hs' := hsf i.val i.isLt
    have hh := hmono (show i.val + 1 ≤ j.val from hij)
    have hpos := hlen ⟨i.val,i.isLt⟩
    omega
  · intro i
    exact hp i.val i.isLt

/-- All incoming rays occur on one ray-augmented orbit, in the order of
their endpoints on the enclosing polygon. -/
private theorem EnclosingPolygonData.ordered_rays {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (hC : 3 ≤ C.card) :
    let R := Q.hNC_rays.toCombMap
    let a := Q.inRays
    let i₀ : Fin Q.m := ⟨0,by linarith [Q.hm]⟩
    ∃ ix : Fin Q.m → Fin (orbitOf R.phi (a i₀)).card, StrictMono ix ∧
      ∀ i, (R.phi ^ (ix i).val) (a i₀) = a i := by
  intro R a i₀
  apply ordered_marks_of_first_return R.phi (by linarith [Q.hm]) a
    (fun i j h => Q.q_inj (congrArg (fun z : {z // z ∈ Q.G_rays} => z.1.2) h))
    (fun i => R.phi_ne_self (a i))
  intro i
  obtain ⟨k,hk,hbefore⟩ := Q.first_ray_after_leaf hC i
  refine ⟨k + 1,by omega,?_,?_⟩
  · rw [pow_succ, Equiv.Perm.mul_apply, Q.phi_at_ray_leaf]
    exact hk
  · intro t ht ht' j
    have hs : t - 1 + 1 = t := by omega
    rw [← hs, pow_succ, Equiv.Perm.mul_apply, Q.phi_at_ray_leaf]
    exact hbefore (t - 1) (by omega) j

/-- Filtering a cyclic list replaces its successor by the first
positive iterate that stays in the filter. -/
private lemma formPerm_filter_first_return {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (P : α → Bool) (x : α) (hx : x ∈ l)
    (hxP : P x = true) (n : ℕ) (hn : 0 < n) (hy : P ((l.formPerm ^ n) x) = true)
    (hskip : ∀ t, 0 < t → t < n → P ((l.formPerm ^ t) x) = false) :
    (l.filter P).formPerm x = (l.formPerm ^ n) x := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
  let c := x :: (v ++ u)
  have hc : c.Nodup := by
    change ((x :: v) ++ u).Nodup
    rw [← List.rotate_append_length_eq u (x :: v)]
    exact List.nodup_rotate.mpr hl
  have he : c.formPerm = (u ++ x :: v).formPerm := by
    change ((x :: v) ++ u).formPerm = _
    rw [← List.rotate_append_length_eq u (x :: v), List.formPerm_rotate _ hl]
  have hef : (c.filter P).formPerm = ((u ++ x :: v).filter P).formPerm := by
    change (((x :: v) ++ u).filter P).formPerm = _
    simp only [List.filter_append]
    rw [← List.rotate_append_length_eq (u.filter P) ((x :: v).filter P)]
    exact List.formPerm_rotate _ (by simpa only [List.filter_append] using hl.filter P) _
  rw [← he] at hy hskip ⊢
  rw [← hef]
  have hp (k : ℕ) :
      (c.formPerm ^ k) x = c.get ⟨k % c.length, Nat.mod_lt _ (by simp [c])⟩ := by
    have h := List.formPerm_pow_apply_getElem c hc k 0 (by simp [c])
    rw [zero_add] at h
    rw [List.get_eq_getElem]
    exact h
  have hperiod : (c.formPerm ^ c.length) x = x := by
    rw [hp]
    simp [c]
  have hnle : n ≤ c.length := by
    by_contra! h
    have hh := hskip c.length (by simp [c]) h
    rw [hperiod,hxP] at hh
    contradiction
  let tail := v ++ u
  have hlen : c.length = tail.length + 1 := rfl
  change (x :: tail).Nodup at hc
  change ((x :: tail).filter P).formPerm x = _
  simp only [List.filter_cons, hxP, ↓reduceIte]
  have hnone (k : ℕ) (hk : k + 1 < n) (hlt : k < tail.length) : P tail[k] = false := by
    have h := hskip (k + 1) (by omega) hk
    rw [hp] at h
    simp only [Nat.mod_eq_of_lt (by omega : k + 1 < c.length)] at h
    exact h
  rcases hnle.eq_or_lt with h | h
  · have hnil : tail.filter P = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
      rw [hnone k (by omega) hk]
      decide
    rw [hnil,h,hperiod]
    simp
  · let k := n - 1
    have hk : k < tail.length := by dsimp [k]; omega
    have hk₁ : k + 1 = n := by dsimp [k]; omega
    have hy' : (c.formPerm ^ n) x = tail[k] := by
      rw [hp]
      simp only [Nat.mod_eq_of_lt h]
      simp only [← hk₁]
      rfl
    have hnil : (tail.take k).filter P = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      rw [List.mem_take_iff_getElem] at ha
      obtain ⟨j,hj,rfl⟩ := ha
      rw [hnone j (by omega) (lt_of_lt_of_le hj (min_le_right _ _))]
      decide
    have hf : tail.filter P = tail[k] :: (tail.drop (k + 1)).filter P := by
      conv_lhs => rw [← List.take_append_drop k tail]
      rw [List.filter_append, hnil, List.nil_append, List.drop_eq_getElem_cons hk,
        List.filter_cons, ← hy', hy]
      simp only [hy', if_true]
    rw [hf,hy']
    exact List.formPerm_apply_head _ _ _ (by
      have hh := hc.filter P
      simp only [List.filter_cons,hxP,↓reduceIte,hf] at hh
      exact hh)

private lemma NonCrossing.sigma_pow_src {V : Finset P2} {T : Finset (P2 × P2)}
    (hT : NonCrossing V T) (u : {z // z ∈ T}) (n : ℕ) :
    ((hT.toCombMap.sigma ^ n) u).1.1 = u.1.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,hT.toCombMap.sigma_fst,ih]

private lemma NonCrossing.sigma_pow_val {V : Finset P2} {T : Finset (P2 × P2)}
    (hT : NonCrossing V T) (u : {z // z ∈ T}) (n : ℕ) :
    ((hT.toCombMap.sigma ^ n) u).1 = ((rawStar T u.1.1).formPerm ^ n) u.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,sigma_val,
      hT.sigma_pow_src,ih]

private def EnclosingPolygonData.contactEmbed {C B : Finset P2}
    (Q : EnclosingPolygonData C B) : {z // z ∈ contactDarts C} ↪ {z // z ∈ Q.G_rays} where
  toFun d := ⟨d.1, by
    let z := d.1
    change z ∈ _
    rw [Q.hG_rays]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ d.2)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : {z // z ∈ Q.G_rays} => z.1) h)

private lemma EnclosingPolygonData.contact_or_inRay_of_src_C {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (d : {z // z ∈ Q.G_rays}) (hd : d.1.1 ∈ C) :
    d.1 ∈ contactDarts C ∨ ∃ i, d = Q.inRays i := by
  let z := d.1
  have hz : z ∈ Q.G_rays := d.2
  rw [Q.hG_rays] at hz
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with (hz | ⟨i,hi⟩) | ⟨i,hi⟩
  · exact Or.inl hz
  · exact Or.inr ⟨i,Subtype.ext hi.symm⟩
  · have hh : Q.q i = d.1.1 := congrArg Prod.fst hi
    exact (Q.q_not_C i (hh.symm ▸ hd)).elim

private lemma EnclosingPolygonData.not_contact_ray {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) :
    (Q.inRays i).1 ∉ contactDarts C ∧
      (Q.hNC_rays.toCombMap.alpha (Q.inRays i)).1 ∉ contactDarts C := by
  change (Q.bp i,Q.q i) ∉ contactDarts C ∧ (Q.q i,Q.bp i) ∉ contactDarts C
  exact ⟨fun h => Q.q_not_C i (mem_contactDarts.mp h).2.1,
    fun h => Q.q_not_C i (mem_contactDarts.mp h).1⟩

private lemma EnclosingPolygonData.contact_first_return {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (hG : NonCrossing C (contactDarts C))
    (d : {z // z ∈ contactDarts C}) :
    let R := Q.hNC_rays.toCombMap
    let G := hG.toCombMap
    ∃ k : ℕ, 0 < k ∧ (R.phi ^ k) (Q.contactEmbed d) = Q.contactEmbed (G.phi d) ∧
      ∀ t, 0 < t → t < k → ((R.phi ^ t) (Q.contactEmbed d)).1 ∉ contactDarts C := by
  classical
  intro R G
  let u := R.alpha (Q.contactEmbed d)
  let p := d.1.2
  let r (n : ℕ) := (R.sigma ^ n) u
  have hp : p ∈ C := (G.mem_V _ d.2).2.1
  have hsrc (n : ℕ) : (r n).1.1 = p := Q.hNC_rays.sigma_pow_src u n
  have hu : u.1 ∈ contactDarts C := G.symm _ d.2
  have hex : ∃ n : ℕ, 0 < n ∧ (r n).1 ∈ contactDarts C := by
    by_cases h : R.sigma u = u
    · exact ⟨1,by omega,by simpa [r,h] using hu⟩
    · let n := (orbitOf R.sigma u).card
      have hn : 0 < n := Finset.card_pos.mpr
        ⟨u,(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl⟩
      have he : r n = u := orbit_period R.sigma u h
      exact ⟨n,hn,by rw [he]; exact hu⟩
  let n := Nat.find hex
  obtain ⟨hn,hnmem⟩ := Nat.find_spec hex
  have hskip (t : ℕ) (ht : 0 < t) (ht' : t < n) :
      (r t).1 ∉ contactDarts C := fun h => Nat.find_min hex ht' ⟨ht,h⟩
  have hsub : contactDarts C ⊆ Q.G_rays := fun z hz => (Q.contactEmbed ⟨z,hz⟩).2
  have hpow (t : ℕ) : (r t).1 = ((rawStar Q.G_rays p).formPerm ^ t) u.1 :=
    Q.hNC_rays.sigma_pow_val u t
  have hform := formPerm_filter_first_return (rawStar Q.G_rays p)
    ((angularStar_nodup Q.G_rays p).map Subtype.val_injective)
    (fun z => decide (z ∈ contactDarts C)) u.1 (mem_rawStar.mpr ⟨u.2,rfl⟩)
    (by simpa using hu) n hn
    (by rw [← hpow n]; simpa using hnmem)
    (fun t ht ht' => by rw [← hpow t]; simpa using hskip t ht ht')
  rw [← rawStar_of_subset Q.hNC_rays
    (show NonCrossing Q.V_Q (contactDarts C) from
      ⟨fun z hz => Q.hNC_rays.mem_V z (hsub hz), hG.symm,
       fun z hz v hv => Q.hNC_rays.vertex_clear z (hsub hz) v hv,
       fun z hz w hw => Q.hNC_rays.edge_clear z (hsub hz) w (hsub hw)⟩) hsub p,
    ← hpow n] at hform
  have hresult : r n = Q.contactEmbed (G.phi d) := by
    apply Subtype.ext
    have hh := sigma_val hG (G.alpha d)
    exact hform.symm.trans hh.symm
  have hstep (t : ℕ) (ht : 0 < t) (ht' : t < n) :
      R.phi (r t) = R.alpha (r t) ∧ R.phi (R.alpha (r t)) = r (t + 1) ∧
        (R.alpha (r t)).1 ∉ contactDarts C := by
    have htt : (r t).1.1 ∈ C := hsrc t ▸ hp
    rcases Q.contact_or_inRay_of_src_C (r t) htt with h | ⟨i,hi⟩
    · exact (hskip t ht ht' h).elim
    · refine ⟨?_,?_,?_⟩
      · rw [hi]
        exact Q.phi_at_ray_leaf i
      · have hh : R.phi (R.alpha (r t)) = R.sigma (r t) := rfl
        rw [hh]
        simp only [r,pow_succ',Equiv.Perm.mul_apply]
      · rw [hi]
        exact (Q.not_contact_ray i).2
  have hodd (t : ℕ) (ht : t < n) : (R.phi ^ (2 * t + 1)) (Q.contactEmbed d) = r (t + 1) := by
    induction t with
    | zero => simp [r,u,CombMap.phi]
    | succ t ih =>
      have hh : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      rw [hh,pow_add,Equiv.Perm.mul_apply,ih (by omega),pow_succ',Equiv.Perm.mul_apply,pow_one]
      rw [(hstep (t + 1) (by omega) (by omega)).1,
        (hstep (t + 1) (by omega) (by omega)).2.1]
  refine ⟨2 * (n - 1) + 1,by omega,?_,?_⟩
  · rw [hodd (n - 1) (by omega),show n - 1 + 1 = n by omega]
    exact hresult
  · intro t ht ht'
    let j := (t - 1) / 2
    have hj : j + 1 < n := by omega
    by_cases htodd : t = 2 * j + 1
    · rw [htodd,hodd j (by omega)]
      exact hskip (j + 1) (by omega) hj
    · have hteven : t = (2 * j + 1) + 1 := by omega
      rw [hteven,pow_succ',Equiv.Perm.mul_apply,hodd j (by omega),
        (hstep (j + 1) (by omega) hj).1]
      exact (hstep (j + 1) (by omega) hj).2.2

set_option maxHeartbeats 1000000 in
private lemma orbit_period_le {α : Type*} [Fintype α] (φ : Equiv.Perm α)
    (a : α) (ha : φ a ≠ a) {n : ℕ} (hn : 0 < n) (he : (φ ^ n) a = a) :
    (orbitOf φ a).card ≤ n := by
  let : DecidableRel φ.SameCycle := φ.instDecidableRelSameCycle
  let f := φ.cycleOf a
  have hs : f.support = orbitOf φ a := by
    ext x
    exact (Equiv.Perm.mem_support_cycleOf_iff' (f := φ) (x := a) (y := x) ha).trans
      (mem_orbitOf_iff φ).symm
  have hc : f.IsCycle := φ.isCycle_cycleOf ha
  by_contra! h
  have hh : n < orderOf f := by rw [hc.orderOf,hs]; exact h
  have ha' : a ∈ f.support := by rw [hs]; exact (mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl
  have hn' : a ∈ (f ^ n).support := by rw [hc.support_pow_of_pos_of_lt_orderOf hn hh]; exact ha'
  have he' : (f ^ n) a = a := (φ.cycleOf_pow_apply_self a n).trans he
  exact (Equiv.Perm.mem_support.mp hn') he'

/-- Transfer a marked cyclic walk to the first-return permutation on the
retained darts. Each deleted excursion has constant projected vertex
until the next retained dart. -/
private theorem transfer_ordered_marks {α β γ : Type*} [Fintype α] [Fintype β]
    (P : Equiv.Perm α) (R : Equiv.Perm β) (j : α ↪ β) (f : α → γ) (g : β → γ)
    (hmatch : ∀ a, g (j a) = f a) (hfixP : ∀ a, P a ≠ a) (hfixR : ∀ b, R b ≠ b)
    (hconst : ∀ b, (¬ ∃ a, j a = b) → g (R b) = g b)
    (hret : ∀ a, ∃ k : ℕ, 0 < k ∧ (R ^ k) (j a) = j (P a) ∧
      ∀ t, 0 < t → t < k → ¬ ∃ x, j x = (R ^ t) (j a))
    {m : ℕ} (hm : 2 ≤ m) (p : Fin m → γ) (hp : Function.Injective p)
    (r : β) (ix : Fin m → Fin (orbitOf R r).card) (hix : StrictMono ix)
    (hmark : ∀ i, g ((R ^ (ix i).val) r) = p i)
    (hdeleted : ∀ i, ¬ ∃ a, j a = (R ^ (ix i).val) r) :
    ∃ d : α, ∃ iy : Fin m → Fin (orbitOf P d).card, StrictMono iy ∧
      ∀ i, f ((P ^ (iy i).val) d) = p i := by
  classical
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨1,by omega⟩
  let b₀ := (R ^ (ix i₀).val) r
  let L := (orbitOf R b₀).card
  have hL : 0 < L := Finset.card_pos.mpr
    ⟨b₀,(mem_orbitOf_iff R).mpr Equiv.Perm.SameCycle.rfl⟩
  have hL' : L = (orbitOf R r).card := congrArg Finset.card
    ((orbitOf_eq_iff R).mpr (show R.SameCycle b₀ r from
      (show R.SameCycle r b₀ from ⟨((ix i₀).val : ℤ),by simp [b₀]⟩).symm))
  let t (i : Fin m) := (ix i).val - (ix i₀).val
  have hbase (i : Fin m) : (R ^ t i) b₀ = (R ^ (ix i).val) r := by
    have hh : (ix i₀).val ≤ (ix i).val := hix.monotone (by change 0 ≤ i.val; omega)
    simp only [b₀, ← Equiv.Perm.mul_apply, ← pow_add, t, Nat.sub_add_cancel hh]
  have ht (i : Fin m) : t i < L := by
    rw [hL']
    exact lt_of_le_of_lt (Nat.sub_le _ _) (ix i).isLt
  have htmono : StrictMono t := by
    intro i k hik
    have hl : (ix i₀).val ≤ (ix i).val := hix.monotone (by change 0 ≤ i.val; omega)
    have hh : (ix i).val < (ix k).val := hix hik
    dsimp [t]
    omega
  have hmark₀ (i : Fin m) : g ((R ^ t i) b₀) = p i := (congrArg g (hbase i)).trans (hmark i)
  have hdel₀ (i : Fin m) : ¬ ∃ a, j a = (R ^ t i) b₀ := hbase i ▸ hdeleted i
  have hconst_between (y : β) (u v : ℕ) (huv : u ≤ v)
      (hno : ∀ n, u ≤ n → n < v → ¬ ∃ a, j a = (R ^ n) y) :
      g ((R ^ v) y) = g ((R ^ u) y) := by
    induction v with
    | zero =>
      have : u = 0 := by omega
      subst u
      rfl
    | succ v ih =>
      by_cases h : u = v + 1
      · rw [h]
      · rw [pow_succ',Equiv.Perm.mul_apply,hconst _ (hno v (by omega) (by omega))]
        exact ih (by omega) (fun n hn hn' => hno n hn (by omega))
  let K := (Finset.range L).filter fun s => ∃ a, j a = (R ^ s) b₀
  have hK : K.Nonempty := by
    by_contra h
    have hh : ∀ n < L, ¬ ∃ a, j a = (R ^ n) b₀ := by
      intro n hn he
      exact h ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,he⟩⟩
    have h₁ := hconst_between b₀ 0 (t i₁) (Nat.zero_le _)
      (fun n _ hn => hh n (hn.trans (ht i₁)))
    have hh₀ : g b₀ = p i₀ := hmark i₀
    rw [hmark₀ i₁,pow_zero] at h₁
    change p i₁ = g b₀ at h₁
    have hi := hp (h₁.trans hh₀)
    have hv : (1 : ℕ) = 0 := congrArg Fin.val hi
    omega
  obtain ⟨s,hs,hsmax⟩ := Finset.exists_max_image K id hK
  obtain ⟨hslt, a, ha⟩ := Finset.mem_filter.mp hs
  have hsl : s < L := Finset.mem_range.mp hslt
  have hbefore (i : Fin m) : t i < s := by
    by_contra! h
    have hne : t i ≠ s := fun hh => hdel₀ i ⟨a,hh ▸ ha⟩
    have hs' : s < t i := lt_of_le_of_ne h (Ne.symm hne)
    have htail := hconst_between b₀ (t i) L (ht i).le (fun n hn hn' he =>
      (not_le_of_gt (hs'.trans_le hn)) (hsmax n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn',he⟩)))
    rw [orbit_period R b₀ (hfixR _),hmark₀ i] at htail
    have hi := hp ((hmark i₀).symm.trans htail)
    have hv : 0 = i.val := congrArg Fin.val hi
    have hh : t i = 0 := by rw [← hi]; exact Nat.sub_self _
    omega
  let u (i : Fin m) := L - s + t i
  have hu (i : Fin m) : u i < L := by dsimp [u]; have := hbefore i; omega
  have humono : StrictMono u := fun _ _ h => Nat.add_lt_add_left (htmono h) _
  have hshift (i : Fin m) : (R ^ u i) (j a) = (R ^ t i) b₀ := by
    have he : u i + s = t i + L := by dsimp [u]; omega
    rw [ha, ← Equiv.Perm.mul_apply, ← pow_add, he, pow_add, Equiv.Perm.mul_apply,
      orbit_period R b₀ (hfixR _)]
  have hmark' (i : Fin m) : g ((R ^ u i) (j a)) = p i := by rw [hshift,hmark₀]
  have hdel' (i : Fin m) : ¬ ∃ x, j x = (R ^ u i) (j a) := by rw [hshift]; exact hdel₀ i
  have hLja : (orbitOf R (j a)).card = L := congrArg Finset.card
    ((orbitOf_eq_iff R).mpr (show R.SameCycle (j a) b₀ from
      (show R.SameCycle b₀ (j a) from ⟨(s : ℤ),by simpa using ha.symm⟩).symm))
  choose len hlen hnext hskip using hret
  let S (n : ℕ) := ∑ k ∈ Finset.range n, len ((P ^ k) a)
  have hS (n : ℕ) : S (n + 1) = S n + len ((P ^ n) a) := Finset.sum_range_succ _ _
  have hSmono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hS]
    omega
  have hpower (n : ℕ) : (R ^ S n) (j a) = j ((P ^ n) a) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [hS,add_comm (S n),pow_add,Equiv.Perm.mul_apply,ih,hnext,pow_succ',Equiv.Perm.mul_apply]
  let D := (orbitOf P a).card
  have hD : 0 < D := Finset.card_pos.mpr
    ⟨a,(mem_orbitOf_iff _).mpr Equiv.Perm.SameCycle.rfl⟩
  have hSD : L ≤ S D := by
    have hpos : 0 < S D := by
      have hh := hSmono (show 1 ≤ D by omega)
      have h := hlen ((P ^ (0 : ℕ)) a)
      rw [show (1 : ℕ) = 0 + 1 by rfl, hS] at hh
      omega
    have hper : (R ^ S D) (j a) = j a := by
      rw [hpower, orbit_period P a (hfixP _)]
    rw [← hLja]
    exact orbit_period_le R _ (hfixR _) hpos hper
  have hinterval (N k : ℕ) (hk : k < S N) :
      ∃ n < N, S n ≤ k ∧ k < S (n + 1) := by
    induction N with
    | zero => simp [S] at hk
    | succ N ih =>
      by_cases h : S N ≤ k
      · exact ⟨N,by omega,h,hk⟩
      · obtain ⟨n,hn,hsn,hsn'⟩ := ih (by omega)
        exact ⟨n,by omega,hsn,hsn'⟩
  choose v hv huv' huv'' using fun i => hinterval D (u i) ((hu i).trans_le hSD)
  have hval (i : Fin m) : f ((P ^ (v i + 1)) a) = p i := by
    have hlt : S (v i) < u i := by
      rcases (huv' i).eq_or_lt with he | he
      · exact (hdel' i ⟨_,he ▸ (hpower (v i)).symm⟩).elim
      · exact he
    have hc := hconst_between (j a) (u i) (S (v i + 1)) (huv'' i).le ?_
    · rw [hpower,hmatch,hmark' i] at hc
      exact hc
    · intro k hk hk'
      have hs' : k - S (v i) + S (v i) = k := Nat.sub_add_cancel (hlt.le.trans hk)
      rw [hS] at hk'
      have he : (R ^ k) (j a) = (R ^ (k - S (v i))) (j ((P ^ v i) a)) := by
        conv_lhs => rw [← hs',pow_add,Equiv.Perm.mul_apply,hpower]
      rw [he]
      exact hskip _ _ (by omega) (by omega)
  have hvm : StrictMono v := by
    intro i k hik
    have hlt := humono hik
    have hne : v i ≠ v k := by
      intro he
      apply ne_of_lt hik
      apply hp
      rw [← hval i,← hval k,he]
    by_contra! hle
    have h := hSmono (show v k + 1 ≤ v i by omega)
    exact (not_lt_of_ge ((huv'' k).le.trans h |>.trans (huv' i))) hlt
  let d := P a
  have hcard : (orbitOf P d).card = D := congrArg Finset.card
    ((orbitOf_eq_iff P).mpr (show P.SameCycle d a from
      (show P.SameCycle a d from ⟨1,by simp [d]⟩).symm))
  refine ⟨d,fun i => ⟨v i, by rw [hcard]; exact hv i⟩,hvm,?_⟩
  intro i
  change f ((P ^ v i) (P a)) = _
  rw [← Equiv.Perm.mul_apply,← pow_succ]
  exact hval i

private noncomputable def EnclosingPolygonData.dropRayVertex {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (x : P2) : P2 :=
  if h : ∃ i, Q.q i = x then Q.bp (Classical.choose h) else x

private lemma EnclosingPolygonData.dropRayVertex_of_mem {C B : Finset P2}
    (Q : EnclosingPolygonData C B) {x : P2} (hx : x ∈ C) : Q.dropRayVertex x = x := by
  unfold EnclosingPolygonData.dropRayVertex
  rw [dif_neg (by rintro ⟨i,rfl⟩; exact Q.q_not_C i hx)]

private lemma EnclosingPolygonData.dropRayVertex_endpoint {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (i : Fin Q.m) : Q.dropRayVertex (Q.q i) = Q.bp i := by
  unfold EnclosingPolygonData.dropRayVertex
  have h : ∃ j, Q.q j = Q.q i := ⟨i,rfl⟩
  rw [dif_pos h, Q.q_inj (Classical.choose_spec h)]

private lemma EnclosingPolygonData.dropRayVertex_same_step {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (d : {z // z ∈ Q.G_rays})
    (hd : ¬ ∃ a, Q.contactEmbed a = d) :
    Q.dropRayVertex (Q.hNC_rays.toCombMap.phi d).1.1 = Q.dropRayVertex d.1.1 := by
  rw [Q.hNC_rays.toCombMap.phi_fst]
  let z := d.1
  have hz : z ∈ Q.G_rays := d.2
  rw [Q.hG_rays] at hz
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with (hz | ⟨i,hi⟩) | ⟨i,hi⟩
  · exact (hd ⟨⟨z,hz⟩,Subtype.ext rfl⟩).elim
  · change Q.dropRayVertex z.2 = Q.dropRayVertex z.1
    rw [← hi]
    exact (Q.dropRayVertex_endpoint i).trans (Q.dropRayVertex_of_mem (Q.bp_mem i)).symm
  · change Q.dropRayVertex z.2 = Q.dropRayVertex z.1
    rw [← hi]
    exact (Q.dropRayVertex_of_mem (Q.bp_mem i)).trans (Q.dropRayVertex_endpoint i).symm

/-- Deleting all ray-leaf excursions keeps the marked bases in cyclic
order on a contact orbit. -/
private theorem EnclosingPolygonData.contact_mark_positions {C B : Finset P2}
    (Q : EnclosingPolygonData C B) (hG : NonCrossing C (contactDarts C))
    (hC : 3 ≤ C.card) (hB : 2 ≤ B.card) :
    let M := hG.toCombMap
    ∃ (d : {z // z ∈ contactDarts C})
      (ix : Fin B.card → Fin (orbitOf M.phi d).card), StrictMono ix ∧
        ∀ i, M.orbitVertex d (ix i) = Q.pB i := by
  intro M
  let R := Q.hNC_rays.toCombMap
  let f (z : {z // z ∈ contactDarts C}) := z.1.1
  let g (z : {z // z ∈ Q.G_rays}) := Q.dropRayVertex z.1.1
  obtain ⟨rx,hrx,hrays⟩ := Q.ordered_rays hC
  let r := Q.inRays ⟨0,by linarith [Q.hm]⟩
  let ix := rx ∘ Q.idx
  have hmatch (a : {z // z ∈ contactDarts C}) : g (Q.contactEmbed a) = f a :=
    Q.dropRayVertex_of_mem (M.mem_V _ a.2).1
  have hret (a : {z // z ∈ contactDarts C}) :
      ∃ k : ℕ, 0 < k ∧ (R.phi ^ k) (Q.contactEmbed a) = Q.contactEmbed (M.phi a) ∧
        ∀ t, 0 < t → t < k → ¬ ∃ x, Q.contactEmbed x = (R.phi ^ t) (Q.contactEmbed a) := by
    obtain ⟨k,hk,hreach,hskip⟩ := Q.contact_first_return hG a
    refine ⟨k,hk,hreach,?_⟩
    intro t ht ht' ⟨x,hx⟩
    exact hskip t ht ht' (congrArg (fun z : {z // z ∈ Q.G_rays} => z.1) hx ▸ x.2)
  have hmark (i : Fin B.card) : g ((R.phi ^ (ix i).val) r) = Q.pB i := by
    have hh := hrays (Q.idx i)
    change (R.phi ^ (ix i).val) r = Q.inRays (Q.idx i) at hh
    rw [hh]
    exact (Q.dropRayVertex_of_mem (Q.bp_mem _)).trans (Q.bp_idx i)
  have hdeleted (i : Fin B.card) : ¬ ∃ a, Q.contactEmbed a = (R.phi ^ (ix i).val) r := by
    rintro ⟨a,ha⟩
    rw [show (R.phi ^ (ix i).val) r = Q.inRays (Q.idx i) from hrays (Q.idx i)] at ha
    exact (Q.not_contact_ray (Q.idx i)).1
      (congrArg (fun z : {z // z ∈ Q.G_rays} => z.1) ha ▸ a.2)
  exact transfer_ordered_marks M.phi R.phi Q.contactEmbed f g hmatch M.phi_ne_self R.phi_ne_self
    Q.dropRayVertex_same_step hret hB Q.pB Q.pB_inj r ix (hrx.comp Q.idx_strictMono) hmark hdeleted

private lemma dartGap_reverse {a b : P2} (hab : a ≠ b) : dartGap (a,b) (b,a) = π := by
  have he := dartArg_reverse hab
  unfold dartGap
  by_cases h : 0 < dartArg (a,b)
  · rw [if_pos h] at he
    rw [if_pos (by linarith [pi_pos])]
    linarith
  · rw [if_neg h] at he
    rw [if_neg (by linarith [pi_pos])]
    linarith

private lemma chord_gaps_two {n : ℕ} (hn : n = 2) (p : Fin n → P2) (hp : Function.Injective p) :
    ∀ i, dartGap (p i,p (finRotate n i))
      (p (finRotate n i),p (finRotate n (finRotate n i))) = π := by
  subst n
  have hcycle (i : Fin 2) : finRotate 2 (finRotate 2 i) = i := by
    fin_cases i <;> decide
  have hne (i : Fin 2) : i ≠ finRotate 2 i := by
    fin_cases i <;> decide
  intro i
  rw [hcycle]
  exact dartGap_reverse (fun h => hne i (hp h))

/-- Extract the marked boundary data of the contact drawing. -/
lemma contact_boundary_input : ContactBoundaryInput := by
  intro C B hsep hC hB hc hBC _ hsupport
  let M := (contactDarts_nonCrossing hsep).toCombMap
  by_cases hB₂ : B.card = 2
  · have hs : ∀ p ∈ B, ∃ n : P2, ∀ x ∈ C, x ≠ p → ⟪x - p,n⟫_ℝ < 0 := by
      intro p hp
      obtain ⟨n,_,hn⟩ := hsupport p hp
      exact ⟨n,hn⟩
    obtain ⟨O,hO,hcover⟩ := contact_exposed_vertices_one_orbit hsep hC hc hBC hs
    obtain ⟨d,rfl⟩ := (mem_orbitsOf_iff M.phi).mp hO
    obtain ⟨ix,hix,p,hp⟩ := contact_markedOrbit_positions M d hcover
    let τ (i : Fin B.card) := dartGap ((p i).1,(p (finRotate B.card i)).1)
      ((p (finRotate B.card i)).1,(p (finRotate B.card (finRotate B.card i))).1)
    have hgap : ∀ i, τ i = π := chord_gaps_two hB₂ (fun i => (p i).1)
      (fun _ _ h => p.injective (Subtype.ext h))
    have hsum : ∑ i, τ i = 2 * π := by
      simp only [hgap, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hB₂,
        Nat.cast_ofNat]
    exact ⟨orbitOf M.phi d,(mem_orbitsOf_iff M.phi).mpr ⟨d,rfl⟩,
      ⟨outerBoundaryData_of_markedOrbit M d hB ix hix p hp τ
        (fun i => (hgap i).symm ▸ pi_pos) hsum (fun i => chord_gap_trig _ _ _ (hgap i).le)⟩⟩
  · obtain ⟨Q⟩ := exists_enclosing_polygon_data C B hsep hC hB hc hBC hsupport
    let p : Fin B.card ≃ B := Equiv.ofBijective (fun i => ⟨Q.pB i,Q.pB_mem i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h => Q.pB_inj (congrArg Subtype.val h), by simp⟩)
    obtain ⟨d,ix,hix,hp⟩ := Q.contact_mark_positions (contactDarts_nonCrossing hsep) hC hB
    exact ⟨orbitOf M.phi d,(mem_orbitsOf_iff M.phi).mpr ⟨d,rfl⟩,
      ⟨outerBoundaryData_of_markedOrbit M d hB ix hix p hp Q.turnB
        Q.turnB_pos Q.turnB_sum Q.turnB_chords⟩⟩

/-- Reduction to Euler equality and the marked boundary data. -/
theorem h1 : H1 := H1_of_geometric_inputs contact_euler_input contact_boundary_input

end H1Planar

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.H1 := H1Planar.h1
