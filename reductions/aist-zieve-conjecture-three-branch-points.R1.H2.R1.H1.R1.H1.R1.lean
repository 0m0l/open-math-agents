import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Refines the genus-0 three-part branch partition residual H1 (d >= 8, a.card = 3,
-- 3 <= b.card <= c.card, b.card + c.card = d - 1, c.card + 4 <= d) by unconditionally
-- resolving two complete infinite families:
-- 1. Leaf-free boundary (1 ∉ b ∧ 1 ∉ c): proves that the excess-leaf identity
--    plus gcd = 1 forces Odd d, d >= 9, and b = c = {3, 2^{(d-3)/2}}, and explicitly
--    realizes every three-part partition a via iterated 2-edge subdivision of the
--    Theta(1,1,1) base map (when 2*a1 < d) and Dumbbell(1,1,1) base map (when 2*a1 > d).
-- 2. Two-fixed-point family (a.count 1 = 2, i.e. a = {d-2, 1, 1}): proved for all d >= 8
--    and all admissible (b, c) via a rooted-edge bipartite tree induction and three
--    1-edge lift operations (Op W, Op B, Op A).
-- Splits the remaining open triples (which all satisfy 1 ∈ b ∨ 1 ∈ c and a.count 1 ≤ 1) into:
-- - H1: unique-fixed-point regime (a.count 1 = 1, 1 ∈ b ∨ 1 ∈ c)
-- - H2: fixed-point-free a regime (1 ∉ a, 1 ∈ b ∨ 1 ∈ c).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points
open OMA.R_aist_zieve_conjecture_three_branch_points_R1

/-! ### Section 1: Orbit lengths, cycle-merge formula, and `Fin` extension -/

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_cast {d d' : ℕ} (h : d = d') (p : Perm (Fin d)) :
    fullCycleType ((finCongr h).permCongr p) = fullCycleType p := by
  subst h
  simp [finCongr, fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

/-! ### `ext0` and `ext2`: Embeddings `Fin m → Fin (m + 1)` and `Fin m → Fin (m + 2)` -/

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_inv {m : ℕ} (p : Perm (Fin m)) : (ext0 p)⁻¹ = ext0 p⁻¹ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

/-! ### Section 2: Three 1-edge lift operations (`opW`, `opB`, `opA`) and `subdiv` -/

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

/-! ### 2-Edge Subdivision (`lift_subdiv`) for Family 1 (Theta & Dumbbell) -/

private def ext2 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 2)) :=
  ext0 (ext0 p)

private lemma ext2_zero {m : ℕ} (p : Perm (Fin m)) : ext2 p 0 = 0 := rfl
private lemma ext2_one_pt {m : ℕ} (p : Perm (Fin m)) : ext2 p 1 = 1 := rfl
private lemma ext2_succ2 {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext2 p i.succ.succ = (p i).succ.succ := rfl
private lemma ext2_mul {m : ℕ} (p q : Perm (Fin m)) : ext2 (p * q) = ext2 p * ext2 q := by
  simp [ext2, ext0_mul]
private lemma ext2_inv {m : ℕ} (p : Perm (Fin m)) : (ext2 p)⁻¹ = ext2 p⁻¹ := rfl
private lemma ext2_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext2 p) = fullCycleType p + {1, 1} := by
  simp only [ext2, ext0_fullCycleType, add_assoc]
  rfl
private lemma ext2_sameCycle_succ2 {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext2 p).SameCycle i.succ.succ j.succ.succ ↔ p.SameCycle i j := by
  simp [ext2, ext0_sameCycle_succ]
private lemma ext2_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext2 p).SameCycle i.succ.succ 0 := ext0_not_sameCycle_zero (ext0 p) i.succ
private lemma ext2_not_sameCycle_one {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext2 p).SameCycle i.succ.succ 1 := by
  intro h
  have h' : (ext0 p).SameCycle i.succ 0 := (ext0_sameCycle_succ (ext0 p) i.succ 0).mp h
  exact ext0_not_sameCycle_zero p i h'
private lemma ext2_not_sameCycle_zero_one {m : ℕ} (p : Perm (Fin m)) :
    ¬ (ext2 p).SameCycle (0 : Fin (m + 2)) 1 := by
  intro h
  have := h.eq_of_left (ext2_zero p)
  exact Fin.succ_ne_zero (0 : Fin (m + 1)) this.symm
private lemma ext2_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext2 p) 0 = 1 :=
  (oL_eq_one_iff (ext2 p) 0).mpr (ext2_zero p)
private lemma ext2_oL_one {m : ℕ} (p : Perm (Fin m)) : oL (ext2 p) 1 = 1 :=
  (oL_eq_one_iff (ext2 p) 1).mpr (ext2_one_pt p)
private lemma ext2_oL_succ2 {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext2 p) i.succ.succ = oL p i := by
  simp [ext2, ext0_oL_succ]

private lemma lift_subdiv_core {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let u' : Fin (m + 2) := u.succ.succ
    let y' := ext2 y * swap (0 : Fin (m + 2)) 1
    let z' := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
    let x' := (y' * z')⁻¹
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    y' * z' = ext2 (y * z) * swap (z⁻¹ u).succ.succ 0 * swap u' 1 := by
  intro u' y' z' x'
  have hmul : x' * y' * z' = 1 := by simp [x', mul_assoc]
  have hu0 : u' ≠ 0 := Fin.succ_ne_zero u.succ
  have hu1 : u' ≠ 1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have h01 : (0 : Fin (m + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
  have hswap3 : swap (0 : Fin (m + 2)) 1 * swap u' 0 * swap u' 1 = swap u' 0 := by
    apply Equiv.ext
    intro v
    change swap (0 : Fin (m + 2)) 1 (swap u' 0 (swap u' 1 v)) = swap u' 0 v
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_of_ne_of_ne hu0.symm h01, swap_apply_right,
        swap_apply_of_ne_of_ne hu0 hu1]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_right, swap_apply_left, swap_apply_left,
          swap_apply_of_ne_of_ne hu1.symm h01.symm]
      · by_cases hvu : v = u'
        · subst hvu
          rw [swap_apply_left, swap_apply_of_ne_of_ne hu1.symm h01.symm, swap_apply_right,
            swap_apply_left]
        · rw [swap_apply_of_ne_of_ne hvu hv1, swap_apply_of_ne_of_ne hvu hv0,
            swap_apply_of_ne_of_ne hv0 hv1]
  have hw'_eq : y' * z' = ext2 (y * z) * swap (z⁻¹ u).succ.succ 0 * swap u' 1 := by
    have hconj_z : (ext2 z)⁻¹ * swap u' 0 * ext2 z = swap (z⁻¹ u).succ.succ 0 := by
      apply Equiv.ext
      intro v
      change (ext2 z)⁻¹ (swap u' 0 (ext2 z v)) = swap (z⁻¹ u).succ.succ 0 v
      refine Fin.cases ?_ (fun i => ?_) v
      · rw [ext2_zero, swap_apply_right, ext2_inv, ext2_succ2, swap_apply_right]
      · refine Fin.cases ?_ (fun j => ?_) i
        · have h1eq : (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) := rfl
          have hzu1 : (1 : Fin (m + 2)) ≠ (z⁻¹ u).succ.succ := fun h =>
            Fin.succ_ne_zero (z⁻¹ u) (Fin.succ_injective _ h.symm)
          rw [h1eq, ext2_one_pt, swap_apply_of_ne_of_ne hu1.symm h01.symm, ext2_inv, ext2_one_pt,
            swap_apply_of_ne_of_ne hzu1 h01.symm]
        · by_cases hj : j = z⁻¹ u
          · rw [hj, ext2_succ2, perm_apply_inv z]
            change (ext2 z)⁻¹ (swap u' 0 u') = swap (z⁻¹ u).succ.succ 0 (z⁻¹ u).succ.succ
            rw [swap_apply_left, swap_apply_left, ext2_inv, ext2_zero]
          · have hne1 : (z j).succ.succ ≠ u' := fun h =>
              hj (by have := Fin.succ_injective _ (Fin.succ_injective _ h); rw [← this, perm_inv_apply z])
            have hne2 : j.succ.succ ≠ (z⁻¹ u).succ.succ := fun h =>
              hj (Fin.succ_injective _ (Fin.succ_injective _ h))
            rw [ext2_succ2, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero (z j).succ),
              ext2_inv, ext2_succ2, perm_inv_apply z,
              swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero j.succ)]
    calc y' * z' = ext2 y * (swap 0 1 * swap u' 0 * swap u' 1) * ext2 z * swap u' 1 := by
          simp only [y', z', mul_assoc]
      _ = ext2 y * swap u' 0 * ext2 z * swap u' 1 := by rw [hswap3]
      _ = ext2 y * ext2 z * ((ext2 z)⁻¹ * swap u' 0 * ext2 z) * swap u' 1 := by group
      _ = ext2 (y * z) * swap (z⁻¹ u).succ.succ 0 * swap u' 1 := by rw [← ext2_mul, hconj_z]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 2))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h01_y : y' 0 = 1 := by change ext2 y (swap 0 1 0) = 1; rw [swap_apply_left, ext2_one_pt]
    have h10_y : y' 1 = 0 := by change ext2 y (swap 0 1 1) = 0; rw [swap_apply_right, ext2_zero]
    have h0u_z : z' 0 = u' := by
      change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 0))) = u'
      rw [swap_apply_of_ne_of_ne hu0.symm h01, ext2_zero,
        swap_apply_of_ne_of_ne hu0.symm h01, swap_apply_right]
    have hu0_z : z' u' = 0 := by
      change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 u'))) = 0
      rw [swap_apply_left, ext2_one_pt, swap_apply_right, swap_apply_left]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ.succ = (y a).succ.succ) ∧
        (∃ g ∈ G, g a.succ.succ = (z a).succ.succ) := by
      intro a
      have ha1 : a.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
      refine ⟨⟨y', hy', ?_⟩, ?_⟩
      · change ext2 y (swap 0 1 a.succ.succ) = (y a).succ.succ
        rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero a.succ) ha1, ext2_succ2]
      · by_cases hau : a = u
        · rw [hau]
          by_cases hzu : z u = u
          · exact ⟨1, G.one_mem, by simp [hzu]⟩
          · have hne1 : (z u).succ.succ ≠ u' := fun h =>
              hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
            have hne2 : (z u).succ.succ ≠ 1 := fun h =>
              Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
            have hz1 : z' 1 = (z u).succ.succ := by
              change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 1))) = (z u).succ.succ
              rw [swap_apply_right, ext2_succ2, swap_apply_of_ne_of_ne hne1 hne2,
                swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero (z u).succ)]
            exact ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', by
              rw [Perm.mul_apply, Perm.mul_apply,
                show (u.succ.succ : Fin (m + 2)) = u' from rfl, hu0_z, h01_y, hz1]⟩
        · have hne_au : a.succ.succ ≠ u' := fun h =>
            hau (Fin.succ_injective _ (Fin.succ_injective _ h))
          by_cases hza : z a = u
          · have hza1 : z' a.succ.succ = 1 := by
              change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 a.succ.succ))) = 1
              rw [swap_apply_of_ne_of_ne hne_au ha1, ext2_succ2, hza,
                show (u.succ.succ : Fin (m + 2)) = u' from rfl, swap_apply_left,
                swap_apply_of_ne_of_ne hu1.symm h01.symm]
            exact ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', by
              rw [Perm.mul_apply, Perm.mul_apply, hza1, h10_y, h0u_z, hza]⟩
          · have hne_zu : (z a).succ.succ ≠ u' := fun h =>
              hza (Fin.succ_injective _ (Fin.succ_injective _ h))
            have hne_z1 : (z a).succ.succ ≠ 1 := fun h =>
              Fin.succ_ne_zero (z a) (Fin.succ_injective _ h)
            exact ⟨z', hz', by
              change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 a.succ.succ))) = (z a).succ.succ
              rw [swap_apply_of_ne_of_ne hne_au ha1, ext2_succ2,
                swap_apply_of_ne_of_ne hne_zu hne_z1,
                swap_apply_of_ne_of_ne hne_zu (Fin.succ_ne_zero (z a).succ)]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ.succ = (g0 a).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ.succ = a.succ.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ v : Fin (m + 2), ∃ g ∈ G, g 0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun i => Fin.cases ⟨y', hy', h01_y⟩ (fun j => ?_) i) v
      rcases htr_yz u j with ⟨g0, hg0, hgj⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u_z, u', hgg, hgj]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hfy : fullCycleType y' = fullCycleType y + {2} := by
    have h := fullCycleType_mul_swap (ext2 y) (ext2_not_sameCycle_zero_one y)
    rw [ext2_fullCycleType, ext2_oL_zero, ext2_oL_one] at h
    simpa [y', add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {2} := by
    let z1 := swap u' 1 * ext2 z * swap u' 1
    have hz1_fc : fullCycleType z1 = fullCycleType z + {1, 1} := by
      have hinv : swap u' 1 = (swap u' 1)⁻¹ := by simp
      rw [show z1 = swap u' 1 * ext2 z * (swap u' 1)⁻¹ by rw [← hinv],
        fullCycleType_conj, ext2_fullCycleType]
    have hz1_u : z1 u' = u' := by
      change swap u' 1 (ext2 z (swap u' 1 u')) = u'
      rw [swap_apply_left, ext2_one_pt, swap_apply_right]
    have hz1_0 : z1 0 = 0 := by
      change swap u' 1 (ext2 z (swap u' 1 0)) = 0
      rw [swap_apply_of_ne_of_ne hu0.symm h01, ext2_zero, swap_apply_of_ne_of_ne hu0.symm h01]
    have hnz : ¬ z1.SameCycle u' 0 := fun h => hu0 (h.eq_of_left hz1_u)
    have h := fullCycleType_swap_mul z1 hnz
    rw [hz1_fc, (oL_eq_one_iff z1 u').mpr hz1_u, (oL_eq_one_iff z1 0).mpr hz1_0] at h
    simpa [z', z1, add_assoc, add_comm, add_left_comm] using h
  exact ⟨hmul, htr', hfy, hfz, hw'_eq⟩

private lemma lift_subdiv {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let u' : Fin (m + 2) := u.succ.succ
    let y' := ext2 y * swap (0 : Fin (m + 2)) 1
    let z' := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
    let x' := (y' * z')⁻¹
    let w := y * z
    let w' := y' * z'
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    (¬ w.SameCycle u (z⁻¹ u) →
      fullCycleType x' + {oL w u, oL w (z⁻¹ u)} =
        fullCycleType x + {oL w u + 1, oL w (z⁻¹ u) + 1}) ∧
    (w.SameCycle u (z⁻¹ u) →
      fullCycleType x' + {oL w u} = fullCycleType x + {oL w u + 2}) ∧
    (∀ i j : Fin m, w'.SameCycle i.succ.succ j.succ.succ ↔ w.SameCycle i j) ∧
    (∀ i : Fin m, w'.SameCycle (z'⁻¹ i.succ.succ) (z⁻¹ i).succ.succ) := by
  intro u' y' z' x' w w'
  rcases lift_subdiv_core hxyz htr u with ⟨hmul, htr', hfy, hfz, hw'_eq⟩
  have hu0 : u' ≠ 0 := Fin.succ_ne_zero u.succ
  have hu1 : u' ≠ 1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have h01 : (0 : Fin (m + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
  let v0 : Fin (m + 2) := (z⁻¹ u).succ.succ
  let w1 := ext2 w * swap v0 0
  change w' = w1 * swap u' 1 at hw'_eq
  have hnw0 : ¬ (ext2 w).SameCycle v0 0 := ext2_not_sameCycle_zero w (z⁻¹ u)
  have hfw1 : fullCycleType w1 + {oL w (z⁻¹ u)} = fullCycleType w + {oL w (z⁻¹ u) + 1} + {1} := by
    have h := fullCycleType_mul_swap (ext2 w) hnw0
    rw [ext2_fullCycleType, ext2_oL_succ2, ext2_oL_zero] at h
    have h1 : fullCycleType w1 + {oL w (z⁻¹ u)} + {1} =
        fullCycleType w + {oL w (z⁻¹ u) + 1} + {1} + {1} := by
      have hL : fullCycleType w1 + {oL w (z⁻¹ u)} + {1} =
          fullCycleType (ext2 w * swap v0 0) + {oL w (z⁻¹ u), 1} := by
        ext t; simp [w1, Multiset.count_cons, Multiset.count_singleton]; try ring
      have hR : fullCycleType w + {oL w (z⁻¹ u) + 1} + {1} + {1} =
          fullCycleType w + {1, 1} + {oL w (z⁻¹ u) + 1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [hL, hR]; exact h
    exact add_right_cancel h1
  have hw1_fix1 : w1 1 = 1 := by
    have hv01 : (1 : Fin (m + 2)) ≠ v0 := fun h => Fin.succ_ne_zero (z⁻¹ u) (Fin.succ_injective _ h.symm)
    change ext2 w (swap v0 0 1) = 1
    rw [swap_apply_of_ne_of_ne hv01 h01.symm, ext2_one_pt]
  have hnw1 : ¬ w1.SameCycle u' 1 := fun h => hu1 (h.symm.eq_of_left hw1_fix1).symm
  have hoL_w1_1 : oL w1 1 = 1 := (oL_eq_one_iff w1 1).mpr hw1_fix1
  have hfx_eq : fullCycleType x = fullCycleType w := by
    have hx_inv : x = w⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [w, mul_assoc] using hxyz)
    rw [hx_inv, fullCycleType_inv]
  have hfx'_eq : fullCycleType x' = fullCycleType w' := fullCycleType_inv w'
  have hfw2 : fullCycleType w' + {oL w1 u', 1} = fullCycleType w1 + {oL w1 u' + 1} := by
    have h := fullCycleType_mul_swap w1 hnw1
    rw [hoL_w1_1, ← hw'_eq] at h
    exact h
  refine ⟨hmul, htr', hfy, hfz, ?_, ?_, ?_, ?_⟩
  · -- Distinct faces: ¬ w.SameCycle u (z⁻¹ u)
    intro hne
    have h1 : ¬ (ext2 w).SameCycle v0 u' := fun h => hne ((ext2_sameCycle_succ2 w _ _).mp h).symm
    have h2 : ¬ (ext2 w).SameCycle (0 : Fin (m + 2)) u' := fun h => ext2_not_sameCycle_zero w u h.symm
    have hou1 : oL w1 u' = oL w u := by
      rw [oL_mul_swap_other (ext2 w) h1 h2, ext2_oL_succ2]
    rw [hou1] at hfw2
    have hsum : fullCycleType w' + {oL w u, oL w (z⁻¹ u)} + {1} =
        fullCycleType w + {oL w u + 1, oL w (z⁻¹ u) + 1} + {1} := by
      have hp1 : ({oL w u, oL w (z⁻¹ u)} : Multiset ℕ) = {oL w u} + {oL w (z⁻¹ u)} := rfl
      have hp2 : ({oL w u + 1, oL w (z⁻¹ u) + 1} : Multiset ℕ) = {oL w u + 1} + {oL w (z⁻¹ u) + 1} := rfl
      have hp3 : ({oL w u, 1} : Multiset ℕ) = {oL w u} + {1} := rfl
      rw [hp3] at hfw2
      calc fullCycleType w' + {oL w u, oL w (z⁻¹ u)} + {1}
        = (fullCycleType w' + ({oL w u} + {1})) + {oL w (z⁻¹ u)} := by rw [hp1]; abel
        _ = (fullCycleType w1 + {oL w u + 1}) + {oL w (z⁻¹ u)} := by rw [hfw2]
        _ = (fullCycleType w1 + {oL w (z⁻¹ u)}) + {oL w u + 1} := by abel
        _ = (fullCycleType w + {oL w (z⁻¹ u) + 1} + {1}) + {oL w u + 1} := by rw [hfw1]
        _ = fullCycleType w + {oL w u + 1, oL w (z⁻¹ u) + 1} + {1} := by rw [hp2]; abel
    rw [hfx'_eq, hfx_eq]
    exact add_right_cancel hsum
  · -- Same face: w.SameCycle u (z⁻¹ u)
    intro hse
    have h1 : (ext2 w).SameCycle v0 u' := (ext2_sameCycle_succ2 w _ _).mpr hse.symm
    have hsc : w1.SameCycle v0 u' := (sameCycle_mul_swap (ext2 w) hnw0 u').mpr (Or.inl h1)
    have hou1 : oL w1 u' = oL w u + 1 := by
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext2 w) hnw0, ext2_oL_succ2, ext2_oL_zero,
        oL_of_sameCycle hse.symm]
    rw [hou1] at hfw2
    rw [oL_of_sameCycle hse.symm] at hfw1
    have hp3 : ({oL w u + 1, 1} : Multiset ℕ) = {oL w u + 1} + {1} := rfl
    rw [hp3] at hfw2
    have hsum : fullCycleType w' + {oL w u} + ({oL w u + 1} + {1}) =
        fullCycleType w + {oL w u + 2} + ({oL w u + 1} + {1}) := by
      calc fullCycleType w' + {oL w u} + ({oL w u + 1} + {1})
        = (fullCycleType w' + ({oL w u + 1} + {1})) + {oL w u} := by abel
        _ = (fullCycleType w1 + {oL w u + 1 + 1}) + {oL w u} := by rw [hfw2]
        _ = (fullCycleType w1 + {oL w u}) + {oL w u + 2} := by abel
        _ = (fullCycleType w + {oL w u + 1} + {1}) + {oL w u + 2} := by rw [hfw1]
        _ = fullCycleType w + {oL w u + 2} + ({oL w u + 1} + {1}) := by abel
    rw [hfx'_eq, hfx_eq]
    exact add_right_cancel hsum
  · -- SameCycle preservation on all old edges i.succ.succ, j.succ.succ
    intro i j
    have hw1_sc : w1.SameCycle i.succ.succ j.succ.succ ↔ w.SameCycle i j := by
      by_cases hi : w.SameCycle (z⁻¹ u) i
      · have h1 : w1.SameCycle v0 i.succ.succ :=
          (sameCycle_mul_swap (ext2 w) hnw0 i.succ.succ).mpr (Or.inl ((ext2_sameCycle_succ2 w _ _).mpr hi))
        constructor
        · intro h
          have h2 : w1.SameCycle v0 j.succ.succ := h1.trans h
          rcases (sameCycle_mul_swap (ext2 w) hnw0 j.succ.succ).mp h2 with ha | hb
          · exact hi.symm.trans ((ext2_sameCycle_succ2 w _ _).mp ha)
          · exact False.elim (ext2_not_sameCycle_zero w j hb.symm)
        · intro h
          have h2 : w1.SameCycle v0 j.succ.succ :=
            (sameCycle_mul_swap (ext2 w) hnw0 j.succ.succ).mpr
              (Or.inl ((ext2_sameCycle_succ2 w _ _).mpr (hi.trans h)))
          exact h1.symm.trans h2
      · have hna : ¬ (ext2 w).SameCycle v0 i.succ.succ := fun h =>
          hi ((ext2_sameCycle_succ2 w _ _).mp h)
        have hnb : ¬ (ext2 w).SameCycle (0 : Fin (m + 2)) i.succ.succ := fun h =>
          ext2_not_sameCycle_zero w i h.symm
        rw [sameCycle_mul_swap_other (ext2 w) hna hnb, ext2_sameCycle_succ2]
    rw [hw'_eq]
    by_cases hi : w1.SameCycle u' i.succ.succ
    · have h1 : (w1 * swap u' 1).SameCycle u' i.succ.succ :=
        (sameCycle_mul_swap w1 hnw1 i.succ.succ).mpr (Or.inl hi)
      constructor
      · intro h
        have h2 : (w1 * swap u' 1).SameCycle u' j.succ.succ := h1.trans h
        rcases (sameCycle_mul_swap w1 hnw1 j.succ.succ).mp h2 with ha | hb
        · exact hw1_sc.mp (hi.symm.trans ha)
        · exact False.elim ((Fin.succ_ne_zero j) (Fin.succ_injective _ (hb.eq_of_left hw1_fix1).symm))
      · intro h
        have h2 : (w1 * swap u' 1).SameCycle u' j.succ.succ :=
          (sameCycle_mul_swap w1 hnw1 j.succ.succ).mpr (Or.inl (hi.trans (hw1_sc.mpr h)))
        exact h1.symm.trans h2
    · have hnb : ¬ w1.SameCycle (1 : Fin (m + 2)) i.succ.succ := fun h =>
        Fin.succ_ne_zero i (Fin.succ_injective _ (h.eq_of_left hw1_fix1).symm)
      rw [sameCycle_mul_swap_other w1 hi hnb, hw1_sc]
  · -- Face preservation of z'⁻¹ i.succ.succ
    intro i
    have hz'_inv : z'⁻¹ = swap u' 1 * ext2 z⁻¹ * swap u' 1 * swap u' 0 := by
      simp [z', mul_assoc, ext2_inv]
    have hw1_0 : w1.SameCycle 0 v0 :=
      ((sameCycle_mul_swap (ext2 w) hnw0 0).mpr (Or.inr (SameCycle.refl _ 0))).symm
    have hw'_0 : w'.SameCycle 0 v0 := by
      rw [hw'_eq]
      by_cases h0 : w1.SameCycle u' 0
      · have h1 := (sameCycle_mul_swap w1 hnw1 0).mpr (Or.inl h0)
        have h2 := (sameCycle_mul_swap w1 hnw1 v0).mpr (Or.inl (h0.trans hw1_0))
        exact h1.symm.trans h2
      · have hnb : ¬ w1.SameCycle (1 : Fin (m + 2)) 0 := fun h =>
          h01 (h.eq_of_left hw1_fix1).symm
        exact (sameCycle_mul_swap_other w1 h0 hnb).mpr hw1_0
    have hw'_1 : w'.SameCycle 1 u' := by
      rw [hw'_eq]
      exact ((sameCycle_mul_swap w1 hnw1 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
    by_cases hiu : i = u
    · rw [hiu]
      have hval : z'⁻¹ u' = 0 := by
        rw [hz'_inv]
        change swap u' 1 (ext2 z⁻¹ (swap u' 1 (swap u' 0 u'))) = 0
        rw [swap_apply_left, swap_apply_of_ne_of_ne hu0.symm h01, ext2_zero,
          swap_apply_of_ne_of_ne hu0.symm h01]
      change w'.SameCycle (z'⁻¹ u') v0
      rw [hval]
      exact hw'_0
    · have hne_iu : i.succ.succ ≠ u' := fun h =>
        hiu (Fin.succ_injective _ (Fin.succ_injective _ h))
      have hne_i1 : i.succ.succ ≠ 1 := fun h =>
        Fin.succ_ne_zero i (Fin.succ_injective _ h)
      by_cases hzi : z⁻¹ i = u
      · have hval : z'⁻¹ i.succ.succ = 1 := by
          rw [hz'_inv]
          change swap u' 1 (ext2 z⁻¹ (swap u' 1 (swap u' 0 i.succ.succ))) = 1
          rw [swap_apply_of_ne_of_ne hne_iu (Fin.succ_ne_zero i.succ),
            swap_apply_of_ne_of_ne hne_iu hne_i1, ext2_succ2, hzi,
            show (u.succ.succ : Fin (m + 2)) = u' from rfl, swap_apply_left]
        rw [hval, hzi]
        exact hw'_1
      · have hne_zu : (z⁻¹ i).succ.succ ≠ u' := fun h =>
          hzi (Fin.succ_injective _ (Fin.succ_injective _ h))
        have hne_z1 : (z⁻¹ i).succ.succ ≠ 1 := fun h =>
          Fin.succ_ne_zero (z⁻¹ i) (Fin.succ_injective _ h)
        have hval : z'⁻¹ i.succ.succ = (z⁻¹ i).succ.succ := by
          rw [hz'_inv]
          change swap u' 1 (ext2 z⁻¹ (swap u' 1 (swap u' 0 i.succ.succ))) = (z⁻¹ i).succ.succ
          rw [swap_apply_of_ne_of_ne hne_iu (Fin.succ_ne_zero i.succ),
            swap_apply_of_ne_of_ne hne_iu hne_i1, ext2_succ2,
            swap_apply_of_ne_of_ne hne_zu hne_z1]
        rw [hval]

/-! ### Section 3: Family 1 — Leaf-Free Core (`1 ∉ b ∧ 1 ∉ c`) -/

private lemma multiset_two_le_sum {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x) :
    2 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h2 a (by simp)
    have ht : 2 * t.card ≤ t.sum := ih (fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma multiset_eq_three_cons_twos {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x)
    (hsum : s.sum = 2 * s.card + 1) :
    1 ≤ s.card ∧ s = 3 ::ₘ Multiset.replicate (s.card - 1) 2 := by
  induction s using Multiset.induction_on with
  | empty => simp at hsum
  | cons a t ih =>
    have ha : 2 ≤ a := h2 a (by simp)
    have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => h2 x (Multiset.mem_cons_of_mem hx)
    have hts : 2 * t.card ≤ t.sum := multiset_two_le_sum ht2
    simp only [Multiset.card_cons, Multiset.sum_cons] at hsum ⊢
    by_cases ha3 : a = 3
    · subst ha3
      have hteq : t.sum = 2 * t.card := by omega
      have hall2 : ∀ x ∈ t, x = 2 := by
        intro x hx
        obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hx
        have hx2 : 2 ≤ x := ht2 x (by simp)
        have ht'2 : 2 * t'.card ≤ t'.sum :=
          multiset_two_le_sum (fun y hy => ht2 y (Multiset.mem_cons_of_mem hy))
        simp only [Multiset.sum_cons, Multiset.card_cons] at hteq
        omega
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      congr 1
      exact Multiset.eq_replicate.mpr ⟨rfl, hall2⟩
    · have ha2 : a = 2 := by omega
      subst ha2
      have hts' : t.sum = 2 * t.card + 1 := by omega
      obtain ⟨htpos, hteq⟩ := ih ht2 hts'
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      have hsub : t.card = (t.card - 1) + 1 := by omega
      conv_rhs => rw [hsub, Multiset.replicate_succ]
      conv_lhs => rw [hteq]
      exact Multiset.cons_swap 2 3 _

private lemma leaf_free_classification {d : ℕ} {b c : Multiset ℕ}
    (hd : 8 ≤ d) (hb : Branch d b) (hc : Branch d c)
    (hsum_card : b.card + c.card = d - 1) (hb1 : 1 ∉ b) (hc1 : 1 ∉ c) :
    Odd d ∧ 9 ≤ d ∧
    b = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 ∧
    c = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 := by
  have hb2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
    have hpos := hb.1 x hx
    have hne : x ≠ 1 := fun h => hb1 (h ▸ hx)
    omega
  have hc2 : ∀ x ∈ c, 2 ≤ x := fun x hx => by
    have hpos := hc.1 x hx
    have hne : x ≠ 1 := fun h => hc1 (h ▸ hx)
    omega
  have hbs := multiset_two_le_sum hb2
  have hcs := multiset_two_le_sum hc2
  rw [hb.2.1] at hbs
  rw [hc.2.1] at hcs
  have hb_ne : b.sum ≠ 2 * b.card := by
    intro heq
    have hall2 : ∀ x ∈ b, x = 2 := by
      intro x hx
      obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hx
      have hx2 := hb2 x (by simp)
      have hb's := multiset_two_le_sum (fun y hy => hb2 y (Multiset.mem_cons_of_mem hy))
      simp only [Multiset.sum_cons, Multiset.card_cons] at heq
      omega
    have hdvd : 2 ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hall2 x hx])
    rw [hb.2.2.2] at hdvd
    omega
  have hc_ne : c.sum ≠ 2 * c.card := by
    intro heq
    have hall2 : ∀ x ∈ c, x = 2 := by
      intro x hx
      obtain ⟨c', rfl⟩ := Multiset.exists_cons_of_mem hx
      have hx2 := hc2 x (by simp)
      have hc's := multiset_two_le_sum (fun y hy => hc2 y (Multiset.mem_cons_of_mem hy))
      simp only [Multiset.sum_cons, Multiset.card_cons] at heq
      omega
    have hdvd : 2 ∣ c.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hall2 x hx])
    rw [hc.2.2.2] at hdvd
    omega
  rw [hb.2.1] at hb_ne
  rw [hc.2.1] at hc_ne
  have hb_eq : d = 2 * b.card + 1 := by omega
  have hc_eq : d = 2 * c.card + 1 := by omega
  have hodd : Odd d := ⟨b.card, hb_eq⟩
  have hd9 : 9 ≤ d := by omega
  have hbc : b.card - 1 = (d - 3) / 2 := by omega
  have hcc : c.card - 1 = (d - 3) / 2 := by omega
  have hbm := (multiset_eq_three_cons_twos hb2 (by rw [hb.2.1]; omega)).2
  have hcm := (multiset_eq_three_cons_twos hc2 (by rw [hc.2.1]; omega)).2
  rw [hbc] at hbm
  rw [hcc] at hcm
  exact ⟨hodd, hd9, hbm, hcm⟩

private lemma iter_subdiv_diff {m : ℕ} (k : ℕ) :
    ∀ {s0 s1 s2 r : ℕ} {x y z : Perm (Fin m)} (u0 u1 u2 f0 f1 f2 : Fin m),
      x * y * z = 1 → Transitive x y z →
      fullCycleType x = {s0, s1, s2} →
      fullCycleType y = 3 ::ₘ Multiset.replicate r 2 →
      fullCycleType z = 3 ::ₘ Multiset.replicate r 2 →
      oL (y * z) f0 = s0 → oL (y * z) f1 = s1 → oL (y * z) f2 = s2 →
      ¬ (y * z).SameCycle f0 f1 → ¬ (y * z).SameCycle f0 f2 → ¬ (y * z).SameCycle f1 f2 →
      (y * z).SameCycle u0 f0 → (y * z).SameCycle (z⁻¹ u0) f1 →
      ∃ (x' y' z' : Perm (Fin (m + 2 * k))) (e0 e1 e2 g0 g1 g2 : Fin (m + 2 * k)),
        x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
        fullCycleType x' = {s0 + k, s1 + k, s2} ∧
        fullCycleType y' = 3 ::ₘ Multiset.replicate (r + k) 2 ∧
        fullCycleType z' = 3 ::ₘ Multiset.replicate (r + k) 2 ∧
        oL (y' * z') g0 = s0 + k ∧ oL (y' * z') g1 = s1 + k ∧ oL (y' * z') g2 = s2 ∧
        ¬ (y' * z').SameCycle g0 g1 ∧ ¬ (y' * z').SameCycle g0 g2 ∧ ¬ (y' * z').SameCycle g1 g2 ∧
        (∀ a : Fin 3,
          let ua := match a with | 0 => u0 | 1 => u1 | 2 => u2
          let ea := match a with | 0 => e0 | 1 => e1 | 2 => e2
          (((y * z).SameCycle ua f0 → (y' * z').SameCycle ea g0) ∧
           ((y * z).SameCycle ua f1 → (y' * z').SameCycle ea g1) ∧
           ((y * z).SameCycle ua f2 → (y' * z').SameCycle ea g2) ∧
           ((y * z).SameCycle (z⁻¹ ua) f0 → (y' * z').SameCycle (z'⁻¹ ea) g0) ∧
           ((y * z).SameCycle (z⁻¹ ua) f1 → (y' * z').SameCycle (z'⁻¹ ea) g1) ∧
           ((y * z).SameCycle (z⁻¹ ua) f2 → (y' * z').SameCycle (z'⁻¹ ea) g2))) := by
  induction k generalizing m with
  | zero =>
    intro s0 s1 s2 r x y z u0 u1 u2 f0 f1 f2 hxyz htr hfx hfy hfz hf0 hf1 hf2 h01 h02 h12 _ _
    exact ⟨x, y, z, u0, u1, u2, f0, f1, f2, hxyz, htr, hfx, hfy, hfz, hf0, hf1, hf2, h01, h02, h12,
      fun a => by fin_cases a <;> exact ⟨id, id, id, id, id, id⟩⟩
  | succ k ih =>
    intro s0 s1 s2 r x y z u0 u1 u2 f0 f1 f2 hxyz htr hfx hfy hfz hf0 hf1 hf2 h01 h02 h12 hu0f0 hu0f1
    have hnd : ¬ (y * z).SameCycle u0 (z⁻¹ u0) := fun h => h01 (hu0f0.symm.trans (h.trans hu0f1))
    have hs := lift_subdiv hxyz htr u0
    rcases hs with ⟨hmul1, htr1, hfy1, hfz1, hfx1_diff, _, hsc1, hz1⟩
    let u0' : Fin (m + 2) := u0.succ.succ
    let y1 := ext2 y * swap (0 : Fin (m + 2)) 1
    let z1 := swap u0' 0 * (swap u0' 1 * ext2 z * swap u0' 1)
    let x1 := (y1 * z1)⁻¹
    have hfx1 : fullCycleType x1 = {s0 + 1, s1 + 1, s2} := by
      have h1 : fullCycleType x1 + {s0, s1} = {s0, s1, s2} + {s0 + 1, s1 + 1} := by
        have h := hfx1_diff hnd
        rw [oL_of_sameCycle hu0f0, hf0, oL_of_sameCycle hu0f1, hf1, hfx] at h
        exact h
      have h2 : fullCycleType x1 + {s0, s1} = {s0 + 1, s1 + 1, s2} + {s0, s1} := by
        rw [h1]
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      exact add_right_cancel h2
    have hfy1' : fullCycleType y1 = 3 ::ₘ Multiset.replicate (r + 1) 2 := by
      rw [hfy1, hfy, Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have hfz1' : fullCycleType z1 = 3 ::ₘ Multiset.replicate (r + 1) 2 := by
      rw [hfz1, hfz, Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have h01' : ¬ (y1 * z1).SameCycle f0.succ.succ f1.succ.succ := fun h => h01 ((hsc1 f0 f1).mp h)
    have h02' : ¬ (y1 * z1).SameCycle f0.succ.succ f2.succ.succ := fun h => h02 ((hsc1 f0 f2).mp h)
    have h12' : ¬ (y1 * z1).SameCycle f1.succ.succ f2.succ.succ := fun h => h12 ((hsc1 f1 f2).mp h)
    have hzu0 : z1⁻¹ u0' = 0 := by
      have hu00 : (0 : Fin (m + 2)) ≠ u0' := (Fin.succ_ne_zero u0.succ).symm
      have h01_ne : (0 : Fin (m + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
      have hz10_eq : z1 0 = u0' := by
        change swap u0' 0 (swap u0' 1 (ext2 z (swap u0' 1 0))) = u0'
        rw [swap_apply_of_ne_of_ne hu00 h01_ne, ext2_zero,
          swap_apply_of_ne_of_ne hu00 h01_ne, swap_apply_right]
      exact (z1.symm_apply_eq).mpr hz10_eq.symm
    have hcard_le : s0 + 1 ≤ oL (y1 * z1) f0.succ.succ ∧
        s1 + 1 ≤ oL (y1 * z1) f1.succ.succ ∧ s2 ≤ oL (y1 * z1) f2.succ.succ := by
      have hsub0 : (orbSet (y * z) f0).image (fun i => i.succ.succ) ∪ {1} ⊆
          orbSet (y1 * z1) f0.succ.succ := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, mem_orbSet] at hv ⊢
        rcases hv with ⟨i, hi, rfl⟩ | rfl
        · exact (hsc1 f0 i).mpr hi
        · have h1u : (y1 * z1).SameCycle u0' 1 := ⟨1, by simp [y1, z1, ext2_one_pt]⟩
          exact ((hsc1 f0 u0).mpr hu0f0.symm).trans h1u
      have hsub1 : (orbSet (y * z) f1).image (fun i => i.succ.succ) ∪ {0} ⊆
          orbSet (y1 * z1) f1.succ.succ := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, mem_orbSet] at hv ⊢
        rcases hv with ⟨i, hi, rfl⟩ | rfl
        · exact (hsc1 f1 i).mpr hi
        · have hz10 : (y1 * z1).SameCycle (z1⁻¹ u0') (z⁻¹ u0).succ.succ := hz1 u0
          rw [hzu0] at hz10
          exact ((hsc1 f1 (z⁻¹ u0)).mpr hu0f1.symm).trans hz10.symm
      have hsub2 : (orbSet (y * z) f2).image (fun i => i.succ.succ) ⊆
          orbSet (y1 * z1) f2.succ.succ := by
        intro v hv
        simp only [Finset.mem_image, mem_orbSet] at hv ⊢
        rcases hv with ⟨i, hi, rfl⟩
        exact (hsc1 f2 i).mpr hi
      have hinj : Function.Injective (fun i : Fin m => i.succ.succ) := fun a b h =>
        Fin.succ_injective _ (Fin.succ_injective _ h)
      have hd0 : Disjoint ((orbSet (y * z) f0).image (fun i => i.succ.succ)) {1} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_image, not_exists, not_and]
        intro a _ ha
        exact Fin.succ_ne_zero a (Fin.succ_injective _ ha)
      have hd1 : Disjoint ((orbSet (y * z) f1).image (fun i => i.succ.succ)) {0} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_image, not_exists, not_and]
        intro a _ ha
        exact Fin.succ_ne_zero a.succ ha
      have hc0 := Finset.card_le_card hsub0
      rw [Finset.card_union_of_disjoint hd0, Finset.card_image_of_injective _ hinj,
        Finset.card_singleton] at hc0
      have hc1 := Finset.card_le_card hsub1
      rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ hinj,
        Finset.card_singleton] at hc1
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hinj] at hc2
      change oL (y * z) f0 + 1 ≤ oL (y1 * z1) f0.succ.succ at hc0
      change oL (y * z) f1 + 1 ≤ oL (y1 * z1) f1.succ.succ at hc1
      change oL (y * z) f2 ≤ oL (y1 * z1) f2.succ.succ at hc2
      rw [hf0] at hc0; rw [hf1] at hc1; rw [hf2] at hc2
      exact ⟨hc0, hc1, hc2⟩
    have hsum_le : oL (y1 * z1) f0.succ.succ + oL (y1 * z1) f1.succ.succ +
        oL (y1 * z1) f2.succ.succ ≤ m + 2 := by
      have hd01 := orbSet_disjoint h01'
      have hd02 := orbSet_disjoint h02'
      have hd12 := orbSet_disjoint h12'
      have hd01_2 : Disjoint (orbSet (y1 * z1) f0.succ.succ ∪ orbSet (y1 * z1) f1.succ.succ)
          (orbSet (y1 * z1) f2.succ.succ) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      have hle := Finset.card_le_univ
        ((orbSet (y1 * z1) f0.succ.succ ∪ orbSet (y1 * z1) f1.succ.succ) ∪
          orbSet (y1 * z1) f2.succ.succ)
      rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
        Fintype.card_fin] at hle
      exact hle
    have hmsum : s0 + s1 + s2 = m := by
      have h1 : (fullCycleType x).sum = m := by
        have hle := cycleType_sum_le x
        simp [fullCycleType, Nat.add_sub_of_le hle]
      rw [hfx] at h1
      simpa [add_assoc] using h1
    have ho0 : oL (y1 * z1) f0.succ.succ = s0 + 1 := by omega
    have ho1 : oL (y1 * z1) f1.succ.succ = s1 + 1 := by omega
    have ho2 : oL (y1 * z1) f2.succ.succ = s2 := by omega
    have hu0f0' : (y1 * z1).SameCycle u0' f0.succ.succ := (hsc1 u0 f0).mpr hu0f0
    have hu0f1' : (y1 * z1).SameCycle (z1⁻¹ u0') f1.succ.succ :=
      (hz1 u0).trans ((hsc1 (z⁻¹ u0) f1).mpr hu0f1)
    rcases ih u0' u1.succ.succ u2.succ.succ f0.succ.succ f1.succ.succ f2.succ.succ
      hmul1 htr1 hfx1 hfy1' hfz1' ho0 ho1 ho2 h01' h02' h12' hu0f0' hu0f1' with
      ⟨x', y', z', e0, e1, e2, g0, g1, g2, hmul', htr', hfx', hfy', hfz',
        hg0, hg1, hg2, h01'', h02'', h12'', hpres⟩
    have hdim : m + 2 + 2 * k = m + 2 * (k + 1) := by omega
    have hcast : ∀ {n n' : ℕ} (hn : n = n') {a0 a1 a2 b : ℕ}
        (h : ∃ (x' y' z' : Perm (Fin n)) (e0 e1 e2 g0 g1 g2 : Fin n),
          x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
          fullCycleType x' = {a0, a1, a2} ∧
          fullCycleType y' = 3 ::ₘ Multiset.replicate b 2 ∧
          fullCycleType z' = 3 ::ₘ Multiset.replicate b 2 ∧
          oL (y' * z') g0 = a0 ∧ oL (y' * z') g1 = a1 ∧ oL (y' * z') g2 = a2 ∧
          ¬ (y' * z').SameCycle g0 g1 ∧ ¬ (y' * z').SameCycle g0 g2 ∧ ¬ (y' * z').SameCycle g1 g2 ∧
          (∀ a : Fin 3,
            let ua := match a with | 0 => u0 | 1 => u1 | 2 => u2
            let ea := match a with | 0 => e0 | 1 => e1 | 2 => e2
            (((y * z).SameCycle ua f0 → (y' * z').SameCycle ea g0) ∧
             ((y * z).SameCycle ua f1 → (y' * z').SameCycle ea g1) ∧
             ((y * z).SameCycle ua f2 → (y' * z').SameCycle ea g2) ∧
             ((y * z).SameCycle (z⁻¹ ua) f0 → (y' * z').SameCycle (z'⁻¹ ea) g0) ∧
             ((y * z).SameCycle (z⁻¹ ua) f1 → (y' * z').SameCycle (z'⁻¹ ea) g1) ∧
             ((y * z).SameCycle (z⁻¹ ua) f2 → (y' * z').SameCycle (z'⁻¹ ea) g2)))),
        ∃ (x' y' z' : Perm (Fin n')) (e0 e1 e2 g0 g1 g2 : Fin n'),
          x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
          fullCycleType x' = {a0, a1, a2} ∧
          fullCycleType y' = 3 ::ₘ Multiset.replicate b 2 ∧
          fullCycleType z' = 3 ::ₘ Multiset.replicate b 2 ∧
          oL (y' * z') g0 = a0 ∧ oL (y' * z') g1 = a1 ∧ oL (y' * z') g2 = a2 ∧
          ¬ (y' * z').SameCycle g0 g1 ∧ ¬ (y' * z').SameCycle g0 g2 ∧ ¬ (y' * z').SameCycle g1 g2 ∧
          (∀ a : Fin 3,
            let ua := match a with | 0 => u0 | 1 => u1 | 2 => u2
            let ea := match a with | 0 => e0 | 1 => e1 | 2 => e2
            (((y * z).SameCycle ua f0 → (y' * z').SameCycle ea g0) ∧
             ((y * z).SameCycle ua f1 → (y' * z').SameCycle ea g1) ∧
             ((y * z).SameCycle ua f2 → (y' * z').SameCycle ea g2) ∧
             ((y * z).SameCycle (z⁻¹ ua) f0 → (y' * z').SameCycle (z'⁻¹ ea) g0) ∧
             ((y * z).SameCycle (z⁻¹ ua) f1 → (y' * z').SameCycle (z'⁻¹ ea) g1) ∧
             ((y * z).SameCycle (z⁻¹ ua) f2 → (y' * z').SameCycle (z'⁻¹ ea) g2))) := by
      intro n n' hn; subst hn; exact fun h => h
    apply hcast hdim
    refine ⟨x', y', z', e0, e1, e2, g0, g1, g2, hmul', htr', ?_, ?_, ?_, ?_, ?_, hg2,
      h01'', h02'', h12'', ?_⟩
    · rw [hfx']; ring_nf
    · rw [hfy']; ring_nf
    · rw [hfz']; ring_nf
    · rw [hg0]; omega
    · rw [hg1]; omega
    · intro a
      have hp := hpres a
      fin_cases a
      · exact ⟨fun h => hp.1 ((hsc1 u0 f0).mpr h), fun h => hp.2.1 ((hsc1 u0 f1).mpr h),
          fun h => hp.2.2.1 ((hsc1 u0 f2).mpr h),
          fun h => hp.2.2.2.1 ((hz1 u0).trans ((hsc1 _ f0).mpr h)),
          fun h => hp.2.2.2.2.1 ((hz1 u0).trans ((hsc1 _ f1).mpr h)),
          fun h => hp.2.2.2.2.2 ((hz1 u0).trans ((hsc1 _ f2).mpr h))⟩
      · exact ⟨fun h => hp.1 ((hsc1 u1 f0).mpr h), fun h => hp.2.1 ((hsc1 u1 f1).mpr h),
          fun h => hp.2.2.1 ((hsc1 u1 f2).mpr h),
          fun h => hp.2.2.2.1 ((hz1 u1).trans ((hsc1 _ f0).mpr h)),
          fun h => hp.2.2.2.2.1 ((hz1 u1).trans ((hsc1 _ f1).mpr h)),
          fun h => hp.2.2.2.2.2 ((hz1 u1).trans ((hsc1 _ f2).mpr h))⟩
      · exact ⟨fun h => hp.1 ((hsc1 u2 f0).mpr h), fun h => hp.2.1 ((hsc1 u2 f1).mpr h),
          fun h => hp.2.2.1 ((hsc1 u2 f2).mpr h),
          fun h => hp.2.2.2.1 ((hz1 u2).trans ((hsc1 _ f0).mpr h)),
          fun h => hp.2.2.2.2.1 ((hz1 u2).trans ((hsc1 _ f1).mpr h)),
          fun h => hp.2.2.2.2.2 ((hz1 u2).trans ((hsc1 _ f2).mpr h))⟩

private lemma iter_subdiv_same {m : ℕ} (k : ℕ) :
    ∀ {s0 s1 s2 r : ℕ} {x y z : Perm (Fin m)} (u f0 : Fin m),
      x * y * z = 1 → Transitive x y z →
      fullCycleType x = {s0, s1, s2} →
      fullCycleType y = 3 ::ₘ Multiset.replicate r 2 →
      fullCycleType z = 3 ::ₘ Multiset.replicate r 2 →
      oL (y * z) f0 = s0 →
      (y * z).SameCycle u f0 → (y * z).SameCycle (z⁻¹ u) f0 →
      ∃ (x' y' z' : Perm (Fin (m + 2 * k))),
        x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
        fullCycleType x' = {s0 + 2 * k, s1, s2} ∧
        fullCycleType y' = 3 ::ₘ Multiset.replicate (r + k) 2 ∧
        fullCycleType z' = 3 ::ₘ Multiset.replicate (r + k) 2 := by
  induction k generalizing m with
  | zero =>
    intro s0 s1 s2 r x y z u f0 hxyz htr hfx hfy hfz _ _ _
    exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  | succ k ih =>
    intro s0 s1 s2 r x y z u f0 hxyz htr hfx hfy hfz hf0 huf0 hzuf0
    have hsc_u : (y * z).SameCycle u (z⁻¹ u) := huf0.trans hzuf0.symm
    rcases lift_subdiv hxyz htr u with ⟨hmul1, htr1, hfy1, hfz1, _, hfx1_same, hsc1, hz1⟩
    let u' : Fin (m + 2) := u.succ.succ
    let y1 := ext2 y * swap (0 : Fin (m + 2)) 1
    let z1 := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
    let x1 := (y1 * z1)⁻¹
    have hfx1 : fullCycleType x1 = {s0 + 2, s1, s2} := by
      have h1 : fullCycleType x1 + {s0} = {s0, s1, s2} + {s0 + 2} := by
        have h := hfx1_same hsc_u
        rw [oL_of_sameCycle huf0, hf0, hfx] at h
        exact h
      have h2 : fullCycleType x1 + {s0} = {s0 + 2, s1, s2} + {s0} := by
        rw [h1]
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      exact add_right_cancel h2
    have hfy1' : fullCycleType y1 = 3 ::ₘ Multiset.replicate (r + 1) 2 := by
      rw [hfy1, hfy, Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have hfz1' : fullCycleType z1 = 3 ::ₘ Multiset.replicate (r + 1) 2 := by
      rw [hfz1, hfz, Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have ho0 : oL (y1 * z1) f0.succ.succ = s0 + 2 := by
      have hu00 : (0 : Fin (m + 2)) ≠ u' := (Fin.succ_ne_zero u.succ).symm
      have h01_ne : (0 : Fin (m + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
      have hzu0 : z1⁻¹ u' = 0 := by
        have hz10_eq : z1 0 = u' := by
          change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 0))) = u'
          rw [swap_apply_of_ne_of_ne hu00 h01_ne, ext2_zero,
            swap_apply_of_ne_of_ne hu00 h01_ne, swap_apply_right]
        exact (z1.symm_apply_eq).mpr hz10_eq.symm
      have horb : orbSet (y1 * z1) f0.succ.succ =
          (orbSet (y * z) f0).image (fun i => i.succ.succ) ∪ {0, 1} := by
        ext v
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) v
        · simp only [mem_orbSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            true_or, or_true, iff_true]
          have hz10 : (y1 * z1).SameCycle (z1⁻¹ u') (z⁻¹ u).succ.succ := hz1 u
          rw [hzu0] at hz10
          exact ((hsc1 f0 (z⁻¹ u)).mpr hzuf0.symm).trans hz10.symm
        · have h1eq : (Fin.succ (0 : Fin (m + 1))) = (1 : Fin (m + 2)) := rfl
          rw [h1eq]
          simp only [mem_orbSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            or_true, iff_true]
          have h1u : (y1 * z1).SameCycle u' 1 := ⟨1, by simp [y1, z1, ext2_one_pt]⟩
          exact ((hsc1 f0 u).mpr huf0.symm).trans h1u
        · simp only [mem_orbSet, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          have hne0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero j.succ
          have hne1 : j.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
          simp only [hne0, hne1, or_false]
          exact ⟨fun h => ⟨j, (hsc1 f0 j).mp h, rfl⟩, fun ⟨a, ha, haj⟩ => by
            have := Fin.succ_injective _ (Fin.succ_injective _ haj)
            exact this ▸ (hsc1 f0 a).mpr ha⟩
      have hd : Disjoint ((orbSet (y * z) f0).image (fun i => i.succ.succ)) ({0, 1} : Finset _) := by
        rw [Finset.disjoint_right]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_image, not_exists, not_and]
        intro a _ ha
        rcases hv with rfl | rfl
        · exact Fin.succ_ne_zero a.succ ha
        · exact Fin.succ_ne_zero a (Fin.succ_injective _ ha)
      have hinj : Function.Injective (fun i : Fin m => i.succ.succ) := fun a b h =>
        Fin.succ_injective _ (Fin.succ_injective _ h)
      simp only [oL, horb, Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ hinj, Finset.card_pair h01_ne]
      exact congrArg (· + 2) hf0
    have huf0' : (y1 * z1).SameCycle u' f0.succ.succ := (hsc1 u f0).mpr huf0
    have hzuf0' : (y1 * z1).SameCycle (z1⁻¹ u') f0.succ.succ :=
      (hz1 u).trans ((hsc1 (z⁻¹ u) f0).mpr hzuf0)
    rcases ih u' f0.succ.succ hmul1 htr1 hfx1 hfy1' hfz1' ho0 huf0' hzuf0' with
      ⟨x', y', z', hmul', htr', hfx', hfy', hfz'⟩
    have hdim : m + 2 + 2 * k = m + 2 * (k + 1) := by omega
    have h1 : s0 + 2 + 2 * k = s0 + 2 * (k + 1) := by omega
    have h2 : r + 1 + k = r + (k + 1) := by omega
    rw [h1] at hfx'
    rw [h2] at hfy' hfz'
    rcases realizable_cast hdim ⟨x', y', z', hfx', hfy', hfz', hmul', htr'⟩ with
      ⟨xa, ya, za, hfxa, hfya, hfza, hmula, htra⟩
    exact ⟨xa, ya, za, hmula, htra, hfxa, hfya, hfza⟩

private lemma theta_realizable (k0 k1 k2 : ℕ) :
    ∃ x y z : Perm (Fin (3 + 2 * k0 + 2 * k1 + 2 * k2)),
      fullCycleType x = {1 + k0 + k2, 1 + k0 + k1, 1 + k1 + k2} ∧
      fullCycleType y = 3 ::ₘ Multiset.replicate (k0 + k1 + k2) 2 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate (k0 + k1 + k2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let y0 : Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
  let z0 : Perm (Fin 3) := ([0, 2, 1] : List (Fin 3)).formPerm
  let x0 : Perm (Fin 3) := 1
  have hxyz0 : x0 * y0 * z0 = 1 := by decide
  have hyz0 : y0 * z0 = 1 := by decide
  have htr0 : Transitive x0 y0 z0 := by
    rw [transitive_iff_yz hxyz0]
    intro i j
    have hy : y0 ∈ Subgroup.closure ({y0, z0} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨y0, hy, by decide⟩
    · exact ⟨y0 * y0, Subgroup.mul_mem _ hy hy, by decide⟩
    · exact ⟨y0 * y0, Subgroup.mul_mem _ hy hy, by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨y0, hy, by decide⟩
    · exact ⟨y0, hy, by decide⟩
    · exact ⟨y0 * y0, Subgroup.mul_mem _ hy hy, by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hfx0 : fullCycleType x0 = {1, 1, 1} := by
    simp [x0, fullCycleType]
  have hfy0 : fullCycleType y0 = 3 ::ₘ Multiset.replicate 0 2 := by
    have hnd : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
    have hcyc : y0.cycleType = {y0.support.card} := (List.isCycle_formPerm hnd (by decide)).cycleType
    have hcard : y0.support.card = 3 := by decide
    simp [fullCycleType, hcyc, hcard]
  have hfz0 : fullCycleType z0 = 3 ::ₘ Multiset.replicate 0 2 := by
    have hnd : ([0, 2, 1] : List (Fin 3)).Nodup := by decide
    have hcyc : z0.cycleType = {z0.support.card} := (List.isCycle_formPerm hnd (by decide)).cycleType
    have hcard : z0.support.card = 3 := by decide
    simp [fullCycleType, hcyc, hcard]
  have ho0 : oL (y0 * z0) 0 = 1 := by rw [hyz0]; exact (oL_eq_one_iff 1 0).mpr rfl
  have ho1 : oL (y0 * z0) 1 = 1 := by rw [hyz0]; exact (oL_eq_one_iff 1 1).mpr rfl
  have ho2 : oL (y0 * z0) 2 = 1 := by rw [hyz0]; exact (oL_eq_one_iff 1 2).mpr rfl
  have h01 : ¬ (y0 * z0).SameCycle 0 1 := by rw [hyz0]; intro h; exact absurd (h.eq_of_left rfl) (by decide)
  have h02 : ¬ (y0 * z0).SameCycle 0 2 := by rw [hyz0]; intro h; exact absurd (h.eq_of_left rfl) (by decide)
  have h12 : ¬ (y0 * z0).SameCycle 1 2 := by rw [hyz0]; intro h; exact absurd (h.eq_of_left rfl) (by decide)
  have hz0_inv0 : z0⁻¹ 0 = 1 := by decide
  have hz0_inv1 : z0⁻¹ 1 = 2 := by decide
  have hz0_inv2 : z0⁻¹ 2 = 0 := by decide
  -- Step 1: subdivide edge 0 (between f0=0 and f1=1) k0 times
  rcases iter_subdiv_diff k0 (0 : Fin 3) 1 2 0 1 2 hxyz0 htr0 hfx0 hfy0 hfz0 ho0 ho1 ho2 h01 h02 h12
    (SameCycle.refl _ _) (by rw [hz0_inv0]) with
    ⟨x1, y1, z1, e0, e1, e2, g0, g1, g2, hxyz1, htr1, hfx1, hfy1, hfz1,
      hg0, hg1, hg2, hg01, hg02, hg12, hp1⟩
  have he1_g1 : (y1 * z1).SameCycle e1 g1 := (hp1 1).2.1 (SameCycle.refl _ _)
  have hze1_g2 : (y1 * z1).SameCycle (z1⁻¹ e1) g2 := (hp1 1).2.2.2.2.2 (by rw [hz0_inv1])
  have he2_g2 : (y1 * z1).SameCycle e2 g2 := (hp1 2).2.2.1 (SameCycle.refl _ _)
  have hze2_g0 : (y1 * z1).SameCycle (z1⁻¹ e2) g0 := (hp1 2).2.2.2.1 (by rw [hz0_inv2])
  -- Step 2: subdivide edge e1 (between g1 and g2) k1 times
  have hfx1' : fullCycleType x1 = {1 + k0, 1, 1 + k0} := by
    rw [hfx1]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  rcases iter_subdiv_diff k1 e1 e2 e0 g1 g2 g0 hxyz1 htr1 hfx1' hfy1 hfz1 hg1 hg2 hg0
    hg12 (fun h => hg01 h.symm) (fun h => hg02 h.symm) he1_g1 hze1_g2 with
    ⟨x2, y2, z2, d1, d2, d0, h1, h2, h0, hxyz2, htr2, hfx2, hfy2, hfz2,
      hh1, hh2, hh0, hh12, hh10, hh20, hp2⟩
  have hd2_h2 : (y2 * z2).SameCycle d2 h2 := (hp2 1).2.1 he2_g2
  have hzd2_h0 : (y2 * z2).SameCycle (z2⁻¹ d2) h0 := (hp2 1).2.2.2.2.2 hze2_g0
  -- Step 3: subdivide edge d2 (between h2 and h0) k2 times
  have hfx2' : fullCycleType x2 = {1 + k1, 1 + k0, 1 + k0 + k1} := by
    rw [hfx2]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  rcases iter_subdiv_diff k2 d2 d0 d1 h2 h0 h1 hxyz2 htr2 hfx2' hfy2 hfz2 hh2 hh0 hh1
    hh20 (fun h => hh12 h.symm) (fun h => hh10 h.symm) hd2_h2 hzd2_h0 with
    ⟨x3, y3, z3, _, _, _, _, _, _, hxyz3, htr3, hfx3, hfy3, hfz3, _, _, _, _, _, _, _⟩
  refine ⟨x3, y3, z3, ?_, ?_, ?_, hxyz3, htr3⟩
  · rw [hfx3]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · rw [hfy3]; simp [add_assoc]
  · rw [hfz3]; simp [add_assoc]

private lemma dumbbell_realizable (l1 l2 k : ℕ) :
    ∃ x y z : Perm (Fin (5 + 2 * l1 + 2 * l2 + 2 * k)),
      fullCycleType x = {3 + l1 + l2 + 2 * k, 1 + l1, 1 + l2} ∧
      fullCycleType y = 3 ::ₘ Multiset.replicate (1 + l1 + l2 + k) 2 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate (1 + l1 + l2 + k) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let y0 : Perm (Fin 5) := ([0, 1, 2] : List (Fin 5)).formPerm * ([3, 4] : List (Fin 5)).formPerm
  let z0 : Perm (Fin 5) := ([0, 1] : List (Fin 5)).formPerm * ([2, 3, 4] : List (Fin 5)).formPerm
  let x0 : Perm (Fin 5) := (y0 * z0)⁻¹
  have hxyz0 : x0 * y0 * z0 = 1 := by simp [x0, mul_assoc]
  have htr0 : Transitive x0 y0 z0 := by
    rw [transitive_iff_yz hxyz0]
    let G := Subgroup.closure ({y0, z0} : Set (Perm (Fin 5)))
    have hy : y0 ∈ G := Subgroup.subset_closure (by simp)
    have hz : z0 ∈ G := Subgroup.subset_closure (by simp)
    have hr : ∀ j : Fin 5, ∃ g ∈ G, g 0 = j := by
      intro j
      fin_cases j
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y0, hy, by decide⟩
      · exact ⟨y0 * y0, G.mul_mem hy hy, by decide⟩
      · exact ⟨z0 * (y0 * y0), G.mul_mem hz (G.mul_mem hy hy), by decide⟩
      · exact ⟨y0 * (z0 * (y0 * y0)), G.mul_mem hy (G.mul_mem hz (G.mul_mem hy hy)), by decide⟩
    intro i j
    rcases hr i with ⟨gi, hgi, hi⟩
    rcases hr j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hfx0 : fullCycleType x0 = {3, 1, 1} := by
    have hx_eq : x0 = ([0, 4, 2] : List (Fin 5)).formPerm := by decide
    have hnd : ([0, 4, 2] : List (Fin 5)).Nodup := by decide
    have hcyc : x0.cycleType = {x0.support.card} := by
      rw [hx_eq]; exact (List.isCycle_formPerm hnd (by decide)).cycleType
    have hcard : x0.support.card = 3 := by decide
    simp only [fullCycleType, hcyc, hcard, Multiset.sum_singleton]
    decide
  have hfy0 : fullCycleType y0 = 3 ::ₘ Multiset.replicate 1 2 := by
    have hd : Equiv.Perm.Disjoint ([0, 1, 2] : List (Fin 5)).formPerm ([3, 4] : List (Fin 5)).formPerm := by
      intro i; fin_cases i <;> decide
    have hc1 : (([0, 1, 2] : List (Fin 5)).formPerm).cycleType = {3} := by
      have h := (List.isCycle_formPerm (by decide : ([0, 1, 2] : List (Fin 5)).Nodup) (by decide)).cycleType
      have hc : (([0, 1, 2] : List (Fin 5)).formPerm).support.card = 3 := by decide
      rw [h, hc]
    have hc2 : (([3, 4] : List (Fin 5)).formPerm).cycleType = {2} := by
      have h := (List.isCycle_formPerm (by decide : ([3, 4] : List (Fin 5)).Nodup) (by decide)).cycleType
      have hc : (([3, 4] : List (Fin 5)).formPerm).support.card = 2 := by decide
      rw [h, hc]
    have hct : y0.cycleType = {3, 2} := by
      change (([0, 1, 2] : List (Fin 5)).formPerm * ([3, 4] : List (Fin 5)).formPerm).cycleType = {3, 2}
      rw [hd.cycleType_mul, hc1, hc2]; rfl
    simp only [fullCycleType, hct]; decide
  have hfz0 : fullCycleType z0 = 3 ::ₘ Multiset.replicate 1 2 := by
    have hd : Equiv.Perm.Disjoint ([0, 1] : List (Fin 5)).formPerm ([2, 3, 4] : List (Fin 5)).formPerm := by
      intro i; fin_cases i <;> decide
    have hc1 : (([0, 1] : List (Fin 5)).formPerm).cycleType = {2} := by
      have h := (List.isCycle_formPerm (by decide : ([0, 1] : List (Fin 5)).Nodup) (by decide)).cycleType
      have hc : (([0, 1] : List (Fin 5)).formPerm).support.card = 2 := by decide
      rw [h, hc]
    have hc2 : (([2, 3, 4] : List (Fin 5)).formPerm).cycleType = {3} := by
      have h := (List.isCycle_formPerm (by decide : ([2, 3, 4] : List (Fin 5)).Nodup) (by decide)).cycleType
      have hc : (([2, 3, 4] : List (Fin 5)).formPerm).support.card = 3 := by decide
      rw [h, hc]
    have hct : z0.cycleType = {2, 3} := by
      change (([0, 1] : List (Fin 5)).formPerm * ([2, 3, 4] : List (Fin 5)).formPerm).cycleType = {2, 3}
      rw [hd.cycleType_mul, hc1, hc2]; rfl
    simp only [fullCycleType, hct]; decide
  -- Orbits of y0 * z0 = (0, 2, 4)(1)(3)
  have hw_eq : y0 * z0 = ([0, 2, 4] : List (Fin 5)).formPerm := by decide
  have ho1 : oL (y0 * z0) 1 = 1 := (oL_eq_one_iff _ 1).mpr (by decide)
  have ho3 : oL (y0 * z0) 3 = 1 := (oL_eq_one_iff _ 3).mpr (by decide)
  have ho0 : oL (y0 * z0) 0 = 3 := by
    have hne : (y0 * z0) 0 ≠ 0 := by decide
    rw [oL_eq_card_cycleOf hne]
    have hcyc : (y0 * z0).cycleOf 0 = y0 * z0 := by
      rw [hw_eq]
      have hc := List.isCycle_formPerm (by decide : ([0, 2, 4] : List (Fin 5)).Nodup) (by decide)
      exact hc.cycleOf_eq (by decide)
    rw [hcyc]; decide
  have h01 : ¬ (y0 * z0).SameCycle 0 1 := fun h => absurd (h.symm.eq_of_left (by decide)) (by decide)
  have h03 : ¬ (y0 * z0).SameCycle 0 3 := fun h => absurd (h.symm.eq_of_left (by decide)) (by decide)
  have h13 : ¬ (y0 * z0).SameCycle 1 3 := fun h => absurd (h.eq_of_left (by decide)) (by decide)
  have hz0_0 : z0⁻¹ 0 = 1 := by decide
  have hz0_3 : z0⁻¹ 3 = 2 := by decide
  have hz0_2 : z0⁻¹ 2 = 4 := by decide
  have hsc02 : (y0 * z0).SameCycle 2 0 := ⟨2, by decide⟩
  have hsc04 : (y0 * z0).SameCycle 4 0 := ⟨1, by decide⟩
  -- Step 1: subdivide edge 0 (between f0=0 and f1=1) l1 times
  rcases iter_subdiv_diff l1 (0 : Fin 5) 3 2 0 1 3 hxyz0 htr0 hfx0 hfy0 hfz0 ho0 ho1 ho3 h01 h03 h13
    (SameCycle.refl _ _) (by rw [hz0_0]) with
    ⟨x1, y1, z1, e0, e3, e2, g0, g1, g3, hxyz1, htr1, hfx1, hfy1, hfz1,
      hg0, hg1, hg3, hg01, hg03, hg13, hp1⟩
  have he3_g3 : (y1 * z1).SameCycle e3 g3 := (hp1 1).2.2.1 (SameCycle.refl _ _)
  have hze3_g0 : (y1 * z1).SameCycle (z1⁻¹ e3) g0 := (hp1 1).2.2.2.1 (by rw [hz0_3]; exact hsc02)
  have he2_g0 : (y1 * z1).SameCycle e2 g0 := (hp1 2).1 hsc02
  have hze2_g0 : (y1 * z1).SameCycle (z1⁻¹ e2) g0 := (hp1 2).2.2.2.1 (by rw [hz0_2]; exact hsc04)
  -- Step 2: subdivide edge e3 (between g3 and g0) l2 times
  have hfx1' : fullCycleType x1 = {1, 3 + l1, 1 + l1} := by
    rw [hfx1]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  rcases iter_subdiv_diff l2 e3 e2 e0 g3 g0 g1 hxyz1 htr1 hfx1' hfy1 hfz1 hg3 hg0 hg1
    (fun h => hg03 h.symm) (fun h => hg13 h.symm) hg01 he3_g3 hze3_g0 with
    ⟨x2, y2, z2, d3, d2, d0, h3, h0, h1, hxyz2, htr2, hfx2, hfy2, hfz2,
      hh3, hh0, hh1, hh30, hh31, hh01, hp2⟩
  have hd2_h0 : (y2 * z2).SameCycle d2 h0 := (hp2 1).2.1 he2_g0
  have hzd2_h0 : (y2 * z2).SameCycle (z2⁻¹ d2) h0 := (hp2 1).2.2.2.2.1 hze2_g0
  -- Step 3: subdivide bridge edge d2 (both sides in h0!) k times
  have hfx2' : fullCycleType x2 = {3 + l1 + l2, 1 + l1, 1 + l2} := by
    rw [hfx2]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  rcases iter_subdiv_same k d2 h0 hxyz2 htr2 hfx2' hfy2 hfz2 hh0 hd2_h0 hzd2_h0 with
    ⟨x3, y3, z3, hxyz3, htr3, hfx3, hfy3, hfz3⟩
  refine ⟨x3, y3, z3, hfx3, ?_, ?_, hxyz3, htr3⟩
  · rw [hfy3]
  · rw [hfz3]

private lemma realizable_leaf_free {d : ℕ} {a b c : Multiset ℕ}
    (hd : 8 ≤ d) (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (ha3 : a.card = 3) (hsum_card : b.card + c.card = d - 1)
    (hb1 : 1 ∉ b) (hc1 : 1 ∉ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨hodd, hd9, hbeq, hceq⟩ := leaf_free_classification hd hb hc hsum_card hb1 hc1
  rcases Multiset.card_eq_three.mp ha3 with ⟨p, q, r, rfl⟩
  have hp : 0 < p := ha.1 p (by simp)
  have hq : 0 < q := ha.1 q (by simp)
  have hr : 0 < r := ha.1 r (by simp)
  have hpqr : p + q + r = d := by
    have hs := ha.2.1
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs
    omega
  -- Order (p, q, r) as (a1, a2, a3) with a1 >= a2 >= a3
  have hord : ∃ a1 a2 a3 : ℕ, ({p, q, r} : Multiset ℕ) = {a1, a2, a3} ∧
      a1 + a2 + a3 = d ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ a2 ≤ a1 ∧ a3 ≤ a1 := by
    by_cases hpq : q ≤ p
    · by_cases hpr : r ≤ p
      · exact ⟨p, q, r, rfl, hpqr, hp, hq, hr, hpq, hpr⟩
      · exact ⟨r, p, q, by ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring, by omega, hr, hp, hq, by omega, by omega⟩
    · by_cases hqr : r ≤ q
      · exact ⟨q, p, r, by ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring, by omega, hq, hp, hr, by omega, hqr⟩
      · exact ⟨r, p, q, by ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring, by omega, hr, hp, hq, by omega, by omega⟩
  rcases hord with ⟨a1, a2, a3, ha_eq, hasum, ha1p, ha2p, ha3p, ha21, ha31⟩
  rcases hodd with ⟨m, rfl⟩
  by_cases htri : 2 * a1 < 2 * m + 1
  · -- Theta case: L_i = (2*m + 1) - 2*a_i >= 1, all odd!
    let k0 := m - a3
    let k1 := m - a1
    let k2 := m - a2
    have hdim : 3 + 2 * k0 + 2 * k1 + 2 * k2 = 2 * m + 1 := by omega
    have hsumk : k0 + k1 + k2 = (2 * m + 1 - 3) / 2 := by omega
    rcases realizable_cast hdim (theta_realizable k0 k1 k2) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, ha_eq]
      have h1 : 1 + k0 + k2 = a1 := by omega
      have h2 : 1 + k0 + k1 = a2 := by omega
      have h3 : 1 + k1 + k2 = a3 := by omega
      rw [h1, h2, h3]
    · rw [hfy, hbeq, hsumk]
    · rw [hfz, hceq, hsumk]
  · -- Dumbbell case: 2 * a1 > 2 * m + 1, so a1 - a2 - a3 >= 1 is odd!
    let l1 := a2 - 1
    let l2 := a3 - 1
    let k := m - a2 - a3
    have hdim : 5 + 2 * l1 + 2 * l2 + 2 * k = 2 * m + 1 := by omega
    have hsumk : 1 + l1 + l2 + k = (2 * m + 1 - 3) / 2 := by omega
    rcases realizable_cast hdim (dumbbell_realizable l1 l2 k) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, ha_eq]
      have h1 : 3 + l1 + l2 + 2 * k = a1 := by omega
      have h2 : 1 + l1 = a2 := by omega
      have h3 : 1 + l2 = a3 := by omega
      rw [h1, h2, h3]
    · rw [hfy, hbeq, hsumk]
    · rw [hfz, hceq, hsumk]

/-! ### Section 4: Family 2 — Two Fixed Points in `a` (`a.count 1 = 2`, i.e., `a = {d - 2, 1, 1}`) -/

private lemma multiset_count_one_ge {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) :
    2 * s.card ≤ s.sum + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
    by_cases ha1 : a = 1
    · subst ha1; simp; omega
    · have : a ≠ 1 := ha1
      simp [Ne.symm this]; omega

private lemma rooted_tree :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (b0 c0 : ℕ) (Br Cr : Multiset ℕ),
        0 < b0 → 0 < c0 →
        (∀ x ∈ Br, 0 < x) → (∀ x ∈ Cr, 0 < x) →
        b0 + Br.sum = m → c0 + Cr.sum = m →
        Br.card + Cr.card + 2 = m + 1 →
        (m = 1 ∨ 3 ≤ b0 + c0) →
        ∃ (x y z : Perm (Fin m)) (u : Fin m),
          fullCycleType x = {m} ∧
          fullCycleType y = b0 ::ₘ Br ∧
          fullCycleType z = c0 ::ₘ Cr ∧
          x * y * z = 1 ∧ Transitive x y z ∧
          oL y u = b0 ∧ oL z u = c0 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ b0 c0 Br Cr hb0 hc0 hBr hCr hBsum hCsum hcard hroot
    by_cases hm0 : m = 0
    · subst hm0
      have hBr0 : Br = 0 := Multiset.card_eq_zero.mp (by omega)
      have hCr0 : Cr = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hBr0 hCr0
      simp only [Multiset.sum_zero, add_zero] at hBsum hCsum
      subst hBsum hCsum
      refine ⟨1, 1, 1, 0, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
      · simp [fullCycleType]
      · simp [fullCycleType]
      · simp [fullCycleType]
      · intro i j; exact ⟨1, Subgroup.one_mem _, by rw [Fin.eq_zero i, Fin.eq_zero j]; rfl⟩
      · exact (oL_eq_one_iff 1 0).mpr rfl
      · exact (oL_eq_one_iff 1 0).mpr rfl
    · have hm1 : 1 ≤ m := by omega
      have h3 : 3 ≤ b0 + c0 := by rcases hroot with h | h; omega; exact h
      have hB1 := multiset_count_one_ge (s := b0 ::ₘ Br) (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'; exact hb0; exact hBr x hx')
      have hC1 := multiset_count_one_ge (s := c0 ::ₘ Cr) (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'; exact hc0; exact hCr x hx')
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons] at hB1 hC1
      have hleaf : 1 ∈ Br ∨ 1 ∈ Cr := by
        by_contra hnone
        push Not at hnone
        have h1 : Br.count 1 = 0 := Multiset.count_eq_zero.mpr hnone.1
        have h2 : Cr.count 1 = 0 := Multiset.count_eq_zero.mpr hnone.2
        rw [h1] at hB1; rw [h2] at hC1
        have hbc_not_both : (if 1 = b0 then 1 else 0) + (if 1 = c0 then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        omega
      rcases hleaf with h1Br | h1Cr
      · -- 1 ∈ Br: peel a white leaf (use lift_opB!)
        obtain ⟨Br', rfl⟩ := Multiset.exists_cons_of_mem h1Br
        by_cases hCr2 : ∃ k ∈ Cr, 2 ≤ k
        · -- Subcase 1a: decrement k ∈ Cr (outside root cycle c0)
          rcases hCr2 with ⟨k, hkCr, hk2⟩
          obtain ⟨Cr', rfl⟩ := Multiset.exists_cons_of_mem hkCr
          have hBr'p : ∀ x ∈ Br', 0 < x := fun x hx => hBr x (Multiset.mem_cons_of_mem hx)
          have hCr'p : ∀ x ∈ (k - 1) ::ₘ Cr', 0 < x := fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hCr x (Multiset.mem_cons_of_mem hx')
          have hBs : b0 + Br'.sum = m := by simp only [Multiset.sum_cons] at hBsum; omega
          have hCs : c0 + ((k - 1) ::ₘ Cr').sum = m := by
            simp only [Multiset.sum_cons] at hCsum ⊢; omega
          have hcd : Br'.card + ((k - 1) ::ₘ Cr').card + 2 = m + 1 := by
            simp only [Multiset.card_cons] at hcard ⊢; omega
          rcases ih hm1 b0 c0 Br' ((k - 1) ::ₘ Cr') hb0 hc0 hBr'p hCr'p hBs hCs hcd (Or.inr h3) with
            ⟨x, y, z, u, hfx, hfy, hfz, hxyz, htr, hou_y, hou_z⟩
          have hfz' : fullCycleType z = oL z u ::ₘ (k - 1) ::ₘ Cr' := by rw [hou_z]; exact hfz
          obtain ⟨v, hnv, hov⟩ := exists_other_elem_of_fullCycleType z u hfz'
          rcases lift_opB hxyz htr v with
            ⟨hmul', htr', hfx', hfy', hfz', _, _, _, hzn, _, hy_pres⟩
          refine ⟨ext0 x * swap (y v).succ 0, ext0 y, swap v.succ 0 * ext0 z, u.succ,
            ?_, ?_, ?_, hmul', htr', ?_, ?_⟩
          · rw [oL_eq_of_fullCycleType_singleton hfx (y v), hfx] at hfx'
            simpa [add_comm] using hfx'
          · rw [hfy', hfy]
            ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
          · rw [hov, hfz] at hfz'
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq] at hfz'
            have h1 : fullCycleType (swap v.succ 0 * ext0 z) + {k - 1} =
                (c0 ::ₘ k ::ₘ Cr') + {k - 1} := by
              have h2 : (c0 ::ₘ (k - 1) ::ₘ Cr') + {k} = (c0 ::ₘ k ::ₘ Cr') + {k - 1} := by
                ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
              rw [← h2]; exact hfz'
            exact add_right_cancel h1
          · rw [(hy_pres u).1, hou_y]
          · rw [(hzn u (fun h => hnv h.symm)).1, hou_z]
        · -- Subcase 1b: all of Cr are 1s, so c0 >= 2; decrement c0 (apply lift_opB at u!)
          push Not at hCr2
          have hCr1 : ∀ x ∈ Cr, x = 1 := fun x hx => by
            have := hCr x hx; have := hCr2 x hx; omega
          have hCrsum : Cr.sum = Cr.card := by
            rw [Multiset.eq_replicate.mpr ⟨rfl, hCr1⟩]; simp
          have hc0_2 : 2 ≤ c0 := by simp only [Multiset.card_cons] at hcard; omega
          have hBr'p : ∀ x ∈ Br', 0 < x := fun x hx => hBr x (Multiset.mem_cons_of_mem hx)
          have hBs : b0 + Br'.sum = m := by simp only [Multiset.sum_cons] at hBsum; omega
          have hCs : (c0 - 1) + Cr.sum = m := by omega
          have hcd : Br'.card + Cr.card + 2 = m + 1 := by
            simp only [Multiset.card_cons] at hcard; omega
          have hroot' : m = 1 ∨ 3 ≤ b0 + (c0 - 1) := by
            by_cases hbc3 : 3 ≤ b0 + (c0 - 1)
            · exact Or.inr hbc3
            · left
              have hb0_1 : b0 = 1 := by omega
              have hc0_2' : c0 = 2 := by omega
              have hBrc0 : Br'.card = 0 := by simp only [Multiset.card_cons] at hcard; omega
              have hBr'0 : Br' = 0 := Multiset.card_eq_zero.mp hBrc0
              subst hBr'0
              simp only [Multiset.sum_zero, add_zero] at hBs
              omega
          rcases ih hm1 b0 (c0 - 1) Br' Cr hb0 (by omega) hBr'p hCr hBs hCs hcd hroot' with
            ⟨x, y, z, u, hfx, hfy, hfz, hxyz, htr, hou_y, hou_z⟩
          rcases lift_opB hxyz htr u with
            ⟨hmul', htr', hfx', hfy', hfz', _, _, _, _, hzs, hy_pres⟩
          refine ⟨ext0 x * swap (y u).succ 0, ext0 y, swap u.succ 0 * ext0 z, u.succ,
            ?_, ?_, ?_, hmul', htr', ?_, ?_⟩
          · rw [oL_eq_of_fullCycleType_singleton hfx (y u), hfx] at hfx'
            simpa [add_comm] using hfx'
          · rw [hfy', hfy]
            ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
          · rw [hou_z, hfz] at hfz'
            have hc_eq : c0 - 1 + 1 = c0 := by omega
            rw [hc_eq] at hfz'
            have h1 : fullCycleType (swap u.succ 0 * ext0 z) + {c0 - 1} =
                (c0 ::ₘ Cr) + {c0 - 1} := by
              have h2 : ((c0 - 1) ::ₘ Cr) + {c0} = (c0 ::ₘ Cr) + {c0 - 1} := by
                ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
              rw [← h2]; exact hfz'
            exact add_right_cancel h1
          · rw [(hy_pres u).1, hou_y]
          · rw [(hzs u (SameCycle.refl _ _)).1, hou_z]; omega
      · -- 1 ∈ Cr: peel a black leaf (use lift_opW!)
        obtain ⟨Cr', rfl⟩ := Multiset.exists_cons_of_mem h1Cr
        by_cases hBr2 : ∃ k ∈ Br, 2 ≤ k
        · rcases hBr2 with ⟨k, hkBr, hk2⟩
          obtain ⟨Br', rfl⟩ := Multiset.exists_cons_of_mem hkBr
          have hCr'p : ∀ x ∈ Cr', 0 < x := fun x hx => hCr x (Multiset.mem_cons_of_mem hx)
          have hBr'p : ∀ x ∈ (k - 1) ::ₘ Br', 0 < x := fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hBr x (Multiset.mem_cons_of_mem hx')
          have hBs : b0 + ((k - 1) ::ₘ Br').sum = m := by
            simp only [Multiset.sum_cons] at hBsum ⊢; omega
          have hCs : c0 + Cr'.sum = m := by simp only [Multiset.sum_cons] at hCsum; omega
          have hcd : ((k - 1) ::ₘ Br').card + Cr'.card + 2 = m + 1 := by
            simp only [Multiset.card_cons] at hcard ⊢; omega
          rcases ih hm1 b0 c0 ((k - 1) ::ₘ Br') Cr' hb0 hc0 hBr'p hCr'p hBs hCs hcd (Or.inr h3) with
            ⟨x, y, z, u, hfx, hfy, hfz, hxyz, htr, hou_y, hou_z⟩
          have hfy' : fullCycleType y = oL y u ::ₘ (k - 1) ::ₘ Br' := by rw [hou_y]; exact hfy
          obtain ⟨v, hnv, hov⟩ := exists_other_elem_of_fullCycleType y u hfy'
          rcases lift_opW hxyz htr v with
            ⟨hmul', htr', hfx', hfy', hfz', _, _, _, hyn, _, hz_pres⟩
          refine ⟨ext0 x * swap (y v).succ 0, ext0 y * swap v.succ 0, ext0 z, u.succ,
            ?_, ?_, ?_, hmul', htr', ?_, ?_⟩
          · rw [oL_eq_of_fullCycleType_singleton hfx (y v), hfx] at hfx'
            simpa [add_comm] using hfx'
          · rw [hov, hfy] at hfy'
            have hk_eq : k - 1 + 1 = k := by omega
            rw [hk_eq] at hfy'
            have h1 : fullCycleType (ext0 y * swap v.succ 0) + {k - 1} =
                (b0 ::ₘ k ::ₘ Br') + {k - 1} := by
              have h2 : (b0 ::ₘ (k - 1) ::ₘ Br') + {k} = (b0 ::ₘ k ::ₘ Br') + {k - 1} := by
                ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
              rw [← h2]; exact hfy'
            exact add_right_cancel h1
          · rw [hfz', hfz]
            ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
          · rw [(hyn u (fun h => hnv h.symm)).1, hou_y]
          · rw [(hz_pres u).1, hou_z]
        · push Not at hBr2
          have hBr1 : ∀ x ∈ Br, x = 1 := fun x hx => by
            have := hBr x hx; have := hBr2 x hx; omega
          have hBrsum : Br.sum = Br.card := by
            rw [Multiset.eq_replicate.mpr ⟨rfl, hBr1⟩]; simp
          have hb0_2 : 2 ≤ b0 := by simp only [Multiset.card_cons] at hcard; omega
          have hCr'p : ∀ x ∈ Cr', 0 < x := fun x hx => hCr x (Multiset.mem_cons_of_mem hx)
          have hBs : (b0 - 1) + Br.sum = m := by omega
          have hCs : c0 + Cr'.sum = m := by simp only [Multiset.sum_cons] at hCsum; omega
          have hcd : Br.card + Cr'.card + 2 = m + 1 := by
            simp only [Multiset.card_cons] at hcard; omega
          have hroot' : m = 1 ∨ 3 ≤ (b0 - 1) + c0 := by
            by_cases hbc3 : 3 ≤ (b0 - 1) + c0
            · exact Or.inr hbc3
            · left
              have hc0_1 : c0 = 1 := by omega
              have hb0_2' : b0 = 2 := by omega
              have hCrc0 : Cr'.card = 0 := by simp only [Multiset.card_cons] at hcard; omega
              have hCr'0 : Cr' = 0 := Multiset.card_eq_zero.mp hCrc0
              subst hCr'0
              simp only [Multiset.sum_zero, add_zero] at hCs
              omega
          rcases ih hm1 (b0 - 1) c0 Br Cr' (by omega) hc0 hBr hCr'p hBs hCs hcd hroot' with
            ⟨x, y, z, u, hfx, hfy, hfz, hxyz, htr, hou_y, hou_z⟩
          rcases lift_opW hxyz htr u with
            ⟨hmul', htr', hfx', hfy', hfz', _, _, _, _, hys, hz_pres⟩
          refine ⟨ext0 x * swap (y u).succ 0, ext0 y * swap u.succ 0, ext0 z, u.succ,
            ?_, ?_, ?_, hmul', htr', ?_, ?_⟩
          · rw [oL_eq_of_fullCycleType_singleton hfx (y u), hfx] at hfx'
            simpa [add_comm] using hfx'
          · rw [hou_y, hfy] at hfy'
            have hb_eq : b0 - 1 + 1 = b0 := by omega
            rw [hb_eq] at hfy'
            have h1 : fullCycleType (ext0 y * swap u.succ 0) + {b0 - 1} =
                (b0 ::ₘ Br) + {b0 - 1} := by
              have h2 : ((b0 - 1) ::ₘ Br) + {b0} = (b0 ::ₘ Br) + {b0 - 1} := by
                ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
              rw [← h2]; exact hfy'
            exact add_right_cancel h1
          · rw [hfz', hfz]
            ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
          · rw [(hys u (SameCycle.refl _ _)).1, hou_y]; omega
          · rw [(hz_pres u).1, hou_z]

private lemma multiset_max_two_count_two {d : ℕ} {s : Multiset ℕ}
    (hpos : ∀ x ∈ s, 0 < x) (hsum : s.sum = d) (hcard : s.card + 4 ≤ d) (hmax : ∀ x ∈ s, x ≤ 2) :
    4 ≤ s.count 2 := by
  have haux : ∀ t : Multiset ℕ, (∀ x ∈ t, x = 1 ∨ x = 2) → t.sum = t.card + t.count 2 := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a r ih =>
      intro h12
      have hr := ih (fun x hx => h12 x (Multiset.mem_cons_of_mem hx))
      rcases h12 a (by simp) with rfl | rfl
      · simp [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons]; omega
      · simp [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons]; omega
  have h12 : ∀ x ∈ s, x = 1 ∨ x = 2 := fun x hx => by
    have := hpos x hx; have := hmax x hx; omega
  have heq := haux s h12
  omega

private lemma multiset_exists_four_from_two_le {d : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c) (hsum_card : b.card + c.card = d - 1)
    (hc_max : ∀ x ∈ c, x ≤ 2) :
    (∃ b0 ∈ b, 5 ≤ b0) ∨ (∃ b0 b1 : ℕ, ∃ Br : Multiset ℕ, b = b0 ::ₘ b1 ::ₘ Br ∧ 3 ≤ b0 ∧ 3 ≤ b1) := by
  have hcsum : c.sum ≤ 2 * c.card := by
    have haux : ∀ t : Multiset ℕ, (∀ x ∈ t, x ≤ 2) → t.sum ≤ 2 * t.card := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro _; simp
      | cons a r ih =>
        intro h
        have ha := h a (by simp)
        have hr := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.sum_cons, Multiset.card_cons]; omega
    exact haux c hc_max
  rw [hc.2.1] at hcsum
  have h1d : 1 ≤ d := by
    rcases hc.2.2.1 with ⟨n, hn, hn1⟩
    have hle : n ≤ c.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) n hn
    rw [hc.2.1] at hle; omega
  have hb_ex : 2 * b.card + 2 ≤ d := by omega
  by_cases h5 : ∃ b0 ∈ b, 5 ≤ b0
  · exact Or.inl h5
  · right
    push Not at h5
    have h3 : ∃ b0 ∈ b, 3 ≤ b0 := by
      by_contra hnone
      push Not at hnone
      have hle2 : ∀ x ∈ b, x ≤ 2 := fun x hx => by have := hnone x hx; omega
      have hbs : b.sum ≤ 2 * b.card := by
        have haux : ∀ t : Multiset ℕ, (∀ x ∈ t, x ≤ 2) → t.sum ≤ 2 * t.card := by
          intro t
          induction t using Multiset.induction_on with
          | empty => intro _; simp
          | cons a r ih =>
            intro h
            have ha := h a (by simp)
            have hr := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
            simp only [Multiset.sum_cons, Multiset.card_cons]; omega
        exact haux b hle2
      rw [hb.2.1] at hbs; omega
    rcases h3 with ⟨b0, hb0_mem, hb0_3⟩
    obtain ⟨Br0, rfl⟩ := Multiset.exists_cons_of_mem hb0_mem
    have h3' : ∃ b1 ∈ Br0, 3 ≤ b1 := by
      by_contra hnone
      push Not at hnone
      have hle2 : ∀ x ∈ Br0, x ≤ 2 := fun x hx => by have := hnone x hx; omega
      have hBr_sum : Br0.sum ≤ 2 * Br0.card := by
        have haux : ∀ t : Multiset ℕ, (∀ x ∈ t, x ≤ 2) → t.sum ≤ 2 * t.card := by
          intro t
          induction t using Multiset.induction_on with
          | empty => intro _; simp
          | cons a r ih =>
            intro h
            have ha := h a (by simp)
            have hr := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
            simp only [Multiset.sum_cons, Multiset.card_cons]; omega
        exact haux Br0 hle2
      have hb0_le4 : b0 ≤ 4 := by have := h5 b0 (by simp); omega
      have hsum_b : b0 + Br0.sum = d := by simpa [Multiset.sum_cons] using hb.2.1
      have hcard_b : 2 * (Br0.card + 1) + 2 ≤ d := by simpa [Multiset.card_cons] using hb_ex
      have hb0_4 : b0 = 4 := by omega
      have hBr_eq : Br0.sum = 2 * Br0.card := by omega
      have hall2 : ∀ x ∈ Br0, x = 2 := by
        intro x hx
        obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hx
        have hx2 := hle2 x (by simp)
        have hr's : r'.sum ≤ 2 * r'.card := by
          have haux : ∀ t : Multiset ℕ, (∀ y ∈ t, y ≤ 2) → t.sum ≤ 2 * t.card := by
            intro t
            induction t using Multiset.induction_on with
            | empty => intro _; simp
            | cons a r ih =>
              intro h
              have ha := h a (by simp)
              have hr := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
              simp only [Multiset.sum_cons, Multiset.card_cons]; omega
          exact haux r' (fun y hy => hle2 y (Multiset.mem_cons_of_mem hy))
        simp only [Multiset.sum_cons, Multiset.card_cons] at hBr_eq
        omega
      have hdvd : 2 ∣ (b0 ::ₘ Br0).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · rw [hb0_4]; norm_num
        · rw [hall2 x hx'])
      rw [hb.2.2.2] at hdvd
      omega
    rcases h3' with ⟨b1, hb1_mem, hb1_3⟩
    obtain ⟨Br, rfl⟩ := Multiset.exists_cons_of_mem hb1_mem
    exact ⟨b0, b1, Br, rfl, hb0_3, hb1_3⟩

private lemma realizable_a_two_ones_c_max2 {d : ℕ} {b c : Multiset ℕ}
    (hd : 8 ≤ d) (hb : Branch d b) (hc : Branch d c)
    (hsum_card : b.card + c.card = d - 1) (hc_ub : c.card + 4 ≤ d)
    (hc_max : ∀ x ∈ c, x ≤ 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {d - 2, 1, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc2_cnt : 4 ≤ c.count 2 := multiset_max_two_count_two hc.1 hc.2.1 hc_ub hc_max
  -- Peel four 2s from c: two are dropped, one is kept as root c0 = 2!
  have h2m1 : 2 ∈ c := Multiset.count_pos.mp (by omega)
  obtain ⟨c1, rfl⟩ := Multiset.exists_cons_of_mem h2m1
  have h2m2 : 2 ∈ c1 := Multiset.count_pos.mp (by
    simp only [Multiset.count_cons_self] at hc2_cnt; omega)
  obtain ⟨c2, rfl⟩ := Multiset.exists_cons_of_mem h2m2
  have h2m3 : 2 ∈ c2 := Multiset.count_pos.mp (by
    simp only [Multiset.count_cons_self] at hc2_cnt; omega)
  obtain ⟨Cr, rfl⟩ := Multiset.exists_cons_of_mem h2m3
  have hCrp : ∀ x ∈ Cr, 0 < x := fun x hx =>
    hc.1 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))
  have hCrsum : 2 + Cr.sum = d - 4 := by
    have hs := hc.2.1
    simp only [Multiset.sum_cons] at hs; omega
  have hdim : d - 4 + 1 + 1 + 1 + 1 = d := by omega
  rcases multiset_exists_four_from_two_le hb hc hsum_card hc_max with
    ⟨b0, hb0_mem, hb0_5⟩ | ⟨b0, b1, Br, rfl, hb0_3, hb1_3⟩
  · -- Subcase: b has b0 >= 5
    obtain ⟨Br, rfl⟩ := Multiset.exists_cons_of_mem hb0_mem
    have hBrp : ∀ x ∈ Br, 0 < x := fun x hx => hb.1 x (Multiset.mem_cons_of_mem hx)
    have hBs : (b0 - 4) + Br.sum = d - 4 := by
      have hs := hb.2.1; simp only [Multiset.sum_cons] at hs; omega
    have hcd : Br.card + Cr.card + 2 = d - 4 + 1 := by
      simp only [Multiset.card_cons] at hsum_card; omega
    rcases rooted_tree (d - 4) (by omega) (b0 - 4) 2 Br Cr (by omega) (by omega)
      hBrp hCrp hBs hCrsum hcd (Or.inr (by omega)) with
      ⟨x0, y0, z0, u, hfx0, hfy0, hfz0, hxyz0, htr0, hou_y, _⟩
    -- Op W at u -> edge 0 is black leaf in u.succ's y-cycle!
    rcases lift_opW hxyz0 htr0 u with
      ⟨hxyz1, htr1, hfx1, hfy1, hfz1, ho1_y0, ho1_z0, hsc1, _, hys1, hz1⟩
    let x1 := ext0 x0 * swap (y0 u).succ 0
    let y1 := ext0 y0 * swap u.succ 0
    let z1 := ext0 z0
    have hfx1' : fullCycleType x1 = {d - 4 + 1} := by
      rw [oL_eq_of_fullCycleType_singleton hfx0 (y0 u), hfx0] at hfx1
      simpa [x1, add_comm] using hfx1
    have hfy1' : fullCycleType y1 = (b0 - 3) ::ₘ Br := by
      rw [hou_y, hfy0] at hfy1
      have h : b0 - 4 + 1 = b0 - 3 := by omega
      rw [h] at hfy1
      have h2 : ((b0 - 4) ::ₘ Br) + {b0 - 3} = ((b0 - 3) ::ₘ Br) + {b0 - 4} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy1; exact add_right_cancel hfy1
    have ho1_yu : oL y1 u.succ = b0 - 3 := by rw [(hys1 u (SameCycle.refl _ _)).1, hou_y]; omega
    -- Second Op W at u.succ -> edge 0 is 2nd black leaf, old edge 0 becomes edge (0 : Fin _).succ!
    rcases lift_opW hxyz1 htr1 u.succ with
      ⟨hxyz2, htr2, hfx2, hfy2, hfz2, ho2_y0, ho2_z0, hsc2, _, hys2, hz2⟩
    let x2 := ext0 x1 * swap (y1 u.succ).succ 0
    let y2 := ext0 y1 * swap u.succ.succ 0
    let z2 := ext0 z1
    have hfx2' : fullCycleType x2 = {d - 4 + 1 + 1} := by
      rw [oL_eq_of_fullCycleType_singleton hfx1' (y1 u.succ), hfx1'] at hfx2
      simpa [x2, y1, add_comm] using hfx2
    have hfy2' : fullCycleType y2 = (b0 - 2) ::ₘ Br := by
      rw [ho1_yu, hfy1'] at hfy2
      have h : b0 - 3 + 1 = b0 - 2 := by omega
      rw [h] at hfy2
      have h2 : ((b0 - 3) ::ₘ Br) + {b0 - 2} = ((b0 - 2) ::ₘ Br) + {b0 - 3} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy2; exact add_right_cancel hfy2
    have hfz2' : fullCycleType z2 = 1 ::ₘ 1 ::ₘ 2 ::ₘ Cr := by
      rw [hfz2, hfz1, hfz0]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have ho2_y_0 : oL y2 0 = b0 - 2 := by rw [ho2_y0, ho1_yu]; omega
    have ho2_y_1 : oL y2 (0 : Fin _).succ = b0 - 2 := by
      rw [(hys2 0 hsc1).1, ho1_y0, hou_y]; omega
    have ho2_z_1 : oL z2 (0 : Fin _).succ = 1 := by rw [(hz2 0).1, ho1_z0]
    have hsc2_y : y2.SameCycle 0 (0 : Fin _).succ :=
      hsc2.symm.trans (hys2 0 hsc1).2
    have hnz2 : ¬ z2.SameCycle 0 (0 : Fin _).succ := fun h =>
      ext0_not_sameCycle_zero z1 0 h.symm
    -- First Op A at 0
    rcases lift_opA hxyz2 htr2 0 with
      ⟨hxyz3, htr3, hfx3, hfy3, hfz3, _, hys3, hzn3, _⟩
    let t3 := swap (0 : Fin (d - 4 + 1 + 1)).succ (0 : Fin (d - 4 + 1 + 1 + 1))
    let x3 := t3 * ext0 x2 * t3
    let y3 := t3 * ext0 y2
    let z3 := ext0 z2 * t3
    have hfy3' : fullCycleType y3 = (b0 - 1) ::ₘ Br := by
      rw [ho2_y_0, hfy2'] at hfy3
      have h : b0 - 2 + 1 = b0 - 1 := by omega
      rw [h] at hfy3
      have h2 : ((b0 - 2) ::ₘ Br) + {b0 - 1} = ((b0 - 1) ::ₘ Br) + {b0 - 2} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy3; exact add_right_cancel hfy3
    have hfz3' : fullCycleType z3 = 2 ::ₘ 1 ::ₘ 2 ::ₘ Cr := by
      rw [ho2_z0, hfz2'] at hfz3
      have h2 : (1 ::ₘ 1 ::ₘ 2 ::ₘ Cr) + {1 + 1} = (2 ::ₘ 1 ::ₘ 2 ::ₘ Cr) + {1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfz3; exact add_right_cancel hfz3
    have ho3_y : oL y3 (0 : Fin _).succ.succ = b0 - 1 := by
      rw [(hys3 (0 : Fin _).succ hsc2_y).1, ho2_y_1]; omega
    have ho3_z : oL z3 (0 : Fin _).succ.succ = 1 := by
      rw [(hzn3 (0 : Fin _).succ hnz2).1, ho2_z_1]
    -- Second Op A at (0 : Fin _).succ.succ
    rcases lift_opA hxyz3 htr3 (0 : Fin _).succ.succ with
      ⟨hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _⟩
    refine realizable_cast hdim ⟨_, _, _, ?_, ?_, ?_, hxyz4, htr4⟩
    · rw [hfx4, hfx3, hfx2']
      have hdeq : d - 4 + 1 + 1 = d - 2 := by omega
      rw [hdeq]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    · rw [ho3_y, hfy3'] at hfy4
      have h : b0 - 1 + 1 = b0 := by omega
      rw [h] at hfy4
      have h2 : ((b0 - 1) ::ₘ Br) + {b0} = (b0 ::ₘ Br) + {b0 - 1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy4; exact add_right_cancel hfy4
    · rw [ho3_z, hfz3'] at hfz4
      have h2 : (2 ::ₘ 1 ::ₘ 2 ::ₘ Cr) + {1 + 1} = (2 ::ₘ 2 ::ₘ 2 ::ₘ Cr) + {1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfz4; exact add_right_cancel hfz4
  · -- Subcase: b = b0 ::ₘ b1 ::ₘ Br with b0 >= 3, b1 >= 3
    have hBrp : ∀ x ∈ (b1 - 2) ::ₘ Br, 0 < x := fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hb.1 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx'))
    have hBs : (b0 - 2) + ((b1 - 2) ::ₘ Br).sum = d - 4 := by
      have hs := hb.2.1; simp only [Multiset.sum_cons] at hs ⊢; omega
    have hcd : ((b1 - 2) ::ₘ Br).card + Cr.card + 2 = d - 4 + 1 := by
      simp only [Multiset.card_cons] at hsum_card ⊢; omega
    rcases rooted_tree (d - 4) (by omega) (b0 - 2) 2 ((b1 - 2) ::ₘ Br) Cr (by omega) (by omega)
      hBrp hCrp hBs hCrsum hcd (Or.inr (by omega)) with
      ⟨x0, y0, z0, u, hfx0, hfy0, hfz0, hxyz0, htr0, hou_y, _⟩
    have hfy0' : fullCycleType y0 = oL y0 u ::ₘ (b1 - 2) ::ₘ Br := by rw [hou_y]; exact hfy0
    obtain ⟨w, hnw, how⟩ := exists_other_elem_of_fullCycleType y0 u hfy0'
    -- Op W at u -> edge 0 is black leaf in u.succ's y-cycle!
    rcases lift_opW hxyz0 htr0 u with
      ⟨hxyz1, htr1, hfx1, hfy1, hfz1, ho1_y0, ho1_z0, hsc1, hyn1, _, hz1⟩
    let x1 := ext0 x0 * swap (y0 u).succ 0
    let y1 := ext0 y0 * swap u.succ 0
    let z1 := ext0 z0
    have hfx1' : fullCycleType x1 = {d - 4 + 1} := by
      rw [oL_eq_of_fullCycleType_singleton hfx0 (y0 u), hfx0] at hfx1
      simpa [x1, add_comm] using hfx1
    have hfy1' : fullCycleType y1 = (b0 - 1) ::ₘ (b1 - 2) ::ₘ Br := by
      rw [hou_y, hfy0] at hfy1
      have h : b0 - 2 + 1 = b0 - 1 := by omega
      rw [h] at hfy1
      have h2 : ((b0 - 2) ::ₘ (b1 - 2) ::ₘ Br) + {b0 - 1} =
          ((b0 - 1) ::ₘ (b1 - 2) ::ₘ Br) + {b0 - 2} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy1; exact add_right_cancel hfy1
    have ho1_w : oL y1 w.succ = b1 - 2 := by rw [(hyn1 w hnw).1, how]
    have hnw1 : ¬ y1.SameCycle w.succ 0 := fun h => (hyn1 w hnw).2 (hsc1.trans h.symm)
    -- Op W at w.succ -> edge 0 is 2nd black leaf in w.succ.succ's y-cycle!
    rcases lift_opW hxyz1 htr1 w.succ with
      ⟨hxyz2, htr2, hfx2, hfy2, hfz2, ho2_y0, ho2_z0, hsc2, hyn2, _, hz2⟩
    let x2 := ext0 x1 * swap (y1 w.succ).succ 0
    let y2 := ext0 y1 * swap w.succ.succ 0
    let z2 := ext0 z1
    have hfx2' : fullCycleType x2 = {d - 4 + 1 + 1} := by
      rw [oL_eq_of_fullCycleType_singleton hfx1' (y1 w.succ), hfx1'] at hfx2
      simpa [x2, y1, add_comm] using hfx2
    have hfy2' : fullCycleType y2 = (b0 - 1) ::ₘ (b1 - 1) ::ₘ Br := by
      rw [ho1_w, hfy1'] at hfy2
      have h : b1 - 2 + 1 = b1 - 1 := by omega
      rw [h] at hfy2
      have h2 : ((b0 - 1) ::ₘ (b1 - 2) ::ₘ Br) + {b1 - 1} =
          ((b0 - 1) ::ₘ (b1 - 1) ::ₘ Br) + {b1 - 2} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy2; exact add_right_cancel hfy2
    have hfz2' : fullCycleType z2 = 1 ::ₘ 1 ::ₘ 2 ::ₘ Cr := by
      rw [hfz2, hfz1, hfz0]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have ho2_y_0 : oL y2 0 = b1 - 1 := by rw [ho2_y0, ho1_w]; omega
    have ho2_y_1 : oL y2 (0 : Fin _).succ = b0 - 1 := by
      rw [(hyn2 0 hnw1).1, ho1_y0, hou_y]; omega
    have ho2_z_1 : oL z2 (0 : Fin _).succ = 1 := by rw [(hz2 0).1, ho1_z0]
    have hny2 : ¬ y2.SameCycle 0 (0 : Fin _).succ := fun h =>
      (hyn2 0 hnw1).2 (hsc2.trans h)
    have hnz2 : ¬ z2.SameCycle 0 (0 : Fin _).succ := fun h =>
      ext0_not_sameCycle_zero z1 0 h.symm
    -- First Op A at 0
    rcases lift_opA hxyz2 htr2 0 with
      ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hyn3, _, hzn3, _⟩
    let t3 := swap (0 : Fin (d - 4 + 1 + 1)).succ (0 : Fin (d - 4 + 1 + 1 + 1))
    let x3 := t3 * ext0 x2 * t3
    let y3 := t3 * ext0 y2
    let z3 := ext0 z2 * t3
    have hfy3' : fullCycleType y3 = (b0 - 1) ::ₘ b1 ::ₘ Br := by
      rw [ho2_y_0, hfy2'] at hfy3
      have h : b1 - 1 + 1 = b1 := by omega
      rw [h] at hfy3
      have h2 : ((b0 - 1) ::ₘ (b1 - 1) ::ₘ Br) + {b1} =
          ((b0 - 1) ::ₘ b1 ::ₘ Br) + {b1 - 1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy3; exact add_right_cancel hfy3
    have hfz3' : fullCycleType z3 = 2 ::ₘ 1 ::ₘ 2 ::ₘ Cr := by
      rw [ho2_z0, hfz2'] at hfz3
      have h2 : (1 ::ₘ 1 ::ₘ 2 ::ₘ Cr) + {1 + 1} = (2 ::ₘ 1 ::ₘ 2 ::ₘ Cr) + {1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfz3; exact add_right_cancel hfz3
    have ho3_y : oL y3 (0 : Fin _).succ.succ = b0 - 1 := by
      rw [(hyn3 (0 : Fin _).succ hny2).1, ho2_y_1]
    have ho3_z : oL z3 (0 : Fin _).succ.succ = 1 := by
      rw [(hzn3 (0 : Fin _).succ hnz2).1, ho2_z_1]
    -- Second Op A at (0 : Fin _).succ.succ
    rcases lift_opA hxyz3 htr3 (0 : Fin _).succ.succ with
      ⟨hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _⟩
    refine realizable_cast hdim ⟨_, _, _, ?_, ?_, ?_, hxyz4, htr4⟩
    · rw [hfx4, hfx3, hfx2']
      have hdeq : d - 4 + 1 + 1 = d - 2 := by omega
      rw [hdeq]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    · rw [ho3_y, hfy3'] at hfy4
      have h : b0 - 1 + 1 = b0 := by omega
      rw [h] at hfy4
      have h2 : ((b0 - 1) ::ₘ b1 ::ₘ Br) + {b0} = (b0 ::ₘ b1 ::ₘ Br) + {b0 - 1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfy4; exact add_right_cancel hfy4
    · rw [ho3_z, hfz3'] at hfz4
      have h2 : (2 ::ₘ 1 ::ₘ 2 ::ₘ Cr) + {1 + 1} = (2 ::ₘ 2 ::ₘ 2 ::ₘ Cr) + {1} := by
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [h2] at hfz4; exact add_right_cancel hfz4

private lemma realizable_a_two_ones_3_has2 {d : ℕ} {b c : Multiset ℕ}
    (hd : 8 ≤ d) (hb : Branch d b) (hc : Branch d c)
    (hsum_card : b.card + c.card = d - 1) (hb_ub : b.card + 4 ≤ d)
    (hb3 : ∃ x ∈ b, x = 3) (hb_max : ∀ x ∈ b, x ≤ 3)
    (hc3 : ∃ x ∈ c, x = 3) (hc2 : 2 ∈ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {d - 2, 1, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hb3 with ⟨_, hb3_mem, rfl⟩
  obtain ⟨Br0, rfl⟩ := Multiset.exists_cons_of_mem hb3_mem
  have hb2_ex : ∃ b1 ∈ Br0, 2 ≤ b1 := by
    by_contra hnone; push Not at hnone
    have hall1 : ∀ x ∈ Br0, x = 1 := fun x hx => by
      have := hb.1 x (Multiset.mem_cons_of_mem hx); have := hnone x hx; omega
    have hsum1 : Br0.sum = Br0.card := by rw [Multiset.eq_replicate.mpr ⟨rfl, hall1⟩]; simp
    have hs := hb.2.1; simp only [Multiset.sum_cons, Multiset.card_cons] at hs hb_ub
    omega
  rcases hb2_ex with ⟨b1, hb1_mem, hb1_2⟩
  obtain ⟨Br, rfl⟩ := Multiset.exists_cons_of_mem hb1_mem
  rcases hc3 with ⟨_, hc3_mem, rfl⟩
  obtain ⟨Cr0, rfl⟩ := Multiset.exists_cons_of_mem hc3_mem
  have hc2' : 2 ∈ Cr0 := by
    rcases Multiset.mem_cons.mp hc2 with h | h
    · omega
    · exact h
  obtain ⟨Cr, rfl⟩ := Multiset.exists_cons_of_mem hc2'
  have hBrp : ∀ x ∈ (1 : ℕ) ::ₘ Br, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hb.1 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx'))
  have hCrp : ∀ x ∈ Cr, 0 < x := fun x hx =>
    hc.1 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  have hBs : (b1 - 1) + ((1 : ℕ) ::ₘ Br).sum = d - 3 := by
    have hs := hb.2.1; simp only [Multiset.sum_cons] at hs ⊢; omega
  have hCs : 2 + Cr.sum = d - 3 := by
    have hs := hc.2.1; simp only [Multiset.sum_cons] at hs; omega
  have hcd : ((1 : ℕ) ::ₘ Br).card + Cr.card + 2 = d - 3 + 1 := by
    simp only [Multiset.card_cons] at hsum_card ⊢; omega
  rcases rooted_tree (d - 3) (by omega) (b1 - 1) 2 ((1 : ℕ) ::ₘ Br) Cr (by omega) (by omega)
    hBrp hCrp hBs hCs hcd (Or.inr (by omega)) with
    ⟨x0, y0, z0, u, hfx0, hfy0, hfz0, hxyz0, htr0, hou_y, hou_z⟩
  have hfy0' : fullCycleType y0 = oL y0 u ::ₘ 1 ::ₘ Br := by rw [hou_y]; exact hfy0
  obtain ⟨w, hnw, how⟩ := exists_other_elem_of_fullCycleType y0 u hfy0'
  -- Op W at w (1 -> 2 in y, adds black leaf 0)
  rcases lift_opW hxyz0 htr0 w with
    ⟨hxyz1, htr1, hfx1, hfy1, hfz1, ho1_y0, ho1_z0, hsc1, hyn1, _, hz1⟩
  let x1 := ext0 x0 * swap (y0 w).succ 0
  let y1 := ext0 y0 * swap w.succ 0
  let z1 := ext0 z0
  have hfx1' : fullCycleType x1 = {d - 3 + 1} := by
    rw [oL_eq_of_fullCycleType_singleton hfx0 (y0 w), hfx0] at hfx1
    simpa [x1, add_comm] using hfx1
  have hfy1' : fullCycleType y1 = (b1 - 1) ::ₘ 2 ::ₘ Br := by
    rw [how, hfy0] at hfy1
    have h2 : ((b1 - 1) ::ₘ 1 ::ₘ Br) + {1 + 1} = ((b1 - 1) ::ₘ 2 ::ₘ Br) + {1} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfy1; exact add_right_cancel hfy1
  have hfz1' : fullCycleType z1 = 1 ::ₘ 2 ::ₘ Cr := by
    rw [hfz1, hfz0]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  have ho1_yu : oL y1 u.succ = b1 - 1 := by rw [(hyn1 u (fun h => hnw h.symm)).1, hou_y]
  have ho1_zu : oL z1 u.succ = 2 := by rw [(hz1 u).1, hou_z]
  have hny1 : ¬ y1.SameCycle 0 u.succ := fun h =>
    (hyn1 u (fun h' => hnw h'.symm)).2 (hsc1.trans h)
  have hnz1 : ¬ z1.SameCycle 0 u.succ := fun h =>
    ext0_not_sameCycle_zero z0 u h.symm
  -- First Op A at 0 (y: 2 -> 3, z: 1 -> 2)
  rcases lift_opA hxyz1 htr1 0 with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hyn2, _, hzn2, _⟩
  let t2 := swap (0 : Fin (d - 3 + 1)).succ (0 : Fin (d - 3 + 1 + 1))
  let x2 := t2 * ext0 x1 * t2
  let y2 := t2 * ext0 y1
  let z2 := ext0 z1 * t2
  have hfy2' : fullCycleType y2 = (b1 - 1) ::ₘ 3 ::ₘ Br := by
    rw [ho1_y0, how, hfy1'] at hfy2
    have h2 : ((b1 - 1) ::ₘ 2 ::ₘ Br) + {1 + 1 + 1} = ((b1 - 1) ::ₘ 3 ::ₘ Br) + {1 + 1} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfy2; exact add_right_cancel hfy2
  have hfz2' : fullCycleType z2 = 2 ::ₘ 2 ::ₘ Cr := by
    rw [ho1_z0, hfz1'] at hfz2
    have h2 : (1 ::ₘ 2 ::ₘ Cr) + {1 + 1} = (2 ::ₘ 2 ::ₘ Cr) + {1} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfz2; exact add_right_cancel hfz2
  have ho2_yu : oL y2 u.succ.succ = b1 - 1 := by rw [(hyn2 u.succ hny1).1, ho1_yu]
  have ho2_zu : oL z2 u.succ.succ = 2 := by rw [(hzn2 u.succ hnz1).1, ho1_zu]
  -- Second Op A at u.succ.succ (y: b1-1 -> b1, z: 2 -> 3)
  rcases lift_opA hxyz2 htr2 u.succ.succ with
    ⟨hxyz3, htr3, hfx3, hfy3, hfz3, _, _, _, _⟩
  have hdim : d - 3 + 1 + 1 + 1 = d := by omega
  refine realizable_cast hdim ⟨_, _, _, ?_, ?_, ?_, hxyz3, htr3⟩
  · rw [hfx3, hfx2, hfx1']
    have hdeq : d - 3 + 1 = d - 2 := by omega
    rw [hdeq]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · rw [ho2_yu, hfy2'] at hfy3
    have h : b1 - 1 + 1 = b1 := by omega
    rw [h] at hfy3
    have h2 : ((b1 - 1) ::ₘ 3 ::ₘ Br) + {b1} = (3 ::ₘ b1 ::ₘ Br) + {b1 - 1} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfy3; exact add_right_cancel hfy3
  · rw [ho2_zu, hfz2'] at hfz3
    have h2 : (2 ::ₘ 2 ::ₘ Cr) + {2 + 1} = (3 ::ₘ 2 ::ₘ Cr) + {2} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfz3; exact add_right_cancel hfz3

private lemma realizable_a_two_ones_3_no2 {d : ℕ} {b c : Multiset ℕ}
    (hd : 8 ≤ d) (hb : Branch d b) (hc : Branch d c)
    (hsum_card : b.card + c.card = d - 1) (hb_ub : b.card + 4 ≤ d) (hc_ub : c.card + 4 ≤ d)
    (hb_max : ∀ x ∈ b, x ≤ 3) (hc_max : ∀ x ∈ c, x ≤ 3)
    (hb2 : 2 ∉ b) (hc2 : 2 ∉ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {d - 2, 1, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hall13 : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → (∀ x ∈ s, x ≤ 3) → 2 ∉ s →
      s.sum = s.card + 2 * s.count 3 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _ _ _; simp
    | cons a r ih =>
      intro hp hm hno2
      have hr := ih (fun x hx => hp x (Multiset.mem_cons_of_mem hx))
        (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
        (fun h => hno2 (Multiset.mem_cons_of_mem h))
      have ha_p := hp a (by simp)
      have ha_m := hm a (by simp)
      have ha_ne2 : a ≠ 2 := fun h => hno2 (h ▸ Multiset.mem_cons_self a r)
      simp only [Multiset.sum_cons, Multiset.card_cons, Multiset.count_cons]
      by_cases ha3 : a = 3
      · subst ha3; simp; omega
      · have ha1 : a = 1 := by omega
        subst ha1; simp; omega
  have hb_s := hall13 b hb.1 hb_max hb2
  have hc_s := hall13 c hc.1 hc_max hc2
  rw [hb.2.1] at hb_s; rw [hc.2.1] at hc_s
  have hb3_cnt : 2 ≤ b.count 3 := by omega
  have hc3_cnt : 2 ≤ c.count 3 := by omega
  have hb1_mem : 1 ∈ b := by
    by_contra h1
    have hall3 : ∀ x ∈ b, x = 3 := fun x hx => by
      have := hb.1 x hx; have := hb_max x hx
      have hne1 : x ≠ 1 := fun h => h1 (h ▸ hx)
      have hne2 : x ≠ 2 := fun h => hb2 (h ▸ hx)
      omega
    have hdvd : 3 ∣ b.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hall3 x hx])
    rw [hb.2.2.2] at hdvd; omega
  -- Peel two 3s and one 1 from b; peel two 3s from c
  have hb3_1 : 3 ∈ b := Multiset.count_pos.mp (by omega)
  obtain ⟨b1, rfl⟩ := Multiset.exists_cons_of_mem hb3_1
  have hb3_2 : 3 ∈ b1 := Multiset.count_pos.mp (by simp only [Multiset.count_cons_self] at hb3_cnt; omega)
  obtain ⟨b2, rfl⟩ := Multiset.exists_cons_of_mem hb3_2
  have hb1' : 1 ∈ b2 := by
    rcases Multiset.mem_cons.mp hb1_mem with h | h
    · omega
    · rcases Multiset.mem_cons.mp h with h' | h'
      · omega
      · exact h'
  obtain ⟨Br, rfl⟩ := Multiset.exists_cons_of_mem hb1'
  have hc3_1 : 3 ∈ c := Multiset.count_pos.mp (by omega)
  obtain ⟨c1, rfl⟩ := Multiset.exists_cons_of_mem hc3_1
  have hc3_2 : 3 ∈ c1 := Multiset.count_pos.mp (by simp only [Multiset.count_cons_self] at hc3_cnt; omega)
  obtain ⟨Cr, rfl⟩ := Multiset.exists_cons_of_mem hc3_2
  have hBrp : ∀ x ∈ (1 : ℕ) ::ₘ Br, 0 < x := fun x hx => by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hb.1 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
  have hCrp : ∀ x ∈ Cr, 0 < x := fun x hx =>
    hc.1 x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  have hBs : 2 + ((1 : ℕ) ::ₘ Br).sum = d - 4 := by
    have hs := hb.2.1; simp only [Multiset.sum_cons] at hs ⊢; omega
  have hCs : 2 + Cr.sum = d - 4 := by
    have hs := hc.2.1; simp only [Multiset.sum_cons] at hs; omega
  have hcd : ((1 : ℕ) ::ₘ Br).card + Cr.card + 2 = d - 4 + 1 := by
    simp only [Multiset.card_cons] at hsum_card ⊢; omega
  rcases rooted_tree (d - 4) (by omega) 2 2 ((1 : ℕ) ::ₘ Br) Cr (by omega) (by omega)
    hBrp hCrp hBs hCs hcd (Or.inr (by omega)) with
    ⟨x0, y0, z0, u, hfx0, hfy0, hfz0, hxyz0, htr0, hou_y, hou_z⟩
  have hfy0' : fullCycleType y0 = oL y0 u ::ₘ 1 ::ₘ Br := by rw [hou_y]; exact hfy0
  obtain ⟨w, hnw, how⟩ := exists_other_elem_of_fullCycleType y0 u hfy0'
  -- Step 1: Op W at w -> edge 0 is black leaf (z-len 1), w's y-cycle becomes 2!
  rcases lift_opW hxyz0 htr0 w with
    ⟨hxyz1, htr1, hfx1, hfy1, hfz1, ho1_y0, ho1_z0, hsc1, hyn1, _, hz1⟩
  let x1 := ext0 x0 * swap (y0 w).succ 0
  let y1 := ext0 y0 * swap w.succ 0
  let z1 := ext0 z0
  have hfx1' : fullCycleType x1 = {d - 4 + 1} := by
    rw [oL_eq_of_fullCycleType_singleton hfx0 (y0 w), hfx0] at hfx1
    simpa [x1, add_comm] using hfx1
  have hfy1' : fullCycleType y1 = 2 ::ₘ 2 ::ₘ Br := by
    rw [how, hfy0] at hfy1
    have h2 : (2 ::ₘ 1 ::ₘ Br) + {1 + 1} = (2 ::ₘ 2 ::ₘ Br) + {1} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfy1; exact add_right_cancel hfy1
  have hfz1' : fullCycleType z1 = 1 ::ₘ 2 ::ₘ Cr := by
    rw [hfz1, hfz0]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  have ho1_yu : oL y1 u.succ = 2 := by rw [(hyn1 u (fun h => hnw h.symm)).1, hou_y]
  have ho1_zu : oL z1 u.succ = 2 := by rw [(hz1 u).1, hou_z]
  have hny1 : ¬ y1.SameCycle 0 u.succ := fun h =>
    (hyn1 u (fun h' => hnw h'.symm)).2 (hsc1.trans h)
  have hnz1 : ¬ z1.SameCycle 0 u.succ := fun h => ext0_not_sameCycle_zero z0 u h.symm
  -- Step 2: Op B at 0 -> adds white leaf 1 to y, grows 0's z-cycle 1 -> 2!
  rcases lift_opB hxyz1 htr1 0 with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, _, _, hzn2, hzs2, hy2⟩
  let x2 := ext0 x1 * swap (y1 0).succ 0
  let y2 := ext0 y1
  let z2 := swap (0 : Fin _).succ 0 * ext0 z1
  have hfx2' : fullCycleType x2 = {d - 4 + 1 + 1} := by
    rw [oL_eq_of_fullCycleType_singleton hfx1' (y1 0), hfx1'] at hfx2
    simpa [x2, y1, add_comm] using hfx2
  have hfy2' : fullCycleType y2 = 1 ::ₘ 2 ::ₘ 2 ::ₘ Br := by
    rw [hfy2, hfy1']; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  have hfz2' : fullCycleType z2 = 2 ::ₘ 2 ::ₘ Cr := by
    rw [ho1_z0, hfz1'] at hfz2
    have h2 : (1 ::ₘ 2 ::ₘ Cr) + {1 + 1} = (2 ::ₘ 2 ::ₘ Cr) + {1} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfz2; exact add_right_cancel hfz2
  have ho2_y0s : oL y2 (0 : Fin _).succ = 2 := by rw [(hy2 0).1, ho1_y0, how]
  have ho2_z0s : oL z2 (0 : Fin _).succ = 2 := by rw [(hzs2 0 (SameCycle.refl _ _)).1, ho1_z0]
  have ho2_yu : oL y2 u.succ.succ = 2 := by rw [(hy2 u.succ).1, ho1_yu]
  have ho2_zu : oL z2 u.succ.succ = 2 := by rw [(hzn2 u.succ hnz1).1, ho1_zu]
  have hny2 : ¬ y2.SameCycle (0 : Fin _).succ u.succ.succ := fun h => hny1 ((hy2 0).2 u.succ |>.mp h)
  have hnz2 : ¬ z2.SameCycle (0 : Fin _).succ u.succ.succ := (hzn2 u.succ hnz1).2
  -- Step 3: Op A at (0 : Fin _).succ -> y: 2 -> 3, z: 2 -> 3!
  rcases lift_opA hxyz2 htr2 (0 : Fin _).succ with
    ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hyn3, _, hzn3, _⟩
  let t3 := swap (0 : Fin (d - 4 + 1)).succ.succ (0 : Fin (d - 4 + 1 + 1 + 1))
  let x3 := t3 * ext0 x2 * t3
  let y3 := t3 * ext0 y2
  let z3 := ext0 z2 * t3
  have hfy3' : fullCycleType y3 = 3 ::ₘ 2 ::ₘ 1 ::ₘ Br := by
    rw [ho2_y0s, hfy2'] at hfy3
    have h2 : (1 ::ₘ 2 ::ₘ 2 ::ₘ Br) + {2 + 1} = (3 ::ₘ 2 ::ₘ 1 ::ₘ Br) + {2} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfy3; exact add_right_cancel hfy3
  have hfz3' : fullCycleType z3 = 3 ::ₘ 2 ::ₘ Cr := by
    rw [ho2_z0s, hfz2'] at hfz3
    have h2 : (2 ::ₘ 2 ::ₘ Cr) + {2 + 1} = (3 ::ₘ 2 ::ₘ Cr) + {2} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfz3; exact add_right_cancel hfz3
  have ho3_yu : oL y3 u.succ.succ.succ = 2 := by rw [(hyn3 u.succ.succ hny2).1, ho2_yu]
  have ho3_zu : oL z3 u.succ.succ.succ = 2 := by rw [(hzn3 u.succ.succ hnz2).1, ho2_zu]
  -- Step 4: Op A at u.succ.succ.succ -> y: 2 -> 3, z: 2 -> 3!
  rcases lift_opA hxyz3 htr3 u.succ.succ.succ with
    ⟨hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _⟩
  have hdim : d - 4 + 1 + 1 + 1 + 1 = d := by omega
  refine realizable_cast hdim ⟨_, _, _, ?_, ?_, ?_, hxyz4, htr4⟩
  · rw [hfx4, hfx3, hfx2']
    have hdeq : d - 4 + 1 + 1 = d - 2 := by omega
    rw [hdeq]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · rw [ho3_yu, hfy3'] at hfy4
    have h2 : (3 ::ₘ 2 ::ₘ 1 ::ₘ Br) + {2 + 1} = (3 ::ₘ 3 ::ₘ 1 ::ₘ Br) + {2} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfy4; exact add_right_cancel hfy4
  · rw [ho3_zu, hfz3'] at hfz4
    have h2 : (3 ::ₘ 2 ::ₘ Cr) + {2 + 1} = (3 ::ₘ 3 ::ₘ Cr) + {2} := by
      ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    rw [h2] at hfz4; exact add_right_cancel hfz4

private lemma realizable_a_two_ones {d : ℕ} {b c : Multiset ℕ}
    (hd : 8 ≤ d) (hb : Branch d b) (hc : Branch d c)
    (hsum_card : b.card + c.card = d - 1) (hb_ub : b.card + 4 ≤ d) (hc_ub : c.card + 4 ≤ d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {d - 2, 1, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hlf : 1 ∉ b ∧ 1 ∉ c
  · have ha : Branch d ({d - 2, 1, 1} : Multiset ℕ) := by
      refine ⟨?_, ?_, ⟨d - 2, by simp, by omega⟩, ?_⟩
      · intro x hx
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega
      · exact Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (by simp : (1 : ℕ) ∈ ({d - 2, 1, 1} : Multiset ℕ)))
    exact realizable_leaf_free hd ha hb hc (by simp) hsum_card hlf.1 hlf.2
  · by_cases hc3 : ∃ c0 ∈ c, 3 ≤ c0
    · by_cases hb3 : ∃ b0 ∈ b, 3 ≤ b0
      · -- Both b and c have a part >= 3! Check if some pair sums to >= 7!
        by_cases h7 : (∃ b0 ∈ b, 4 ≤ b0) ∨ (∃ c0 ∈ c, 4 ≤ c0)
        · -- Case 1: b0 >= 3, c0 >= 3, b0 + c0 >= 7 -> rooted_tree + two Op A at u!
          have hpair : ∃ b0 ∈ b, ∃ c0 ∈ c, 3 ≤ b0 ∧ 3 ≤ c0 ∧ 7 ≤ b0 + c0 := by
            rcases h7 with ⟨b0, hb0, hb4⟩ | ⟨c0, hc0, hc4⟩
            · rcases hc3 with ⟨c0, hc0, hc3'⟩
              exact ⟨b0, hb0, c0, hc0, by omega, hc3', by omega⟩
            · rcases hb3 with ⟨b0, hb0, hb3'⟩
              exact ⟨b0, hb0, c0, hc0, hb3', by omega, by omega⟩
          rcases hpair with ⟨b0, hb0_mem, c0, hc0_mem, hb0_3, hc0_3, hbc7⟩
          obtain ⟨Br, rfl⟩ := Multiset.exists_cons_of_mem hb0_mem
          obtain ⟨Cr, rfl⟩ := Multiset.exists_cons_of_mem hc0_mem
          have hBrp : ∀ x ∈ Br, 0 < x := fun x hx => hb.1 x (Multiset.mem_cons_of_mem hx)
          have hCrp : ∀ x ∈ Cr, 0 < x := fun x hx => hc.1 x (Multiset.mem_cons_of_mem hx)
          have hBs : (b0 - 2) + Br.sum = d - 2 := by
            have hs := hb.2.1; simp only [Multiset.sum_cons] at hs; omega
          have hCs : (c0 - 2) + Cr.sum = d - 2 := by
            have hs := hc.2.1; simp only [Multiset.sum_cons] at hs; omega
          have hcd : Br.card + Cr.card + 2 = d - 2 + 1 := by
            simp only [Multiset.card_cons] at hsum_card; omega
          rcases rooted_tree (d - 2) (by omega) (b0 - 2) (c0 - 2) Br Cr (by omega) (by omega)
            hBrp hCrp hBs hCs hcd (Or.inr (by omega)) with
            ⟨x0, y0, z0, u, hfx0, hfy0, hfz0, hxyz0, htr0, hou_y, hou_z⟩
          rcases lift_opA hxyz0 htr0 u with
            ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hys1, _, hzs1⟩
          let t1 := swap u.succ (0 : Fin (d - 2 + 1))
          let x1 := t1 * ext0 x0 * t1
          let y1 := t1 * ext0 y0
          let z1 := ext0 z0 * t1
          have hfy1' : fullCycleType y1 = (b0 - 1) ::ₘ Br := by
            rw [hou_y, hfy0] at hfy1
            have h : b0 - 2 + 1 = b0 - 1 := by omega
            rw [h] at hfy1
            have h2 : ((b0 - 2) ::ₘ Br) + {b0 - 1} = ((b0 - 1) ::ₘ Br) + {b0 - 2} := by
              ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
            rw [h2] at hfy1; exact add_right_cancel hfy1
          have hfz1' : fullCycleType z1 = (c0 - 1) ::ₘ Cr := by
            rw [hou_z, hfz0] at hfz1
            have h : c0 - 2 + 1 = c0 - 1 := by omega
            rw [h] at hfz1
            have h2 : ((c0 - 2) ::ₘ Cr) + {c0 - 1} = ((c0 - 1) ::ₘ Cr) + {c0 - 2} := by
              ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
            rw [h2] at hfz1; exact add_right_cancel hfz1
          have ho1_y : oL y1 u.succ = b0 - 1 := by rw [(hys1 u (SameCycle.refl _ _)).1, hou_y]; omega
          have ho1_z : oL z1 u.succ = c0 - 1 := by rw [(hzs1 u (SameCycle.refl _ _)).1, hou_z]; omega
          rcases lift_opA hxyz1 htr1 u.succ with
            ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, _, _, _⟩
          have hdim : d - 2 + 1 + 1 = d := by omega
          refine realizable_cast hdim ⟨_, _, _, ?_, ?_, ?_, hxyz2, htr2⟩
          · rw [hfx2, hfx1, hfx0]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
          · rw [ho1_y, hfy1'] at hfy2
            have h : b0 - 1 + 1 = b0 := by omega
            rw [h] at hfy2
            have h2 : ((b0 - 1) ::ₘ Br) + {b0} = (b0 ::ₘ Br) + {b0 - 1} := by
              ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
            rw [h2] at hfy2; exact add_right_cancel hfy2
          · rw [ho1_z, hfz1'] at hfz2
            have h : c0 - 1 + 1 = c0 := by omega
            rw [h] at hfz2
            have h2 : ((c0 - 1) ::ₘ Cr) + {c0} = (c0 ::ₘ Cr) + {c0 - 1} := by
              ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
            rw [h2] at hfz2; exact add_right_cancel hfz2
        · -- Case 4: max(b) = max(c) = 3
          push Not at h7
          have hb_max : ∀ x ∈ b, x ≤ 3 := fun x hx => by have := h7.1 x hx; omega
          have hc_max : ∀ x ∈ c, x ≤ 3 := fun x hx => by have := h7.2 x hx; omega
          have hb3_eq : ∃ x ∈ b, x = 3 := by
            rcases hb3 with ⟨x, hx, hx3⟩; exact ⟨x, hx, by have := hb_max x hx; omega⟩
          have hc3_eq : ∃ x ∈ c, x = 3 := by
            rcases hc3 with ⟨x, hx, hx3⟩; exact ⟨x, hx, by have := hc_max x hx; omega⟩
          by_cases hc2 : 2 ∈ c
          · exact realizable_a_two_ones_3_has2 hd hb hc hsum_card hb_ub hb3_eq hb_max hc3_eq hc2
          · by_cases hb2 : 2 ∈ b
            · exact realizable_swap_bc (realizable_a_two_ones_3_has2 hd hc hb
                (by omega) hc_ub hc3_eq hc_max hb3_eq hb2)
            · exact realizable_a_two_ones_3_no2 hd hb hc hsum_card hb_ub hc_ub hb_max hc_max hb2 hc2
      · -- Case 3: max(b) <= 2 -> swap b and c, reduce to Case 2!
        push Not at hb3
        have hb_max : ∀ x ∈ b, x ≤ 2 := fun x hx => by have := hb3 x hx; omega
        exact realizable_swap_bc (realizable_a_two_ones_c_max2 hd hc hb (by omega) hb_ub hb_max)
    · -- Case 2: max(c) <= 2
      push Not at hc3
      have hc_max : ∀ x ∈ c, x ≤ 2 := fun x hx => by have := hc3 x hx; omega
      exact realizable_a_two_ones_c_max2 hd hb hc hsum_card hc_ub hc_max

/-! ### Section 5: Residual Hypotheses and Main Reduction -/

/-- Genus-0 spherical covers with d >= 8, a = {p, q, 1} (p, q >= 2), and at least one leaf in b or c. -/
def H1 : Prop :=
  ∀ (d : ℕ), 8 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a.card = 3 → a.count 1 = 1 → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → b.card ≤ c.card →
    b.card + c.card = d - 1 →
    c.card + 4 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 spherical covers with d >= 8, a.card = 3 with no fixed points (1 ∉ a), and at least one leaf in b or c. -/
def H2 : Prop :=
  ∀ (d : ℕ), 8 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    a.card = 3 → 1 ∉ a → (1 ∈ b ∨ 1 ∈ c) →
    3 ≤ b.card → b.card ≤ c.card →
    b.card + c.card = d - 1 →
    c.card + 4 ≤ d →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 d hd8 a b c ha hb hc ha3 hb3 hbc hsum hc_ub hal hbl hcl hlcm
  by_cases hlf : 1 ∉ b ∧ 1 ∉ c
  · exact realizable_leaf_free hd8 ha hb hc ha3 hsum hlf.1 hlf.2
  · have hleaf : 1 ∈ b ∨ 1 ∈ c := by tauto
    have hcnt_le : a.count 1 ≤ 3 := by
      have := Multiset.count_le_card 1 a; omega
    have hcnt_ne3 : a.count 1 ≠ 3 := by
      intro h3
      have ha_eq : a = Multiset.replicate 3 1 := by
        have hle : Multiset.replicate 3 1 ≤ a := Multiset.le_count_iff_replicate_le.mp (by omega)
        exact (Multiset.eq_of_le_of_card_le hle (by simp [ha3])).symm
      have hs := ha.2.1
      rw [ha_eq] at hs
      simp at hs
      omega
    by_cases h2ones : a.count 1 = 2
    · have ha_eq : a = {d - 2, 1, 1} := by
        have h1m : 1 ∈ a := Multiset.count_pos.mp (by omega)
        obtain ⟨a1, rfl⟩ := Multiset.exists_cons_of_mem h1m
        have h1m2 : 1 ∈ a1 := Multiset.count_pos.mp (by
          simp only [Multiset.count_cons_self] at h2ones; omega)
        obtain ⟨a2, rfl⟩ := Multiset.exists_cons_of_mem h1m2
        have hc2 : a2.card = 1 := by simp only [Multiset.card_cons] at ha3; omega
        obtain ⟨u, rfl⟩ := Multiset.card_eq_one.mp hc2
        have hs := ha.2.1
        simp only [Multiset.sum_cons, Multiset.sum_singleton] at hs
        have hu : u = d - 2 := by omega
        subst hu
        ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      rw [ha_eq]
      exact realizable_a_two_ones hd8 hb hc hsum (by omega) hc_ub
    · by_cases h1one : a.count 1 = 1
      · exact h1 d hd8 a b c ha hb hc ha3 h1one hleaf hb3 hbc hsum hc_ub hal hbl hcl hlcm
      · have h0 : a.count 1 = 0 := by omega
        have h1not : 1 ∉ a := Multiset.count_eq_zero.mp h0
        exact h2 d hd8 a b c ha hb hc ha3 h1not hleaf hb3 hbc hsum hc_ub hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1
