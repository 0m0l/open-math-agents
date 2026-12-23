import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Refines the genus-0 |a| >= 4 spherical cover residual H2 (10 <= d, 4 <= |a| <= |b| <= |c|,
-- |a| + |b| + |c| = d + 2, c.card + 6 <= d) by unconditionally proving two infinite families:
-- 1. Single non-digon face ((a.filter (2 <= .)).card = 1, i.e. a = {d - |a| + 1, 1^{|a|-1}}):
--    proved for all |a| >= 4 and all d >= 10 via the Universal Bipartite Multi-Tree Theorem
--    (edge inflation + star base + Op W / iterated Op A leaf peeling).
-- 2. Four-face leaf-free boundary (|a| = 4 and 1 not in b and 1 not in c):
--    proves that the excess-leaf identity plus gcd = 1 forces b = c = {3, 3, 2^k} for even d
--    and c = {3, 2^k} with b in {{5, 2^k}, {4, 3, 2^k}, {3, 3, 3, 2^k}} for odd d, and
--    realizes every admissible 4-part partition a via iterated 2-edge subdivision of 12 small
--    decide-verified base maps (d <= 9).
-- Splits the remaining open genus-0 |a| >= 4 triples by non-digon face count r = (a.filter (2 <= .)).card:
-- - H1: r = 2 (two-face multi-maps, a = {p, q, 1^s} with s >= 2)
-- - H2: r = 3 (three-face multi-maps, a = {a1, a2, a3, 1^s} with s >= 1)
-- - H3: 4 <= r (at least four non-digon faces).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1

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

/-! ### Section 3: Family 1 — Universal Bipartite Multi-Tree Theorem (`(a.filter (2 ≤ ·)).card = 1`) -/

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

private lemma realizable_r1_one {d : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (hsum : a.card + b.card + c.card = d + 2)
    (hr1 : (a.filter (2 ≤ ·)).card = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb0 : b ≠ 0 := by intro h0; rcases hb.2.2.1 with ⟨n, hn, _⟩; rw [h0] at hn; simp at hn
  have hc0 : c ≠ 0 := by intro h0; rcases hc.2.2.1 with ⟨n, hn, _⟩; rw [h0] at hn; simp at hn
  have hgcd : (b + c).gcd = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hb.2.2.2]
    exact Multiset.dvd_gcd.mpr (fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
  have ha_ge2_1 : ∃ k, a.filter (2 ≤ ·) = {k} := Multiset.card_eq_one.mp hr1
  rcases ha_ge2_1 with ⟨k, hk_filt⟩
  have ha_lt2 : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    ext x
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hmem => by have := ha.1 x hmem; omega)
  have ha_split : a = k ::ₘ Multiset.replicate (a.count 1) 1 := by
    have h1 := Multiset.filter_add_not (2 ≤ ·) a
    rw [hk_filt, ha_lt2] at h1
    rw [← Multiset.singleton_add]
    exact h1.symm
  have ha_card : a.card = 1 + a.count 1 := by
    have := congrArg Multiset.card ha_split; simp at this; omega
  have ha_sum : k + a.count 1 = d := by
    have := congrArg Multiset.sum ha_split; rw [ha.2.1] at this; simp at this; omega
  have hk_eq : k = b.card + c.card - 1 := by omega
  have hcnt_eq : a.count 1 = d - k := by omega
  have hle : (b + c).gcd * (b.card + c.card - 1) ≤ d := by rw [hgcd, one_mul]; omega
  rcases universal_multiTree (b.card + c.card) rfl hb0 hc0 hb.1 hc.1 hb.2.1 hc.2.1 hle with
    ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rw [← hk_eq, ← hcnt_eq, ← ha_split] at hfx
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-! ### Section 4: Family 2 — Four-Face Leaf-Free Boundary (`a.card = 4 ∧ 1 ∉ b ∧ 1 ∉ c`) -/

private lemma multiset_two_le_sum {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x) :
    2 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h2 a (by simp)
    have ht : 2 * t.card ≤ t.sum := ih (fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma multiset_eq_twos {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x)
    (hsum : s.sum = 2 * s.card) :
    s = Multiset.replicate s.card 2 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨rfl, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hx2 : 2 ≤ x := h2 x (by simp)
  have ht2 : 2 * t.card ≤ t.sum :=
    multiset_two_le_sum (fun y hy => h2 y (Multiset.mem_cons_of_mem hy))
  simp only [Multiset.sum_cons, Multiset.card_cons] at hsum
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
      have hteq : t = Multiset.replicate t.card 2 := multiset_eq_twos ht2 (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      exact congrArg (3 ::ₘ ·) hteq
    · have ha2 : a = 2 := by omega
      subst ha2
      obtain ⟨htpos, hteq⟩ := ih ht2 (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      have hsub : t.card = (t.card - 1) + 1 := by omega
      conv_rhs => rw [hsub, Multiset.replicate_succ]
      conv_lhs => rw [hteq]
      exact Multiset.cons_swap 2 3 _

private lemma multiset_eq_excess2_any {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x)
    (hsum : s.sum = 2 * s.card + 2) :
    (1 ≤ s.card ∧ s = 4 ::ₘ Multiset.replicate (s.card - 1) 2) ∨
    (2 ≤ s.card ∧ s = 3 ::ₘ 3 ::ₘ Multiset.replicate (s.card - 2) 2) := by
  induction s using Multiset.induction_on with
  | empty => simp at hsum
  | cons a t ih =>
    have ha : 2 ≤ a := h2 a (by simp)
    have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => h2 x (Multiset.mem_cons_of_mem hx)
    have hts : 2 * t.card ≤ t.sum := multiset_two_le_sum ht2
    simp only [Multiset.card_cons, Multiset.sum_cons] at hsum ⊢
    by_cases ha4 : a = 4
    · subst ha4
      left
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      exact congrArg (4 ::ₘ ·) (multiset_eq_twos ht2 (by omega))
    · by_cases ha3 : a = 3
      · subst ha3
        right
        obtain ⟨htpos, hteq⟩ := multiset_eq_three_cons_twos ht2 (by omega)
        refine ⟨by omega, ?_⟩
        have hsub : t.card + 1 - 2 = t.card - 1 := by omega
        rw [hsub]
        exact congrArg (3 ::ₘ ·) hteq
      · have ha2 : a = 2 := by omega
        subst ha2
        rcases ih ht2 (by omega) with ⟨htpos, hteq⟩ | ⟨ht2c, hteq⟩
        · left
          refine ⟨by omega, ?_⟩
          rw [Nat.add_sub_cancel]
          have hsub : t.card = (t.card - 1) + 1 := by omega
          conv_rhs => rw [hsub, Multiset.replicate_succ]
          conv_lhs => rw [hteq]
          exact Multiset.cons_swap 2 4 _
        · right
          refine ⟨by omega, ?_⟩
          have hsub : t.card + 1 - 2 = (t.card - 2) + 1 := by omega
          rw [hsub, Multiset.replicate_succ]
          conv_lhs => rw [hteq]
          rw [Multiset.cons_swap 2 3 _, Multiset.cons_swap 2 3 _]

private lemma multiset_eq_excess2_gcd {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x)
    (hsum : s.sum = 2 * s.card + 2) (hgcd : s.gcd = 1) :
    2 ≤ s.card ∧ s = 3 ::ₘ 3 ::ₘ Multiset.replicate (s.card - 2) 2 := by
  rcases multiset_eq_excess2_any h2 hsum with ⟨_, h4⟩ | h33
  · exfalso
    have hdvd : 2 ∣ s.gcd := by
      rw [Multiset.dvd_gcd]
      intro x hx
      rw [h4] at hx
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    rw [hgcd] at hdvd
    omega
  · exact h33

private lemma multiset_eq_excess3 {s : Multiset ℕ} (h2 : ∀ x ∈ s, 2 ≤ x)
    (hsum : s.sum = 2 * s.card + 3) :
    (1 ≤ s.card ∧ s = 5 ::ₘ Multiset.replicate (s.card - 1) 2) ∨
    (2 ≤ s.card ∧ s = 4 ::ₘ 3 ::ₘ Multiset.replicate (s.card - 2) 2) ∨
    (3 ≤ s.card ∧ s = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate (s.card - 3) 2) := by
  induction s using Multiset.induction_on with
  | empty => simp at hsum
  | cons a t ih =>
    have ha : 2 ≤ a := h2 a (by simp)
    have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => h2 x (Multiset.mem_cons_of_mem hx)
    have hts : 2 * t.card ≤ t.sum := multiset_two_le_sum ht2
    simp only [Multiset.card_cons, Multiset.sum_cons] at hsum ⊢
    by_cases ha5 : a = 5
    · subst ha5
      left
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      exact congrArg (5 ::ₘ ·) (multiset_eq_twos ht2 (by omega))
    · by_cases ha4 : a = 4
      · subst ha4
        right; left
        obtain ⟨htpos, hteq⟩ := multiset_eq_three_cons_twos ht2 (by omega)
        refine ⟨by omega, ?_⟩
        have hsub : t.card + 1 - 2 = t.card - 1 := by omega
        rw [hsub]
        exact congrArg (4 ::ₘ ·) hteq
      · by_cases ha3 : a = 3
        · subst ha3
          rcases multiset_eq_excess2_any ht2 (by omega) with ⟨htpos, hteq⟩ | ⟨ht2c, hteq⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have hsub : t.card + 1 - 2 = t.card - 1 := by omega
            rw [hsub]
            conv_lhs => rw [hteq]
            exact Multiset.cons_swap 3 4 _
          · right; right
            refine ⟨by omega, ?_⟩
            have hsub : t.card + 1 - 3 = t.card - 2 := by omega
            rw [hsub]
            exact congrArg (3 ::ₘ ·) hteq
        · have ha2 : a = 2 := by omega
          subst ha2
          rcases ih ht2 (by omega) with ⟨htpos, hteq⟩ | ⟨ht2c, hteq⟩ | ⟨ht3c, hteq⟩
          · left
            refine ⟨by omega, ?_⟩
            rw [Nat.add_sub_cancel]
            have hsub : t.card = (t.card - 1) + 1 := by omega
            conv_rhs => rw [hsub, Multiset.replicate_succ]
            conv_lhs => rw [hteq]
            exact Multiset.cons_swap 2 5 _
          · right; left
            refine ⟨by omega, ?_⟩
            have hsub : t.card + 1 - 2 = (t.card - 2) + 1 := by omega
            rw [hsub, Multiset.replicate_succ]
            conv_lhs => rw [hteq]
            rw [Multiset.cons_swap 2 4 _, Multiset.cons_swap 2 3 _]
          · right; right
            refine ⟨by omega, ?_⟩
            have hsub : t.card + 1 - 3 = (t.card - 3) + 1 := by omega
            rw [hsub, Multiset.replicate_succ]
            conv_lhs => rw [hteq]
            rw [Multiset.cons_swap 2 3 _, Multiset.cons_swap 2 3 _, Multiset.cons_swap 2 3 _]

private lemma quad_leaf_free_classification {d : ℕ} {b c : Multiset ℕ}
    (hd : 10 ≤ d) (hb : Branch d b) (hc : Branch d c)
    (hbc : b.card ≤ c.card) (hsum_card : b.card + c.card = d - 2)
    (hb1 : 1 ∉ b) (hc1 : 1 ∉ c) :
    (d % 2 = 0 ∧
      b = 3 ::ₘ 3 ::ₘ Multiset.replicate ((d - 6) / 2) 2 ∧
      c = 3 ::ₘ 3 ::ₘ Multiset.replicate ((d - 6) / 2) 2) ∨
    (d % 2 = 1 ∧ 11 ≤ d ∧
      c = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 ∧
      (b = 5 ::ₘ Multiset.replicate ((d - 5) / 2) 2 ∨
       b = 4 ::ₘ 3 ::ₘ Multiset.replicate ((d - 7) / 2) 2 ∨
       b = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate ((d - 9) / 2) 2)) := by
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
  have hb_ne : d ≠ 2 * b.card := by
    intro heq
    have htw := multiset_eq_twos hb2 (by rw [hb.2.1]; exact heq)
    have hdvd : 2 ∣ b.gcd := by
      rw [Multiset.dvd_gcd]
      intro x hx
      rw [htw, Multiset.mem_replicate] at hx
      rw [hx.2]
    rw [hb.2.2.2] at hdvd
    omega
  have hc_ne : d ≠ 2 * c.card := by
    intro heq
    have htw := multiset_eq_twos hc2 (by rw [hc.2.1]; exact heq)
    have hdvd : 2 ∣ c.gcd := by
      rw [Multiset.dvd_gcd]
      intro x hx
      rw [htw, Multiset.mem_replicate] at hx
      rw [hx.2]
    rw [hc.2.2.2] at hdvd
    omega
  by_cases hpar : d % 2 = 0
  · left
    have hbc_eq : b.card = (d - 2) / 2 := by omega
    have hcc_eq : c.card = (d - 2) / 2 := by omega
    have hbm := (multiset_eq_excess2_gcd hb2 (by rw [hb.2.1]; omega) hb.2.2.2).2
    have hcm := (multiset_eq_excess2_gcd hc2 (by rw [hc.2.1]; omega) hc.2.2.2).2
    have hsub1 : b.card - 2 = (d - 6) / 2 := by omega
    have hsub2 : c.card - 2 = (d - 6) / 2 := by omega
    rw [hsub1] at hbm
    rw [hsub2] at hcm
    exact ⟨hpar, hbm, hcm⟩
  · right
    have hodd : d % 2 = 1 := by omega
    have hd11 : 11 ≤ d := by omega
    have hcm := (multiset_eq_three_cons_twos hc2 (by rw [hc.2.1]; omega)).2
    have hsubc : c.card - 1 = (d - 3) / 2 := by omega
    rw [hsubc] at hcm
    refine ⟨hodd, hd11, hcm, ?_⟩
    rcases multiset_eq_excess3 hb2 (by rw [hb.2.1]; omega) with
      ⟨_, hb5⟩ | ⟨_, hb43⟩ | ⟨_, hb333⟩
    · left
      have hsub : b.card - 1 = (d - 5) / 2 := by omega
      rwa [hsub] at hb5
    · right; left
      have hsub : b.card - 2 = (d - 7) / 2 := by omega
      rwa [hsub] at hb43
    · right; right
      have hsub : b.card - 3 = (d - 9) / 2 := by omega
      rwa [hsub] at hb333

private lemma exists_sorted4 {a : Multiset ℕ} (hc : a.card = 4) :
    ∃ a1 a2 a3 a4 : ℕ, a1 ≤ a2 ∧ a2 ≤ a3 ∧ a3 ≤ a4 ∧ a = {a1, a2, a3, a4} := by
  have hlen : (a.sort (· ≤ ·)).length = 4 := by
    rw [Multiset.length_sort, hc]
  have hpw : (a.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort a (· ≤ ·)
  have hcoe : (↑(a.sort (· ≤ ·)) : Multiset ℕ) = a := Multiset.sort_eq a (· ≤ ·)
  match hl : a.sort (· ≤ ·) with
  | [a1, a2, a3, a4] =>
    rw [hl] at hpw hcoe
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    refine ⟨a1, a2, a3, a4, hpw.1.1, hpw.2.1.1, hpw.2.2.1, ?_⟩
    rw [← hcoe]
    rfl
  | [] => rw [hl] at hlen; simp at hlen
  | [_] => rw [hl] at hlen; simp at hlen
  | [_, _] => rw [hl] at hlen; simp at hlen
  | [_, _, _] => rw [hl] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => rw [hl] at hlen; simp at hlen

private lemma a_not_all_eq_of_gcd_one {d a1 a2 a3 a4 : ℕ} (hd : 10 ≤ d)
    (ha_sum : a1 + a2 + a3 + a4 = d)
    (ha_eq : ({a1, a2, a3, a4} : Multiset ℕ).gcd = 1)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) :
    a1 + a2 < a3 + a4 := by
  by_contra hle
  have heq1 : a1 = a2 := by omega
  have heq2 : a2 = a3 := by omega
  have heq3 : a3 = a4 := by omega
  subst heq1 heq2 heq3
  have hdvd : a1 ∣ ({a1, a1, a1, a1} : Multiset ℕ).gcd := by
    rw [Multiset.dvd_gcd]
    intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact dvd_refl _
  rw [ha_eq] at hdvd
  have h1 : a1 ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

private def HasQuadMap (d : ℕ) (f : Fin 4 → ℕ) (b c : Multiset ℕ)
    (adj : Fin 4 → Fin 4 → Prop) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin 4 → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = {f 0, f 1, f 2, f 3} ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ i : Fin 4, oL (y * z) (g i) = f i) ∧
    (∀ i j : Fin 4, i ≠ j → ¬ (y * z).SameCycle (g i) (g j)) ∧
    (∀ i j : Fin 4, adj i j →
      ∃ u : Fin d,
        ((y * z).SameCycle (g i) u ∧ (y * z).SameCycle (g j) (z⁻¹ u)) ∨
        ((y * z).SameCycle (g j) u ∧ (y * z).SameCycle (g i) (z⁻¹ u)))

private lemma HasQuadMap.cast {d d' : ℕ} {f f' : Fin 4 → ℕ} {b b' c c' : Multiset ℕ}
    {adj : Fin 4 → Fin 4 → Prop} (hd : d = d') (hf : f = f') (hb : b = b') (hc : c = c')
    (h : HasQuadMap d f b c adj) : HasQuadMap d' f' b' c' adj := by
  subst hd hf hb hc
  exact h

private lemma HasQuadMap.toRealizable {d : ℕ} {f : Fin 4 → ℕ} {a b c : Multiset ℕ}
    {adj : Fin 4 → Fin 4 → Prop} (h : HasQuadMap d f b c adj)
    (ha : ({f 0, f 1, f 2, f 3} : Multiset ℕ) = a) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _, _⟩
  exact ⟨x, y, z, hfx.trans ha, hfy, hfz, hxyz, htr⟩

private lemma multiset4_sub_add_diff (f : Fin 4 → ℕ) (i j : Fin 4) (hij : i ≠ j)
    (m : Multiset ℕ)
    (h : m + {f i, f j} = {f 0, f 1, f 2, f 3} + {f i + 1, f j + 1}) :
    m = {f 0 + (if (0 : Fin 4) = i ∨ (0 : Fin 4) = j then 1 else 0),
         f 1 + (if (1 : Fin 4) = i ∨ (1 : Fin 4) = j then 1 else 0),
         f 2 + (if (2 : Fin 4) = i ∨ (2 : Fin 4) = j then 1 else 0),
         f 3 + (if (3 : Fin 4) = i ∨ (3 : Fin 4) = j then 1 else 0)} := by
  apply add_right_cancel (b := ({f i, f j} : Multiset ℕ))
  rw [h]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring)

private lemma multiset4_sub_add_same (f : Fin 4 → ℕ) (i : Fin 4)
    (m : Multiset ℕ)
    (h : m + {f i} = {f 0, f 1, f 2, f 3} + {f i + 2}) :
    m = {f 0 + (if (0 : Fin 4) = i then 2 else 0),
         f 1 + (if (1 : Fin 4) = i then 2 else 0),
         f 2 + (if (2 : Fin 4) = i then 2 else 0),
         f 3 + (if (3 : Fin 4) = i then 2 else 0)} := by
  apply add_right_cancel (b := ({f i} : Multiset ℕ))
  rw [h]
  fin_cases i <;> (ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring)

private lemma quad_subdiv_diff_step {d : ℕ} {f : Fin 4 → ℕ} {b c : Multiset ℕ}
    {adj : Fin 4 → Fin 4 → Prop} (h : HasQuadMap d f b c adj)
    (i j : Fin 4) (hij : i ≠ j) (hadj : adj i j) :
    HasQuadMap (d + 2) (fun t => f t + (if t = i ∨ t = j then 1 else 0))
      (2 ::ₘ b) (2 ::ₘ c) adj := by
  rcases h with ⟨x, y, z, g, hxyz, htr, hfx, hfy, hfz, ho, hdisj, hA⟩
  have haux : ∀ (p q : Fin 4) (hpq : p ≠ q) (u : Fin d),
      (y * z).SameCycle (g p) u → (y * z).SameCycle (g q) (z⁻¹ u) →
      HasQuadMap (d + 2) (fun t => f t + (if t = p ∨ t = q then 1 else 0))
        (2 ::ₘ b) (2 ::ₘ c) adj := by
    intro p q hpq u hpu hqu
    have hnd : ¬ (y * z).SameCycle u (z⁻¹ u) := fun hsc =>
      hdisj p q hpq ((hpu.trans hsc).trans hqu.symm)
    rcases lift_subdiv hxyz htr u with ⟨hmul1, htr1, hfy1, hfz1, hfx1_diff, _, hsc1, hz1⟩
    let u' : Fin (d + 2) := u.succ.succ
    let y1 := ext2 y * swap (0 : Fin (d + 2)) 1
    let z1 := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
    let x1 := (y1 * z1)⁻¹
    let g1 : Fin 4 → Fin (d + 2) := fun t => (g t).succ.succ
    have hfx1_eq : fullCycleType x1 + {f p, f q} = {f 0, f 1, f 2, f 3} + {f p + 1, f q + 1} := by
      have h := hfx1_diff hnd
      rw [oL_of_sameCycle hpu.symm, ho p, oL_of_sameCycle hqu.symm, ho q, hfx] at h
      exact h
    have hfx1 := multiset4_sub_add_diff f p q hpq (fullCycleType x1) hfx1_eq
    have hfy1' : fullCycleType y1 = 2 ::ₘ b := by
      rw [hfy1, hfy]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have hfz1' : fullCycleType z1 = 2 ::ₘ c := by
      rw [hfz1, hfz]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have hdisj1 : ∀ s t : Fin 4, s ≠ t → ¬ (y1 * z1).SameCycle (g1 s) (g1 t) := fun s t hst hsc =>
      hdisj s t hst ((hsc1 (g s) (g t)).mp hsc)
    have hzu0 : z1⁻¹ u' = 0 := by
      have hu00 : (0 : Fin (d + 2)) ≠ u' := (Fin.succ_ne_zero u.succ).symm
      have h01_ne : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
      have hz10_eq : z1 0 = u' := by
        change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 0))) = u'
        rw [swap_apply_of_ne_of_ne hu00 h01_ne, ext2_zero,
          swap_apply_of_ne_of_ne hu00 h01_ne, swap_apply_right]
      exact (z1.symm_apply_eq).mpr hz10_eq.symm
    have hinj : Function.Injective (fun v : Fin d => v.succ.succ) := fun a b h =>
      Fin.succ_injective _ (Fin.succ_injective _ h)
    have hbase_le : ∀ t : Fin 4, f t ≤ oL (y1 * z1) (g1 t) := by
      intro t
      have hsub : (orbSet (y * z) (g t)).image (fun v => v.succ.succ) ⊆
          orbSet (y1 * z1) (g1 t) := by
        intro v hv
        simp only [Finset.mem_image, mem_orbSet] at hv ⊢
        rcases hv with ⟨a, ha, rfl⟩
        exact (hsc1 (g t) a).mpr ha
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hc
      change oL (y * z) (g t) ≤ oL (y1 * z1) (g1 t) at hc
      rwa [ho t] at hc
    have hp_le : f p + 1 ≤ oL (y1 * z1) (g1 p) := by
      have hsub : (orbSet (y * z) (g p)).image (fun v => v.succ.succ) ∪ {1} ⊆
          orbSet (y1 * z1) (g1 p) := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, mem_orbSet] at hv ⊢
        rcases hv with ⟨a, ha, rfl⟩ | rfl
        · exact (hsc1 (g p) a).mpr ha
        · have h1u : (y1 * z1).SameCycle u' 1 := ⟨1, by simp [y1, z1, ext2_one_pt]⟩
          exact ((hsc1 (g p) u).mpr hpu).trans h1u
      have hd1 : Disjoint ((orbSet (y * z) (g p)).image (fun v => v.succ.succ)) {1} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_image, not_exists, not_and]
        intro a _ ha
        exact Fin.succ_ne_zero a (Fin.succ_injective _ ha)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd1, Finset.card_image_of_injective _ hinj,
        Finset.card_singleton] at hc
      change oL (y * z) (g p) + 1 ≤ oL (y1 * z1) (g1 p) at hc
      rwa [ho p] at hc
    have hq_le : f q + 1 ≤ oL (y1 * z1) (g1 q) := by
      have hsub : (orbSet (y * z) (g q)).image (fun v => v.succ.succ) ∪ {0} ⊆
          orbSet (y1 * z1) (g1 q) := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, mem_orbSet] at hv ⊢
        rcases hv with ⟨a, ha, rfl⟩ | rfl
        · exact (hsc1 (g q) a).mpr ha
        · have hz10 : (y1 * z1).SameCycle (z1⁻¹ u') (z⁻¹ u).succ.succ := hz1 u
          rw [hzu0] at hz10
          exact ((hsc1 (g q) (z⁻¹ u)).mpr hqu).trans hz10.symm
      have hd0 : Disjoint ((orbSet (y * z) (g q)).image (fun v => v.succ.succ)) {0} := by
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_image, not_exists, not_and]
        intro a _ ha
        exact Fin.succ_ne_zero a.succ ha
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd0, Finset.card_image_of_injective _ hinj,
        Finset.card_singleton] at hc
      change oL (y * z) (g q) + 1 ≤ oL (y1 * z1) (g1 q) at hc
      rwa [ho q] at hc
    have ht_le : ∀ t : Fin 4, f t + (if t = p ∨ t = q then 1 else 0) ≤ oL (y1 * z1) (g1 t) := by
      intro t
      by_cases htp : t = p
      · subst htp; simpa using hp_le
      · by_cases htq : t = q
        · subst htq; simpa [htp] using hq_le
        · simpa [htp, htq] using hbase_le t
    have hsum_d : f 0 + f 1 + f 2 + f 3 = d := by
      have h1 : (fullCycleType x).sum = d := by
        have hle := cycleType_sum_le x
        simp [fullCycleType, Nat.add_sub_of_le hle]
      rw [hfx] at h1
      simpa [add_assoc] using h1
    have hsum_le : oL (y1 * z1) (g1 0) + oL (y1 * z1) (g1 1) +
        oL (y1 * z1) (g1 2) + oL (y1 * z1) (g1 3) ≤ d + 2 := by
      have hd01 := orbSet_disjoint (hdisj1 0 1 (by decide))
      have hd02 := orbSet_disjoint (hdisj1 0 2 (by decide))
      have hd03 := orbSet_disjoint (hdisj1 0 3 (by decide))
      have hd12 := orbSet_disjoint (hdisj1 1 2 (by decide))
      have hd13 := orbSet_disjoint (hdisj1 1 3 (by decide))
      have hd23 := orbSet_disjoint (hdisj1 2 3 (by decide))
      have hdu1 : Disjoint (orbSet (y1 * z1) (g1 0) ∪ orbSet (y1 * z1) (g1 1))
          (orbSet (y1 * z1) (g1 2)) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      have hdu2 : Disjoint ((orbSet (y1 * z1) (g1 0) ∪ orbSet (y1 * z1) (g1 1)) ∪
          orbSet (y1 * z1) (g1 2)) (orbSet (y1 * z1) (g1 3)) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
      have hle := Finset.card_le_univ
        (((orbSet (y1 * z1) (g1 0) ∪ orbSet (y1 * z1) (g1 1)) ∪
          orbSet (y1 * z1) (g1 2)) ∪ orbSet (y1 * z1) (g1 3))
      rw [Finset.card_union_of_disjoint hdu2, Finset.card_union_of_disjoint hdu1,
        Finset.card_union_of_disjoint hd01, Fintype.card_fin] at hle
      exact hle
    have hinc_sum : (if (0 : Fin 4) = p ∨ (0 : Fin 4) = q then 1 else 0) +
        (if (1 : Fin 4) = p ∨ (1 : Fin 4) = q then 1 else 0) +
        (if (2 : Fin 4) = p ∨ (2 : Fin 4) = q then 1 else 0) +
        (if (3 : Fin 4) = p ∨ (3 : Fin 4) = q then 1 else 0) = 2 := by
      fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | decide
    have ho0 := ht_le 0; have ho1 := ht_le 1; have ho2 := ht_le 2; have ho3 := ht_le 3
    have heq0 : oL (y1 * z1) (g1 0) = f 0 + (if (0 : Fin 4) = p ∨ (0 : Fin 4) = q then 1 else 0) := by omega
    have heq1 : oL (y1 * z1) (g1 1) = f 1 + (if (1 : Fin 4) = p ∨ (1 : Fin 4) = q then 1 else 0) := by omega
    have heq2 : oL (y1 * z1) (g1 2) = f 2 + (if (2 : Fin 4) = p ∨ (2 : Fin 4) = q then 1 else 0) := by omega
    have heq3 : oL (y1 * z1) (g1 3) = f 3 + (if (3 : Fin 4) = p ∨ (3 : Fin 4) = q then 1 else 0) := by omega
    refine ⟨x1, y1, z1, g1, hmul1, htr1, hfx1, hfy1', hfz1', ?_, hdisj1, ?_⟩
    · intro t
      fin_cases t
      · exact heq0
      · exact heq1
      · exact heq2
      · exact heq3
    · intro r s hrs
      rcases hA r s hrs with ⟨v, ⟨hvr, hvs⟩ | ⟨hvs, hvr⟩⟩
      · exact ⟨v.succ.succ, Or.inl ⟨(hsc1 (g r) v).mpr hvr,
          ((hsc1 (g s) (z⁻¹ v)).mpr hvs).trans (hz1 v).symm⟩⟩
      · exact ⟨v.succ.succ, Or.inr ⟨(hsc1 (g s) v).mpr hvs,
          ((hsc1 (g r) (z⁻¹ v)).mpr hvr).trans (hz1 v).symm⟩⟩
  rcases hA i j hadj with ⟨u, ⟨hiu, hju⟩ | ⟨hju, hiu⟩⟩
  · exact haux i j hij u hiu hju
  · have h := haux j i hij.symm u hju hiu
    exact h.cast rfl (by funext t; simp [or_comm]) rfl rfl

private lemma quad_subdiv_diff_iter (k : ℕ) {d : ℕ} {f : Fin 4 → ℕ} {b c : Multiset ℕ}
    {adj : Fin 4 → Fin 4 → Prop} (h : HasQuadMap d f b c adj)
    (i j : Fin 4) (hij : i ≠ j) (hadj : adj i j) :
    HasQuadMap (d + 2 * k) (fun t => f t + (if t = i ∨ t = j then k else 0))
      (b + Multiset.replicate k 2) (c + Multiset.replicate k 2) adj := by
  induction k generalizing d f b c with
  | zero =>
    exact h.cast (by omega) (by funext t; simp) (by simp) (by simp)
  | succ k ih =>
    have h1 := quad_subdiv_diff_step h i j hij hadj
    have h2 := ih h1
    refine h2.cast (by omega) ?_ ?_ ?_
    · funext t
      by_cases ht : t = i ∨ t = j
      · simp only [ht, ↓reduceIte]; omega
      · simp only [ht, ↓reduceIte, add_zero]
    · rw [Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons]; try ring
    · rw [Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons]; try ring

private lemma quad_subdiv_bridge_step {d : ℕ} {f : Fin 4 → ℕ} {b c : Multiset ℕ}
    {adj : Fin 4 → Fin 4 → Prop} (h : HasQuadMap d f b c adj)
    (i : Fin 4) (hadj : adj i i) :
    HasQuadMap (d + 2) (fun t => f t + (if t = i then 2 else 0))
      (2 ::ₘ b) (2 ::ₘ c) adj := by
  rcases h with ⟨x, y, z, g, hxyz, htr, hfx, hfy, hfz, ho, hdisj, hA⟩
  rcases hA i i hadj with ⟨u, ⟨hiu, hzu⟩ | ⟨hiu, hzu⟩⟩
  all_goals
    have hsc_u : (y * z).SameCycle u (z⁻¹ u) := hiu.symm.trans hzu
    rcases lift_subdiv hxyz htr u with ⟨hmul1, htr1, hfy1, hfz1, _, hfx1_same, hsc1, hz1⟩
    let u' : Fin (d + 2) := u.succ.succ
    let y1 := ext2 y * swap (0 : Fin (d + 2)) 1
    let z1 := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
    let x1 := (y1 * z1)⁻¹
    let g1 : Fin 4 → Fin (d + 2) := fun t => (g t).succ.succ
    have hfx1_eq : fullCycleType x1 + {f i} = {f 0, f 1, f 2, f 3} + {f i + 2} := by
      have h := hfx1_same hsc_u
      rw [oL_of_sameCycle hiu.symm, ho i, hfx] at h
      exact h
    have hfx1 := multiset4_sub_add_same f i (fullCycleType x1) hfx1_eq
    have hfy1' : fullCycleType y1 = 2 ::ₘ b := by
      rw [hfy1, hfy]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have hfz1' : fullCycleType z1 = 2 ::ₘ c := by
      rw [hfz1, hfz]; ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    have hdisj1 : ∀ s t : Fin 4, s ≠ t → ¬ (y1 * z1).SameCycle (g1 s) (g1 t) := fun s t hst hsc =>
      hdisj s t hst ((hsc1 (g s) (g t)).mp hsc)
    have hzu0 : z1⁻¹ u' = 0 := by
      have hu00 : (0 : Fin (d + 2)) ≠ u' := (Fin.succ_ne_zero u.succ).symm
      have h01_ne : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
      have hz10_eq : z1 0 = u' := by
        change swap u' 0 (swap u' 1 (ext2 z (swap u' 1 0))) = u'
        rw [swap_apply_of_ne_of_ne hu00 h01_ne, ext2_zero,
          swap_apply_of_ne_of_ne hu00 h01_ne, swap_apply_right]
      exact (z1.symm_apply_eq).mpr hz10_eq.symm
    have hinj : Function.Injective (fun v : Fin d => v.succ.succ) := fun a b h =>
      Fin.succ_injective _ (Fin.succ_injective _ h)
    have hbase_le : ∀ t : Fin 4, f t ≤ oL (y1 * z1) (g1 t) := by
      intro t
      have hsub : (orbSet (y * z) (g t)).image (fun v => v.succ.succ) ⊆
          orbSet (y1 * z1) (g1 t) := by
        intro v hv
        simp only [Finset.mem_image, mem_orbSet] at hv ⊢
        rcases hv with ⟨a, ha, rfl⟩
        exact (hsc1 (g t) a).mpr ha
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hc
      change oL (y * z) (g t) ≤ oL (y1 * z1) (g1 t) at hc
      rwa [ho t] at hc
    have hi_le : f i + 2 ≤ oL (y1 * z1) (g1 i) := by
      have hsub : (orbSet (y * z) (g i)).image (fun v => v.succ.succ) ∪ ({0, 1} : Finset _) ⊆
          orbSet (y1 * z1) (g1 i) := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
          mem_orbSet] at hv ⊢
        rcases hv with ⟨a, ha, rfl⟩ | rfl | rfl
        · exact (hsc1 (g i) a).mpr ha
        · have hz10 : (y1 * z1).SameCycle (z1⁻¹ u') (z⁻¹ u).succ.succ := hz1 u
          rw [hzu0] at hz10
          exact ((hsc1 (g i) (z⁻¹ u)).mpr hzu).trans hz10.symm
        · have h1u : (y1 * z1).SameCycle u' 1 := ⟨1, by simp [y1, z1, ext2_one_pt]⟩
          exact ((hsc1 (g i) u).mpr hiu).trans h1u
      have hd01 : Disjoint ((orbSet (y * z) (g i)).image (fun v => v.succ.succ))
          ({0, 1} : Finset _) := by
        rw [Finset.disjoint_right]
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_image, not_exists, not_and]
        intro a _ ha
        rcases hv with rfl | rfl
        · exact Fin.succ_ne_zero a.succ ha
        · exact Fin.succ_ne_zero a (Fin.succ_injective _ ha)
      have h01_ne : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd01, Finset.card_image_of_injective _ hinj,
        Finset.card_pair h01_ne] at hc
      change oL (y * z) (g i) + 2 ≤ oL (y1 * z1) (g1 i) at hc
      rwa [ho i] at hc
    have ht_le : ∀ t : Fin 4, f t + (if t = i then 2 else 0) ≤ oL (y1 * z1) (g1 t) := by
      intro t
      by_cases hti : t = i
      · subst hti; simpa using hi_le
      · simpa [hti] using hbase_le t
    have hsum_d : f 0 + f 1 + f 2 + f 3 = d := by
      have h1 : (fullCycleType x).sum = d := by
        have hle := cycleType_sum_le x
        simp [fullCycleType, Nat.add_sub_of_le hle]
      rw [hfx] at h1
      simpa [add_assoc] using h1
    have hsum_le : oL (y1 * z1) (g1 0) + oL (y1 * z1) (g1 1) +
        oL (y1 * z1) (g1 2) + oL (y1 * z1) (g1 3) ≤ d + 2 := by
      have hd01 := orbSet_disjoint (hdisj1 0 1 (by decide))
      have hd02 := orbSet_disjoint (hdisj1 0 2 (by decide))
      have hd03 := orbSet_disjoint (hdisj1 0 3 (by decide))
      have hd12 := orbSet_disjoint (hdisj1 1 2 (by decide))
      have hd13 := orbSet_disjoint (hdisj1 1 3 (by decide))
      have hd23 := orbSet_disjoint (hdisj1 2 3 (by decide))
      have hdu1 : Disjoint (orbSet (y1 * z1) (g1 0) ∪ orbSet (y1 * z1) (g1 1))
          (orbSet (y1 * z1) (g1 2)) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      have hdu2 : Disjoint ((orbSet (y1 * z1) (g1 0) ∪ orbSet (y1 * z1) (g1 1)) ∪
          orbSet (y1 * z1) (g1 2)) (orbSet (y1 * z1) (g1 3)) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
      have hle := Finset.card_le_univ
        (((orbSet (y1 * z1) (g1 0) ∪ orbSet (y1 * z1) (g1 1)) ∪
          orbSet (y1 * z1) (g1 2)) ∪ orbSet (y1 * z1) (g1 3))
      rw [Finset.card_union_of_disjoint hdu2, Finset.card_union_of_disjoint hdu1,
        Finset.card_union_of_disjoint hd01, Fintype.card_fin] at hle
      exact hle
    have hinc_sum : (if (0 : Fin 4) = i then 2 else 0) + (if (1 : Fin 4) = i then 2 else 0) +
        (if (2 : Fin 4) = i then 2 else 0) + (if (3 : Fin 4) = i then 2 else 0) = 2 := by
      fin_cases i <;> decide
    have ho0 := ht_le 0; have ho1 := ht_le 1; have ho2 := ht_le 2; have ho3 := ht_le 3
    have heq0 : oL (y1 * z1) (g1 0) = f 0 + (if (0 : Fin 4) = i then 2 else 0) := by omega
    have heq1 : oL (y1 * z1) (g1 1) = f 1 + (if (1 : Fin 4) = i then 2 else 0) := by omega
    have heq2 : oL (y1 * z1) (g1 2) = f 2 + (if (2 : Fin 4) = i then 2 else 0) := by omega
    have heq3 : oL (y1 * z1) (g1 3) = f 3 + (if (3 : Fin 4) = i then 2 else 0) := by omega
    refine ⟨x1, y1, z1, g1, hmul1, htr1, hfx1, hfy1', hfz1', ?_, hdisj1, ?_⟩
    · intro t
      fin_cases t
      · exact heq0
      · exact heq1
      · exact heq2
      · exact heq3
    · intro r s hrs
      rcases hA r s hrs with ⟨v, ⟨hvr, hvs⟩ | ⟨hvs, hvr⟩⟩
      · exact ⟨v.succ.succ, Or.inl ⟨(hsc1 (g r) v).mpr hvr,
          ((hsc1 (g s) (z⁻¹ v)).mpr hvs).trans (hz1 v).symm⟩⟩
      · exact ⟨v.succ.succ, Or.inr ⟨(hsc1 (g s) v).mpr hvs,
          ((hsc1 (g r) (z⁻¹ v)).mpr hvr).trans (hz1 v).symm⟩⟩

private lemma quad_subdiv_bridge_iter (k : ℕ) {d : ℕ} {f : Fin 4 → ℕ} {b c : Multiset ℕ}
    {adj : Fin 4 → Fin 4 → Prop} (h : HasQuadMap d f b c adj)
    (i : Fin 4) (hadj : adj i i) :
    HasQuadMap (d + 2 * k) (fun t => f t + (if t = i then 2 * k else 0))
      (b + Multiset.replicate k 2) (c + Multiset.replicate k 2) adj := by
  induction k generalizing d f b c with
  | zero =>
    exact h.cast (by omega) (by funext t; simp) (by simp) (by simp)
  | succ k ih =>
    have h1 := quad_subdiv_bridge_step h i hadj
    have h2 := ih h1
    refine h2.cast (by omega) ?_ ?_ ?_
    · funext t
      by_cases ht : t = i
      · simp only [ht, ↓reduceIte]; omega
      · simp only [ht, ↓reduceIte, add_zero]
    · rw [Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons]; try ring
    · rw [Multiset.replicate_succ]
      ext t; simp [Multiset.count_cons]; try ring

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (h : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at h
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · have hl : l.formPerm x ≠ x := by
        intro heq
        apply h
        simp [formPermProd, hls, heq]
      refine ⟨l, by simp, ?_⟩
      by_contra hnot
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right
        by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left
        exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private def applyPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
  | [] => 1
  | false :: ps => y * applyPath y z ps
  | true :: ps => z * applyPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => y (evalPath y z ps v)
  | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
    applyPath y z ps v = evalPath y z ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih =>
    cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private lemma mkQuadMap {d : ℕ} (hd : 0 < d) (Ly Lz Lx : List (List (Fin d)))
    (f : Fin 4 → ℕ) (g : Fin 4 → Fin d) (fid : Fin d → Fin 4)
    (paths : Fin d → List Bool) (adjB : Fin 4 → Fin 4 → Bool)
    (b c : Multiset ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
      Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
      Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
      Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hx_eq : ∀ v : Fin d, formPermProd Ly (formPermProd Lz (formPermProd Lx v)) = v)
    (hpaths : ∀ v : Fin d, evalPath (formPermProd Ly) (formPermProd Lz) (paths v) ⟨0, hd⟩ = v)
    (hfid_inv : ∀ v : Fin d, fid (formPermProd Ly (formPermProd Lz v)) = fid v)
    (hfid_g : ∀ i : Fin 4, fid (g i) = i)
    (hreach : ∀ v : Fin d, ∃ k : Fin d,
      ((formPermProd Ly * formPermProd Lz)^[k.val]) (g (fid v)) = v)
    (hcard : ∀ i : Fin 4, (Finset.univ.filter (fun v : Fin d => fid v = i)).card = f i)
    (hadj : ∀ i j : Fin 4, adjB i j = true →
      ∃ v : Fin d,
        (fid (formPermProd Lz v) = i ∧ fid v = j) ∨
        (fid (formPermProd Lz v) = j ∧ fid v = i))
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = {f 0, f 1, f 2, f 3})
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c) :
    HasQuadMap d f b c (fun i j => adjB i j = true) := by
  let y := formPermProd Ly
  let z := formPermProd Lz
  let x := formPermProd Lx
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx
    rw [hx_inv, mul_assoc, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    intro i j
    have hgi : applyPath y z (paths i) ⟨0, hd⟩ = i := by
      rw [applyPath_eq_evalPath]; exact hpaths i
    have hgj : applyPath y z (paths j) ⟨0, hd⟩ = j := by
      rw [applyPath_eq_evalPath]; exact hpaths j
    refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
      Subgroup.mul_mem _ (applyPath_mem y z (paths j))
        (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
    change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
    have hinv : (applyPath y z (paths i))⁻¹ i = ⟨0, hd⟩ :=
      ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
    rw [hinv, hgj]
  have hfid_zpow : ∀ (k : ℤ) (v : Fin d), fid (((y * z) ^ k) v) = fid v := by
    have hstep : ∀ v : Fin d, fid ((y * z) v) = fid v := hfid_inv
    have hnat : ∀ (n : ℕ) (v : Fin d), fid (((y * z) ^ n) v) = fid v := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ih =>
        intro v
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    intro k v
    cases k with
    | ofNat n => exact hnat n v
    | negSucc n =>
      have h := hnat (n + 1) (((y * z) ^ Int.negSucc n) v)
      have hcancel : ((y * z) ^ (n + 1)) (((y * z) ^ Int.negSucc n) v) = v := by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
        have hzero : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
        rw [hzero, zpow_zero, Equiv.Perm.one_apply]
      rw [hcancel] at h
      exact h.symm
  have hsc_iff : ∀ (i : Fin 4) (v : Fin d), (y * z).SameCycle (g i) v ↔ fid v = i := by
    intro i v
    constructor
    · rintro ⟨k, rfl⟩
      rw [hfid_zpow k (g i), hfid_g i]
    · intro hfv
      rcases hreach v with ⟨k, hk⟩
      rw [hfv] at hk
      refine ⟨(k.val : ℤ), ?_⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact hk
  refine ⟨x, y, z, g, hxyz, htr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]
  · intro i
    have horb : orbSet (y * z) (g i) = Finset.univ.filter (fun v : Fin d => fid v = i) := by
      ext v
      simp only [mem_orbSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsc_iff i v
    simp only [oL, horb, hcard i]
  · intro i j hij hsc
    have h1 := (hsc_iff i (g j)).mp hsc
    rw [hfid_g j] at h1
    exact hij h1.symm
  · intro i j hij
    rcases hadj i j hij with ⟨v, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨z v, Or.inl ⟨(hsc_iff i (z v)).mpr h1, ?_⟩⟩
      rw [perm_inv_apply]
      exact (hsc_iff j v).mpr h2
    · refine ⟨z v, Or.inr ⟨(hsc_iff j (z v)).mpr h1, ?_⟩⟩
      rw [perm_inv_apply]
      exact (hsc_iff i v).mpr h2

-- 12 concrete small base maps (d <= 9), verified by decide via mkQuadMap

private lemma base_Even1 :
    HasQuadMap 6 ![2, 1, 2, 1]
      (3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (fun i j => ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))) := by
  have h := mkQuadMap (d := 6) (by decide)
    [[0, 1, 2], [3, 4, 5]] [[1, 0, 5], [4, 3, 2]] [[0, 3], [2, 5]]
    ![2, 1, 2, 1] ![0, 1, 2, 4] ![0, 1, 2, 0, 3, 2]
    ![[], [false], [false, false], [false, true], [true, false, false], [true]]
    (fun i j => (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 0 && j == 3) ||
      (i == 1 && j == 2) || (i == 2 && j == 3))
    (3 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact h.cast rfl rfl rfl rfl |> fun h' => by
    rcases h' with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Even2 :
    HasQuadMap 8 ![4, 1, 1, 2]
      (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2)
      (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2)
      (fun i j => ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3))) := by
  have h := mkQuadMap (d := 8) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7]] [[1, 0], [4, 3, 7], [2, 5, 6]] [[0, 6, 3, 2], [5, 7]]
    ![4, 1, 1, 2] ![0, 1, 4, 5] ![0, 1, 0, 0, 2, 3, 0, 3]
    ![[], [false], [false, false], [false, true, false, false],
      [false, false, true, false, false], [true, false, false],
      [true, true, false, false], [true, false, true, false, false]]
    (fun i j => (i == 0 && j == 0) || (i == 0 && j == 1) || (i == 0 && j == 2) ||
      (i == 0 && j == 3))
    (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2) (3 ::ₘ 3 ::ₘ Multiset.replicate 1 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd1A :
    HasQuadMap 5 ![2, 1, 1, 1]
      (5 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 1 2)
      (fun i j => ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3))) := by
  have h := mkQuadMap (d := 5) (by decide)
    [[0, 1, 2, 3, 4]] [[1, 0], [4, 3, 2]] [[0, 2]]
    ![2, 1, 1, 1] ![0, 1, 3, 4] ![0, 1, 0, 2, 3]
    ![[], [false], [false, false], [false, false, false], [true, false, false]]
    (fun i j => (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 0 && j == 3) ||
      (i == 2 && j == 3))
    (5 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 1 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd1B :
    HasQuadMap 7 ![4, 1, 1, 1]
      (5 ::ₘ Multiset.replicate 1 2)
      (3 ::ₘ Multiset.replicate 2 2)
      (fun i j => ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3))) := by
  have h := mkQuadMap (d := 7) (by decide)
    [[0, 1, 2, 3, 4], [5, 6]] [[1, 0], [3, 2], [4, 6, 5]] [[0, 5, 4, 2]]
    ![4, 1, 1, 1] ![0, 1, 3, 6] ![0, 1, 0, 2, 0, 0, 3]
    ![[], [false], [false, false], [false, false, false], [false, false, false, false],
      [false, true, false, false, false, false], [true, false, false, false, false]]
    (fun i j => (i == 0 && j == 0) || (i == 0 && j == 1) || (i == 0 && j == 2) ||
      (i == 0 && j == 3))
    (5 ::ₘ Multiset.replicate 1 2) (3 ::ₘ Multiset.replicate 2 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd2A :
    HasQuadMap 7 ![3, 1, 2, 1]
      (4 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 2 2)
      (fun i j => ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3))) := by
  have h := mkQuadMap (d := 7) (by decide)
    [[0, 1, 2, 3], [4, 5, 6]] [[1, 0], [2, 5, 4], [3, 6]] [[0, 6, 2], [3, 4]]
    ![3, 1, 2, 1] ![0, 1, 3, 5] ![0, 1, 0, 2, 2, 3, 0]
    ![[], [false], [false, false], [false, false, false], [true, true, false, false],
      [true, false, false], [true, false, false, false]]
    (fun i j => (i == 0 && j == 1) || (i == 0 && j == 2) || (i == 0 && j == 3) ||
      (i == 2 && j == 3))
    (4 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 2 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd2B :
    HasQuadMap 7 ![4, 1, 1, 1]
      (4 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 2 2)
      (fun i j => ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3))) := by
  have h := mkQuadMap (d := 7) (by decide)
    [[0, 1, 2, 3], [4, 5, 6]] [[1, 0], [3, 2, 4], [6, 5]] [[0, 4, 5, 2]]
    ![4, 1, 1, 1] ![0, 1, 3, 6] ![0, 1, 0, 2, 0, 0, 3]
    ![[], [false], [false, false], [false, false, false], [true, false, false],
      [false, true, false, false], [false, false, true, false, false]]
    (fun i j => (i == 0 && j == 0) || (i == 0 && j == 1) || (i == 0 && j == 2) ||
      (i == 0 && j == 3))
    (4 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 2 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd2C :
    HasQuadMap 7 ![2, 1, 2, 2]
      (4 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 2 2)
      (fun i j => ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))) := by
  have h := mkQuadMap (d := 7) (by decide)
    [[0, 1, 2, 3], [4, 5, 6]] [[1, 0, 4], [2, 6], [3, 5]] [[0, 5], [2, 4], [3, 6]]
    ![2, 1, 2, 2] ![0, 1, 2, 3] ![0, 1, 2, 3, 2, 0, 3]
    ![[], [false], [false, false], [false, false, false], [true],
      [false, true], [true, false, false]]
    (fun i j => (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3))
    (4 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 2 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd3A :
    HasQuadMap 9 ![2, 2, 2, 3]
      (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 3 2)
      (fun i j => i ≠ j) := by
  have h := mkQuadMap (d := 9) (by decide)
    [[0, 3, 8], [1, 5, 4], [2, 7, 6]] [[0, 2, 1], [3, 4], [5, 6], [7, 8]]
    [[0, 7], [1, 3], [2, 5], [4, 6, 8]]
    ![2, 2, 2, 3] ![0, 1, 2, 4] ![0, 1, 2, 1, 3, 2, 3, 0, 3]
    ![[], [true, true], [true], [false], [true, false],
      [false, true, true], [false, false, true], [false, true], [false, false]]
    (fun i j => i != j)
    (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 3 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd3B :
    HasQuadMap 9 ![4, 1, 2, 2]
      (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 3 2)
      (fun i j => ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3))) := by
  have h := mkQuadMap (d := 9) (by decide)
    [[0, 1, 2], [3, 5, 7], [4, 8, 6]] [[1, 0], [2, 4, 3], [5, 6], [7, 8]]
    [[0, 3, 8, 2], [4, 5], [6, 7]]
    ![4, 1, 2, 2] ![0, 1, 4, 6] ![0, 1, 0, 0, 2, 2, 3, 3, 0]
    ![[], [false], [false, false], [true, true, false, false], [true, false, false],
      [false, true, true, false, false], [false, false, true, false, false],
      [true, false, true, false, false], [false, true, false, false]]
    (fun i j => (i == 0 && j == 0) || (i == 0 && j == 1) || (i == 0 && j == 2) ||
      (i == 0 && j == 3))
    (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 3 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd3C :
    HasQuadMap 9 ![3, 1, 3, 2]
      (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 3 2)
      (fun i j => ((i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 3))) := by
  have h := mkQuadMap (d := 9) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[1, 0, 3], [2, 6], [4, 8], [5, 7]]
    [[0, 6, 4], [2, 3, 7], [5, 8]]
    ![3, 1, 3, 2] ![0, 1, 2, 5] ![0, 1, 2, 2, 0, 3, 0, 2, 3]
    ![[], [false], [false, false], [true], [false, true], [false, false, true],
      [true, false, false], [false, true, false, false], [true, false, true]]
    (fun i j => (i == 0 && j == 2) || (i == 0 && j == 3) || (i == 2 && j == 3))
    (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 3 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd3D :
    HasQuadMap 9 ![6, 1, 1, 1]
      (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 3 2)
      (fun i j => ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 3))) := by
  have h := mkQuadMap (d := 9) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[1, 0], [4, 3], [7, 6], [2, 5, 8]]
    [[0, 8, 6, 5, 3, 2]]
    ![6, 1, 1, 1] ![0, 1, 4, 7] ![0, 1, 0, 0, 2, 0, 0, 3, 0]
    ![[], [false], [false, false], [false, true, false, false], [false, false, true, false, false],
      [true, false, false], [false, true, true, false, false],
      [false, false, true, true, false, false], [true, true, false, false]]
    (fun i j => (i == 0 && j == 0) || (i == 0 && j == 3))
    (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 3 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma base_Odd3E :
    HasQuadMap 9 ![4, 3, 1, 1]
      (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2)
      (3 ::ₘ Multiset.replicate 3 2)
      (fun i j => ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1))) := by
  have h := mkQuadMap (d := 9) (by decide)
    [[0, 1, 2], [3, 4, 5], [6, 7, 8]] [[0, 1, 3], [5, 4], [8, 7], [2, 6]]
    [[0, 6, 7, 2], [1, 3, 4]]
    ![4, 3, 1, 1] ![0, 1, 5, 8] ![0, 1, 0, 1, 1, 2, 0, 0, 3]
    ![[], [false], [false, false], [true, false], [false, true, false],
      [false, false, true, false], [true, false, false],
      [false, true, false, false], [false, false, true, false, false]]
    (fun i j => (i == 0 && j == 0) || (i == 0 && j == 1))
    (3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 0 2) (3 ::ₘ Multiset.replicate 3 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases h with ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨x, y, z, g, h1, h2, h3, h4, h5, h6, h7, fun i j hij => h8 i j ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma cons_replicate_add {α : Type*} (a : α) (m n : ℕ) (s : Multiset α) :
    (s + Multiset.replicate m a) + Multiset.replicate n a =
      s + Multiset.replicate (m + n) a := by
  rw [add_assoc, ← Multiset.replicate_add]

-- Shape dispatch lemmas for Family 2

private lemma quad_lf_even {d a1 a2 a3 a4 : ℕ} (hd : 10 ≤ d) (hpar : d % 2 = 0)
    (h1 : 1 ≤ a1) (h12 : a1 ≤ a2) (h34 : a3 ≤ a4) (ha3 : 2 ≤ a3)
    (hsum : a1 + a2 + a3 + a4 = d)
    (hlt : a1 + a2 < a3 + a4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {a1, a2, a3, a4} ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ Multiset.replicate ((d - 6) / 2) 2 ∧
      fullCycleType z = 3 ::ₘ 3 ::ₘ Multiset.replicate ((d - 6) / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hdom : a1 + a2 + a3 ≤ a4
  · let k01 := a1 - 1
    let k02 := a2 - 1
    let k03 := a3 - 2
    let k00 := (a4 - a1 - a2 - a3) / 2
    have h0 := base_Even2
    have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
    have h2s := quad_subdiv_diff_iter k02 h1s 0 2 (by decide) (by simp)
    have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
    have h4s := quad_subdiv_bridge_iter k00 h3s 0 (by simp)
    have hdim : 8 + 2 * k01 + 2 * k02 + 2 * k03 + 2 * k00 = d := by omega
    refine (h4s.cast (f' := ![a4, a1, a2, a3]) hdim ?_ ?_ ?_).toRealizable ?_
    · funext t; fin_cases t <;> simp <;> omega
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
    · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · let k02 := (a3 + a4 - a1 - a2 - 2) / 2
    let s0 := a3 - 2 - k02
    let k01 := min (a1 - 1) s0
    let k03 := s0 - k01
    let k12 := (a1 - 1) - k01
    let k23 := (a2 - 1) - k03
    have h0 := base_Even1
    have h1s := quad_subdiv_diff_iter k02 h0 0 2 (by decide) (by simp)
    have h2s := quad_subdiv_diff_iter k01 h1s 0 1 (by decide) (by simp)
    have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
    have h4s := quad_subdiv_diff_iter k12 h3s 1 2 (by decide) (by simp)
    have h5s := quad_subdiv_diff_iter k23 h4s 2 3 (by decide) (by simp)
    have hdim : 6 + 2 * k02 + 2 * k01 + 2 * k03 + 2 * k12 + 2 * k23 = d := by omega
    refine (h5s.cast (f' := ![a3, a1, a4, a2]) hdim ?_ ?_ ?_).toRealizable ?_
    · funext t; fin_cases t <;> simp <;> omega
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
    · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring

private lemma quad_lf_odd1 {d a1 a2 a3 a4 : ℕ} (hd : 11 ≤ d) (hpar : d % 2 = 1)
    (h1 : 1 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (ha3 : 2 ≤ a3)
    (hsum : a1 + a2 + a3 + a4 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {a1, a2, a3, a4} ∧
      fullCycleType y = 5 ::ₘ Multiset.replicate ((d - 5) / 2) 2 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hdom : a1 + a2 + a3 + 1 ≤ a4
  · let k01 := a1 - 1
    let k02 := a2 - 1
    let k03 := a3 - 1
    let k00 := (a4 - a1 - a2 - a3 - 1) / 2
    have h0 := base_Odd1B
    have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
    have h2s := quad_subdiv_diff_iter k02 h1s 0 2 (by decide) (by simp)
    have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
    have h4s := quad_subdiv_bridge_iter k00 h3s 0 (by simp)
    have hdim : 7 + 2 * k01 + 2 * k02 + 2 * k03 + 2 * k00 = d := by omega
    refine (h4s.cast (f' := ![a4, a1, a2, a3]) hdim ?_ ?_ ?_).toRealizable ?_
    · funext t; fin_cases t <;> simp <;> omega
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 5 ::ₘ Multiset.replicate n 2) (by omega)
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
    · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · let k01 := a1 - 1
    let k23 := (a1 + a2 + a3 - a4 - 1) / 2
    let k02 := a2 - 1 - k23
    let k03 := a3 - 1 - k23
    have h0 := base_Odd1A
    have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
    have h2s := quad_subdiv_diff_iter k02 h1s 0 2 (by decide) (by simp)
    have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
    have h4s := quad_subdiv_diff_iter k23 h3s 2 3 (by decide) (by simp)
    have hdim : 5 + 2 * k01 + 2 * k02 + 2 * k03 + 2 * k23 = d := by omega
    refine (h4s.cast (f' := ![a4, a1, a2, a3]) hdim ?_ ?_ ?_).toRealizable ?_
    · funext t; fin_cases t <;> simp <;> omega
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 5 ::ₘ Multiset.replicate n 2) (by omega)
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
    · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring

private lemma quad_lf_odd2 {d a1 a2 a3 a4 : ℕ} (hd : 11 ≤ d) (hpar : d % 2 = 1)
    (h1 : 1 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (ha3 : 2 ≤ a3)
    (hsum : a1 + a2 + a3 + a4 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {a1, a2, a3, a4} ∧
      fullCycleType y = 4 ::ₘ 3 ::ₘ Multiset.replicate ((d - 7) / 2) 2 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hdom : a1 + a2 + a3 + 1 ≤ a4
  · let k01 := a1 - 1
    let k02 := a2 - 1
    let k03 := a3 - 1
    let k00 := (a4 - a1 - a2 - a3 - 1) / 2
    have h0 := base_Odd2B
    have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
    have h2s := quad_subdiv_diff_iter k02 h1s 0 2 (by decide) (by simp)
    have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
    have h4s := quad_subdiv_bridge_iter k00 h3s 0 (by simp)
    have hdim : 7 + 2 * k01 + 2 * k02 + 2 * k03 + 2 * k00 = d := by omega
    refine (h4s.cast (f' := ![a4, a1, a2, a3]) hdim ?_ ?_ ?_).toRealizable ?_
    · funext t; fin_cases t <;> simp <;> omega
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 4 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
    · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
      exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
    · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · by_cases hgap : a1 + a2 + 3 ≤ a3 + a4
    · let k01 := a1 - 1
      let k23 := (a1 + a2 + a3 - a4 - 1) / 2
      let k02 := a3 - 2 - k23
      let k03 := a2 - 1 - k23
      have h0 := base_Odd2A
      have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
      have h2s := quad_subdiv_diff_iter k02 h1s 0 2 (by decide) (by simp)
      have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
      have h4s := quad_subdiv_diff_iter k23 h3s 2 3 (by decide) (by simp)
      have hdim : 7 + 2 * k01 + 2 * k02 + 2 * k03 + 2 * k23 = d := by omega
      refine (h4s.cast (f' := ![a4, a1, a3, a2]) hdim ?_ ?_ ?_).toRealizable ?_
      · funext t; fin_cases t <;> simp <;> omega
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 4 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
      · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    · -- a3 + a4 = a1 + a2 + 1
      let k01 := a2 - 2
      let k12 := a4 - a2
      let k23 := a3 - 2
      have h0 := base_Odd2C
      have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
      have h2s := quad_subdiv_diff_iter k12 h1s 1 2 (by decide) (by simp)
      have h3s := quad_subdiv_diff_iter k23 h2s 2 3 (by decide) (by simp)
      have hdim : 7 + 2 * k01 + 2 * k12 + 2 * k23 = d := by omega
      refine (h3s.cast (f' := ![a2, a1, a4, a3]) hdim ?_ ?_ ?_).toRealizable ?_
      · funext t; fin_cases t <;> simp <;> omega
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 4 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
      · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring

private lemma odd3A_params {d a1 a2 a3 a4 : ℕ} (hpar : d % 2 = 1)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (ha1 : 2 ≤ a1)
    (hsum : a1 + a2 + a3 + a4 = d) (hndom : ¬ a1 + a2 + a3 ≤ a4 + 1) :
    ∃ e01 e02 e03 e12 e13 e23 : ℕ,
      2 + e01 + e02 + e03 = a1 ∧
      2 + e01 + e12 + e13 = a2 ∧
      2 + e02 + e12 + e23 = a3 ∧
      3 + e03 + e13 + e23 = a4 := by
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 + 2 = a1 := ⟨a1 - 2, by omega⟩
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 + 2 = a2 := ⟨a2 - 2, by omega⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 + 2 = a3 := ⟨a3 - 2, by omega⟩
  obtain ⟨d3, hd3⟩ : ∃ d3, d3 + 3 = a4 := ⟨a4 - 3, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 * s + d3 = d0 + d1 + d2 :=
    ⟨(d0 + d1 + d2 - d3) / 2, by omega⟩
  obtain ⟨e01, he01⟩ : ∃ e01, e01 = s - d2 := ⟨s - d2, rfl⟩
  obtain ⟨rem, hrem⟩ : ∃ rem, rem + e01 = s := ⟨s - e01, by omega⟩
  obtain ⟨e02, he02⟩ : ∃ e02, e02 = min (d0 - e01) rem := ⟨min (d0 - e01) rem, rfl⟩
  obtain ⟨e12, he12⟩ : ∃ e12, e12 + e02 = rem := ⟨rem - e02, by omega⟩
  obtain ⟨e03, he03⟩ : ∃ e03, e03 + e01 + e02 = d0 := ⟨d0 - e01 - e02, by omega⟩
  obtain ⟨e13, he13⟩ : ∃ e13, e13 + e01 + e12 = d1 := ⟨d1 - e01 - e12, by omega⟩
  obtain ⟨e23, he23⟩ : ∃ e23, e23 + e02 + e12 = d2 := ⟨d2 - e02 - e12, by omega⟩
  exact ⟨e01, e02, e03, e12, e13, e23, by omega, by omega, by omega, by omega⟩

private lemma quad_lf_odd3 {d a1 a2 a3 a4 : ℕ} (hd : 11 ≤ d) (hpar : d % 2 = 1)
    (h1 : 1 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (ha3 : 2 ≤ a3)
    (hsum : a1 + a2 + a3 + a4 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {a1, a2, a3, a4} ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate ((d - 9) / 2) 2 ∧
      fullCycleType z = 3 ::ₘ Multiset.replicate ((d - 3) / 2) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases ha2_one : a2 = 1
  · by_cases hbig : a3 + 5 ≤ a4
    · let k03 := a3 - 1
      let k00 := (a4 - a3 - 5) / 2
      have h0 := base_Odd3D
      have h1s := quad_subdiv_diff_iter k03 h0 0 3 (by decide) (by simp)
      have h2s := quad_subdiv_bridge_iter k00 h1s 0 (by simp)
      have hdim : 9 + 2 * k03 + 2 * k00 = d := by omega
      refine (h2s.cast (f' := ![a4, a1, a2, a3]) hdim ?_ ?_ ?_).toRealizable ?_
      · funext t; fin_cases t <;> simp <;> omega
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
      · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    · let k01 := a3 - 3
      let k00 := (a4 - a3 - 1) / 2
      have h0 := base_Odd3E
      have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
      have h2s := quad_subdiv_bridge_iter k00 h1s 0 (by simp)
      have hdim : 9 + 2 * k01 + 2 * k00 = d := by omega
      refine (h2s.cast (f' := ![a4, a3, a1, a2]) hdim ?_ ?_ ?_).toRealizable ?_
      · funext t; fin_cases t <;> simp <;> omega
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
      · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
  · by_cases hdom : a1 + a2 + a3 ≤ a4 + 1
    · let k01 := a1 - 1
      let k02 := a2 - 2
      let k03 := a3 - 2
      let k00 := (a4 + 1 - a1 - a2 - a3) / 2
      have h0 := base_Odd3B
      have h1s := quad_subdiv_diff_iter k01 h0 0 1 (by decide) (by simp)
      have h2s := quad_subdiv_diff_iter k02 h1s 0 2 (by decide) (by simp)
      have h3s := quad_subdiv_diff_iter k03 h2s 0 3 (by decide) (by simp)
      have h4s := quad_subdiv_bridge_iter k00 h3s 0 (by simp)
      have hdim : 9 + 2 * k01 + 2 * k02 + 2 * k03 + 2 * k00 = d := by omega
      refine (h4s.cast (f' := ![a4, a1, a2, a3]) hdim ?_ ?_ ?_).toRealizable ?_
      · funext t; fin_cases t <;> simp <;> omega
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
      · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
        exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
      · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
    · by_cases ha1_one : a1 = 1
      · let k02 := (a3 + a4 - a2 - 4) / 2
        let k03 := (a2 + a3 - a4 - 2) / 2
        let k23 := (a2 + a4 - a3 - 2) / 2
        have h0 := base_Odd3C
        have h1s := quad_subdiv_diff_iter k02 h0 0 2 (by decide) (by simp)
        have h2s := quad_subdiv_diff_iter k03 h1s 0 3 (by decide) (by simp)
        have h3s := quad_subdiv_diff_iter k23 h2s 2 3 (by decide) (by simp)
        have hdim : 9 + 2 * k02 + 2 * k03 + 2 * k23 = d := by omega
        refine (h3s.cast (f' := ![a3, a1, a4, a2]) hdim ?_ ?_ ?_).toRealizable ?_
        · funext t; fin_cases t <;> simp <;> omega
        · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
          exact congrArg (fun n => 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
        · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
          exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)
        · ext t; simp [Multiset.count_cons, Multiset.count_singleton]; try ring
      · obtain ⟨e01, e02, e03, e12, e13, e23, hf0, hf1, hf2, hf3⟩ :=
          odd3A_params hpar h12 h23 h34 (by omega) hsum hdom
        have h0 := base_Odd3A
        have h1s := quad_subdiv_diff_iter e01 h0 0 1 (by decide) (by decide)
        have h2s := quad_subdiv_diff_iter e02 h1s 0 2 (by decide) (by decide)
        have h3s := quad_subdiv_diff_iter e03 h2s 0 3 (by decide) (by decide)
        have h4s := quad_subdiv_diff_iter e12 h3s 1 2 (by decide) (by decide)
        have h5s := quad_subdiv_diff_iter e13 h4s 1 3 (by decide) (by decide)
        have h6s := quad_subdiv_diff_iter e23 h5s 2 3 (by decide) (by decide)
        have hdim : 9 + 2 * e01 + 2 * e02 + 2 * e03 + 2 * e12 + 2 * e13 + 2 * e23 = d := by omega
        refine (h6s.cast (f' := ![a1, a2, a3, a4]) hdim ?_ ?_ ?_).toRealizable (by simp)
        · funext t; fin_cases t <;> simp <;> omega
        · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
          exact congrArg (fun n => 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate n 2) (by omega)
        · simp only [Multiset.cons_add, add_assoc, ← Multiset.replicate_add]
          exact congrArg (fun n => 3 ::ₘ Multiset.replicate n 2) (by omega)

private lemma realizable_quad_leaf_free {d : ℕ} {a b c : Multiset ℕ}
    (hd : 10 ≤ d) (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (ha4 : a.card = 4) (hbc : b.card ≤ c.card) (hsum : a.card + b.card + c.card = d + 2)
    (hb1 : 1 ∉ b) (hc1 : 1 ∉ c) (hr2 : 2 ≤ (a.filter (2 ≤ ·)).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨a1, a2, a3, a4, h12, h23, h34, ha_eq⟩ := exists_sorted4 ha4
  have h1 : 1 ≤ a1 := by
    have := ha.1 a1 (by rw [ha_eq]; simp)
    omega
  have hasum : a1 + a2 + a3 + a4 = d := by
    have h := ha.2.1
    rw [ha_eq] at h
    simpa [Multiset.insert_eq_cons, add_assoc] using h
  have ha3 : 2 ≤ a3 := by
    by_contra hlt
    have ha3_eq : a3 = 1 := by omega
    have ha2_eq : a2 = 1 := by omega
    have ha1_eq : a1 = 1 := by omega
    rw [ha_eq, ha1_eq, ha2_eq, ha3_eq] at hr2
    have hfilt : (({1, 1, 1, a4} : Multiset ℕ).filter (2 ≤ ·)).card ≤ 1 := by
      by_cases h4 : 2 ≤ a4 <;> simp [Multiset.insert_eq_cons, Multiset.filter_singleton, h4]
    omega
  have hbc_sum : b.card + c.card = d - 2 := by omega
  rcases quad_leaf_free_classification hd hb hc hbc hbc_sum hb1 hc1 with
    ⟨hpar, hbm, hcm⟩ | ⟨hpar, hd11, hcm, hbm | hbm | hbm⟩
  · have hlt := a_not_all_eq_of_gcd_one hd hasum (ha_eq ▸ ha.2.2.2) h12 h23 h34
    rw [ha_eq, hbm, hcm]
    exact quad_lf_even hd hpar h1 h12 h34 ha3 hasum hlt
  · rw [ha_eq, hbm, hcm]
    exact quad_lf_odd1 hd11 hpar h1 h12 h23 h34 ha3 hasum
  · rw [ha_eq, hbm, hcm]
    exact quad_lf_odd2 hd11 hpar h1 h12 h23 h34 ha3 hasum
  · rw [ha_eq, hbm, hcm]
    exact quad_lf_odd3 hd11 hpar h1 h12 h23 h34 ha3 hasum

/-! ### Section 5: Residual Hypotheses and Reduction Main Theorem -/

/-- Genus-0 covers with d >= 10, 4 <= a.card <= b.card <= c.card,
exactly 2 parts >= 2 in a, and 1 in b or c when a.card = 4. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    (a.card = 4 → 1 ∈ b ∨ 1 ∈ c) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 covers with d >= 10, 4 <= a.card <= b.card <= c.card,
exactly 3 parts >= 2 in a, and 1 in b or c when a.card = 4. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    (a.card = 4 → 1 ∈ b ∨ 1 ∈ c) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 covers with d >= 10, 4 <= a.card <= b.card <= c.card,
at least 4 parts >= 2 in a, and 1 in b or c when a.card = 4. -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    4 ≤ (a.filter (2 ≤ ·)).card →
    (a.card = 4 → 1 ∈ b ∨ 1 ∈ c) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hal hbl hcl hlcm
  have hr_pos : 1 ≤ (a.filter (2 ≤ ·)).card := by
    by_contra h0
    have hempty : a.filter (2 ≤ ·) = 0 := Multiset.card_eq_zero.mp (by omega)
    have hall1 : ∀ x ∈ a, x ∣ 1 := by
      intro x hx
      have hpos : 0 < x := ha.1 x hx
      have hnot2 : ¬ 2 ≤ x := by
        intro h2
        have hmem : x ∈ a.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, h2⟩
        rw [hempty] at hmem
        exact Multiset.notMem_zero x hmem
      have hx1 : x = 1 := by omega
      rw [hx1]
    have hdvd : a.lcm ∣ 1 := Multiset.lcm_dvd.mpr hall1
    have hle1 : a.lcm ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  by_cases hr1 : (a.filter (2 ≤ ·)).card = 1
  · exact realizable_r1_one ha hb hc hsum hr1
  · have hr2 : 2 ≤ (a.filter (2 ≤ ·)).card := by omega
    by_cases hquad : a.card = 4 ∧ 1 ∉ b ∧ 1 ∉ c
    · exact realizable_quad_leaf_free hd10 ha hb hc hquad.1 hbc hsum hquad.2.1 hquad.2.2 hr2
    · have hlf : a.card = 4 → 1 ∈ b ∨ 1 ∈ c := by
        intro ha4_eq
        by_contra hno
        push_neg at hno
        exact hquad ⟨ha4_eq, hno.1, hno.2⟩
      by_cases hreq2 : (a.filter (2 ≤ ·)).card = 2
      · exact h1 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hreq2 hlf hal hbl hcl hlcm
      · by_cases hreq3 : (a.filter (2 ≤ ·)).card = 3
        · exact h2 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hreq3 hlf hal hbl hcl hlcm
        · have hr4 : 4 ≤ (a.filter (2 ≤ ·)).card := by omega
          exact h3 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hr4 hlf hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1
