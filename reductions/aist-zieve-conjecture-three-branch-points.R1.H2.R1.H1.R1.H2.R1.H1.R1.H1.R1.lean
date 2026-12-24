import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Refines the genus-0 r = 2 residual H1.R1.H1 (2 not in a, 1 in b and 1 in c):
-- 1. Unconditionally proves the complete p = 3 (3 in a) infinite family for all d >= 10 via:
--    (a) Double-Star lift on HasMultiTreeDigonAt (Move A and Move B),
--    (b) HasP3LeafQ closed-form gadgets from Base_13 (d = 10) for b, c subset {1, 3},
--    (c) HasP3Q closed-form gadgets from Base_p3_123 (d = 11) for b subset {1, 2, 3}, c subset {1, 2}.
-- 2. Unconditionally proves the Star-Peelable infinite family for all 4 <= p <= q:
--    (c.count 1 >= p - 1 and max(b) >= p + 1) or symmetric, via Double-Star on HasMultiTreeDigonAt.
-- 3. Losslessly splits remaining non-star-peelable 4 <= p <= q triples into:
--    - H1: 4 in a (p = 4),
--    - H2: 4 not in a (5 <= p) and 4 <= b.count 1 + c.count 1,
--    - H3: 4 not in a (5 <= p) and b.count 1 + c.count 1 <= 3.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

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

/-! ### Section 4A: Multi-Trees with a Guaranteed Digon (`HasMultiTreeDigonAt`) and `p = 2` Lift -/

private lemma oL_x_y_eq_oL_w_zinv {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) (u : Fin d) :
    oL x (y u) = oL (y * z) (z⁻¹ u) := by
  have hx : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
  have hsc : (y * z).SameCycle (y u) (z⁻¹ u) := ⟨-1, by
    rw [zpow_neg_one, ← hx]
    have hxy : x (y u) = z⁻¹ u := by
      have h1 : (x * y) u = z⁻¹ u := by
        have h := congrArg (fun p : Perm (Fin d) => p u) (eq_inv_of_mul_eq_one_left hxyz)
        simpa using h
      simpa [Equiv.Perm.mul_apply] using h1
    exact hxy⟩
  have hinv : oL x (y u) = oL (y * z) (y u) := by
    rw [hx]
    simp only [oL]
    congr 1
    ext v
    simp only [mem_orbSet, Equiv.Perm.sameCycle_inv]
  rw [hinv, oL_of_sameCycle hsc]

private def HasMultiTreeDigonAt (d : ℕ) (b c : Multiset ℕ) (w : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL x (y u) = 1 ∧
    (∀ v : Fin d, ∃ e : Fin d, y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
    (∀ v : Fin d, ∃ e : Fin d, z.SameCycle v e ∧ x.SameCycle g (y e))

private lemma digonAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w : ℕ}
    (ht : HasMultiTreeDigonAt d b c w) : HasMultiTreeDigonAt d' b c w := by
  subst h; exact ht

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma opA_iter_p2 (r : ℕ) :
    ∀ {d q s s1 s2 : ℕ} {b c : Multiset ℕ},
    (∃ (x y z : Perm (Fin d)) (u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2) →
    ∃ (x y z : Perm (Fin (d + r))) (u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ q ::ₘ Multiset.replicate (s + r) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r := by
  induction r with
  | zero =>
    intro d q s s1 s2 b c h
    simpa using h
  | succ r ih =>
    intro d q s s1 s2 b c h
    rcases ih h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x1 := t * ext0 x * t
    let y1 := t * ext0 y
    let z1 := ext0 z * t
    have hfx1' : fullCycleType x1 = 2 ::ₘ q ::ₘ Multiset.replicate (s + (r + 1)) 1 := by
      rw [hfx1, hfx]
      have hrep : Multiset.replicate (s + r) 1 + {1} = Multiset.replicate (s + (r + 1)) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1
      rw [Multiset.cons_add, Multiset.cons_add, hrep]
    have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy1
      have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
        rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz1
      have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
        rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hyu' : oL y1 u.succ = s1 + (r + 1) := by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega
    have hzu' : oL z1 u.succ = s2 + (r + 1) := by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega
    exact ⟨x1, y1, z1, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hyu', hzu'⟩

private lemma digonAt_to_p2 {d m w : ℕ} {b_rem c : Multiset ℕ}
    (hm : 1 ≤ m) (hd_ge : b_rem.card + c.card + 1 ≤ d)
    (ht : HasMultiTreeDigonAt d (w ::ₘ b_rem) c w) :
    ∃ x y z : Perm (Fin (d + m)),
      fullCycleType x = 2 ::ₘ (b_rem.card + c.card) ::ₘ
        Multiset.replicate (d + m - (b_rem.card + c.card + 2)) 1 ∧
      fullCycleType y = (w + m) ::ₘ b_rem ∧
      fullCycleType z = m ::ₘ c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, g, u, hxyz, htr, _, hfx, hfy, hfz, hyu, hxu, _, _⟩
  have hL : (w ::ₘ b_rem).card + c.card - 1 = b_rem.card + c.card := by
    simp only [Multiset.card_cons]; omega
  rw [hL] at hfx
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, _⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap u.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hfx1' : fullCycleType x1 = 2 ::ₘ (b_rem.card + c.card) ::ₘ
      Multiset.replicate (d - (b_rem.card + c.card) - 1) 1 := by
    rw [hfx, hxu] at hfx1
    have hsub : d - (b_rem.card + c.card) = (d - (b_rem.card + c.card) - 1) + 1 := by omega
    rw [hsub, Multiset.replicate_succ] at hfx1
    have h2 : fullCycleType x1 + {1} =
        (2 ::ₘ (b_rem.card + c.card) ::ₘ Multiset.replicate (d - (b_rem.card + c.card) - 1) 1) + {1} := by
      rw [hfx1]
      simp only [show (1 : ℕ) + 1 = 2 by rfl, ← Multiset.singleton_add]
      ac_rfl
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = (w + 1) ::ₘ b_rem := by
    rw [hfy, hyu] at hfy1
    have h2 : fullCycleType y1 + {w} = ((w + 1) ::ₘ b_rem) + {w} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  have hy0' : oL y1 0 = w + 1 := by rw [hy0, hyu]
  rcases opA_iter_p2 (m - 1) ⟨x1, y1, z1, 0, hxyz1, htr1, hfx1', hfy1', hfz1', hy0', hz0⟩ with
    ⟨x2, y2, z2, _, hxyz2, htr2, hfx2, hfy2, hfz2, _, _⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have hrep : d - (b_rem.card + c.card) - 1 + (m - 1) = d + m - (b_rem.card + c.card + 2) := by omega
  have hw : w + 1 + (m - 1) = w + m := by omega
  have hm1 : 1 + (m - 1) = m := by omega
  rw [hrep] at hfx2
  rw [hw] at hfy2
  rw [hm1] at hfz2
  exact realizable_cast hdim ⟨x2, y2, z2, hfx2, hfy2, hfz2, hxyz2, htr2⟩

private lemma multiTree_inflate_digonAt {d g w0 : ℕ} {b c : Multiset ℕ}
    (_hd : 1 ≤ d) (hg2 : 2 ≤ g) (hw0 : w0 ∈ b)
    (ht : HasMultiTree d b c) :
    HasMultiTreeDigonAt (d * g) (b.map (g * ·)) (c.map (g * ·)) (g * w0) := by
  have hg : 1 ≤ g := by omega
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
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k :=
        Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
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
      exact ⟨q, congrArg Prod.fst hm⟩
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
      exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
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
  have hmem_w0 : w0 ∈ fullCycleType y := by rw [hfy]; exact hw0
  rcases exists_mem_oL_of_mem_fullCycleType hmem_w0 with ⟨e0, he0⟩
  have hYu : oL Y (φ (e0, z0)) = g * w0 := by
    rw [show Y = Φ Yp from rfl, hoL_congr, hoL_Y, he0]
  have hzu : oL X (Y (φ (e0, z0))) = 1 := by
    have hlt1 : z0.val + 1 < g := by change 0 + 1 < g; omega
    have hY_eq : Y (φ (e0, z0)) = φ (e0, ⟨1, hlt1⟩) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : z0.val + 1 < g then (e0, ⟨z0.val + 1, h⟩) else (y e0, z0)) = _
      rw [dif_pos hlt1]
    rw [hY_eq, show X = Φ Xp from rfl, hoL_congr]
    exact hoL_Xk e0 ⟨1, hlt1⟩ (fun h => by have := congrArg Fin.val h; change 1 = 0 at this; omega)
  refine ⟨X, Y, Z, φ (gf, z0), φ (e0, z0), hXYZ', htr', ?_, ?_, ?_, ?_, hYu, hzu, ?_, ?_⟩
  · rw [hcard_map, show X = Φ Xp from rfl, hoL_congr, hoL_X0, hgoL]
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

private lemma multiTree_opA_iter_digonAt (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      oL y u0 = s1 ∧ oL x (y u0) = 1 ∧ y.SameCycle u u0 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u u0 : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      oL y u0 = s1 + r ∧ oL x (y u0) = 1 ∧ y.SameCycle u u0 ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero =>
    intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h
    rcases ih hk h with ⟨x, y, z, g, u, u0, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyu0, hxu0,
      hyuu0, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x1 := t * ext0 x * t
    let y1 := t * ext0 y
    let z1 := ext0 z * t
    let g1 := t g.succ
    have hsc_x1 : ∀ a b : Fin (d + r + 1), x1.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2; simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hoL_x1 : ∀ a : Fin (d + r), oL x1 (t a.succ) = oL x a := by
      intro a
      have hcard : (orbSet x1 (t a.succ)).card = (orbSet (ext0 x) a.succ).card := by
        refine Finset.card_bij (fun v _ => t v) ?_ ?_ ?_
        · intro v hv; rw [mem_orbSet] at hv ⊢; rw [hsc_x1] at hv; simpa [t] using hv
        · intro v1 _ v2 _ hv; exact t.injective hv
        · intro v hv; rw [mem_orbSet] at hv
          refine ⟨t v, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x1]; simpa [t] using hv
      rw [oL, hcard, ← oL, ext0_oL_succ]
    have hfx1' : fullCycleType x1 = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      rw [hfx1, hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy1
      have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
        rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz1
      have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
        rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x1.SameCycle g1 (y1 e.succ) := by
      intro e he
      rw [hsc_x1]
      have h1 : t g1 = g.succ := by simp [g1, t]
      have h2 : t (y1 e.succ) = (y e).succ := by simp [y1, t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y1.SameCycle 0 u.succ := ⟨1, by simp [y1, t, ext0_zero]⟩
    have h0_z : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
    have hx_u0_oL : oL x1 (y1 u0.succ) = 1 := by
      have hy1_eq : y1 u0.succ = t (y u0).succ := by simp [y1, ext0_succ]
      rw [hy1_eq, hoL_x1, hxu0]
    refine ⟨x1, y1, z1, g1, u.succ, u0.succ, hxyz1, htr1, by rw [hoL_x1, hgoL], hfx1', hfy1', hfz1',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega,
      by rw [(hy_sc u0 hyuu0).1, hyu0]; omega,
      hx_u0_oL, (sameCycle_swap_zero_mul_iff y u u u0).mpr hyuu0, ?_, ?_⟩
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

private lemma multiTree_attach_white_creates_digon {d w y0 : ℕ} {b c : Multiset ℕ}
    (hw : 2 ≤ w) (hwy : w < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - w) ::ₘ c)) :
    HasMultiTreeDigonAt (d + w) (w ::ₘ b) (y0 ::ₘ c) w := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - w ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - w := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - w) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, _⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hL : b.card + ((y0 - w) ::ₘ c).card - 1 = b.card + c.card := by simp
  rw [hL] at hfx hgoL hxu_oL
  have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL] at hfx1
    have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
    have h2 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1, hsub]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - w + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h2 : fullCycleType z1 + {y0 - w} = ((y0 - w + 1) ::ₘ c) + {y0 - w} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz0' : oL z1 0 = y0 - w + 1 := by rw [hz0, hu_oL]
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hyf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (ext0_sameCycle_iff y e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hzf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff z u e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  -- Now apply FIRST lift_opA at 0 (creates the digon at y2 0 = (0 : Fin (d + 1)).succ!)
  rcases lift_opA hxyz1 htr1 (0 : Fin (d + 1)) with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, _, hy2_sc, _, hz2_sc⟩
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 1 + 1))
  let x2 := t2 * ext0 x1 * t2
  let y2 := t2 * ext0 y1
  let z2 := ext0 z1 * t2
  let g2 := t2 g1.succ
  have hsc_x2 : ∀ a b : Fin (d + 1 + 1), x2.SameCycle a b ↔ (ext0 x1).SameCycle (t2 a) (t2 b) := by
    intro a b
    have hconj : x2 = t2 * ext0 x1 * t2⁻¹ := by simp [x2, t2]
    rw [hconj]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : (t2 * ext0 x1 * t2⁻¹) ^ n = t2 * (ext0 x1) ^ n * t2⁻¹ := conj_zpow
      rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
      have h2 := congrArg t2 hn
      have hti : t2⁻¹ a = t2 a := by simp [t2]
      rw [hti] at h2; simpa [t2] using h2
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 : (t2 * ext0 x1 * t2⁻¹) ^ n = t2 * (ext0 x1) ^ n * t2⁻¹ := conj_zpow
      rw [h1, Perm.mul_apply, Perm.mul_apply]
      have hti : t2⁻¹ a = t2 a := by simp [t2]
      rw [hti, hn]; simp [t2]
  have hoL_x2 : ∀ a : Fin (d + 1), oL x2 (t2 a.succ) = oL x1 a := by
    intro a
    have hcard : (orbSet x2 (t2 a.succ)).card = (orbSet (ext0 x1) a.succ).card := by
      refine Finset.card_bij (fun v _ => t2 v) ?_ ?_ ?_
      · intro v hv; rw [mem_orbSet] at hv ⊢; rw [hsc_x2] at hv; simpa [t2] using hv
      · intro v1 _ v2 _ hv; exact t2.injective hv
      · intro v hv; rw [mem_orbSet] at hv
        refine ⟨t2 v, ?_, by simp [t2]⟩
        rw [mem_orbSet, hsc_x2]; simpa [t2] using hv
    rw [oL, hcard, ← oL, ext0_oL_succ]
  have hx2_fix_y20 : oL x2 (y2 0) = 1 := by
    have hy20_eq : y2 0 = (0 : Fin (d + 1)).succ := by simp [y2, t2, ext0_zero]
    rw [hy20_eq]
    exact (oL_eq_one_iff x2 _).mpr (by simp [x2, t2, ext0_zero])
  have hfx2' : fullCycleType x2 =
      (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx2, hfx1']
    have hrep : Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 + {1} =
        Multiset.replicate (d + 1 + 1 - (b.card + c.card + 1)) 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [Multiset.cons_add, hrep]
  have hfy2' : fullCycleType y2 = 2 ::ₘ b := by
    rw [hfy1', hy0] at hfy2
    have h2 : fullCycleType y2 + {1} = (2 ::ₘ b) + {1} := by
      rw [hfy2]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz2' : fullCycleType z2 = (y0 - w + 2) ::ₘ c := by
    rw [hfz1', hz0'] at hfz2
    have h2 : fullCycleType z2 + {y0 - w + 1} = ((y0 - w + 2) ::ₘ c) + {y0 - w + 1} := by
      rw [hfz2, show y0 - w + 1 + 1 = y0 - w + 2 by omega]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have h0_y2 : y2.SameCycle 0 (0 : Fin (d + 1)).succ := ⟨1, by simp [y2, t2, ext0_zero]⟩
  have h0_z2 : z2.SameCycle (0 : Fin (d + 1)).succ 0 := ⟨1, by simp [z2, t2, ext0_zero]⟩
  have hy2_0' : oL y2 0 = 2 := by
    rw [oL_of_sameCycle h0_y2, (hy2_sc 0 (SameCycle.refl _ _)).1, hy0]
  have hz2_0' : oL z2 0 = y0 - w + 2 := by
    rw [← oL_of_sameCycle h0_z2, (hz2_sc 0 (SameCycle.refl _ _)).1, hz0']
  have hy2_face_lift : ∀ e : Fin (d + 1), x1.SameCycle g1 (y1 e) → x2.SameCycle g2 (y2 e.succ) := by
    intro e he
    rw [hsc_x2]
    have h1 : t2 g2 = g1.succ := by simp [g2, t2]
    have h2 : t2 (y2 e.succ) = (y1 e).succ := by simp [y2, t2, ext0_succ]
    rw [h1, h2, ext0_sameCycle_iff]; exact he
  have hyf2 : ∀ v : Fin (d + 1 + 1), ∃ e : Fin (d + 1 + 1), y2.SameCycle v e ∧ x2.SameCycle g2 (y2 e) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · rcases hyf1 0 with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, h0_y2.trans ((sameCycle_swap_zero_mul_iff y1 0 0 w0).mpr hw1), hy2_face_lift w0 hw2⟩
    · rcases hyf1 e with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff y1 0 e w0).mpr hw1, hy2_face_lift w0 hw2⟩
  have hzf2 : ∀ v : Fin (d + 1 + 1), ∃ e : Fin (d + 1 + 1), z2.SameCycle v e ∧ x2.SameCycle g2 (y2 e) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · rcases hzf1 0 with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, h0_z2.symm.trans ((sameCycle_mul_swap_zero_iff z1 0 0 w0).mpr hw1), hy2_face_lift w0 hw2⟩
    · rcases hzf1 e with ⟨w0, hw1, hw2⟩
      exact ⟨w0.succ, (sameCycle_mul_swap_zero_iff z1 0 e w0).mpr hw1, hy2_face_lift w0 hw2⟩
  rcases multiTree_opA_iter_digonAt (w - 2) (by omega : b.card + c.card + 1 ≤ d + 1 + 1)
    ⟨x2, y2, z2, g2, 0, 0, hxyz2, htr2, by rw [hoL_x2, hg1_oL], hfx2', hfy2', hfz2',
      hy2_0', hz2_0', hy2_0', hx2_fix_y20, SameCycle.refl _ _, hyf2, hzf2⟩ with
    ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
  have hdim : d + 1 + 1 + (w - 2) = d + w := by omega
  have hcard : (w ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hw_eq : 2 + (w - 2) = w := by omega
  have hy0_eq : y0 - w + 2 + (w - 2) = y0 := by omega
  rw [hw_eq] at hfyf hyuf
  rw [hy0_eq] at hfzf
  rw [← hcard] at hgfoL hfxf
  exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma multiTree_opA_iter_other_digon (r : ℕ) :
    ∀ {d k s1 s2 w : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u u0 : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      oL y u0 = w ∧ oL x (y u0) = 1 ∧ ¬ y.SameCycle u u0 ∧
      (∀ v : Fin d, ∃ e : Fin d, y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
      (∀ v : Fin d, ∃ e : Fin d, z.SameCycle v e ∧ x.SameCycle g (y e))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u u0 : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      oL y u0 = w ∧ oL x (y u0) = 1 ∧ ¬ y.SameCycle u u0 ∧
      (∀ v : Fin (d + r), ∃ e : Fin (d + r), y.SameCycle v e ∧ x.SameCycle g (y e)) ∧
      (∀ v : Fin (d + r), ∃ e : Fin (d + r), z.SameCycle v e ∧ x.SameCycle g (y e)) := by
  induction r with
  | zero =>
    intro d k s1 s2 w b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 w b c hk h
    rcases ih hk h with ⟨x, y, z, g, u, u0, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyu0, hxu0,
      hne_sc, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy_other1, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x1 := t * ext0 x * t
    let y1 := t * ext0 y
    let z1 := ext0 z * t
    let g1 := t g.succ
    have hsc_x1 : ∀ a b : Fin (d + r + 1), x1.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2; simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hoL_x1 : ∀ a : Fin (d + r), oL x1 (t a.succ) = oL x a := by
      intro a
      have hcard : (orbSet x1 (t a.succ)).card = (orbSet (ext0 x) a.succ).card := by
        refine Finset.card_bij (fun v _ => t v) ?_ ?_ ?_
        · intro v hv; rw [mem_orbSet] at hv ⊢; rw [hsc_x1] at hv; simpa [t] using hv
        · intro v1 _ v2 _ hv; exact t.injective hv
        · intro v hv; rw [mem_orbSet] at hv
          refine ⟨t v, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x1]; simpa [t] using hv
      rw [oL, hcard, ← oL, ext0_oL_succ]
    have hfx1' : fullCycleType x1 = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      rw [hfx1, hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy1
      have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
        rw [hfy1, show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz1
      have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
        rw [hfz1, show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h2
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x1.SameCycle g1 (y1 e.succ) := by
      intro e he
      rw [hsc_x1]
      have h1 : t g1 = g.succ := by simp [g1, t]
      have h2 : t (y1 e.succ) = (y e).succ := by simp [y1, t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y1.SameCycle 0 u.succ := ⟨1, by simp [y1, t, ext0_zero]⟩
    have h0_z : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
    have hx_u0_oL : oL x1 (y1 u0.succ) = 1 := by
      have hy1_eq : y1 u0.succ = t (y u0).succ := by simp [y1, ext0_succ]
      rw [hy1_eq, hoL_x1, hxu0]
    refine ⟨x1, y1, z1, g1, u.succ, u0.succ, hxyz1, htr1, by rw [hoL_x1, hgoL], hfx1', hfy1', hfz1',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega,
      by rw [(hy_other1 u0 hne_sc).1, hyu0], hx_u0_oL, (hy_other1 u0 hne_sc).2, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u e0).mpr he1), hy_face_lift e0 he2⟩
      · rcases hyf e with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, (sameCycle_swap_zero_mul_iff y u e e0).mpr he1, hy_face_lift e0 he2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u e0).mpr he1), hy_face_lift e0 he2⟩
      · rcases hzf e with ⟨e0, he1, he2⟩
        exact ⟨e0.succ, (sameCycle_mul_swap_zero_iff z u e e0).mpr he1, hy_face_lift e0 he2⟩

private lemma digonAt_preserve_attach_white {d m y0 w : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hL2 : 2 ≤ b.card + c.card) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTreeDigonAt d b ((y0 - m) ::ₘ c) w) :
    HasMultiTreeDigonAt (d + m) (m ::ₘ b) (y0 ::ₘ c) w := by
  rcases ht with ⟨x, y, z, g, ud, hxyz, htr, hgoL, hfx, hfy, hfz, hyud, hxud, hyf, hzf⟩
  have hL : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  rw [hL] at hfx hgoL
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + c.card := by rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL] at hfx1
    have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
    have h2 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1, hsub]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h2 : fullCycleType z1 + {y0 - m} = ((y0 - m + 1) ::ₘ c) + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz0' : oL z1 0 = y0 - m + 1 := by rw [hz0, hu_oL]
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hne_x : ¬ x.SameCycle (y u) (y ud) := fun h => by
    have := oL_of_sameCycle h; omega
  have hx1_ud : oL x1 (y1 ud.succ) = 1 := by
    have hy1ud : y1 ud.succ = (y ud).succ := ext0_succ y ud
    rw [hy1ud]
    have hna : ¬ (ext0 x).SameCycle (y u).succ (y ud).succ := fun h =>
      hne_x ((ext0_sameCycle_succ x _ _).mp h)
    have hnb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (y ud).succ := fun h =>
      ext0_not_sameCycle_zero x (y ud) h.symm
    rw [oL_mul_swap_other (ext0 x) hna hnb, ext0_oL_succ, hxud]
  have hy1_ud : oL y1 ud.succ = w := by rw [(hy_sc1 ud).1, hyud]
  have hy1_ne0 : ¬ y1.SameCycle 0 ud.succ := fun h => ext0_not_sameCycle_zero y ud h.symm
  have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hyf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (ext0_sameCycle_iff y e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩ (fun e => ?_) v
    rcases hzf e with ⟨w0, hw1, hw2⟩
    exact ⟨w0.succ, (sameCycle_swap_zero_mul_iff z u e w0).mpr hw1,
      by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w0)).mpr hw2⟩
  rcases multiTree_opA_iter_other_digon (m - 1) (by omega : b.card + c.card + 1 ≤ d + 1)
    ⟨x1, y1, z1, g1, 0, ud.succ, hxyz1, htr1, hg1_oL, hfx1', hfy1', hfz1', hy0, hz0',
      hy1_ud, hx1_ud, hy1_ne0, hyf1, hzf1⟩ with
    ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have hcard : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hm_eq : 1 + (m - 1) = m := by omega
  have hy0_eq : y0 - m + 1 + (m - 1) = y0 := by omega
  rw [hm_eq] at hfyf
  rw [hy0_eq] at hfzf
  rw [← hcard] at hgfoL hfxf
  exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma exists_other_orbit_of_count_ge2 {d k : ℕ} (p : Perm (Fin d)) (u0 : Fin d)
    (hcnt : 2 ≤ (fullCycleType p).count k) (hk : 0 < k) :
    ∃ u : Fin d, oL p u = k ∧ ¬ p.SameCycle u u0 := by
  by_contra hno
  push Not at hno
  have hsub : Finset.univ.filter (fun v : Fin d => oL p v = k) ⊆ orbSet p u0 := by
    intro v hv
    rw [Finset.mem_filter] at hv
    exact mem_orbSet.mpr (hno v hv.2).symm
  have hle := Finset.card_le_card hsub
  rw [← mul_count_fullCycleType p k] at hle
  by_cases hu0 : oL p u0 = k
  · change k * (fullCycleType p).count k ≤ oL p u0 at hle
    rw [hu0] at hle
    nlinarith
  · have hemp : Finset.univ.filter (fun v : Fin d => oL p v = k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [Finset.mem_filter] at hv
      have hsc := hno v hv.2
      exact hu0 (by rw [← oL_of_sameCycle hsc, hv.2])
    have h0 := mul_count_fullCycleType p k
    rw [hemp, Finset.card_empty] at h0
    nlinarith

private lemma digonAt_preserve_attach_black_other {d m x0 w : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmx : m < x0) (hw_in : w ∈ b) (hL2 : 2 ≤ b.card + c.card)
    (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTreeDigonAt d ((x0 - m) ::ₘ b) c w) :
    HasMultiTreeDigonAt (d + m) (x0 ::ₘ b) (m ::ₘ c) w := by
  rcases ht with ⟨x, y, z, g, ud, hxyz, htr, hgoL, hfx, hfy, hfz, hyud, hxud, hyf, hzf⟩
  have hL : ((x0 - m) ::ₘ b).card + c.card - 1 = b.card + c.card := by simp
  rw [hL] at hfx hgoL
  have hu_ex : ∃ u : Fin d, oL y u = x0 - m ∧ ¬ y.SameCycle u ud := by
    by_cases hxw : x0 - m = w
    · have hcnt : 2 ≤ (fullCycleType y).count (x0 - m) := by
        rw [hfy, Multiset.count_cons_self]
        have h1 : 1 ≤ b.count (x0 - m) := Multiset.count_pos.mpr (hxw ▸ hw_in)
        omega
      exact exists_other_orbit_of_count_ge2 y ud hcnt (by omega)
    · have hmem : x0 - m ∈ fullCycleType y := by rw [hfy]; exact Multiset.mem_cons_self _ _
      rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u, hu⟩
      exact ⟨u, hu, fun h => hxw (by rw [← hu, oL_of_sameCycle h, hyud])⟩
  rcases hu_ex with ⟨u0, hu0, hne_u0⟩
  rcases hyf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL y u = x0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hne_sc : ¬ y.SameCycle u ud := fun h => hne_u0 (hu_sc.trans h)
  have hxu_oL : oL x (y u) = b.card + c.card := by rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hy_sc0, hy_other1, hy_same1, hz_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap u.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hg1_sc_yu : x1.SameCycle g1 (y u).succ :=
    (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
  have hg1_oL : oL x1 g1 = b.card + c.card + 1 := by
    rw [oL_of_sameCycle hg1_sc_yu, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu_oL]
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL] at hfx1
    have hsub : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
    have h2 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1, hsub]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = (x0 - m + 1) ::ₘ b := by
    rw [hfy, hu_oL] at hfy1
    have h2 : fullCycleType y1 + {x0 - m} = ((x0 - m + 1) ::ₘ b) + {x0 - m} := by
      rw [hfy1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz, add_comm, Multiset.singleton_add]
  have hy0' : oL y1 0 = x0 - m + 1 := by rw [hy0, hu_oL]
  have hne_u_ud : ud ≠ u := fun h => hne_sc (h ▸ SameCycle.refl _ _)
  have hy1_ud_eq : y1 ud.succ = (y ud).succ := by
    have hne1 : ud.succ ≠ u.succ := fun h => hne_u_ud (Fin.succ_injective _ h)
    simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
  have hne_x : ¬ x.SameCycle (y u) (y ud) := fun h => by
    have := oL_of_sameCycle h; omega
  have hx1_ud : oL x1 (y1 ud.succ) = 1 := by
    rw [hy1_ud_eq]
    have hna : ¬ (ext0 x).SameCycle (y u).succ (y ud).succ := fun h =>
      hne_x ((ext0_sameCycle_succ x _ _).mp h)
    have hnb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (y ud).succ := fun h =>
      ext0_not_sameCycle_zero x (y ud) h.symm
    rw [oL_mul_swap_other (ext0 x) hna hnb, ext0_oL_succ, hxud]
  have hy1_ud_oL : oL y1 ud.succ = w := by rw [(hy_other1 ud hne_sc).1, hyud]
  have hy1_ud_ne : ¬ y1.SameCycle 0 ud.succ := fun h => (hy_other1 ud hne_sc).2 (hy_sc0.trans h)
  have h0_face : x1.SameCycle g1 (y1 0) := by
    have hy10 : y1 0 = (y u).succ := by
      change ext0 y (swap u.succ 0 0) = (y u).succ
      rw [swap_apply_right, ext0_succ]
    rw [hy10]; exact hg1_sc_yu
  have hyf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), y1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, h0_face⟩ (fun i => ?_) v
    rcases hyf i with ⟨e, he_sc, he_face⟩
    by_cases hiu : y.SameCycle u i
    · exact ⟨0, (hy_same1 i hiu).2.symm.trans hy_sc0, h0_face⟩
    · have hene : e ≠ u := fun h => hiu (h ▸ he_sc.symm)
      have hye : y1 e.succ = (y e).succ := by
        have hne1 : e.succ ≠ u.succ := fun h => hene (Fin.succ_injective _ h)
        simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
      refine ⟨e.succ, (sameCycle_mul_swap_zero_iff y u i e).mpr he_sc, ?_⟩
      rw [hye]; exact (sameCycle_mul_swap_zero_iff x (y u) g (y e)).mpr he_face
  have hzf1 : ∀ v : Fin (d + 1), ∃ e : Fin (d + 1), z1.SameCycle v e ∧ x1.SameCycle g1 (y1 e) := by
    intro v
    refine Fin.cases ⟨0, SameCycle.refl _ _, h0_face⟩ (fun i => ?_) v
    rcases hzf i with ⟨e, he_sc, he_face⟩
    by_cases heu : e = u
    · subst heu
      have hyu1 : y1 e.succ = 0 := by
        change ext0 y (swap e.succ 0 e.succ) = 0
        rw [swap_apply_left, ext0_zero]
      have h0sc : x1.SameCycle g1 0 := hg1_sc_yu.trans ⟨1, by simp [x1, ext0_zero]⟩
      refine ⟨e.succ, (hz_sc1 i).2 e |>.mpr he_sc, ?_⟩
      rw [hyu1]; exact h0sc
    · have hye : y1 e.succ = (y e).succ := by
        have hne1 : e.succ ≠ u.succ := fun h => heu (Fin.succ_injective _ h)
        simp [y1, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero _), ext0_succ]
      refine ⟨e.succ, (hz_sc1 i).2 e |>.mpr he_sc, ?_⟩
      rw [hye]; exact (sameCycle_mul_swap_zero_iff x (y u) g (y e)).mpr he_face
  rcases multiTree_opA_iter_other_digon (m - 1) (by omega : b.card + c.card + 1 ≤ d + 1)
    ⟨x1, y1, z1, g1, 0, ud.succ, hxyz1, htr1, hg1_oL, hfx1', hfy1', hfz1', hy0', hz0,
      hy1_ud_oL, hx1_ud, hy1_ud_ne, hyf1, hzf1⟩ with
    ⟨xf, yf, zf, gf, _, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, _, _, hyuf, hxuf, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have hcard : (x0 ::ₘ b).card + (m ::ₘ c).card - 1 = b.card + c.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hx0_eq : x0 - m + 1 + (m - 1) = x0 := by omega
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hx0_eq] at hfyf
  rw [hm_eq] at hfzf
  rw [← hcard] at hgfoL hfxf
  exact digonAt_cast hdim ⟨xf, yf, zf, gf, uf, hxyzf, htrf, hgfoL, hfxf, hfyf, hfzf, hyuf, hxuf, hyff, hzff⟩

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private lemma digonAt_min_le_gap {d w n : ℕ} {b_rem c : Multiset ℕ}
    (hn : b_rem.card + 1 + c.card = n) (hbr_ne : b_rem ≠ 0) (hc2 : 2 ≤ c.card)
    (hw2 : 2 ≤ w) (_hbr_pos : ∀ x ∈ b_rem, 0 < x) (_hc_pos : ∀ y ∈ c, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : c.sum = d) (hn_le : n ≤ d)
    (hg1 : ((w ::ₘ b_rem) + c).gcd = 1)
    {m : ℕ} (hm_b : ∀ x ∈ b_rem, m ≤ x) (hm_c : ∀ y ∈ c, m ≤ y) :
    n - 1 ≤ d - m := by
  have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
  have hsb : b_rem.card * m ≤ b_rem.sum := multiset_sum_ge_mul_card hm_b
  have hsc : c.card * m ≤ c.sum := multiset_sum_ge_mul_card hm_c
  by_cases hm1 : m ≤ 1
  · omega
  · by_cases hm2 : m = 2
    · subst hm2
      by_contra hlt
      have hdeq : d = n := by omega
      have hall2 : ∀ x ∈ (w ::ₘ b_rem) + c, 2 ∣ x := by
        intro x hx
        have hsum_all : ((w ::ₘ b_rem) + c).sum = 2 * d := by
          simp only [Multiset.sum_add, Multiset.sum_cons, hbsum, hcsum]; omega
        have hge2 : ∀ y ∈ (w ::ₘ b_rem) + c, 2 ≤ y := by
          intro y hy
          simp only [Multiset.mem_add, Multiset.mem_cons] at hy
          rcases hy with (rfl | h1) | h2
          · exact hw2
          · exact hm_b y h1
          · exact hm_c y h2
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hx
        have hx2 : 2 ≤ x := hge2 x hx
        have ht_ge : t.card * 2 ≤ t.sum :=
          multiset_sum_ge_mul_card (fun y hy => hge2 y (ht ▸ Multiset.mem_cons_of_mem hy))
        have htc : t.card + 1 = d := by
          have := congrArg Multiset.card ht
          simp only [Multiset.card_add, Multiset.card_cons] at this
          omega
        have hts : x + t.sum = 2 * d := by
          have := congrArg Multiset.sum ht
          rw [hsum_all, Multiset.sum_cons] at this
          exact this.symm
        have hx_eq : x = 2 := by omega
        rw [hx_eq]
      have hdvd : 2 ∣ ((w ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2
      rw [hg1] at hdvd; omega
    · by_cases hm3 : m = 3
      · subst hm3
        have hsum3 : (b_rem.card + c.card) * 3 ≤ b_rem.sum + c.sum := by rw [Nat.add_mul]; omega
        omega
      · have hm4 : 4 ≤ m := by omega
        have h2m_d : 2 * m ≤ d := by
          have := Nat.mul_le_mul_right m hc2; omega
        by_cases hn4 : n = 4
        · omega
        · have hn5 : 5 ≤ n := by omega
          have hsum_m : (n - 1) * m ≤ 2 * d - 2 := by
            have hbc : b_rem.card + c.card = n - 1 := by omega
            have h1 : (b_rem.card + c.card) * m ≤ b_rem.sum + c.sum := by rw [Nat.add_mul]; omega
            rw [hbc] at h1; omega
          have h4 : 4 ≤ (n - 3) * (m - 2) := by
            have := Nat.mul_le_mul (show 2 ≤ n - 3 by omega) (show 2 ≤ m - 2 by omega); omega
          have hexp : (n - 1) * m = (n - 3) * (m - 2) + 2 * (n - 3) + 2 * (m - 2) + 4 := by
            have hn1 : n - 1 = (n - 3) + 2 := by omega
            have hm1' : m = (m - 2) + 2 := by omega
            conv_lhs => rw [hn1, hm1']
            ring
          omega

private lemma digonAt_step_w2 {d n : ℕ} {b_rem c : Multiset ℕ}
    (hn : b_rem.card + 1 + c.card = n) (hbr_ne : b_rem ≠ 0) (hc2 : 2 ≤ c.card)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : c.sum = d) (hn_le : n ≤ d)
    (hg1 : ((2 ::ₘ b_rem) + c).gcd = 1) (hc3 : ∃ y ∈ c, 3 ≤ y) :
    (∃ v ∈ c, 2 < v ∧ (b_rem + ((v - 2) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - 2) ∨
    (∃ u ∈ b_rem, ∃ v ∈ c, u < v ∧ n - 1 ≤ d - u ∧
      ((2 ::ₘ b_rem.erase u) + ((v - u) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - u ∧
      ∃ y ∈ (v - u) ::ₘ c.erase v, 3 ≤ y) ∨
    (∃ u ∈ c, ∃ v ∈ b_rem, u < v ∧ n - 1 ≤ d - u ∧
      ((2 ::ₘ (v - u) ::ₘ b_rem.erase v) + c.erase u).gcd * (n - 2) ≤ d - u ∧
      ∃ y ∈ c.erase u, 3 ≤ y) := by
  have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_max_exists hc_ne with ⟨Mc, hMc_in, hMc_ge⟩
  have hMc3 : 3 ≤ Mc := by rcases hc3 with ⟨y, hy, hy3⟩; exact le_trans hy3 (hMc_ge y hy)
  set c_rest := c.erase Mc
  have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hMc_in
  have hcr_ne : c_rest ≠ 0 := Multiset.card_pos.mp (by omega)
  have hcr_sum : Mc + c_rest.sum = d := by
    have := congrArg Multiset.sum (Multiset.cons_erase hMc_in)
    rw [hcsum, Multiset.sum_cons] at this; exact this
  set g1 := (b_rem + ((Mc - 2) ::ₘ c_rest)).gcd
  by_cases hg1_ok : g1 * (n - 2) ≤ d - 2
  · exact Or.inl ⟨Mc, hMc_in, by omega, hg1_ok⟩
  · have hg1_ge2 : 2 ≤ g1 := by
      by_contra hlt
      have h1 : g1 ≤ 1 := by omega
      have h2 := Nat.mul_le_mul_right (n - 2) h1
      simp only [one_mul] at h2; omega
    have hg1_br : ∀ x ∈ b_rem, g1 ∣ x := fun x hx =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hg1_cr : ∀ y ∈ c_rest, g1 ∣ y := fun y hy =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
    have hg1_Mc2 : g1 ∣ (Mc - 2) :=
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd2 : ¬ g1 ∣ 2 := by
      intro hd2
      have hall : ∀ x ∈ (2 ::ₘ b_rem) + c, g1 ∣ x := by
        intro x hx
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with (rfl | h1) | h2
        · exact hd2
        · exact hg1_br x h1
        · by_cases hxM : x = Mc
          · rw [hxM]
            have hadd : Mc = (Mc - 2) + 2 := by omega
            rw [hadd]; exact Nat.dvd_add hg1_Mc2 hd2
          · exact hg1_cr x ((Multiset.mem_erase_of_ne hxM).mpr h2)
      have hgd : g1 ∣ ((2 ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at hgd
      have := Nat.eq_one_of_dvd_one hgd; omega
    have hg1_ge3 : 3 ≤ g1 := by
      by_contra hlt
      have h2 : g1 = 2 := by omega
      rw [h2] at hg1_ndvd2
      exact hg1_ndvd2 (dvd_refl 2)
    have hbr_ge : ∀ x ∈ b_rem, g1 ≤ x := fun x hx => dvd_le_of_pos (hbr_pos x hx) (hg1_br x hx)
    have hcr_ge : ∀ y ∈ c_rest, g1 ≤ y := fun y hy =>
      dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy)) (hg1_cr y hy)
    have hMc2_ge : g1 ≤ Mc - 2 := dvd_le_of_pos (by omega) hg1_Mc2
    rcases multiset_min_exists hbr_ne with ⟨mb, hmb_in, hmb_le⟩
    rcases multiset_max_exists hbr_ne with ⟨Mb, hMb_in, hMb_ge⟩
    rcases multiset_min_exists hcr_ne with ⟨mc, hmc_in, hmc_le⟩
    have hmc_in_c : mc ∈ c := Multiset.mem_of_mem_erase hmc_in
    have hcr_sum_ge : c_rest.card * g1 ≤ c_rest.sum := multiset_sum_ge_mul_card hcr_ge
    by_cases hbr1 : b_rem.card = 1
    · have hMb_eq : Mb = d - 2 := by
        rcases Multiset.card_eq_one.mp hbr1 with ⟨v, hv⟩
        rw [hv] at hMb_in hbsum
        simp at hMb_in hbsum; omega
      have hmc_lt : mc < Mb := by
        have := Multiset.le_sum_of_mem hmc_in
        omega
      have hMc_in_er : Mc ∈ c.erase mc := by
        by_cases hne : Mc = mc
        · have := hg1_cr mc hmc_in
          rw [← hne] at this
          have hadd : Mc = (Mc - 2) + 2 := by omega
          have hd2 : g1 ∣ 2 := (Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ this)
          exact absurd hd2 hg1_ndvd2
        · exact (Multiset.mem_erase_of_ne hne).mpr hMc_in
      set g2 := ((2 ::ₘ (Mb - mc) ::ₘ b_rem.erase Mb) + c.erase mc).gcd
      have hg2_dvd2 : g2 ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hg2_le2 : g2 ≤ 2 := Nat.le_of_dvd (by omega) hg2_dvd2
      have hcr_er_sum : mc + (c_rest.erase mc).sum = c_rest.sum := by
        have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
        simpa [Multiset.sum_cons] using this
      have hcr_er_ge : (c_rest.card - 1) * g1 ≤ (c_rest.erase mc).sum := by
        rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]
        exact multiset_sum_ge_mul_card (fun y hy => hcr_ge y (Multiset.mem_of_mem_erase hy))
      have hcr_er_3 : (c_rest.card - 1) * 3 ≤ (c_rest.erase mc).sum :=
        le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_er_ge
      have hbound : 2 * (n - 2) ≤ d - mc := by omega
      exact Or.inr (Or.inr ⟨mc, hmc_in_c, Mb, hMb_in, hmc_lt, by omega,
        le_trans (Nat.mul_le_mul_right _ hg2_le2) hbound, ⟨Mc, hMc_in_er, hMc3⟩⟩)
    · have hbr2 : 2 ≤ b_rem.card := by
        have := Multiset.card_pos.mpr hbr_ne; omega
      by_cases hmb_lt : mb < Mc
      · have hbe : mb + (b_rem.erase mb).sum = d - 2 := by
          have := congrArg Multiset.sum (Multiset.cons_erase hmb_in)
          rw [Multiset.sum_cons] at this; omega
        have hbr_er_3 : (b_rem.card - 1) * 3 ≤ (b_rem.erase mb).sum := by
          rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmb_in]
          exact multiset_sum_ge_mul_card (fun x hx => le_trans hg1_ge3 (hbr_ge x (Multiset.mem_of_mem_erase hx)))
        have hcr_3 : c_rest.card * 3 ≤ c_rest.sum :=
          le_trans (Nat.mul_le_mul_left _ hg1_ge3) hcr_sum_ge
        have hgap : n - 1 ≤ d - mb := by omega
        set g2 := ((2 ::ₘ b_rem.erase mb) + ((Mc - mb) ::ₘ c_rest)).gcd
        have hg2_dvd2 : g2 ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hg2_le2 : g2 ≤ 2 := Nat.le_of_dvd (by omega) hg2_dvd2
        have hg2_ok : g2 * (n - 2) ≤ d - mb := by
          by_cases hg2_1 : g2 ≤ 1
          · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1
            simp only [one_mul] at h1; omega
          · have hg2_eq : g2 = 2 := by omega
            have hcop : Nat.Coprime 2 g1 := by
              rw [Nat.coprime_two_left]
              by_contra hev
              rw [Nat.not_odd_iff_even] at hev
              rcases hev with ⟨k, hk⟩
              have hd2 : 2 ∣ g1 := ⟨k, by omega⟩
              have hall2 : ∀ x ∈ (2 ::ₘ b_rem) + c, 2 ∣ x := by
                intro x hx
                simp only [Multiset.mem_add, Multiset.mem_cons] at hx
                rcases hx with (rfl | h1) | h2
                · exact dvd_refl 2
                · exact dvd_trans hd2 (hg1_br x h1)
                · by_cases hxM : x = Mc
                  · rw [hxM]
                    have hadd : Mc = (Mc - 2) + 2 := by omega
                    rw [hadd]; exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                  · exact dvd_trans hd2 (hg1_cr x ((Multiset.mem_erase_of_ne hxM).mpr h2))
              have h2d : 2 ∣ ((2 ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2
              rw [hg1] at h2d; omega
            have h6_br : ∀ x ∈ b_rem.erase mb, 2 * g1 ≤ x := fun x hx =>
              dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx))))
                  (hg1_br x (Multiset.mem_of_mem_erase hx)))
            have h6_cr : ∀ y ∈ c_rest, 2 * g1 ≤ y := fun y hy =>
              dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy))))
                  (hg1_cr y hy))
            have hs1 : (b_rem.card - 1) * 6 ≤ (b_rem.erase mb).sum := by
              have h1 : (b_rem.card - 1) * (2 * g1) ≤ (b_rem.erase mb).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmb_in]; exact multiset_sum_ge_mul_card h6_br
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            have hs2 : c_rest.card * 6 ≤ c_rest.sum := by
              have h1 : c_rest.card * (2 * g1) ≤ c_rest.sum := multiset_sum_ge_mul_card h6_cr
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            rw [hg2_eq]; omega
        rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y0, hy0⟩
        exact Or.inr (Or.inl ⟨mb, hmb_in, Mc, hMc_in, hmb_lt, hgap, hg2_ok,
          ⟨y0, Multiset.mem_cons_of_mem hy0, le_trans hg1_ge3 (hcr_ge y0 hy0)⟩⟩)
      · have hMc_le_mb : Mc ≤ mb := by omega
        have hmc_lt_Mc : mc < Mc := by
          have hle := hMc_ge mc hmc_in_c
          by_contra hge
          have heq : mc = Mc := by omega
          have hd := hg1_cr mc hmc_in
          rw [heq] at hd
          have hadd : Mc = (Mc - 2) + 2 := by omega
          exact hg1_ndvd2 ((Nat.dvd_add_right hg1_Mc2).mp (hadd ▸ hd))
        have hmc_lt_Mb : mc < Mb := lt_of_lt_of_le hmc_lt_Mc (le_trans hMc_le_mb (hmb_le Mb hMb_in))
        have hMc_in_er : Mc ∈ c.erase mc := (Multiset.mem_erase_of_ne (by omega)).mpr hMc_in
        have hbe : Mb + (b_rem.erase Mb).sum = d - 2 := by
          have := congrArg Multiset.sum (Multiset.cons_erase hMb_in)
          rw [Multiset.sum_cons] at this; omega
        have hce : mc + (c_rest.erase mc).sum = c_rest.sum := by
          have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
          rw [Multiset.sum_cons] at this; exact this
        have hbr_er_3 : (b_rem.card - 1) * 3 ≤ (b_rem.erase Mb).sum := by
          rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hMb_in]
          exact multiset_sum_ge_mul_card (fun x hx => le_trans hg1_ge3 (hbr_ge x (Multiset.mem_of_mem_erase hx)))
        have hcr_er_3 : (c_rest.card - 1) * 3 ≤ (c_rest.erase mc).sum := by
          rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]
          exact multiset_sum_ge_mul_card (fun y hy => le_trans hg1_ge3 (hcr_ge y (Multiset.mem_of_mem_erase hy)))
        have hgap : n - 1 ≤ d - mc := by omega
        set g2 := ((2 ::ₘ (Mb - mc) ::ₘ b_rem.erase Mb) + c.erase mc).gcd
        have hg2_dvd2 : g2 ∣ 2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hg2_ok : g2 * (n - 2) ≤ d - mc := by
          by_cases hg2_1 : g2 ≤ 1
          · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1
            simp only [one_mul] at h1; omega
          · have hg2_eq : g2 = 2 := by have := Nat.le_of_dvd (by omega) hg2_dvd2; omega
            have hcop : Nat.Coprime 2 g1 := by
              rw [Nat.coprime_two_left]
              by_contra hev
              rw [Nat.not_odd_iff_even] at hev
              rcases hev with ⟨k, hk⟩
              have hd2 : 2 ∣ g1 := ⟨k, by omega⟩
              have hall2 : ∀ x ∈ (2 ::ₘ b_rem) + c, 2 ∣ x := by
                intro x hx
                simp only [Multiset.mem_add, Multiset.mem_cons] at hx
                rcases hx with (rfl | h1) | h2
                · exact dvd_refl 2
                · exact dvd_trans hd2 (hg1_br x h1)
                · by_cases hxM : x = Mc
                  · rw [hxM]
                    have hadd : Mc = (Mc - 2) + 2 := by omega
                    rw [hadd]; exact Nat.dvd_add (dvd_trans hd2 hg1_Mc2) (dvd_refl 2)
                  · exact dvd_trans hd2 (hg1_cr x ((Multiset.mem_erase_of_ne hxM).mpr h2))
              have h2d : 2 ∣ ((2 ::ₘ b_rem) + c).gcd := Multiset.dvd_gcd.mpr hall2
              rw [hg1] at h2d; omega
            have h6_br : ∀ x ∈ b_rem.erase Mb, 2 * g1 ≤ x := fun x hx =>
              dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)))))
                  (hg1_br x (Multiset.mem_of_mem_erase hx)))
            have h6_cr : ∀ y ∈ c_rest.erase mc, 2 * g1 ≤ y := fun y hy => by
              have hy_ermc : y ∈ c.erase mc := by
                rw [show c_rest = c.erase Mc from rfl, Multiset.erase_comm] at hy
                exact Multiset.mem_of_mem_erase hy
              exact dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy)))
                (hcop.mul_dvd_of_dvd_of_dvd
                  (hg2_eq ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy_ermc)))
                  (hg1_cr y (Multiset.mem_of_mem_erase hy)))
            have hs1 : (b_rem.card - 1) * 6 ≤ (b_rem.erase Mb).sum := by
              have h1 : (b_rem.card - 1) * (2 * g1) ≤ (b_rem.erase Mb).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hMb_in]; exact multiset_sum_ge_mul_card h6_br
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            have hs2 : (c_rest.card - 1) * 6 ≤ (c_rest.erase mc).sum := by
              have h1 : (c_rest.card - 1) * (2 * g1) ≤ (c_rest.erase mc).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]; exact multiset_sum_ge_mul_card h6_cr
              exact le_trans (Nat.mul_le_mul_left _ (by omega : 6 ≤ 2 * g1)) h1
            rw [hg2_eq]; omega
        exact Or.inr (Or.inr ⟨mc, hmc_in_c, Mb, hMb_in, hmc_lt_Mb, hgap, hg2_ok,
          ⟨Mc, hMc_in_er, hMc3⟩⟩)

private lemma digonAt_step_w3 {d w n : ℕ} {b_rem c : Multiset ℕ}
    (hn : b_rem.card + 1 + c.card = n) (hbr_ne : b_rem ≠ 0) (hc2 : 2 ≤ c.card)
    (hw3 : 3 ≤ w) (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hc_pos : ∀ y ∈ c, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : c.sum = d) (hn_le : n ≤ d)
    (hg1 : ((w ::ₘ b_rem) + c).gcd = 1) :
    (∃ v ∈ c, w < v ∧ (b_rem + ((v - w) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - w) ∨
    (∃ u ∈ b_rem, ∃ v ∈ c, u < v ∧ n - 1 ≤ d - u ∧
      ((w ::ₘ b_rem.erase u) + ((v - u) ::ₘ c.erase v)).gcd * (n - 2) ≤ d - u) ∨
    (∃ u ∈ c, ∃ v ∈ b_rem, u < v ∧ n - 1 ≤ d - u ∧
      ((w ::ₘ (v - u) ::ₘ b_rem.erase v) + c.erase u).gcd * (n - 2) ≤ d - u) := by
  have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_min_exists hbr_ne with ⟨mb, hmb_in, hmb_le⟩
  rcases multiset_max_exists hbr_ne with ⟨Mb, hMb_in, hMb_ge⟩
  rcases multiset_min_exists hc_ne with ⟨mc, hmc_in, hmc_le⟩
  rcases multiset_max_exists hc_ne with ⟨Mc, hMc_in, hMc_ge⟩
  by_cases hcase1 : mb ≤ mc ∧ mb < Mc
  · rcases hcase1 with ⟨hmb_mc, hmb_Mc⟩
    have hgap : n - 1 ≤ d - mb :=
      digonAt_min_le_gap hn hbr_ne hc2 (by omega) hbr_pos hc_pos hbsum hcsum hn_le hg1
        hmb_le (fun y hy => le_trans hmb_mc (hmc_le y hy))
    set g1 := ((w ::ₘ b_rem.erase mb) + ((Mc - mb) ::ₘ c.erase Mc)).gcd
    by_cases hg1_ok : g1 * (n - 2) ≤ d - mb
    · exact Or.inr (Or.inl ⟨mb, hmb_in, Mc, hMc_in, hmb_Mc, hgap, hg1_ok⟩)
    · have hg1_ge2 : 2 ≤ g1 := by
        by_contra hlt; have h1 : g1 ≤ 1 := by omega
        have h2 := Nat.mul_le_mul_right (n - 2) h1; simp only [one_mul] at h2; omega
      have hg1_w : g1 ∣ w :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hg1_br : ∀ x ∈ b_rem.erase mb, g1 ∣ x := fun x hx =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
      have hg1_cr : ∀ y ∈ c.erase Mc, g1 ∣ y := fun y hy =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy)))
      have hg1_diff : g1 ∣ (Mc - mb) :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      have hcr_ne : c.erase Mc ≠ 0 :=
        Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hMc_in, Nat.pred_eq_sub_one]; omega)
      rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y0, hy0_in⟩
      have hy0_c : y0 ∈ c := Multiset.mem_of_mem_erase hy0_in
      have hg1_ndvd_mb : ¬ g1 ∣ mb := by
        intro hdm
        have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g1 ∣ x := by
          intro x hx
          simp only [Multiset.mem_add, Multiset.mem_cons] at hx
          rcases hx with (rfl | h1) | h2
          · exact hg1_w
          · by_cases hxmb : x = mb
            · subst hxmb; exact hdm
            · exact hg1_br x ((Multiset.mem_erase_of_ne hxmb).mpr h1)
          · by_cases hxMc : x = Mc
            · rw [hxMc]
              have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
              rw [← hadd]; exact Nat.dvd_add hg1_diff hdm
            · exact hg1_cr x ((Multiset.mem_erase_of_ne hxMc).mpr h2)
        have hd := Multiset.dvd_gcd.mpr hall
        rw [hg1] at hd
        have := Nat.eq_one_of_dvd_one hd; omega
      have hmb_lt_y0 : mb < y0 := by
        have hle := le_trans hmb_mc (hmc_le y0 hy0_c)
        have hne : mb ≠ y0 := fun h => hg1_ndvd_mb (h ▸ hg1_cr y0 hy0_in)
        omega
      set g2 := ((w ::ₘ b_rem.erase mb) + ((y0 - mb) ::ₘ c.erase y0)).gcd
      have hg2_ok : g2 * (n - 2) ≤ d - mb := by
        by_cases hg2_1 : g2 ≤ 1
        · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1; simp only [one_mul] at h1; omega
        · have hg2_ge2 : 2 ≤ g2 := by omega
          have hMc_ne_y0 : Mc ≠ y0 := by
            intro heq
            have hdMc : g1 ∣ Mc := heq ▸ hg1_cr y0 hy0_in
            have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
            exact hg1_ndvd_mb ((Nat.dvd_add_right hg1_diff).mp (hadd.symm ▸ hdMc))
          have hMc_in_ery0 : Mc ∈ c.erase y0 := (Multiset.mem_erase_of_ne hMc_ne_y0).mpr hMc_in
          have hg2_Mc : g2 ∣ Mc :=
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hMc_in_ery0)))
          have hg2_w : g2 ∣ w :=
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
          have hg2_br : ∀ x ∈ b_rem.erase mb, g2 ∣ x := fun x hx =>
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hx)))
          have hg2_y0mb : g2 ∣ (y0 - mb) :=
            Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
          have hcop : Nat.Coprime g1 g2 := by
            rw [Nat.coprime_iff_gcd_eq_one]
            set p := Nat.gcd g1 g2
            have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
            have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
            have hpMc : p ∣ Mc := dvd_trans hp2 hg2_Mc
            have hpdiff : p ∣ (Mc - mb) := dvd_trans hp1 hg1_diff
            have hpmb : p ∣ mb := by
              have hadd : (Mc - mb) + mb = Mc := Nat.sub_add_cancel (by omega)
              exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMc)
            have hall : ∀ x ∈ (w ::ₘ b_rem) + c, p ∣ x := by
              intro x hx
              simp only [Multiset.mem_add, Multiset.mem_cons] at hx
              rcases hx with (rfl | h1) | h2
              · exact dvd_trans hp1 hg1_w
              · by_cases hxmb : x = mb
                · subst hxmb; exact hpmb
                · exact dvd_trans hp1 (hg1_br x ((Multiset.mem_erase_of_ne hxmb).mpr h1))
              · by_cases hxMc : x = Mc
                · subst hxMc; exact hpMc
                · exact dvd_trans hp1 (hg1_cr x ((Multiset.mem_erase_of_ne hxMc).mpr h2))
            have hd := Multiset.dvd_gcd.mpr hall
            rw [hg1] at hd
            exact Nat.eq_one_of_dvd_one hd
          have hw_ge : g1 * g2 ≤ w :=
            dvd_le_of_pos (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
          have hbr_ge : ∀ x ∈ b_rem.erase mb, g1 * g2 ≤ x := fun x hx =>
            dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx))
              (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx) (hg2_br x hx))
          have hcr2_ge : ∀ y ∈ (c.erase Mc).erase y0, g1 * g2 ≤ y := fun y hy => by
            have hy1 : y ∈ c.erase Mc := Multiset.mem_of_mem_erase hy
            have hy2 : y ∈ c.erase y0 := by
              rw [Multiset.erase_comm] at hy
              exact Multiset.mem_of_mem_erase hy
            exact dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy1))
              (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy1)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hy2)))))
          have hs_b : (b_rem.card - 1) * (g1 * g2) ≤ (b_rem.erase mb).sum := by
            rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmb_in]; exact multiset_sum_ge_mul_card hbr_ge
          have hs_c : (c.card - 2) * (g1 * g2) ≤ ((c.erase Mc).erase y0).sum := by
            have hc2_eq : ((c.erase Mc).erase y0).card = c.card - 2 := by
              rw [Multiset.card_erase_of_mem hy0_in, Multiset.card_erase_of_mem hMc_in,
                Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
            rw [← hc2_eq]; exact multiset_sum_ge_mul_card hcr2_ge
          have hb_sum_eq : mb + (b_rem.erase mb).sum = d - w := by
            have := congrArg Multiset.sum (Multiset.cons_erase hmb_in)
            rw [Multiset.sum_cons] at this; omega
          have hc_sum_eq : Mc + y0 + ((c.erase Mc).erase y0).sum = d := by
            have h1 := congrArg Multiset.sum (Multiset.cons_erase hMc_in)
            have h2 := congrArg Multiset.sum (Multiset.cons_erase hy0_in)
            rw [hcsum, Multiset.sum_cons] at h1
            rw [Multiset.sum_cons] at h2
            omega
          have hMc_ge_g2 : g2 ≤ Mc := dvd_le_of_pos (hc_pos Mc hMc_in) hg2_Mc
          have hy0mb_ge_g2 : g2 ≤ y0 - mb := dvd_le_of_pos (by omega) hg2_y0mb
          have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
          have h2g2_le : 2 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_ge2
          have hsb2 : (b_rem.card - 1) * (2 * g2) ≤ (b_rem.erase mb).sum :=
            le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_b
          have hsc2 : (c.card - 2) * (2 * g2) ≤ ((c.erase Mc).erase y0).sum :=
            le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_c
          have hside_b : b_rem.card * (2 * g2) ≤ d - mb := by
            have h1 : b_rem.card * (2 * g2) = (b_rem.card - 1) * (2 * g2) + 2 * g2 := by
              conv_lhs => rw [show b_rem.card = (b_rem.card - 1) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            omega
          have hside_c : (c.card - 1) * (2 * g2) ≤ d - mb := by
            have h1 : (c.card - 1) * (2 * g2) = (c.card - 2) * (2 * g2) + 2 * g2 := by
              conv_lhs => rw [show c.card - 1 = (c.card - 2) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            omega
          have hsum_sides : (n - 2) * (2 * g2) ≤ 2 * (d - mb) := by
            have hcard_eq : b_rem.card + (c.card - 1) = n - 2 := by omega
            rw [← hcard_eq, Nat.add_mul]; omega
          have hmul_eq : 2 * (g2 * (n - 2)) = (n - 2) * (2 * g2) := by ring
          omega
      exact Or.inr (Or.inl ⟨mb, hmb_in, y0, hy0_c, hmb_lt_y0, hgap, hg2_ok⟩)
  · by_cases hmc_Mb : mc < Mb
    · have hmc_mb : mc ≤ mb := by
        have := hmc_le Mc hMc_in
        by_contra hlt; push Not at hlt
        omega
      have hgap : n - 1 ≤ d - mc :=
        digonAt_min_le_gap hn hbr_ne hc2 (by omega) hbr_pos hc_pos hbsum hcsum hn_le hg1
          (fun x hx => le_trans hmc_mb (hmb_le x hx)) hmc_le
      set g1 := ((w ::ₘ (Mb - mc) ::ₘ b_rem.erase Mb) + c.erase mc).gcd
      by_cases hg1_ok : g1 * (n - 2) ≤ d - mc
      · exact Or.inr (Or.inr ⟨mc, hmc_in, Mb, hMb_in, hmc_Mb, hgap, hg1_ok⟩)
      · have hg1_ge2 : 2 ≤ g1 := by
          by_contra hlt; have h1 : g1 ≤ 1 := by omega
          have h2 := Nat.mul_le_mul_right (n - 2) h1; simp only [one_mul] at h2; omega
        have hg1_w : g1 ∣ w :=
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        have hg1_diff : g1 ∣ (Mb - mc) :=
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
        have hg1_br : ∀ x ∈ b_rem.erase Mb, g1 ∣ x := fun x hx =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))))
        have hg1_cr : ∀ y ∈ c.erase mc, g1 ∣ y := fun y hy =>
          Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
        have hg1_ndvd_mc : ¬ g1 ∣ mc := by
          intro hdm
          have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g1 ∣ x := by
            intro x hx
            simp only [Multiset.mem_add, Multiset.mem_cons] at hx
            rcases hx with (rfl | h1) | h2
            · exact hg1_w
            · by_cases hxMb : x = Mb
              · rw [hxMb]
                have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                rw [← hadd]; exact Nat.dvd_add hg1_diff hdm
              · exact hg1_br x ((Multiset.mem_erase_of_ne hxMb).mpr h1)
            · by_cases hxmc : x = mc
              · subst hxmc; exact hdm
              · exact hg1_cr x ((Multiset.mem_erase_of_ne hxmc).mpr h2)
          have hd := Multiset.dvd_gcd.mpr hall
          rw [hg1] at hd
          have := Nat.eq_one_of_dvd_one hd; omega
        by_cases hbr1 : b_rem.card = 1
        · have hb_single : b_rem = {Mb} := by
            rcases Multiset.card_eq_one.mp hbr1 with ⟨v, hv⟩
            rw [hv] at hMb_in; simp at hMb_in; subst hMb_in; exact hv
          have hMb_sum : w + Mb = d := by rw [hb_single, Multiset.sum_singleton] at hbsum; exact hbsum
          have hn_eq : n = c.card + 2 := by omega
          have hcer_ne : c.erase mc ≠ 0 :=
            Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hmc_in, Nat.pred_eq_sub_one]; omega)
          have hcer_sum : (c.erase mc).sum = d - mc := by
            have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
            rw [hcsum, Multiset.sum_cons] at this; omega
          have hcer_ge : ∀ y ∈ c.erase mc, g1 ≤ y := fun y hy =>
            dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy)) (hg1_cr y hy)
          have hcer_sum_ge : (c.card - 1) * g1 ≤ (c.erase mc).sum := by
            rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]; exact multiset_sum_ge_mul_card hcer_ge
          have hcer_dvd : g1 ∣ (c.erase mc).sum :=
            Multiset.dvd_sum (fun y hy => hg1_cr y hy)
          have hcer_sum_eq : (c.erase mc).sum = g1 * (c.card - 1) := by
            rcases hcer_dvd with ⟨q, hq⟩
            have hq_ge : c.card - 1 ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hcer_sum_ge) (by omega)
            have hq_lt : q < c.card := by
              have : g1 * q < g1 * c.card := by
                have hnc : n - 2 = c.card := by omega
                rw [← hq, hcer_sum, ← hnc]
                exact Nat.lt_of_not_le hg1_ok
              exact Nat.lt_of_mul_lt_mul_left this
            have hq_eq : q = c.card - 1 := by omega
            rw [hq, hq_eq]
          have hall_g1 : ∀ y ∈ c.erase mc, y = g1 := by
            intro y hy
            obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hy
            have hy_ge : g1 ≤ y := hcer_ge y hy
            have ht_ge : t.card * g1 ≤ t.sum :=
              multiset_sum_ge_mul_card (fun z hz => hcer_ge z (ht ▸ Multiset.mem_cons_of_mem hz))
            have htc : t.card + 1 = c.card - 1 := by
              have := congrArg Multiset.card ht
              rw [Multiset.card_erase_of_mem hmc_in, Multiset.card_cons, Nat.pred_eq_sub_one] at this; omega
            have hts : y + t.sum = g1 * (c.card - 1) := by
              have := congrArg Multiset.sum ht
              rw [hcer_sum_eq, Multiset.sum_cons] at this; exact this.symm
            have hmul : g1 * (c.card - 1) = g1 + t.card * g1 := by
              rw [← htc, mul_add, mul_one]; ring
            omega
          have hw_ge_g1 : g1 ≤ w := dvd_le_of_pos (by omega) hg1_w
          have hdiff_ge_g1 : g1 ≤ Mb - mc := dvd_le_of_pos (by omega) hg1_diff
          have hc3 : 3 ≤ c.card := by
            have hsum_w : w + (Mb - mc) = g1 * (c.card - 1) := by omega
            have : g1 * 2 ≤ g1 * (c.card - 1) := by omega
            have : 2 ≤ c.card - 1 := Nat.le_of_mul_le_mul_left this (by omega)
            omega
          rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨y0, hy0_in⟩
          have hy0_eq : y0 = g1 := hall_g1 y0 hy0_in
          have hy0_c : y0 ∈ c := Multiset.mem_of_mem_erase hy0_in
          have hy0_lt_Mb : y0 < Mb := by have := hc_pos mc hmc_in; omega
          have hgap_y0 : n - 1 ≤ d - y0 := by
            have hmc_pos : 1 ≤ mc := hc_pos mc hmc_in
            by_cases hg1_2 : g1 = 2
            · have hw4 : 4 ≤ w := by
                rcases hg1_w with ⟨k, hk⟩; rw [hg1_2] at hk; omega
              have hsum_w : w + (Mb - mc) = 2 * (c.card - 1) := by rw [← hg1_2]; omega
              have hc4 : 4 ≤ c.card := by omega
              omega
            · have hg1_3 : 3 ≤ g1 := by omega
              have h1 : g1 * (c.card - 1) = g1 + g1 * (c.card - 2) := by
                conv_lhs => rw [show c.card - 1 = 1 + (c.card - 2) by omega]
                rw [mul_add, mul_one]
              have h2 : 3 * (c.card - 2) ≤ g1 * (c.card - 2) := Nat.mul_le_mul_right _ hg1_3
              omega
          set g2 := ((w ::ₘ (Mb - y0) ::ₘ b_rem.erase Mb) + c.erase y0).gcd
          have hg2_eq1 : g2 = 1 := by
            have hcer2_ne : (c.erase mc).erase y0 ≠ 0 :=
              Multiset.card_pos.mp (by
                rw [Multiset.card_erase_of_mem hy0_in, Multiset.card_erase_of_mem hmc_in,
                  Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega)
            rcases Multiset.exists_mem_of_ne_zero hcer2_ne with ⟨z0, hz0_in⟩
            have hz0_cer : z0 ∈ c.erase mc := Multiset.mem_of_mem_erase hz0_in
            have hz0_eq : z0 = g1 := hall_g1 z0 hz0_cer
            have hz0_ery0 : z0 ∈ c.erase y0 := by
              rw [Multiset.erase_comm] at hz0_in; exact Multiset.mem_of_mem_erase hz0_in
            have hg2_dvd_g1 : g2 ∣ g1 := by
              rw [← hz0_eq]
              exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz0_ery0))
            have hmc_ne_y0 : mc ≠ y0 := fun h => hg1_ndvd_mc (by rw [h, hy0_eq])
            have hmc_ery0 : mc ∈ c.erase y0 := (Multiset.mem_erase_of_ne hmc_ne_y0).mpr hmc_in
            have hg2_mc : g2 ∣ mc := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hmc_ery0))
            have hg2_Mb : g2 ∣ Mb := by
              have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
              rw [← hadd]; exact Nat.dvd_add (dvd_trans hg2_dvd_g1 hg1_diff) hg2_mc
            have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g2 ∣ x := by
              intro x hx
              rw [hb_single] at hx
              simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at hx
              rcases hx with (rfl | rfl) | h2
              · exact dvd_trans hg2_dvd_g1 hg1_w
              · exact hg2_Mb
              · by_cases hxmc : x = mc
                · subst hxmc; exact hg2_mc
                · exact dvd_trans hg2_dvd_g1 (hg1_cr x ((Multiset.mem_erase_of_ne hxmc).mpr h2))
            have hd := Multiset.dvd_gcd.mpr hall
            rw [hg1] at hd
            exact Nat.eq_one_of_dvd_one hd
          have hg2_ok : g2 * (n - 2) ≤ d - y0 := by rw [hg2_eq1, one_mul]; omega
          exact Or.inr (Or.inr ⟨y0, hy0_c, Mb, hMb_in, hy0_lt_Mb, hgap_y0, hg2_ok⟩)
        · have hbr2 : 2 ≤ b_rem.card := by have := Multiset.card_pos.mpr hbr_ne; omega
          have hber_ne : b_rem.erase Mb ≠ 0 :=
            Multiset.card_pos.mp (by rw [Multiset.card_erase_of_mem hMb_in, Nat.pred_eq_sub_one]; omega)
          rcases Multiset.exists_mem_of_ne_zero hber_ne with ⟨x0, hx0_in⟩
          have hx0_br : x0 ∈ b_rem := Multiset.mem_of_mem_erase hx0_in
          have hmc_lt_x0 : mc < x0 := by
            have hle := le_trans hmc_mb (hmb_le x0 hx0_br)
            have hne : mc ≠ x0 := fun h => hg1_ndvd_mc (h ▸ hg1_br x0 hx0_in)
            omega
          set g2 := ((w ::ₘ (x0 - mc) ::ₘ b_rem.erase x0) + c.erase mc).gcd
          have hg2_ok : g2 * (n - 2) ≤ d - mc := by
            by_cases hg2_1 : g2 ≤ 1
            · have h1 := Nat.mul_le_mul_right (n - 2) hg2_1; simp only [one_mul] at h1; omega
            · have hg2_ge2 : 2 ≤ g2 := by omega
              have hMb_ne_x0 : Mb ≠ x0 := by
                intro heq
                have hdMb : g1 ∣ Mb := heq ▸ hg1_br x0 hx0_in
                have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                exact hg1_ndvd_mc ((Nat.dvd_add_right hg1_diff).mp (hadd.symm ▸ hdMb))
              have hMb_erx0 : Mb ∈ b_rem.erase x0 := (Multiset.mem_erase_of_ne hMb_ne_x0).mpr hMb_in
              have hg2_w : g2 ∣ w :=
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              have hg2_diff : g2 ∣ (x0 - mc) :=
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))))
              have hg2_Mb : g2 ∣ Mb :=
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hMb_erx0))))
              have hg2_cr : ∀ y ∈ c.erase mc, g2 ∣ y := fun y hy =>
                Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
              have hcop : Nat.Coprime g1 g2 := by
                rw [Nat.coprime_iff_gcd_eq_one]
                set p := Nat.gcd g1 g2
                have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
                have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
                have hpMb : p ∣ Mb := dvd_trans hp2 hg2_Mb
                have hpdiff : p ∣ (Mb - mc) := dvd_trans hp1 hg1_diff
                have hpmc : p ∣ mc := by
                  have hadd : (Mb - mc) + mc = Mb := Nat.sub_add_cancel (by omega)
                  exact (Nat.dvd_add_right hpdiff).mp (hadd.symm ▸ hpMb)
                have hall : ∀ x ∈ (w ::ₘ b_rem) + c, p ∣ x := by
                  intro x hx
                  simp only [Multiset.mem_add, Multiset.mem_cons] at hx
                  rcases hx with (rfl | h1) | h2
                  · exact dvd_trans hp1 hg1_w
                  · by_cases hxMb : x = Mb
                    · subst hxMb; exact hpMb
                    · exact dvd_trans hp1 (hg1_br x ((Multiset.mem_erase_of_ne hxMb).mpr h1))
                  · by_cases hxmc : x = mc
                    · subst hxmc; exact hpmc
                    · exact dvd_trans hp1 (hg1_cr x ((Multiset.mem_erase_of_ne hxmc).mpr h2))
                have hd := Multiset.dvd_gcd.mpr hall
                rw [hg1] at hd
                exact Nat.eq_one_of_dvd_one hd
              have hw_ge : g1 * g2 ≤ w :=
                dvd_le_of_pos (by omega) (hcop.mul_dvd_of_dvd_of_dvd hg1_w hg2_w)
              have hbr2_ge : ∀ x ∈ (b_rem.erase Mb).erase x0, g1 * g2 ≤ x := fun x hx => by
                have hx1 : x ∈ b_rem.erase Mb := Multiset.mem_of_mem_erase hx
                have hx2 : x ∈ b_rem.erase x0 := by
                  rw [Multiset.erase_comm] at hx; exact Multiset.mem_of_mem_erase hx
                exact dvd_le_of_pos (hbr_pos x (Multiset.mem_of_mem_erase hx1))
                  (hcop.mul_dvd_of_dvd_of_dvd (hg1_br x hx1)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx2))))))
              have hcr_ge : ∀ y ∈ c.erase mc, g1 * g2 ≤ y := fun y hy =>
                dvd_le_of_pos (hc_pos y (Multiset.mem_of_mem_erase hy))
                  (hcop.mul_dvd_of_dvd_of_dvd (hg1_cr y hy) (hg2_cr y hy))
              have hs_b : (b_rem.card - 2) * (g1 * g2) ≤ ((b_rem.erase Mb).erase x0).sum := by
                have hb2_eq : ((b_rem.erase Mb).erase x0).card = b_rem.card - 2 := by
                  rw [Multiset.card_erase_of_mem hx0_in, Multiset.card_erase_of_mem hMb_in,
                    Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
                rw [← hb2_eq]; exact multiset_sum_ge_mul_card hbr2_ge
              have hs_c : (c.card - 1) * (g1 * g2) ≤ (c.erase mc).sum := by
                rw [← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem hmc_in]; exact multiset_sum_ge_mul_card hcr_ge
              have hb_sum_eq : Mb + x0 + ((b_rem.erase Mb).erase x0).sum = d - w := by
                have h1 := congrArg Multiset.sum (Multiset.cons_erase hMb_in)
                have h2 := congrArg Multiset.sum (Multiset.cons_erase hx0_in)
                rw [Multiset.sum_cons] at h1 h2; omega
              have hc_sum_eq : mc + (c.erase mc).sum = d := by
                have := congrArg Multiset.sum (Multiset.cons_erase hmc_in)
                rw [hcsum, Multiset.sum_cons] at this; exact this
              have hMb_ge_g2 : g2 ≤ Mb := dvd_le_of_pos (hbr_pos Mb hMb_in) hg2_Mb
              have hx0mc_ge_g2 : g2 ≤ x0 - mc := dvd_le_of_pos (by omega) hg2_diff
              have h2g2_le : 2 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_ge2
              have hsb2 : (b_rem.card - 2) * (2 * g2) ≤ ((b_rem.erase Mb).erase x0).sum :=
                le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_b
              have hsc2 : (c.card - 1) * (2 * g2) ≤ (c.erase mc).sum :=
                le_trans (Nat.mul_le_mul_left _ h2g2_le) hs_c
              have hside_b : b_rem.card * (2 * g2) ≤ d - mc := by
                have h1 : b_rem.card * (2 * g2) = (b_rem.card - 2) * (2 * g2) + 2 * g2 + 2 * g2 := by
                  conv_lhs => rw [show b_rem.card = (b_rem.card - 2) + 1 + 1 by omega]
                  rw [Nat.add_mul, Nat.add_mul, one_mul]
                omega
              have hside_c : (c.card - 1) * (2 * g2) ≤ d - mc := by omega
              have hsum_sides : (n - 2) * (2 * g2) ≤ 2 * (d - mc) := by
                have hcard_eq : b_rem.card + (c.card - 1) = n - 2 := by omega
                rw [← hcard_eq, Nat.add_mul]; omega
              have hmul_eq : 2 * (g2 * (n - 2)) = (n - 2) * (2 * g2) := by ring
              omega
          exact Or.inr (Or.inr ⟨mc, hmc_in, x0, hx0_br, hmc_lt_x0, hgap, hg2_ok⟩)
    · exfalso
      have hMb_le_mc : Mb ≤ mc := by omega
      have hmb_le_Mb : mb ≤ Mb := hmb_le Mb hMb_in
      have hmc_le_Mc : mc ≤ Mc := hmc_le Mc hMc_in
      have hMc_le_mb : Mc ≤ mb := by omega
      have hall_br : ∀ x ∈ b_rem, x = mb := fun x hx => by
        have := hmb_le x hx; have := hMb_ge x hx; omega
      have hall_c : ∀ y ∈ c, y = mb := fun y hy => by
        have := hmc_le y hy; have := hMc_ge y hy; omega
      have hbr_sum : b_rem.sum = mb * b_rem.card := by
        have h1 : b_rem = Multiset.replicate b_rem.card mb := Multiset.eq_replicate.mpr ⟨rfl, hall_br⟩
        conv_lhs => rw [h1]; simp [mul_comm]
      have hc_sum : c.sum = mb * c.card := by
        have h1 : c = Multiset.replicate c.card mb := Multiset.eq_replicate.mpr ⟨rfl, hall_c⟩
        conv_lhs => rw [h1]; simp [mul_comm]
      have hmb_dvd_w : mb ∣ w := by
        have hsub : w = mb * (c.card - b_rem.card) := by
          rw [Nat.mul_sub_left_distrib]; omega
        exact ⟨c.card - b_rem.card, hsub⟩
      have hall_dvd : ∀ x ∈ (w ::ₘ b_rem) + c, mb ∣ x := by
        intro x hx
        simp only [Multiset.mem_add, Multiset.mem_cons] at hx
        rcases hx with (rfl | h1) | h2
        · exact hmb_dvd_w
        · rw [hall_br x h1]
        · rw [hall_c x h2]
      have hmb_dvd1 : mb ∣ 1 := by rw [← hg1]; exact Multiset.dvd_gcd.mpr hall_dvd
      have hmb_eq1 : mb = 1 := Nat.eq_one_of_dvd_one hmb_dvd1
      have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
      rw [hmb_eq1, one_mul] at hc_sum
      omega

private lemma universal_multiTree_digonAt :
    ∀ (n : ℕ) {d w : ℕ} {b_rem c : Multiset ℕ},
    b_rem.card + 1 + c.card = n → c ≠ 0 → 2 ≤ w →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c, 0 < y) →
    w + b_rem.sum = d → c.sum = d → n ≤ d →
    ((w ::ₘ b_rem) + c).gcd * (n - 1) ≤ d →
    (3 ≤ w ∨ (∃ y ∈ c, 3 ≤ y) ∨ n = 2) →
    HasMultiTreeDigonAt d (w ::ₘ b_rem) c w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d w b_rem c hn hc0 hw2 hbr_pos hc_pos hbsum hcsum hn_le hgd hcond
    have hbc_ne : (w ::ₘ b_rem) + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
    have hbc_pos : ∀ x ∈ (w ::ₘ b_rem) + c, 0 < x := fun x hx => by
      simp only [Multiset.mem_add, Multiset.mem_cons] at hx
      rcases hx with (rfl | h1) | h2
      · omega
      · exact hbr_pos x h1
      · exact hc_pos x h2
    set g := ((w ::ₘ b_rem) + c).gcd
    have hg_pos : 0 < g := multiset_gcd_pos hbc_ne hbc_pos
    by_cases hg2 : 2 ≤ g
    · have hgw : g ∣ w := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
      have hgb : ∀ x ∈ w ::ₘ b_rem, g ∣ x := fun x hx =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
      have hgc : ∀ y ∈ c, g ∣ y := fun y hy =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy))
      have hdb := multiset_div_gcd hg_pos hgb
      have hdc := multiset_div_gcd hg_pos hgc
      have hdg : g ∣ d := by
        rw [← hcsum]; exact ⟨(c.map (· / g)).sum, by rw [← hdc.2, mul_comm]⟩
      set b' := (w ::ₘ b_rem).map (· / g)
      set c' := c.map (· / g)
      set d' := d / g
      have hb'sum : b'.sum = d' := by
        apply Nat.eq_of_mul_eq_mul_right hg_pos
        rw [hdb.2, Multiset.sum_cons, hbsum, Nat.div_mul_cancel hdg]
      have hc'sum : c'.sum = d' := by
        apply Nat.eq_of_mul_eq_mul_right hg_pos
        rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
      have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hxpos : 0 < x := by
          rcases Multiset.mem_cons.mp hx with rfl | h1
          · omega
          · exact hbr_pos x h1
        exact Nat.div_pos (Nat.le_of_dvd hxpos (hgb x hx)) hg_pos
      have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact Nat.div_pos (Nat.le_of_dvd (hc_pos x hx) (hgc x hx)) hg_pos
      have hgd' : (b' + c').gcd * (b'.card + c'.card - 1) ≤ d' := by
        have hgcd1 : (b' + c').gcd = 1 := by
          apply Nat.eq_one_of_dvd_one
          have hall : ∀ x ∈ (w ::ₘ b_rem) + c, g * (b' + c').gcd ∣ x := by
            intro x hx
            have hgx : g ∣ x := Multiset.gcd_dvd hx
            have hx_in : x / g ∈ b' + c' := by
              rcases Multiset.mem_add.mp hx with h | h
              · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
              · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
            have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
            rwa [Nat.mul_div_cancel' hgx] at h3
          have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hall)
          have hle1 : (b' + c').gcd ≤ 1 :=
            Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
          have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c']) (fun y hy => by
            rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
          have : (b' + c').gcd = 1 := by omega
          rw [this]
        rw [hgcd1, one_mul]
        have hcard_eq : b'.card + c'.card = n := by simp [b', c']; omega
        rw [hcard_eq]
        have : g * (n - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
        exact Nat.le_of_mul_le_mul_left this hg_pos
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hdg) hg_pos
      have hmt := universal_multiTree (b'.card + c'.card) rfl (by simp [b']) (by simp [c', hc0])
        hb'pos hc'pos hb'sum hc'sum hgd'
      have hw'_mem : w / g ∈ b' := Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _)
      have hinf := multiTree_inflate_digonAt hd'_pos hg2 hw'_mem hmt
      rw [hdb.1, hdc.1, Nat.mul_div_cancel' hgw] at hinf
      exact digonAt_cast (Nat.div_mul_cancel hdg) hinf
    · have hg1 : ((w ::ₘ b_rem) + c).gcd = 1 := by omega
      by_cases hbr0 : b_rem = 0
      · subst hbr0
        have hw_eq : w = d := by simpa using hbsum
        subst hw_eq
        have hcard_c : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · exfalso
          rcases Multiset.card_eq_one.mp hc1 with ⟨y, hy⟩
          rw [hy, Multiset.sum_singleton] at hcsum
          subst y
          have hdvd : w ∣ ((w ::ₘ (0 : Multiset ℕ)) + {w}).gcd := by
            apply Multiset.dvd_gcd.mpr
            intro x hx; simp at hx; rw [hx]
          rw [hy] at hg1
          rw [hg1] at hdvd
          have := Nat.eq_one_of_dvd_one hdvd; omega
        · have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
          have hex_y2 : ∃ y0 ∈ c, 2 ≤ y0 := by
            by_contra hall1
            push Not at hall1
            have h1 : ∀ y ∈ c, y = 1 := fun y hy => by have := hc_pos y hy; have := hall1 y hy; omega
            have hcs : c.sum = c.card := by
              have hrep : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, h1⟩
              conv_lhs => rw [hrep]; simp
            omega
          rcases hex_y2 with ⟨y0, hy0_in, hy0_2⟩
          set c_er := c.erase y0
          have hc1_sum : ((y0 - 1) ::ₘ c_er).sum = w - 1 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hy0_in)
            rw [hcsum, Multiset.sum_cons] at this
            simp only [Multiset.sum_cons, c_er]; omega
          have hc1_card : ((y0 - 1) ::ₘ c_er).card = c.card := by
            simp only [Multiset.card_cons, c_er, Multiset.card_erase_of_mem hy0_in, Nat.pred_eq_sub_one]; omega
          have hmt := universal_multiTree (1 + c.card) (by simp [hc1_card])
            (d := w - 1) (b := {w - 1}) (c := (y0 - 1) ::ₘ c_er)
            (by simp) (by simp)
            (fun x hx => by simp at hx; omega)
            (fun y hy => by
              rcases Multiset.mem_cons.mp hy with rfl | h1
              · omega
              · exact hc_pos y (Multiset.mem_of_mem_erase h1))
            (by simp) hc1_sum
            (by
              have hcard_mt : ({w - 1} : Multiset ℕ).card + ((y0 - 1) ::ₘ c_er).card - 1 = c.card := by
                rw [Multiset.card_singleton, hc1_card]; omega
              rw [hcard_mt]
              set g' := (({w - 1} : Multiset ℕ) + ((y0 - 1) ::ₘ c_er)).gcd
              have hge : ∀ y ∈ (y0 - 1) ::ₘ c_er, g' ≤ y := fun y hy => by
                have hypos : 0 < y := by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1)
                exact dvd_le_of_pos hypos (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
              have hsm := multiset_sum_ge_mul_card hge
              rw [hc1_card, hc1_sum, mul_comm] at hsm
              exact hsm)
          rcases hmt with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
          have hy0_mem_z : y0 - 1 ∈ fullCycleType z := by rw [hfz]; simp
          rcases exists_mem_oL_of_mem_fullCycleType hy0_mem_z with ⟨u, hzu⟩
          have hyu : oL y u = w - 1 := by
            have hm : oL y u ∈ fullCycleType y := oL_mem_fullCycleType y u
            rw [hfy, Multiset.mem_singleton] at hm; exact hm
          rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, _, _, _⟩
          let t := swap u.succ (0 : Fin (w - 1 + 1))
          let x1 := t * ext0 x * t
          let y1 := t * ext0 y
          let z1 := ext0 z * t
          have hsc_x1 : ∀ a b : Fin (w - 1), x1.SameCycle (t a.succ) (t b.succ) ↔ x.SameCycle a b := by
            intro a b
            rw [show x1 = t * ext0 x * t⁻¹ from by simp [x1, t]]
            constructor
            · intro hs
              have h1 : (ext0 x).SameCycle a.succ b.succ := by
                rcases hs with ⟨m, hm⟩; refine ⟨m, ?_⟩
                rw [conj_zpow] at hm; have := congrArg t hm; simpa [t] using this
              exact (ext0_sameCycle_succ x a b).mp h1
            · intro hs
              rcases (ext0_sameCycle_succ x a b).mpr hs with ⟨m, hm⟩
              exact ⟨m, by rw [conj_zpow]; simp [t, hm]⟩
          have hoL_x1 : ∀ a : Fin (w - 1), oL x1 (t a.succ) = oL x a := by
            intro a
            have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
            have horb : orbSet x1 (t a.succ) = (orbSet (ext0 x) a.succ).image t := by
              ext v; simp only [mem_orbSet, Finset.mem_image]
              constructor
              · intro hv; refine ⟨t v, ?_, by simp [t]⟩
                rcases hv with ⟨m, hm⟩; refine ⟨m, ?_⟩
                rw [hconj, conj_zpow] at hm; have := congrArg t hm; simpa [t] using this
              · rintro ⟨v0, hv0, rfl⟩; rcases hv0 with ⟨m, hm⟩
                exact ⟨m, by rw [hconj, conj_zpow]; simp [t, hm]⟩
            rw [oL, horb, Finset.card_image_of_injective _ t.injective]
            exact ext0_oL_succ x a
          have hy1_0 : y1 0 = u.succ := by simp [y1, t, ext0_zero]
          have hx1_fix : x1 (y1 0) = y1 0 := by rw [hy1_0]; simp [x1, t, ext0_zero]
          have hfx1' : fullCycleType x1 =
              (({w} : Multiset ℕ).card + c.card - 1) ::ₘ
                Multiset.replicate (w - 1 + 1 - (({w} : Multiset ℕ).card + c.card - 1)) 1 := by
            have hc_eq : ({w - 1} : Multiset ℕ).card + ((y0 - 1) ::ₘ c_er).card - 1 = c.card := by
              rw [Multiset.card_singleton, hc1_card]; omega
            have hc_eq2 : ({w} : Multiset ℕ).card + c.card - 1 = c.card := by simp
            rw [hfx1, hfx, hc_eq, hc_eq2]
            have hrep : Multiset.replicate (w - 1 - c.card) 1 + {1} =
                Multiset.replicate (w - 1 + 1 - c.card) 1 := by
              rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
            rw [Multiset.cons_add, hrep]
          have hfy1' : fullCycleType y1 = {w} := by
            rw [hfy, hyu] at hfy1
            have h2 : fullCycleType y1 + {w - 1} = {w} + {w - 1} := by
              rw [hfy1, (by omega : w - 1 + 1 = w)]; exact add_comm _ _
            exact add_right_cancel h2
          have hfz1' : fullCycleType z1 = c := by
            rw [hfz, hzu] at hfz1
            have h2 : fullCycleType z1 + {y0 - 1} = (y0 ::ₘ c_er) + {y0 - 1} := by
              rw [hfz1, (by omega : y0 - 1 + 1 = y0)]
              simp only [← Multiset.singleton_add]; abel
            have h3 := add_right_cancel h2
            rw [h3]; exact Multiset.cons_erase hy0_in
          have hy1_oL0 : oL y1 0 = w := by
            have hm : oL y1 0 ∈ fullCycleType y1 := oL_mem_fullCycleType y1 0
            rw [hfy1', Multiset.mem_singleton] at hm; exact hm
          have hres : HasMultiTreeDigonAt (w - 1 + 1) {w} c w := by
            refine ⟨x1, y1, z1, t gf.succ, 0, hxyz1, htr1, ?_, hfx1', hfy1', hfz1', hy1_oL0,
              (oL_eq_one_iff x1 (y1 0)).mpr hx1_fix, ?_, ?_⟩
            · rw [hoL_x1, hgoL]
              simp only [Multiset.card_singleton, hc1_card]
            · intro v
              rcases hyf u with ⟨e, _, he_face⟩
              refine ⟨e.succ, ?_, ?_⟩
              · have hall_y : ∀ a b : Fin (w - 1 + 1), y1.SameCycle a b := by
                  intro a b
                  have hcard_orb : (orbSet y1 a).card = w - 1 + 1 := by
                    have := oL_mem_fullCycleType y1 a
                    rw [hfy1', Multiset.mem_singleton] at this
                    show oL y1 a = w - 1 + 1; omega
                  have huniv : orbSet y1 a = Finset.univ :=
                    Finset.eq_univ_of_card _ (by rw [hcard_orb, Fintype.card_fin])
                  have hb_mem : b ∈ orbSet y1 a := by rw [huniv]; exact Finset.mem_univ b
                  exact mem_orbSet.mp hb_mem
                exact hall_y v e.succ
              · have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
            · intro v
              refine Fin.cases ?_ (fun i => ?_) v
              · rcases hzf u with ⟨e, he_sc, he_face⟩
                refine ⟨e.succ, ?_, ?_⟩
                · have hu0 : z1.SameCycle u.succ 0 := ⟨1, by simp [z1, t, ext0_zero]⟩
                  exact hu0.symm.trans ((sameCycle_mul_swap_zero_iff z u u e).mpr he_sc)
                · have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                  rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
              · rcases hzf i with ⟨e, he_sc, he_face⟩
                refine ⟨e.succ, (sameCycle_mul_swap_zero_iff z u i e).mpr he_sc, ?_⟩
                have hye : y1 e.succ = t (y e).succ := by simp [y1, ext0_succ]
                rw [hye]; exact (hsc_x1 gf (y e)).mpr he_face
          exact digonAt_cast (by omega) hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨y0, hy0⟩
          rw [hy0, Multiset.sum_singleton] at hcsum
          subst y0
          have hw_lt : w < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr0 with ⟨x0, hx0⟩
            have := Multiset.le_sum_of_mem hx0
            have := hbr_pos x0 hx0; omega
          have hmt := universal_multiTree (b_rem.card + 1) (by simp)
            (d := d - w) (b := b_rem) (c := {d - w})
            hbr0 (by simp) hbr_pos (fun y hy => by simp at hy; omega) (by omega) (by simp)
            (by
              have hcard_mt : b_rem.card + ({d - w} : Multiset ℕ).card - 1 = b_rem.card := by simp
              rw [hcard_mt]
              set g' := (b_rem + {d - w}).gcd
              have hge : ∀ x ∈ b_rem, g' ≤ x := fun x hx =>
                dvd_le_of_pos (hbr_pos x hx) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
              have hsm := multiset_sum_ge_mul_card hge
              rw [mul_comm] at hsm; omega)
          have hbr_le_dw : b_rem.card + (0 : Multiset ℕ).card ≤ d - w := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rem) (fun x hx => hbr_pos x hx)
            simp at this ⊢; omega
          have hres := multiTree_attach_white_creates_digon (d := d - w) (w := w) (y0 := d)
            (b := b_rem) (c := 0) hw2 hw_lt hbr_le_dw hmt
          rw [hy0]
          exact digonAt_cast (by omega) hres
        · have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
          have hbr_c : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr0
          have hn4 : 4 ≤ n := by omega
          by_cases hw3 : 3 ≤ w
          · rcases digonAt_step_w3 hn hbr0 hc2 hw3 hbr_pos hc_pos hbsum hcsum hn_le hg1 with
              ⟨v, hv_in, hw_lt_v, hgd_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next⟩
            · set c_er := c.erase v
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_sum : ((v - w) ::ₘ c_er).sum = d - w := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this
                simp only [Multiset.sum_cons, c_er]; omega
              have hmt := universal_multiTree (n - 1) (by simp [hcer_card]; omega)
                (d := d - w) (b := b_rem) (c := (v - w) ::ₘ c_er)
                hbr0 (by simp) hbr_pos
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                (by omega) hcer_sum
                (by
                  have hcard_eq : b_rem.card + ((v - w) ::ₘ c_er).card - 1 = n - 2 := by
                    simp [hcer_card]; omega
                  rw [hcard_eq]; exact hgd_next)
              have hk_le_dw : b_rem.card + c_er.card ≤ d - w := by
                have hg'_pos : 0 < (b_rem + ((v - w) ::ₘ c_er)).gcd :=
                  multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · exact hbr_pos z h
                    · rcases Multiset.mem_cons.mp h with rfl | h1
                      · omega
                      · exact hc_pos z (Multiset.mem_of_mem_erase h1))
                have h1 := Nat.mul_le_mul_right (n - 2) (show 1 ≤ _ from hg'_pos)
                rw [one_mul] at h1; omega
              have hres := multiTree_attach_white_creates_digon (d := d - w) (w := w) (y0 := v)
                (b := b_rem) (c := c_er) hw2 hw_lt_v hk_le_dw hmt
              have hv_le_d : v ≤ d := hcsum ▸ Multiset.le_sum_of_mem hv_in
              have hcast := digonAt_cast (by omega : d - w + w = d) hres
              rw [Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase u
              set c_er := c.erase v
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hber_sum : w + b_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [Multiset.sum_cons] at this; dsimp only [b_er]; omega
              have hcer_sum : ((v - u) ::ₘ c_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this
                simp only [Multiset.sum_cons, c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := w) (b_rem := b_er) (c := (v - u) ::ₘ c_er)
                (by simp [hber_card, hcer_card]; omega) (by simp) hw2
                (fun x hx => hbr_pos x (Multiset.mem_of_mem_erase hx))
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inl hw3)
              have hatt := digonAt_preserve_attach_white (d := d - u) (m := u) (y0 := v) (w := w)
                (b := w ::ₘ b_er) (c := c_er) (hbr_pos u hu_in) hu_lt_v
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := by
                have := Multiset.le_sum_of_mem hu_in; omega
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap u w b_er, Multiset.cons_erase hu_in, Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase v
              set c_er := c.erase u
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_ne : c_er ≠ 0 := Multiset.card_pos.mp (by omega)
              have hber_sum : w + ((v - u) ::ₘ b_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [Multiset.sum_cons] at this; simp only [Multiset.sum_cons, b_er]; omega
              have hcer_sum : c_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := w) (b_rem := (v - u) ::ₘ b_er) (c := c_er)
                (by simp [hber_card, hcer_card]; omega) hcer_ne hw2
                (fun x hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | h1
                  · omega
                  · exact hbr_pos x (Multiset.mem_of_mem_erase h1))
                (fun y hy => hc_pos y (Multiset.mem_of_mem_erase hy))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inl hw3)
              have hsw : w ::ₘ (v - u) ::ₘ b_er = (v - u) ::ₘ w ::ₘ b_er := Multiset.cons_swap _ _ _
              rw [hsw] at hsub
              have hatt := digonAt_preserve_attach_black_other (d := d - u) (m := u) (x0 := v) (w := w)
                (b := w ::ₘ b_er) (c := c_er) (hc_pos u hu_in) hu_lt_v (Multiset.mem_cons_self _ _)
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := hcsum ▸ Multiset.le_sum_of_mem hu_in
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap v w b_er, Multiset.cons_erase hv_in, Multiset.cons_erase hu_in] at hcast
              exact hcast
          · have hw_eq2 : w = 2 := by omega
            subst hw_eq2
            have hc3 : ∃ y ∈ c, 3 ≤ y := by
              rcases hcond with h | h | h
              · omega
              · exact h
              · omega
            rcases digonAt_step_w2 hn hbr0 hc2 hbr_pos hc_pos hbsum hcsum hn_le hg1 hc3 with
              ⟨v, hv_in, hw_lt_v, hgd_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next, hc3_next⟩ |
              ⟨u, hu_in, v, hv_in, hu_lt_v, hgap, hgd_next, hc3_next⟩
            · set c_er := c.erase v
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_sum : ((v - 2) ::ₘ c_er).sum = d - 2 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this; simp only [Multiset.sum_cons, c_er]; omega
              have hmt := universal_multiTree (n - 1) (by simp [hcer_card]; omega)
                (d := d - 2) (b := b_rem) (c := (v - 2) ::ₘ c_er)
                hbr0 (by simp) hbr_pos
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                (by omega) hcer_sum
                (by
                  have hcard_eq : b_rem.card + ((v - 2) ::ₘ c_er).card - 1 = n - 2 := by
                    simp [hcer_card]; omega
                  rw [hcard_eq]; exact hgd_next)
              have hk_le_dw : b_rem.card + c_er.card ≤ d - 2 := by
                have hg'_pos : 0 < (b_rem + ((v - 2) ::ₘ c_er)).gcd :=
                  multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · exact hbr_pos z h
                    · rcases Multiset.mem_cons.mp h with rfl | h1
                      · omega
                      · exact hc_pos z (Multiset.mem_of_mem_erase h1))
                have h1 := Nat.mul_le_mul_right (n - 2) (show 1 ≤ _ from hg'_pos)
                rw [one_mul] at h1; omega
              have hres := multiTree_attach_white_creates_digon (d := d - 2) (w := 2) (y0 := v)
                (b := b_rem) (c := c_er) (by omega) hw_lt_v hk_le_dw hmt
              have hv_le_d : v ≤ d := hcsum ▸ Multiset.le_sum_of_mem hv_in
              have hcast := digonAt_cast (by omega : d - 2 + 2 = d) hres
              rw [Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase u
              set c_er := c.erase v
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hv_in
              have hber_sum : 2 + b_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [Multiset.sum_cons] at this; dsimp only [b_er]; omega
              have hcer_sum : ((v - u) ::ₘ c_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [hcsum, Multiset.sum_cons] at this; simp only [Multiset.sum_cons, c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := 2) (b_rem := b_er) (c := (v - u) ::ₘ c_er)
                (by simp [hber_card, hcer_card]; omega) (by simp) (by omega)
                (fun x hx => hbr_pos x (Multiset.mem_of_mem_erase hx))
                (fun y hy => by
                  rcases Multiset.mem_cons.mp hy with rfl | h1
                  · omega
                  · exact hc_pos y (Multiset.mem_of_mem_erase h1))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inr (Or.inl hc3_next))
              have hatt := digonAt_preserve_attach_white (d := d - u) (m := u) (y0 := v) (w := 2)
                (b := 2 ::ₘ b_er) (c := c_er) (hbr_pos u hu_in) hu_lt_v
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := by have := Multiset.le_sum_of_mem hu_in; omega
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap u 2 b_er, Multiset.cons_erase hu_in, Multiset.cons_erase hv_in] at hcast
              exact hcast
            · set b_er := b_rem.erase v
              set c_er := c.erase u
              have hber_card : b_er.card = b_rem.card - 1 := Multiset.card_erase_of_mem hv_in
              have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hu_in
              have hcer_ne : c_er ≠ 0 := Multiset.card_pos.mp (by omega)
              have hber_sum : 2 + ((v - u) ::ₘ b_er).sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hv_in)
                rw [Multiset.sum_cons] at this; simp only [Multiset.sum_cons, b_er]; omega
              have hcer_sum : c_er.sum = d - u := by
                have := congrArg Multiset.sum (Multiset.cons_erase hu_in)
                rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hsub := ih (n - 1) (by omega) (d := d - u) (w := 2) (b_rem := (v - u) ::ₘ b_er) (c := c_er)
                (by simp [hber_card, hcer_card]; omega) hcer_ne (by omega)
                (fun x hx => by
                  rcases Multiset.mem_cons.mp hx with rfl | h1
                  · omega
                  · exact hbr_pos x (Multiset.mem_of_mem_erase h1))
                (fun y hy => hc_pos y (Multiset.mem_of_mem_erase hy))
                hber_sum hcer_sum hgap
                (by rw [show n - 1 - 1 = n - 2 by omega]; exact hgd_next) (Or.inr (Or.inl hc3_next))
              have hsw : 2 ::ₘ (v - u) ::ₘ b_er = (v - u) ::ₘ 2 ::ₘ b_er := Multiset.cons_swap _ _ _
              rw [hsw] at hsub
              have hatt := digonAt_preserve_attach_black_other (d := d - u) (m := u) (x0 := v) (w := 2)
                (b := 2 ::ₘ b_er) (c := c_er) (hc_pos u hu_in) hu_lt_v (Multiset.mem_cons_self _ _)
                (by simp [hber_card, hcer_card]; omega) (by simp [hber_card, hcer_card]; omega) hsub
              have hu_le_d : u ≤ d := hcsum ▸ Multiset.le_sum_of_mem hu_in
              have hcast := digonAt_cast (by omega : d - u + u = d) hatt
              rw [Multiset.cons_swap v 2 b_er, Multiset.cons_erase hv_in, Multiset.cons_erase hu_in] at hcast
              exact hcast

/-! ### Section 4B: Double-Star Lift (`digonAt_to_p_doubleStar`) and `b, c ⊆ {1, 3}` Gadgets (`HasP3LeafQ`) -/

private lemma opA_iter_p2_at (r : ℕ) :
    ∀ {d q s s1 s2 : ℕ} {b c : Multiset ℕ},
    (∃ (x y z : Perm (Fin d)) (u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧ oL x (y u) = 2) →
    ∃ (x y z : Perm (Fin (d + r))) (u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = 2 ::ₘ q ::ₘ Multiset.replicate (s + r) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧ oL x (y u) = 2 := by
  induction r with
  | zero => intro d q s s1 s2 b c h; simpa using h
  | succ r ih =>
    intro d q s s1 s2 b c h
    rcases ih h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hxu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x1 := t * ext0 x * t
    let y1 := t * ext0 y
    let z1 := ext0 z * t
    have hfx1' : fullCycleType x1 = 2 ::ₘ q ::ₘ Multiset.replicate (s + (r + 1)) 1 := by
      rw [hfx1, hfx, ← add_assoc, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    have hfy1' : fullCycleType y1 = (s1 + (r + 1)) ::ₘ b := by
      have h1 := hfy1
      rw [hyu, hfy] at h1
      have h2 : fullCycleType y1 + {s1 + r} = ((s1 + (r + 1)) ::ₘ b) + {s1 + r} := by
        rw [h1]; simp only [← Multiset.singleton_add, add_assoc]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = (s2 + (r + 1)) ::ₘ c := by
      have h1 := hfz1
      rw [hzu, hfz] at h1
      have h2 : fullCycleType z1 + {s2 + r} = ((s2 + (r + 1)) ::ₘ c) + {s2 + r} := by
        rw [h1]; simp only [← Multiset.singleton_add, add_assoc]; abel
      exact add_right_cancel h2
    have hyu' : oL y1 u.succ = s1 + (r + 1) := by
      have := (hy_sc u (SameCycle.refl y u)).1; rw [hyu] at this; omega
    have hzu' : oL z1 u.succ = s2 + (r + 1) := by
      have := (hz_sc u (SameCycle.refl z u)).1; rw [hzu] at this; omega
    have hxu' : oL x1 (y1 u.succ) = 2 := by
      have hy1_eq : y1 u.succ = t (y u).succ := by simp [y1, ext0_succ]
      rw [hy1_eq]
      have hconj : x1 = t * ext0 x * t⁻¹ := by simp [x1, t]
      have horb : orbSet x1 (t (y u).succ) = (orbSet (ext0 x) (y u).succ).image t := by
        ext v; simp only [mem_orbSet, Finset.mem_image]
        constructor
        · intro hv; refine ⟨t v, ?_, by simp [t]⟩
          rcases hv with ⟨n, hn⟩; refine ⟨n, ?_⟩
          rw [hconj, conj_zpow] at hn; have := congrArg t hn; simpa [t] using this
        · rintro ⟨w, hw, rfl⟩; rcases hw with ⟨n, hn⟩
          exact ⟨n, by rw [hconj, conj_zpow]; simp [t, hn]⟩
      rw [oL, horb, Finset.card_image_of_injective _ t.injective]
      change oL (ext0 x) (y u).succ = 2
      rw [ext0_oL_succ, hxu]
    exact ⟨x1, y1, z1, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hyu', hzu', hxu'⟩

private lemma opW_iter_p_at (k : ℕ) :
    ∀ {d p q s s1 s2 : ℕ} {b c : Multiset ℕ},
    (∃ (x y z : Perm (Fin d)) (u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧ oL x (y u) = p) →
    ∃ (x y z : Perm (Fin (d + k))) (u : Fin (d + k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (p + k) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (s1 + k) ::ₘ b ∧ fullCycleType z = Multiset.replicate k 1 + (s2 ::ₘ c) ∧
      oL y u = s1 + k ∧ oL z u = s2 ∧ oL x (y u) = p + k := by
  induction k with
  | zero => intro d p q s s1 s2 b c h; simpa using h
  | succ k ih =>
    intro d p q s s1 s2 b c h
    rcases ih h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hxu⟩
    rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, _, _, _, _, _⟩
    let t := swap u.succ (0 : Fin (d + k + 1))
    let ty := swap (y u).succ (0 : Fin (d + k + 1))
    let x1 := ext0 x * ty
    let y1 := ext0 y * t
    let z1 := ext0 z
    have hfx1' : fullCycleType x1 = (p + (k + 1)) ::ₘ q ::ₘ Multiset.replicate s 1 := by
      have h1 := hfx1; rw [hxu, hfx] at h1
      have h2 : fullCycleType x1 + {p + k} = ((p + (k + 1)) ::ₘ q ::ₘ Multiset.replicate s 1) + {p + k} := by
        rw [h1]; simp only [← Multiset.singleton_add, add_assoc]; abel
      exact add_right_cancel h2
    have hfy1' : fullCycleType y1 = (s1 + (k + 1)) ::ₘ b := by
      have h1 := hfy1; rw [hyu, hfy] at h1
      have h2 : fullCycleType y1 + {s1 + k} = ((s1 + (k + 1)) ::ₘ b) + {s1 + k} := by
        rw [h1]; simp only [← Multiset.singleton_add, add_assoc]; abel
      exact add_right_cancel h2
    have hfz1' : fullCycleType z1 = Multiset.replicate (k + 1) 1 + (s2 ::ₘ c) := by
      rw [hfz1, hfz, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    have hyu' : oL y1 u.succ = s1 + (k + 1) := by
      have hsc : y1.SameCycle u.succ 0 := ⟨1, by simp [y1, t, ext0_zero]⟩
      rw [oL_of_sameCycle hsc, hy0, hyu]; omega
    have hzu' : oL z1 u.succ = s2 := by rw [ext0_oL_succ, hzu]
    have hxu' : oL x1 (y1 u.succ) = p + (k + 1) := by
      have hy1_u : y1 u.succ = 0 := by simp [y1, t, ext0_zero]
      have hsc : x1.SameCycle (y u).succ 0 := ⟨1, by simp [x1, ty, ext0_zero]⟩
      rw [hy1_u, ← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
        ext0_oL_succ, ext0_oL_zero, hxu]; omega
    exact ⟨x1, y1, z1, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hyu', hzu', hxu'⟩

private lemma opB_iter_p_at (k : ℕ) :
    ∀ {d p q s s1 s2 : ℕ} {b c : Multiset ℕ},
    (∃ (x y z : Perm (Fin d)) (u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧ oL x (y u) = p) →
    ∃ (x y z : Perm (Fin (d + k))) (u : Fin (d + k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (p + k) ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = Multiset.replicate k 1 + (s1 ::ₘ b) ∧ fullCycleType z = (s2 + k) ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 + k ∧ oL x (y u) = p + k := by
  induction k with
  | zero => intro d p q s s1 s2 b c h; simpa using h
  | succ k ih =>
    intro d p q s s1 s2 b c h
    rcases ih h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hxu⟩
    rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hz0, _, _, _, _⟩
    let t := swap u.succ (0 : Fin (d + k + 1))
    let ty := swap (y u).succ (0 : Fin (d + k + 1))
    let x1 := ext0 x * ty
    let y1 := ext0 y
    let z1 := t * ext0 z
    have hfx1' : fullCycleType x1 = (p + (k + 1)) ::ₘ q ::ₘ Multiset.replicate s 1 := by
      have h1 := hfx1; rw [hxu, hfx] at h1
      have h2 : fullCycleType x1 + {p + k} = ((p + (k + 1)) ::ₘ q ::ₘ Multiset.replicate s 1) + {p + k} := by
        rw [h1]; simp only [← Multiset.singleton_add, add_assoc]; abel
      exact add_right_cancel h2
    have hfy1' : fullCycleType y1 = Multiset.replicate (k + 1) 1 + (s1 ::ₘ b) := by
      rw [hfy1, hfy, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    have hfz1' : fullCycleType z1 = (s2 + (k + 1)) ::ₘ c := by
      have h1 := hfz1; rw [hzu, hfz] at h1
      have h2 : fullCycleType z1 + {s2 + k} = ((s2 + (k + 1)) ::ₘ c) + {s2 + k} := by
        rw [h1]; simp only [← Multiset.singleton_add, add_assoc]; abel
      exact add_right_cancel h2
    have hyu' : oL y1 u.succ = s1 := by rw [ext0_oL_succ, hyu]
    have hzu' : oL z1 u.succ = s2 + (k + 1) := by
      have hsc : z1.SameCycle 0 u.succ := ⟨1, by simp [z1, t, ext0_zero]⟩
      rw [← oL_of_sameCycle hsc, hz0, hzu]; omega
    have hxu' : oL x1 (y1 u.succ) = p + (k + 1) := by
      rw [show y1 u.succ = (y u).succ from ext0_succ y u]
      rw [oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
        ext0_oL_succ, ext0_oL_zero, hxu]; omega
    exact ⟨x1, y1, z1, u.succ, hxyz1, htr1, hfx1', hfy1', hfz1', hyu', hzu', hxu'⟩

private lemma digonAt_to_p_doubleStar {d m w k1 k2 : ℕ} {b_rem c : Multiset ℕ}
    (hm : 1 ≤ m) (hd_ge : b_rem.card + c.card + 1 ≤ d)
    (ht : HasMultiTreeDigonAt d (w ::ₘ b_rem) c w) :
    ∃ x y z : Perm (Fin (d + m + k1 + k2)),
      fullCycleType x = (2 + k1 + k2) ::ₘ (b_rem.card + c.card) ::ₘ
        Multiset.replicate (d + m - (b_rem.card + c.card + 2)) 1 ∧
      fullCycleType y = Multiset.replicate k2 1 + ((w + m + k1) ::ₘ b_rem) ∧
      fullCycleType z = (m + k2) ::ₘ (Multiset.replicate k1 1 + c) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, _, u, hxyz, htr, _, hfx, hfy, hfz, hyu, hxu, _, _⟩
  have hL : (w ::ₘ b_rem).card + c.card - 1 = b_rem.card + c.card := by
    simp only [Multiset.card_cons]; omega
  rw [hL] at hfx
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, _, _, _, _⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y * swap u.succ (0 : Fin (d + 1))
  let z1 := ext0 z
  have hfx1' : fullCycleType x1 = 2 ::ₘ (b_rem.card + c.card) ::ₘ
      Multiset.replicate (d - (b_rem.card + c.card) - 1) 1 := by
    have h1 := hfx1; rw [hxu, hfx] at h1
    have hsub : d - (b_rem.card + c.card) = (d - (b_rem.card + c.card) - 1) + 1 := by omega
    rw [hsub, Multiset.replicate_succ] at h1
    have h1' : fullCycleType x1 + {1} =
        (b_rem.card + c.card) ::ₘ 1 ::ₘ Multiset.replicate (d - (b_rem.card + c.card) - 1) 1 + {2} := h1
    have h2 : fullCycleType x1 + {1} =
        (2 ::ₘ (b_rem.card + c.card) ::ₘ Multiset.replicate (d - (b_rem.card + c.card) - 1) 1) + {1} := by
      rw [h1']; simp only [← Multiset.singleton_add]
      set R := Multiset.replicate (d - (b_rem.card + c.card) - 1) 1
      calc ({b_rem.card + c.card} + ({1} + R)) + {2}
          = {2} + ({b_rem.card + c.card} + ({1} + R)) := add_comm _ _
        _ = {2} + ({b_rem.card + c.card} + (R + {1})) := by rw [add_comm ({1} : Multiset ℕ) R]
        _ = {2} + (({b_rem.card + c.card} + R) + {1}) := by rw [← add_assoc {b_rem.card + c.card} R {1}]
        _ = ({2} + ({b_rem.card + c.card} + R)) + {1} := by rw [← add_assoc {2}]
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = (w + 1) ::ₘ b_rem := by
    have h1 := hfy1; rw [hyu, hfy] at h1
    have h2 : fullCycleType y1 + {w} = ((w + 1) ::ₘ b_rem) + {w} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy0' : oL y1 0 = w + 1 := by rw [hy0, hyu]
  have hx0' : oL x1 (y1 0) = 2 := by
    have hy1_0 : y1 0 = (y u).succ := by simp [y1, ext0_succ]
    rw [hy1_0, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxu]
  rcases opA_iter_p2_at (m - 1) ⟨x1, y1, z1, 0, hxyz1, htr1, hfx1', hfy1', hfz1', hy0', hz0, hx0'⟩ with
    ⟨x2, y2, z2, u2, hxyz2, htr2, hfx2, hfy2, hfz2, hyu2, hzu2, hxu2⟩
  rcases opW_iter_p_at k1 ⟨x2, y2, z2, u2, hxyz2, htr2, hfx2, hfy2, hfz2, hyu2, hzu2, hxu2⟩ with
    ⟨x3, y3, z3, u3, hxyz3, htr3, hfx3, hfy3, hfz3, hyu3, hzu3, hxu3⟩
  have hfz3_rw : fullCycleType z3 = (1 + (m - 1)) ::ₘ (Multiset.replicate k1 1 + c) := by
    rw [hfz3]; simp only [← Multiset.singleton_add]; abel
  rcases opB_iter_p_at k2 ⟨x3, y3, z3, u3, hxyz3, htr3, hfx3, hfy3, hfz3_rw, hyu3, hzu3, hxu3⟩ with
    ⟨x4, y4, z4, _, hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _⟩
  have hdim : d + 1 + (m - 1) + k1 + k2 = d + m + k1 + k2 := by omega
  have hrep : d - (b_rem.card + c.card) - 1 + (m - 1) = d + m - (b_rem.card + c.card + 2) := by omega
  have hw_eq : w + 1 + (m - 1) + k1 = w + m + k1 := by omega
  have hm_eq : 1 + (m - 1) + k2 = m + k2 := by omega
  rw [hrep] at hfx4
  rw [hw_eq] at hfy4
  rw [hm_eq] at hfz4
  exact realizable_cast hdim ⟨x4, y4, z4, hfx4, hfy4, hfz4, hxyz4, htr4⟩

-- HasP3LeafQ: p = 3 map with a tracked white leaf `u` on Face `Q` (for b, c subset {1, 3})
private def HasP3LeafQ (d q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = 1 ::ₘ b ∧ fullCycleType z = c ∧
    oL y u = 1 ∧ oL x (y u) = q

private lemma HasP3LeafQ.cast {d d' q q' s s' : ℕ} {b b' c c' : Multiset ℕ}
    (hd : d = d') (hq : q = q') (hs : s = s') (hb : b = b') (hc : c = c')
    (h : HasP3LeafQ d q s b c) : HasP3LeafQ d' q' s' b' c' := by
  subst hd; subst hq; subst hs; subst hb; subst hc; exact h

private lemma HasP3LeafQ.toRealizable {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = 1 ::ₘ b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

-- Gadget 1 (`33_digon`): opW u -> opB 0 -> opA 1 (+3 d, +2 q, +1 s, +3 b, +3 c, leaf at 1)
private lemma p3L_gadget_33_digon {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    HasP3LeafQ (d + 3) (q + 2) (s + 1) (3 ::ₘ b) (3 ::ₘ c) := by
  rcases h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hxq⟩
  -- Step 1: lift_opW at u
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, _, _, _, _⟩
  let t1 := swap u.succ (0 : Fin (d + 1))
  let ty1 := swap (y u).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty1
  let y1 := ext0 y * t1
  let z1 := ext0 z
  have hfx1' : fullCycleType x1 = 3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [hxq, hfx] at h1
    have h2 : fullCycleType x1 + {q} = (3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1) + {q} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 2 ::ₘ b := by
    have h1 := hfy1; rw [hyu, hfy] at h1
    have h2 : fullCycleType y1 + {1} = (2 ::ₘ b) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy1_0_oL : oL y1 0 = 2 := by rw [hy1_0, hyu]
  have hx1_y10 : oL x1 (y1 0) = q + 1 := by
    have hy1_0_val : y1 0 = (y u).succ := by simp [y1, t1, ext0_succ]
    rw [hy1_0_val, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxq]
  -- Step 2: lift_opB at 0
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, hz2_0, _, _, _, _⟩
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let ty2 := swap (y1 0).succ (0 : Fin (d + 2))
  let x2 := ext0 x1 * ty2
  let y2 := ext0 y1
  let z2 := t2 * ext0 z1
  have hfx2' : fullCycleType x2 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx2; rw [hx1_y10, hfx1'] at h1
    have h2 : fullCycleType x2 + {q + 1} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q + 1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy2' : fullCycleType y2 = 1 ::ₘ 2 ::ₘ b := by
    rw [hfy2, hfy1']; simp only [← Multiset.singleton_add]; abel
  have hfz2' : fullCycleType z2 = 2 ::ₘ c := by
    have h1 := hfz2; rw [hz1_0, hfz1'] at h1
    have h2 : fullCycleType z2 + {1} = (2 ::ₘ c) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy2_1_oL : oL y2 (0 : Fin (d + 1)).succ = 2 := by rw [ext0_oL_succ, hy1_0_oL]
  have hz2_1_oL : oL z2 (0 : Fin (d + 1)).succ = 2 := by
    have hsc : z2.SameCycle 0 (0 : Fin (d + 1)).succ := ⟨1, by simp [z2, t2, ext0_zero]⟩
    rw [← oL_of_sameCycle hsc, hz2_0, hz1_0]
  have hx2_0 : oL x2 0 = q + 2 := by
    have hsc : x2.SameCycle (y1 0).succ 0 := ⟨1, by simp [x2, ty2, ext0_zero]⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, hx1_y10]
  -- Step 3: lift_opA at 1 = (0 : Fin (d + 1)).succ
  rcases lift_opA hxyz2 htr2 (0 : Fin (d + 1)).succ with ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hy3_other, _, _, _⟩
  let t3 := swap ((0 : Fin (d + 1)).succ.succ) (0 : Fin (d + 3))
  let x3 := t3 * ext0 x2 * t3
  let y3 := t3 * ext0 y2
  let z3 := ext0 z2 * t3
  have hfx3' : fullCycleType x3 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate (s + 1) 1 := by
    rw [hfx3, hfx2', Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hfy3' : fullCycleType y3 = 1 ::ₘ 3 ::ₘ b := by
    have h1 := hfy3; rw [hy2_1_oL, hfy2'] at h1
    have h2 : fullCycleType y3 + {2} = (1 ::ₘ 3 ::ₘ b) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz3' : fullCycleType z3 = 3 ::ₘ c := by
    have h1 := hfz3; rw [hz2_1_oL, hfz2'] at h1
    have h2 : fullCycleType z3 + {2} = (3 ::ₘ c) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  -- Track white leaf at 1 = (0 : Fin (d + 2)).succ!
  have hnot_sc : ¬ y2.SameCycle (0 : Fin (d + 1)).succ 0 := by
    intro hsc
    have h0 := oL_of_sameCycle hsc
    rw [hy2_1_oL, hy2_0] at h0; omega
  have hy3_1_oL : oL y3 (0 : Fin (d + 2)).succ = 1 := by
    have := (hy3_other 0 hnot_sc).1; rw [hy2_0] at this; exact this
  have hy3_1_val : y3 (0 : Fin (d + 2)).succ = t3 (0 : Fin (d + 2)).succ := by
    have hy2_0_fix : y2 0 = 0 := ext0_zero y1
    change t3 (ext0 y2 (0 : Fin (d + 2)).succ) = t3 (0 : Fin (d + 2)).succ
    rw [ext0_succ, hy2_0_fix]
  have hx3_1 : oL x3 (y3 (0 : Fin (d + 2)).succ) = q + 2 := by
    rw [hy3_1_val]
    have hconj : x3 = t3 * ext0 x2 * t3⁻¹ := by simp [x3, t3]
    have horb : orbSet x3 (t3 (0 : Fin (d + 2)).succ) = (orbSet (ext0 x2) (0 : Fin (d + 2)).succ).image t3 := by
      ext v; simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hv; refine ⟨t3 v, ?_, by simp [t3]⟩
        rcases hv with ⟨n, hn⟩; refine ⟨n, ?_⟩
        rw [hconj, conj_zpow] at hn; have := congrArg t3 hn; simpa [t3] using this
      · rintro ⟨w, hw, rfl⟩; rcases hw with ⟨n, hn⟩
        exact ⟨n, by rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply, perm_inv_apply, hn]⟩
    rw [oL, horb, Finset.card_image_of_injective _ t3.injective]
    change oL (ext0 x2) (0 : Fin (d + 2)).succ = q + 2
    rw [ext0_oL_succ, hx2_0]
  exact ⟨x3, y3, z3, (0 : Fin (d + 2)).succ, hxyz3, htr3, hfx3', hfy3', hfz3', hy3_1_oL, hx3_1⟩

private lemma p3L_gadget_33_digon_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    HasP3LeafQ (d + 3 * k) (q + 2 * k) (s + k)
      (Multiset.replicate k 3 + b) (Multiset.replicate k 3 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) (by omega) (by simp) (by simp)
  | succ k ih =>
    have h1 := p3L_gadget_33_digon ih
    exact h1.cast (by omega) (by omega) (by omega)
      (by rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)
      (by rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)

-- Gadget 2 rich (`add_11`): opW u -> opW 0 -> opB 0 -> opB 0
-- Gives TWO white leaves (0 and 1) on Face Q = q + 4!
private lemma p3L_gadget_add_11_rich {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    ∃ (x4 y4 z4 : Perm (Fin (d + 4))) (u0 u1 : Fin (d + 4)),
      x4 * y4 * z4 = 1 ∧ Transitive x4 y4 z4 ∧
      fullCycleType x4 = 3 ::ₘ (q + 4) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y4 = 1 ::ₘ 1 ::ₘ 3 ::ₘ b ∧ fullCycleType z4 = 1 ::ₘ 3 ::ₘ c ∧
      oL y4 u0 = 1 ∧ oL x4 (y4 u0) = q + 4 ∧
      oL y4 u1 = 1 ∧ oL x4 (y4 u1) = q + 4 ∧ u0 ≠ u1 := by
  rcases h with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hxq⟩
  -- Step 1: lift_opW at u (1->2 in b, +1 c, q+1)
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy1_0, hz1_0, _, _, _, _⟩
  let t1 := swap u.succ (0 : Fin (d + 1))
  let ty1 := swap (y u).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty1
  let y1 := ext0 y * t1
  let z1 := ext0 z
  have hfx1' : fullCycleType x1 = 3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [hxq, hfx] at h1
    have h2 : fullCycleType x1 + {q} = (3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1) + {q} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 2 ::ₘ b := by
    have h1 := hfy1; rw [hyu, hfy] at h1
    have h2 : fullCycleType y1 + {1} = (2 ::ₘ b) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy1_0_oL : oL y1 0 = 2 := by rw [hy1_0, hyu]
  have hx1_y10 : oL x1 (y1 0) = q + 1 := by
    have hy1_0_val : y1 0 = (y u).succ := by simp [y1, t1, ext0_succ]
    rw [hy1_0_val, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxq]
  -- Step 2: lift_opW at 0 (2->3 in b, +1 c, q+2)
  rcases lift_opW hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, hz2_0, _, _, _, _⟩
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let ty2 := swap (y1 0).succ (0 : Fin (d + 2))
  let x2 := ext0 x1 * ty2
  let y2 := ext0 y1 * t2
  let z2 := ext0 z1
  have hfx2' : fullCycleType x2 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx2; rw [hx1_y10, hfx1'] at h1
    have h2 : fullCycleType x2 + {q + 1} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q + 1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy2' : fullCycleType y2 = 3 ::ₘ b := by
    have h1 := hfy2; rw [hy1_0_oL, hfy1'] at h1
    have h2 : fullCycleType y2 + {2} = (3 ::ₘ b) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz2' : fullCycleType z2 = 1 ::ₘ 1 ::ₘ c := by
    rw [hfz2, hfz1']; simp only [← Multiset.singleton_add]; abel
  have hx2_y20 : oL x2 (y2 0) = q + 2 := by
    have hy2_0_val : y2 0 = (y1 0).succ := by
      change ext0 y1 (t2 0) = (y1 0).succ
      rw [show t2 0 = (0 : Fin (d + 1)).succ from swap_apply_right _ _, ext0_succ]
    rw [hy2_0_val, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, hx1_y10]
  -- Step 3: lift_opB at 0 (1->2 in c, +1 b, q+3; leaf 0 on Q!)
  rcases lift_opB hxyz2 htr2 (0 : Fin (d + 2)) with ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hy3_0, hz3_0, _, _, _, _⟩
  let t3 := swap (0 : Fin (d + 2)).succ (0 : Fin (d + 3))
  let ty3 := swap (y2 0).succ (0 : Fin (d + 3))
  let x3 := ext0 x2 * ty3
  let y3 := ext0 y2
  let z3 := t3 * ext0 z2
  have hfx3' : fullCycleType x3 = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx3; rw [hx2_y20, hfx2'] at h1
    have h2 : fullCycleType x3 + {q + 2} = (3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1) + {q + 2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy3' : fullCycleType y3 = 1 ::ₘ 3 ::ₘ b := by
    rw [hfy3, hfy2']; simp only [← Multiset.singleton_add]; abel
  have hfz3' : fullCycleType z3 = 2 ::ₘ 1 ::ₘ c := by
    have h1 := hfz3; rw [hz2_0, hfz2'] at h1
    have h2 : fullCycleType z3 + {1} = (2 ::ₘ 1 ::ₘ c) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hz3_0_oL : oL z3 0 = 2 := by rw [hz3_0, hz2_0]
  have hx3_y30 : oL x3 (y3 0) = q + 3 := by
    have hy3_0_val : y3 0 = 0 := ext0_zero y2
    have hsc : x3.SameCycle (y2 0).succ 0 := ⟨1, by simp [x3, ty3, ext0_zero]⟩
    rw [hy3_0_val, ← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x2) (ext0_not_sameCycle_zero x2 (y2 0)),
      ext0_oL_succ, ext0_oL_zero, hx2_y20]
  -- Step 4: lift_opB at 0 (2->3 in c, +1 b, q+4; BOTH 0 and 1 are white leaves on Q!)
  rcases lift_opB hxyz3 htr3 (0 : Fin (d + 3)) with ⟨hxyz4, htr4, hfx4, hfy4, hfz4, hy4_0, _, _, _, _, _⟩
  let t4 := swap (0 : Fin (d + 3)).succ (0 : Fin (d + 4))
  let ty4 := swap (y3 0).succ (0 : Fin (d + 4))
  let x4 := ext0 x3 * ty4
  let y4 := ext0 y3
  let z4 := t4 * ext0 z3
  have hfx4' : fullCycleType x4 = 3 ::ₘ (q + 4) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx4; rw [hx3_y30, hfx3'] at h1
    have h2 : fullCycleType x4 + {q + 3} = (3 ::ₘ (q + 4) ::ₘ Multiset.replicate s 1) + {q + 3} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy4' : fullCycleType y4 = 1 ::ₘ 1 ::ₘ 3 ::ₘ b := by
    rw [hfy4, hfy3']; simp only [← Multiset.singleton_add]; abel
  have hfz4' : fullCycleType z4 = 1 ::ₘ 3 ::ₘ c := by
    have h1 := hfz4; rw [hz3_0_oL, hfz3'] at h1
    have h2 : fullCycleType z4 + {2} = (1 ::ₘ 3 ::ₘ c) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hy4_1_oL : oL y4 (0 : Fin (d + 3)).succ = 1 := by rw [ext0_oL_succ, hy3_0]
  have hx4_y40 : oL x4 (y4 0) = q + 4 := by
    have hy4_0_val : y4 0 = 0 := ext0_zero y3
    have hsc : x4.SameCycle (y3 0).succ 0 := ⟨1, by simp [x4, ty4, ext0_zero]⟩
    rw [hy4_0_val, ← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x3) (ext0_not_sameCycle_zero x3 (y3 0)),
      ext0_oL_succ, ext0_oL_zero, hx3_y30]
  have hx4_y41 : oL x4 (y4 (0 : Fin (d + 3)).succ) = q + 4 := by
    have hy4_1_val : y4 (0 : Fin (d + 3)).succ = (y3 0).succ := ext0_succ y3 0
    rw [hy4_1_val, oL_mul_swap_left (ext0 x3) (ext0_not_sameCycle_zero x3 (y3 0)),
      ext0_oL_succ, ext0_oL_zero, hx3_y30]
  exact ⟨x4, y4, z4, 0, (0 : Fin (d + 3)).succ, hxyz4, htr4, hfx4', hfy4', hfz4',
    hy4_0, hx4_y40, hy4_1_oL, hx4_y41, (Fin.succ_ne_zero 0).symm⟩

private lemma p3L_gadget_add_11 {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    HasP3LeafQ (d + 4) (q + 4) s (1 ::ₘ 3 ::ₘ b) (1 ::ₘ 3 ::ₘ c) := by
  rcases p3L_gadget_add_11_rich h with ⟨x4, y4, z4, u0, _, h1, h2, h3, h4, h5, h6, h7, _, _, _⟩
  exact ⟨x4, y4, z4, u0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma p3L_gadget_add_11_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    HasP3LeafQ (d + 4 * k) (q + 4 * k) s
      (Multiset.replicate k 1 + Multiset.replicate k 3 + b)
      (Multiset.replicate k 1 + Multiset.replicate k 3 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) rfl (by simp) (by simp)
  | succ k ih =>
    have h1 := p3L_gadget_add_11 ih
    exact h1.cast (by omega) (by omega) rfl
      (by rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)
      (by rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)

-- Gadget 3 (`skew`): `add_11_rich` + `opW u0` + `opW 0` (+6 d, +6 q, +0 s, +3,3 b, +3,1,1,1 c, leaf at u1.succ.succ!)
private lemma p3L_gadget_skew {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    HasP3LeafQ (d + 6) (q + 6) s (3 ::ₘ 3 ::ₘ b) (1 ::ₘ 1 ::ₘ 1 ::ₘ 3 ::ₘ c) := by
  rcases p3L_gadget_add_11_rich h with ⟨x4, y4, z4, u0, u1, hxyz4, htr4, hfx4, hfy4, hfz4,
    hyu0, hxu0, hyu1, hxu1, hne⟩
  have hsc4 : x4.SameCycle (y4 u0) (y4 u1) := by
    by_contra hnot
    -- Wait: u0 = 0, u1 = 1 in add_11_rich! Actually let's check: both have oL = q + 4, and
    -- wait: could q + 4 = 3? No, q + 4 >= 4 > 3! So there is ONLY ONE cycle of length q + 4 in x4!
    have hcnt : (fullCycleType x4).count (q + 4) = 1 := by
      rw [hfx4, Multiset.count_cons, Multiset.count_cons, Multiset.count_replicate]
      simp
    have hmul := mul_count_fullCycleType x4 (q + 4)
    rw [hcnt, mul_one] at hmul
    have hdisj := orbSet_disjoint hnot
    have hsub : orbSet x4 (y4 u0) ∪ orbSet x4 (y4 u1) ⊆ Finset.univ.filter (fun v => oL x4 v = q + 4) := by
      intro v hv
      simp only [Finset.mem_union, mem_orbSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with h0 | h1
      · rw [← oL_of_sameCycle h0, hxu0]
      · rw [← oL_of_sameCycle h1, hxu1]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, ← hmul] at hle
    change oL x4 (y4 u0) + oL x4 (y4 u1) ≤ q + 4 at hle
    rw [hxu0, hxu1] at hle; omega
  -- Step 5: lift_opW at u0
  rcases lift_opW hxyz4 htr4 u0 with ⟨hxyz5, htr5, hfx5, hfy5, hfz5, hy5_0, _, _, _, _, _⟩
  let t5 := swap u0.succ (0 : Fin (d + 5))
  let ty5 := swap (y4 u0).succ (0 : Fin (d + 5))
  let x5 := ext0 x4 * ty5
  let y5 := ext0 y4 * t5
  let z5 := ext0 z4
  have hfx5' : fullCycleType x5 = 3 ::ₘ (q + 5) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx5; rw [hxu0, hfx4] at h1
    have h2 : fullCycleType x5 + {q + 4} = (3 ::ₘ (q + 5) ::ₘ Multiset.replicate s 1) + {q + 4} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy5' : fullCycleType y5 = 2 ::ₘ 1 ::ₘ 3 ::ₘ b := by
    have h1 := hfy5; rw [hyu0, hfy4] at h1
    have h2 : fullCycleType y5 + {1} = (2 ::ₘ 1 ::ₘ 3 ::ₘ b) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz5' : fullCycleType z5 = 1 ::ₘ 1 ::ₘ 3 ::ₘ c := by
    rw [hfz5, hfz4]; simp only [← Multiset.singleton_add]; abel
  have hy5_0_oL : oL y5 0 = 2 := by rw [hy5_0, hyu0]
  have hy5_u1 : y5 u1.succ = (y4 u1).succ := by
    have hne' : u1.succ ≠ u0.succ := fun h => hne (Fin.succ_injective _ h).symm
    simp [y5, t5, swap_apply_of_ne_of_ne hne' (Fin.succ_ne_zero u1), ext0_succ]
  have hy5_u1_fix : y5 u1.succ = u1.succ := by
    rw [hy5_u1, (oL_eq_one_iff y4 u1).mp hyu1]
  have hx5_sc : x5.SameCycle (y5 0) (y5 u1.succ) := by
    have hy5_0_val : y5 0 = (y4 u0).succ := by simp [y5, t5, ext0_succ]
    rw [hy5_0_val, hy5_u1]
    exact (sameCycle_mul_swap_zero_iff x4 (y4 u0) (y4 u0) (y4 u1)).mpr hsc4
  have hx5_y50 : oL x5 (y5 0) = q + 5 := by
    have hy5_0_val : y5 0 = (y4 u0).succ := by simp [y5, t5, ext0_succ]
    rw [hy5_0_val, oL_mul_swap_left (ext0 x4) (ext0_not_sameCycle_zero x4 (y4 u0)),
      ext0_oL_succ, ext0_oL_zero, hxu0]
  -- Step 6: lift_opW at 0
  rcases lift_opW hxyz5 htr5 (0 : Fin (d + 5)) with ⟨hxyz6, htr6, hfx6, hfy6, hfz6, _, _, _, _, _, _⟩
  let t6 := swap (0 : Fin (d + 5)).succ (0 : Fin (d + 6))
  let ty6 := swap (y5 0).succ (0 : Fin (d + 6))
  let x6 := ext0 x5 * ty6
  let y6 := ext0 y5 * t6
  let z6 := ext0 z5
  have hfx6' : fullCycleType x6 = 3 ::ₘ (q + 6) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx6; rw [hx5_y50, hfx5'] at h1
    have h2 : fullCycleType x6 + {q + 5} = (3 ::ₘ (q + 6) ::ₘ Multiset.replicate s 1) + {q + 5} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy6' : fullCycleType y6 = 1 ::ₘ 3 ::ₘ 3 ::ₘ b := by
    have h1 := hfy6; rw [hy5_0_oL, hfy5'] at h1
    have h2 : fullCycleType y6 + {2} = (1 ::ₘ 3 ::ₘ 3 ::ₘ b) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz6' : fullCycleType z6 = 1 ::ₘ 1 ::ₘ 1 ::ₘ 3 ::ₘ c := by
    rw [hfz6, hfz5']; simp only [← Multiset.singleton_add]; abel
  have hy6_u1_fix : y6 u1.succ.succ = u1.succ.succ := by
    have hne1 : u1.succ.succ ≠ (0 : Fin (d + 5)).succ := fun h =>
      Fin.succ_ne_zero u1 (Fin.succ_injective _ h)
    change ext0 y5 (t6 u1.succ.succ) = u1.succ.succ
    rw [show t6 u1.succ.succ = u1.succ.succ from
      swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero u1.succ), ext0_succ, hy5_u1_fix]
  have hx6_u1 : oL x6 (y6 u1.succ.succ) = q + 6 := by
    rw [hy6_u1_fix, ← hy5_u1_fix]
    have hsc6 : x6.SameCycle (y5 0).succ (y5 u1.succ).succ :=
      (sameCycle_mul_swap_zero_iff x5 (y5 0) (y5 0) (y5 u1.succ)).mpr hx5_sc
    rw [← oL_of_sameCycle hsc6, oL_mul_swap_left (ext0 x5) (ext0_not_sameCycle_zero x5 (y5 0)),
      ext0_oL_succ, ext0_oL_zero, hx5_y50]
  exact ⟨x6, y6, z6, u1.succ.succ, hxyz6, htr6, hfx6', hfy6', hfz6',
    (oL_eq_one_iff y6 _).mpr hy6_u1_fix, hx6_u1⟩

private lemma p3L_gadget_skew_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3LeafQ d q s b c) :
    HasP3LeafQ (d + 6 * k) (q + 6 * k) s
      (Multiset.replicate (2 * k) 3 + b)
      (Multiset.replicate (3 * k) 1 + Multiset.replicate k 3 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) rfl (by simp) (by simp)
  | succ k ih =>
    have h1 := p3L_gadget_skew ih
    exact h1.cast (by omega) (by omega) rfl
      (by
        have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel)
      (by
        have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
        rw [h3, Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ,
          Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel)

private lemma multiset_eq_13 {s : Multiset ℕ} (h : ∀ x ∈ s, x = 1 ∨ x = 3) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 3) 3 := by
  ext t
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · by_cases ht3 : t = 3
    · subst ht3; simp
    · simp only [if_neg (Ne.symm ht1), if_neg (Ne.symm ht3), add_zero]
      exact Multiset.count_eq_zero.mpr (fun hm => by rcases h t hm with rfl | rfl <;> contradiction)

/-! ### Section 4B: `HasP3Q` Gadgets & Closed-Form Realizations for Branches 2 and 3 -/

private def HasP3Q (d q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u e : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL x (y u) = q ∧ oL y u = 2 ∧
    x.SameCycle (y u) e ∧ x.SameCycle e (z⁻¹ e)

private lemma HasP3Q.cast {d d' q q' s s' : ℕ} {b b' c c' : Multiset ℕ}
    (hd : d = d') (hq : q = q') (hs : s = s') (hb : b = b') (hc : c = c')
    (h : HasP3Q d q s b c) : HasP3Q d' q' s' b' c' := by
  subst hd; subst hq; subst hs; subst hb; subst hc; exact h

private lemma HasP3Q.toRealizable {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3Q d q s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, hxyz, htr, hfx, hfy, hfz, _, _, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma x_eq_inv_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    x = (y * z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)

private lemma sameCycle_x_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1)
    (a b : Fin d) : x.SameCycle a b ↔ (y * z).SameCycle a b := by
  rw [x_eq_inv_yz hxyz, sameCycle_inv_iff]

private lemma oL_x_eq_oL_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1)
    (a : Fin d) : oL x a = oL (y * z) a := by
  rw [x_eq_inv_yz hxyz]
  simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff (y * z) a v


-- Core 4-step gadget `opW u -> opB 0 -> opW 0 -> opA 0` transforming a `2`-cycle `u` of `y`
-- into two `3`-cycles of `y` and two new `2`-cycles of `z`, while tracking any separate `e`
-- (and optionally a separate `2`-cycle `v` of `y` on Face `Q`).
private lemma p3Q_gadgetB_core {d q s : ℕ} {b c : Multiset ℕ}
    {x y z : Perm (Fin d)} {u e : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (hfx : fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfy : fullCycleType y = 2 ::ₘ b) (hfz : fullCycleType z = c)
    (hxq : oL x (y u) = q) (hyu : oL y u = 2)
    (hxe : x.SameCycle (y u) e) (hbridge : x.SameCycle e (z⁻¹ e)) :
    ∃ (x4 y4 z4 : Perm (Fin (d + 4))),
      x4 * y4 * z4 = 1 ∧ Transitive x4 y4 z4 ∧
      fullCycleType x4 = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate (s + 1) 1 ∧
      fullCycleType y4 = 3 ::ₘ 3 ::ₘ b ∧ fullCycleType z4 = 2 ::ₘ 2 ::ₘ c ∧
      (∀ v : Fin d, ¬ y.SameCycle u v → x.SameCycle (y u) (y v) → oL y v = 2 →
        oL x4 (y4 v.succ.succ.succ.succ) = q + 3 ∧
        oL y4 v.succ.succ.succ.succ = 2 ∧
        x4.SameCycle (y4 v.succ.succ.succ.succ) e.succ.succ.succ.succ ∧
        x4.SameCycle e.succ.succ.succ.succ (z4⁻¹ e.succ.succ.succ.succ)) := by
  -- Step 1: lift_opW at u
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hz1_0, _, _, _, _⟩
  let t1 := swap u.succ (0 : Fin (d + 1))
  let ty1 := swap (y u).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty1
  let y1 := ext0 y * t1
  let z1 := ext0 z
  have hy1_0_val : y1 0 = (y u).succ := by simp [y1, t1, ext0_succ]
  have hx1_sc : ∀ a b' : Fin d, x1.SameCycle a.succ b'.succ ↔ x.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x (y u) a b'
  have hx1_sc0 : x1.SameCycle (y u).succ 0 := ⟨1, by simp [x1, ty1, ext0_zero]⟩
  have hoL_x1_0 : oL x1 0 = q + 1 := by
    rw [← oL_of_sameCycle hx1_sc0, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxq]
  have hoL_x1_yu : oL x1 (y u).succ = q + 1 := by rw [oL_of_sameCycle hx1_sc0, hoL_x1_0]
  have hfx1' : fullCycleType x1 = 3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [hfx, hxq] at h1
    change fullCycleType x1 + {q} = (3 ::ₘ q ::ₘ Multiset.replicate s 1) + {q + 1} at h1
    have h2 : fullCycleType x1 + {q} = (3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1) + {q} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 3 ::ₘ b := by
    have h1 := hfy1; rw [hfy, hyu] at h1
    change fullCycleType y1 + {2} = (2 ::ₘ b) + {3} at h1
    have h2 : fullCycleType y1 + {2} = (3 ::ₘ b) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  -- Step 2: lift_opB at 0
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, _, _, _, _, _⟩
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let ty2 := swap (y1 0).succ (0 : Fin (d + 2))
  let x2 := ext0 x1 * ty2
  let y2 := ext0 y1
  let z2 := t2 * ext0 z1
  have hy2_0_val : y2 0 = 0 := ext0_zero y1
  have hx2_sc : ∀ a b' : Fin (d + 1), x2.SameCycle a.succ b'.succ ↔ x1.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x1 (y1 0) a b'
  have hx2_sc0 : x2.SameCycle (y1 0).succ 0 := ⟨1, by simp [x2, ty2, ext0_zero]⟩
  have hoL_x2_0 : oL x2 0 = q + 2 := by
    rw [← oL_of_sameCycle hx2_sc0, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, hy1_0_val, hoL_x1_yu]
  have hfx2' : fullCycleType x2 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx2; rw [hfx1', hy1_0_val, hoL_x1_yu] at h1
    change fullCycleType x2 + {q + 1} = (3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1) + {q + 2} at h1
    have h2 : fullCycleType x2 + {q + 1} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q + 1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy2' : fullCycleType y2 = 1 ::ₘ 3 ::ₘ b := by
    rw [hfy2, hfy1']; simp only [← Multiset.singleton_add]; abel
  have hfz2' : fullCycleType z2 = 2 ::ₘ c := by
    have h1 := hfz2; rw [hfz1', hz1_0] at h1
    change fullCycleType z2 + {1} = (1 ::ₘ c) + {2} at h1
    have h2 : fullCycleType z2 + {1} = (2 ::ₘ c) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  -- Step 3: lift_opW at 0
  rcases lift_opW hxyz2 htr2 (0 : Fin (d + 2)) with ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hy3_0, hz3_0, _, _, _, _⟩
  let t3 := swap (0 : Fin (d + 2)).succ (0 : Fin (d + 3))
  let ty3 := swap (y2 0).succ (0 : Fin (d + 3))
  let x3 := ext0 x2 * ty3
  let y3 := ext0 y2 * t3
  let z3 := ext0 z2
  have hx3_sc : ∀ a b' : Fin (d + 2), x3.SameCycle a.succ b'.succ ↔ x2.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x2 (y2 0) a b'
  have hx3_sc0 : x3.SameCycle (y2 0).succ 0 := ⟨1, by simp [x3, ty3, ext0_zero]⟩
  have hoL_x3_0 : oL x3 0 = q + 3 := by
    rw [← oL_of_sameCycle hx3_sc0, oL_mul_swap_left (ext0 x2) (ext0_not_sameCycle_zero x2 (y2 0)),
      ext0_oL_succ, ext0_oL_zero, hy2_0_val, hoL_x2_0]
  have hoL_x3_1 : oL x3 (0 : Fin (d + 2)).succ = q + 3 := by
    rw [← hy2_0_val]; rw [oL_of_sameCycle hx3_sc0, hoL_x3_0]
  have hfx3' : fullCycleType x3 = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx3; rw [hfx2', hy2_0_val, hoL_x2_0] at h1
    change fullCycleType x3 + {q + 2} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q + 3} at h1
    have h2 : fullCycleType x3 + {q + 2} = (3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1) + {q + 2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy3' : fullCycleType y3 = 2 ::ₘ 3 ::ₘ b := by
    have h1 := hfy3; rw [hfy2', hy2_0] at h1
    change fullCycleType y3 + {1} = (1 ::ₘ 3 ::ₘ b) + {2} at h1
    have h2 : fullCycleType y3 + {1} = (2 ::ₘ 3 ::ₘ b) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz3' : fullCycleType z3 = 1 ::ₘ 2 ::ₘ c := by
    rw [hfz3, hfz2']; simp only [← Multiset.singleton_add]; abel
  -- Step 4: lift_opA at 0
  rcases lift_opA hxyz3 htr3 (0 : Fin (d + 3)) with ⟨hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _⟩
  let t4 := swap (0 : Fin (d + 3)).succ (0 : Fin (d + 4))
  let x4 := t4 * ext0 x3 * t4
  let y4 := t4 * ext0 y3
  let z4 := ext0 z3 * t4
  have hfx4' : fullCycleType x4 = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate (s + 1) 1 := by
    rw [hfx4, hfx3', Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hfy4' : fullCycleType y4 = 3 ::ₘ 3 ::ₘ b := by
    have h1 := hfy4; rw [hfy3', hy3_0, hy2_0] at h1
    change fullCycleType y4 + {2} = (2 ::ₘ 3 ::ₘ b) + {3} at h1
    have h2 : fullCycleType y4 + {2} = (3 ::ₘ 3 ::ₘ b) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz4' : fullCycleType z4 = 2 ::ₘ 2 ::ₘ c := by
    have h1 := hfz4; rw [hfz3', hz3_0] at h1
    change fullCycleType z4 + {1} = (1 ::ₘ 2 ::ₘ c) + {2} at h1
    have h2 : fullCycleType z4 + {1} = (2 ::ₘ 2 ::ₘ c) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hx4_sc : ∀ a b' : Fin (d + 3), x4.SameCycle (t4 a.succ) (t4 b'.succ) ↔ x3.SameCycle a b' := by
    intro a b'
    rw [show x4 = t4 * ext0 x3 * t4⁻¹ from by simp [x4, t4]]
    constructor
    · intro hs
      have h1 : (ext0 x3).SameCycle a.succ b'.succ := by
        rcases hs with ⟨n, hn⟩; refine ⟨n, ?_⟩
        rw [conj_zpow] at hn; have := congrArg t4 hn; simpa [t4] using this
      exact (ext0_sameCycle_succ x3 a b').mp h1
    · intro hs
      rcases (ext0_sameCycle_succ x3 a b').mpr hs with ⟨n, hn⟩
      exact ⟨n, by rw [conj_zpow]; simp [t4, hn]⟩
  have hoL_x4 : ∀ a : Fin (d + 3), oL x4 (t4 a.succ) = oL x3 a := by
    intro a
    have hconj : x4 = t4 * ext0 x3 * t4⁻¹ := by simp [x4, t4]
    have horb : orbSet x4 (t4 a.succ) = (orbSet (ext0 x3) a.succ).image t4 := by
      ext w; simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hw; refine ⟨t4 w, ?_, by simp [t4]⟩
        rcases hw with ⟨n, hn⟩; refine ⟨n, ?_⟩
        rw [hconj, conj_zpow] at hn; have := congrArg t4 hn; simpa [t4] using this
      · rintro ⟨w0, hw0, rfl⟩; rcases hw0 with ⟨n, hn⟩
        exact ⟨n, by rw [hconj, conj_zpow]; simp [t4, hn]⟩
    rw [oL, horb, Finset.card_image_of_injective _ t4.injective]
    exact ext0_oL_succ x3 a
  have ht4_fix : ∀ a : Fin (d + 2), t4 a.succ.succ = a.succ.succ := fun a =>
    swap_apply_of_ne_of_ne (fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h))
      (Fin.succ_ne_zero a.succ)
  refine ⟨x4, y4, z4, hxyz4, htr4, hfx4', hfy4', hfz4', ?_⟩
  intro v hnv hxv hyv
  have hv_ne_u : v ≠ u := fun h => hnv (h ▸ SameCycle.refl y u)
  have hy1_v : y1 v.succ = (y v).succ := by
    simp [y1, t1, swap_apply_of_ne_of_ne (fun h => hv_ne_u (Fin.succ_injective _ h))
      (Fin.succ_ne_zero v), ext0_succ]
  have hy2_v : y2 v.succ.succ = (y v).succ.succ := by simp [y2, ext0_succ, hy1_v]
  have hy3_v : y3 v.succ.succ.succ = (y v).succ.succ.succ := by
    have hne : v.succ.succ.succ ≠ (0 : Fin (d + 2)).succ := fun h =>
      Fin.succ_ne_zero v.succ (Fin.succ_injective _ h)
    change ext0 y2 (t3 v.succ.succ.succ) = (y v).succ.succ.succ
    rw [show t3 v.succ.succ.succ = v.succ.succ.succ from
      swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero v.succ.succ), ext0_succ, hy2_v]
  have hy4_v : y4 v.succ.succ.succ.succ = (y v).succ.succ.succ.succ := by
    simp only [y4, Perm.mul_apply, ext0_succ, hy3_v]
    exact ht4_fix (y v).succ.succ
  have hsc3_vy : x3.SameCycle (y v).succ.succ.succ (0 : Fin (d + 2)).succ := by
    have h1 : x1.SameCycle (y v).succ (y u).succ := (hx1_sc (y v) (y u)).mpr hxv.symm
    have h2 : x2.SameCycle (y v).succ.succ (y1 0).succ := by
      rw [hy1_0_val]; exact (hx2_sc (y v).succ (y u).succ).mpr h1
    have h3 : x2.SameCycle (y v).succ.succ 0 := h2.trans hx2_sc0
    exact (hx3_sc (y v).succ.succ 0).mpr h3
  have hsc3_ve : x3.SameCycle (y v).succ.succ.succ e.succ.succ.succ := by
    have h1 : x1.SameCycle (y v).succ e.succ := (hx1_sc (y v) e).mpr (hxv.symm.trans hxe)
    have h2 : x2.SameCycle (y v).succ.succ e.succ.succ := (hx2_sc (y v).succ e.succ).mpr h1
    exact (hx3_sc (y v).succ.succ e.succ.succ).mpr h2
  have hsc3_eb : x3.SameCycle e.succ.succ.succ (z⁻¹ e).succ.succ.succ := by
    have h1 : x1.SameCycle e.succ (z⁻¹ e).succ := (hx1_sc e (z⁻¹ e)).mpr hbridge
    have h2 : x2.SameCycle e.succ.succ (z⁻¹ e).succ.succ := (hx2_sc e.succ (z⁻¹ e).succ).mpr h1
    exact (hx3_sc e.succ.succ (z⁻¹ e).succ.succ).mpr h2
  have hz4_inv_e : z4⁻¹ e.succ.succ.succ.succ = (z⁻¹ e).succ.succ.succ.succ := by
    have hinv4 : z4⁻¹ = t4 * ext0 z3⁻¹ := by dsimp only [z4]; rw [mul_inv_rev]; simp [t4, ext0_inv]
    have hinv3 : z3⁻¹ = ext0 z2⁻¹ := rfl
    have hinv2 : z2⁻¹ = ext0 z1⁻¹ * t2 := by dsimp only [z2]; rw [mul_inv_rev]; simp [t2, ext0_inv]
    have hinv1 : z1⁻¹ = ext0 z⁻¹ := rfl
    rw [hinv4, Perm.mul_apply, ext0_succ, hinv3, ext0_succ, hinv2, Perm.mul_apply]
    have hne2 : e.succ.succ ≠ (0 : Fin (d + 1)).succ := fun h =>
      Fin.succ_ne_zero e (Fin.succ_injective _ h)
    rw [swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero e.succ), hinv1, ext0_succ, ext0_succ]
    exact ht4_fix (z⁻¹ e).succ.succ
  have hoL_y4_v : oL y4 v.succ.succ.succ.succ = 2 := by
    have hy4_yv : y4 (y v).succ.succ.succ.succ = v.succ.succ.succ.succ := by
      have hyvv : y (y v) = v := by
        have horb : (orbSet y v).card = 2 := hyv
        have hyv_ne : y v ≠ v := fun h => by rw [(oL_eq_one_iff y v).mpr h] at hyv; omega
        have hmem0 : v ∈ orbSet y v := mem_orbSet.mpr (SameCycle.refl y v)
        have hmem1 : y v ∈ orbSet y v := mem_orbSet.mpr ⟨1, rfl⟩
        have hsub : ({v, y v} : Finset (Fin d)) ⊆ orbSet y v := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        have hcard2 : ({v, y v} : Finset (Fin d)).card = 2 := Finset.card_pair hyv_ne.symm
        have heq : orbSet y v = {v, y v} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hmem2 : y (y v) ∈ orbSet y v := mem_orbSet.mpr ⟨2, by simp [sq]⟩
        rw [heq] at hmem2; simp at hmem2
        rcases hmem2 with h | h
        · exact h
        · exact absurd h hyv_ne
      have hyv_ne_u : y v ≠ u := fun h => hnv (h ▸ ⟨-1, by simp⟩)
      have hy1_yv : y1 (y v).succ = v.succ := by
        simp [y1, t1, swap_apply_of_ne_of_ne (fun h => hyv_ne_u (Fin.succ_injective _ h))
          (Fin.succ_ne_zero (y v)), ext0_succ, hyvv]
      have hy2_yv : y2 (y v).succ.succ = v.succ.succ := by simp [y2, ext0_succ, hy1_yv]
      have hy3_yv : y3 (y v).succ.succ.succ = v.succ.succ.succ := by
        have hne : (y v).succ.succ.succ ≠ (0 : Fin (d + 2)).succ := fun h =>
          Fin.succ_ne_zero (y v).succ (Fin.succ_injective _ h)
        change ext0 y2 (t3 (y v).succ.succ.succ) = v.succ.succ.succ
        rw [show t3 (y v).succ.succ.succ = (y v).succ.succ.succ from
          swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y v).succ.succ), ext0_succ, hy2_yv]
      simp only [y4, Perm.mul_apply, ext0_succ, hy3_yv]
      exact ht4_fix v.succ.succ
    have hne_vyv : v.succ.succ.succ.succ ≠ (y v).succ.succ.succ.succ := fun h => by
      have hv_eq : v = y v := Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ h)))
      rw [(oL_eq_one_iff y v).mpr hv_eq.symm] at hyv; omega
    have horb : orbSet y4 v.succ.succ.succ.succ = {v.succ.succ.succ.succ, (y v).succ.succ.succ.succ} := by
      ext w; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨n, rfl⟩
        have hpow : ∀ k : ℤ, (y4 ^ k) v.succ.succ.succ.succ = v.succ.succ.succ.succ ∨
            (y4 ^ k) v.succ.succ.succ.succ = (y v).succ.succ.succ.succ := by
          intro k
          induction k using Int.induction_on with
          | zero => left; simp
          | succ m ih =>
            rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, hy4_v]
            · left; rw [h, hy4_yv]
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
            have hinv1 : y4⁻¹ v.succ.succ.succ.succ = (y v).succ.succ.succ.succ :=
              (Perm.inv_eq_iff_eq).mpr hy4_yv.symm
            have hinv2 : y4⁻¹ (y v).succ.succ.succ.succ = v.succ.succ.succ.succ :=
              (Perm.inv_eq_iff_eq).mpr hy4_v.symm
            rcases ih with h | h
            · right; rw [h, hinv1]
            · left; rw [h, hinv2]
        exact hpow n
      · rintro (rfl | rfl)
        · exact SameCycle.refl y4 _
        · exact ⟨1, by simpa using hy4_v⟩
    rw [oL, horb, Finset.card_pair hne_vyv]
  refine ⟨?_, hoL_y4_v, ?_, ?_⟩
  · rw [hy4_v, ← ht4_fix (y v).succ.succ, hoL_x4, oL_of_sameCycle hsc3_vy, hoL_x3_1]
  · rw [hy4_v, ← ht4_fix (y v).succ.succ, ← ht4_fix e.succ.succ]
    exact (hx4_sc (y v).succ.succ.succ e.succ.succ.succ).mpr hsc3_ve
  · rw [hz4_inv_e, ← ht4_fix e.succ.succ, ← ht4_fix (z⁻¹ e).succ.succ]
    exact (hx4_sc e.succ.succ.succ (z⁻¹ e).succ.succ.succ).mpr hsc3_eb

-- Gadget B_raw: converts HasP3Q (with `2 :: b`) into a Realizable triple with `3 :: 3 :: b`
private lemma p3Q_gadgetB_raw {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3Q d q s (2 ::ₘ b) c) :
    ∃ x y z : Perm (Fin (d + 4)),
      fullCycleType x = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate (s + 1) 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ b ∧ fullCycleType z = 2 ::ₘ 2 ::ₘ c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hxq, hyu, hxe, hbridge⟩
  rcases p3Q_gadgetB_core hxyz htr hfx hfy hfz hxq hyu hxe hbridge with
    ⟨x4, y4, z4, hxyz4, htr4, hfx4, hfy4, hfz4, _⟩
  exact ⟨x4, y4, z4, hfx4, hfy4, hfz4, hxyz4, htr4⟩

-- Subdiv step on `HasP3Q`: adds `2` to `b` and `2` to `c` (and also exposes the fresh `2`-cycle `0` on Q!)
private lemma p3Q_subdiv_rich {d q s : ℕ} {b c : Multiset ℕ}
    (h : HasP3Q d q s b c) :
    ∃ (x1 y1 z1 : Perm (Fin (d + 2))) (u1 v1 e1 : Fin (d + 2)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      fullCycleType x1 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y1 = 2 ::ₘ b ∧ fullCycleType z1 = 2 ::ₘ c ∧
      oL x1 (y1 u1) = q + 2 ∧ oL y1 u1 = 2 ∧
      x1.SameCycle (y1 u1) e1 ∧ x1.SameCycle e1 (z1⁻¹ e1) ∧
      ¬ y1.SameCycle u1 v1 ∧ x1.SameCycle (y1 u1) (y1 v1) ∧ oL y1 v1 = 2 := by
  rcases h with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hxq, hyu, hxe, hbridge⟩
  rcases lift_subdiv hxyz htr e with ⟨hxyz1, htr1, hfy1, hfz1, _, hfx_same, hw1_sc, hz1_sc⟩
  let e' : Fin (d + 2) := e.succ.succ
  let y1 := ext2 y * swap (0 : Fin (d + 2)) 1
  let z1 := swap e' 0 * (swap e' 1 * ext2 z * swap e' 1)
  let x1 := (y1 * z1)⁻¹
  let w := y * z
  let w1 := y1 * z1
  have hw_bridge : w.SameCycle e (z⁻¹ e) := (sameCycle_x_iff_yz hxyz e (z⁻¹ e)).mp hbridge
  have hw_oL_e : oL w e = q := by
    rw [← oL_x_eq_oL_yz hxyz e, ← oL_of_sameCycle hxe, hxq]
  have hfx1' : fullCycleType x1 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx_same hw_bridge
    rw [hw_oL_e, hfx] at h1
    have h2 : fullCycleType x1 + {q} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 2 ::ₘ b := by
    rw [hfy1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz1' : fullCycleType z1 = 2 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy1_0 : y1 0 = 1 := by change ext2 y (swap 0 1 0) = 1; rw [swap_apply_left, ext2_one_pt]
  have hy1_1 : y1 1 = 0 := by change ext2 y (swap 0 1 1) = 0; rw [swap_apply_right, ext2_zero]
  have hy1_succ2 : ∀ i : Fin d, y1 i.succ.succ = (y i).succ.succ := fun i => by
    have hi1 : i.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    change ext2 y (swap 0 1 i.succ.succ) = (y i).succ.succ
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.succ) hi1, ext2_succ2]
  have hw1_e_1 : w1.SameCycle e' 1 := by
    have hcore := (lift_subdiv_core hxyz htr e).2.2.2.2
    change w1 = ext2 w * swap (z⁻¹ e).succ.succ 0 * swap e' 1 at hcore
    have hw1_1 : w1 e' = (ext2 w * swap (z⁻¹ e).succ.succ 0) 1 := by
      rw [hcore, Perm.mul_apply, swap_apply_left]
    have hne : (1 : Fin (d + 2)) ≠ (z⁻¹ e).succ.succ := fun h =>
      Fin.succ_ne_zero (z⁻¹ e) (Fin.succ_injective _ h.symm)
    have h01 : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
    have hw1_e_eq : w1 e' = 1 := by
      rw [hw1_1, Perm.mul_apply, swap_apply_of_ne_of_ne hne h01.symm, ext2_one_pt]
    exact ⟨1, by simpa using hw1_e_eq⟩
  have hsc_x1_ue : x1.SameCycle (y1 u.succ.succ) e' := by
    rw [hy1_succ2, sameCycle_x_iff_yz hxyz1]
    exact (hw1_sc (y u) e).mpr ((sameCycle_x_iff_yz hxyz (y u) e).mp hxe)
  have hsc_x1_bridge : x1.SameCycle e' (z1⁻¹ e') := by
    rw [sameCycle_x_iff_yz hxyz1]
    have h1 := (hw1_sc e (z⁻¹ e)).mpr hw_bridge
    exact h1.trans (hz1_sc e).symm
  have hsc_x1_u0 : x1.SameCycle (y1 u.succ.succ) (y1 0) := by
    rw [hy1_0]
    exact hsc_x1_ue.trans ((sameCycle_x_iff_yz hxyz1 e' 1).mpr hw1_e_1)
  have hoL_x1_e' : oL x1 e' = q + 2 := by
    rw [oL_x_eq_oL_yz hxyz1]
    have hcore := (lift_subdiv_core hxyz htr e).2.2.2.2
    change w1 = ext2 w * swap (z⁻¹ e).succ.succ 0 * swap e' 1 at hcore
    let v0 : Fin (d + 2) := (z⁻¹ e).succ.succ
    let wa := ext2 w * swap v0 0
    have hnw0 : ¬ (ext2 w).SameCycle v0 0 := ext2_not_sameCycle_zero w (z⁻¹ e)
    have hwa_sc : wa.SameCycle e' v0 := (sameCycle_mul_swap (ext2 w) hnw0 e').mpr
      (Or.inl ((ext2_sameCycle_succ2 w (z⁻¹ e) e).mpr hw_bridge.symm)) |> SameCycle.symm
    have hoL_wa_e' : oL wa e' = q + 1 := by
      rw [oL_of_sameCycle hwa_sc, oL_mul_swap_left (ext2 w) hnw0, ext2_oL_succ2, ext2_oL_zero,
        ← oL_of_sameCycle hw_bridge, hw_oL_e]
    have hwa_fix1 : wa 1 = 1 := by
      have hne : (1 : Fin (d + 2)) ≠ v0 := fun h => Fin.succ_ne_zero (z⁻¹ e) (Fin.succ_injective _ h.symm)
      have h01 : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
      change ext2 w (swap v0 0 1) = 1
      rw [swap_apply_of_ne_of_ne hne h01.symm, ext2_one_pt]
    have hne_e'1 : e' ≠ 1 := fun h => Fin.succ_ne_zero e (Fin.succ_injective _ h)
    have hnw1 : ¬ wa.SameCycle e' 1 := fun h => hne_e'1 (h.symm.eq_of_left hwa_fix1).symm
    change oL w1 e' = q + 2
    rw [hcore, oL_mul_swap_left wa hnw1, hoL_wa_e', (oL_eq_one_iff wa 1).mpr hwa_fix1]
  have hoL_x1_yu : oL x1 (y1 u.succ.succ) = q + 2 := by
    rw [oL_of_sameCycle hsc_x1_ue, hoL_x1_e']
  have hoL_y1_0 : oL y1 0 = 2 := by
    have h01 : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
    have horb : orbSet y1 0 = {0, 1} := by
      ext v; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨n, rfl⟩
        have hp : ∀ k : ℤ, (y1 ^ k) 0 = 0 ∨ (y1 ^ k) 0 = 1 := by
          intro k; induction k using Int.induction_on with
          | zero => left; simp
          | succ m ih =>
            rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h, hy1_0]
            · left; rw [h, hy1_1]
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
            have hi0 : y1⁻¹ 0 = 1 := (Perm.inv_eq_iff_eq).mpr hy1_1.symm
            have hi1 : y1⁻¹ 1 = 0 := (Perm.inv_eq_iff_eq).mpr hy1_0.symm
            rcases ih with h | h
            · right; rw [h, hi0]
            · left; rw [h, hi1]
        exact hp n
      · rintro (rfl | rfl)
        · exact SameCycle.refl y1 0
        · exact ⟨1, by simpa using hy1_0⟩
    rw [oL, horb, Finset.card_pair h01]
  have hoL_y1_u : oL y1 u.succ.succ = 2 := by
    have hnot0 : ¬ (ext2 y).SameCycle (0 : Fin (d + 2)) u.succ.succ := fun h =>
      ext2_not_sameCycle_zero y u h.symm
    have hnot1 : ¬ (ext2 y).SameCycle (1 : Fin (d + 2)) u.succ.succ := fun h =>
      ext2_not_sameCycle_one y u h.symm
    rw [oL_mul_swap_other (ext2 y) hnot0 hnot1, ext2_oL_succ2, hyu]
  have hny_u0 : ¬ y1.SameCycle u.succ.succ 0 := by
    intro hsc
    have hnot0 : ¬ (ext2 y).SameCycle (0 : Fin (d + 2)) u.succ.succ := fun h =>
      ext2_not_sameCycle_zero y u h.symm
    have hnot1 : ¬ (ext2 y).SameCycle (1 : Fin (d + 2)) u.succ.succ := fun h =>
      ext2_not_sameCycle_one y u h.symm
    rcases (sameCycle_mul_swap (ext2 y) (ext2_not_sameCycle_zero_one y) u.succ.succ).mp hsc.symm with h | h
    · exact hnot0 h
    · exact hnot1 h
  exact ⟨x1, y1, z1, u.succ.succ, 0, e', hxyz1, htr1, hfx1', hfy1', hfz1',
    hoL_x1_yu, hoL_y1_u, hsc_x1_ue, hsc_x1_bridge, hny_u0, hsc_x1_u0, hoL_y1_0⟩

private lemma p3Q_subdiv {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 2) (q + 2) s (2 ::ₘ b) (2 ::ₘ c) := by
  rcases p3Q_subdiv_rich h with ⟨x1, y1, z1, u1, _, e1, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _⟩
  exact ⟨x1, y1, z1, u1, e1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma p3Q_subdiv_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 2 * k) (q + 2 * k) s (Multiset.replicate k 2 + b) (Multiset.replicate k 2 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) rfl (by simp) (by simp)
  | succ k ih =>
    have h1 := p3Q_subdiv ih
    exact h1.cast (by omega) (by omega) rfl
      (by rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)
      (by rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)

-- Gadget B2: `subdiv` + `gadgetB_core`! Adds `6` to `d`, `5` to `q`, `1` to `s`, `3,3` to `b`, `2,2,2` to `c`!
private lemma p3Q_gadgetB2 {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 6) (q + 5) (s + 1) (3 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases p3Q_subdiv_rich h with ⟨x1, y1, z1, u1, v1, e1, hxyz1, htr1, hfx1, hfy1, hfz1,
    hxq1, hyu1, hxe1, hbr1, hny, hxv1, hyv1⟩
  rcases p3Q_gadgetB_core hxyz1 htr1 hfx1 hfy1 hfz1 hxq1 hyu1 hxe1 hbr1 with
    ⟨x4, y4, z4, hxyz4, htr4, hfx4, hfy4, hfz4, htrack⟩
  rcases htrack v1 hny hxv1 hyv1 with ⟨hxq4, hyv4, hxe4, hbr4⟩
  exact ⟨x4, y4, z4, v1.succ.succ.succ.succ, e1.succ.succ.succ.succ,
    hxyz4, htr4, hfx4, hfy4, hfz4, hxq4, hyv4, hxe4, hbr4⟩

private lemma p3Q_gadgetB2_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 6 * k) (q + 5 * k) (s + k)
      (Multiset.replicate (2 * k) 3 + b) (Multiset.replicate (3 * k) 2 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) (by omega) (by simp) (by simp)
  | succ k ih =>
    have h1 := p3Q_gadgetB2 ih
    exact h1.cast (by omega) (by omega) (by omega)
      (by
        have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
        rw [h2, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel)
      (by
        have h3 : 3 * (k + 1) = (3 * k) + 1 + 1 + 1 := by omega
        rw [h3, Multiset.replicate_succ, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel)

-- Gadget L2 rich: `opW u -> opB 0 -> opW 0`, exposing `oL z3 u3 = 1` and `e3 ≠ u3`
private lemma p3Q_gadgetL2_rich {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    ∃ (x3 y3 z3 : Perm (Fin (d + 3))) (u3 e3 : Fin (d + 3)),
      x3 * y3 * z3 = 1 ∧ Transitive x3 y3 z3 ∧
      fullCycleType x3 = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y3 = 3 ::ₘ b ∧ fullCycleType z3 = 1 ::ₘ 2 ::ₘ c ∧
      oL x3 (y3 u3) = q + 3 ∧ oL y3 u3 = 2 ∧
      x3.SameCycle (y3 u3) e3 ∧ x3.SameCycle e3 (z3⁻¹ e3) ∧
      oL z3 u3 = 1 ∧ e3 ≠ u3 := by
  rcases h with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hxq, hyu, hxe, hbridge⟩
  have h2b : ∃ b_rem, b = 2 ::ₘ b_rem := by
    have h2mem : 2 ∈ b := by rw [← hfy, ← hyu]; exact oL_mem_fullCycleType y u
    exact Multiset.exists_cons_of_mem h2mem
  rcases h2b with ⟨b_rem, rfl⟩
  -- Step 1: lift_opW at u
  rcases lift_opW hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, _, hz1_0, _, _, _, _⟩
  let t1 := swap u.succ (0 : Fin (d + 1))
  let ty1 := swap (y u).succ (0 : Fin (d + 1))
  let x1 := ext0 x * ty1
  let y1 := ext0 y * t1
  let z1 := ext0 z
  have hy1_0_val : y1 0 = (y u).succ := by simp [y1, t1, ext0_succ]
  have hx1_sc : ∀ a b' : Fin d, x1.SameCycle a.succ b'.succ ↔ x.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x (y u) a b'
  have hx1_sc0 : x1.SameCycle (y u).succ 0 := ⟨1, by simp [x1, ty1, ext0_zero]⟩
  have hoL_x1_0 : oL x1 0 = q + 1 := by
    rw [← oL_of_sameCycle hx1_sc0, oL_mul_swap_left (ext0 x) (ext0_not_sameCycle_zero x (y u)),
      ext0_oL_succ, ext0_oL_zero, hxq]
  have hoL_x1_yu : oL x1 (y u).succ = q + 1 := by rw [oL_of_sameCycle hx1_sc0, hoL_x1_0]
  have hfx1' : fullCycleType x1 = 3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx1; rw [hfx, hxq] at h1
    change fullCycleType x1 + {q} = (3 ::ₘ q ::ₘ Multiset.replicate s 1) + {q + 1} at h1
    have h2 : fullCycleType x1 + {q} = (3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1) + {q} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy1' : fullCycleType y1 = 3 ::ₘ b_rem := by
    have h1 := hfy1; rw [hfy, hyu] at h1
    change fullCycleType y1 + {2} = (2 ::ₘ b_rem) + {3} at h1
    have h2 : fullCycleType y1 + {2} = (3 ::ₘ b_rem) + {2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz1' : fullCycleType z1 = 1 ::ₘ c := by
    rw [hfz1, hfz]; simp only [← Multiset.singleton_add]; abel
  -- Step 2: lift_opB at 0
  rcases lift_opB hxyz1 htr1 (0 : Fin (d + 1)) with ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hy2_0, _, _, _, _, _⟩
  let t2 := swap (0 : Fin (d + 1)).succ (0 : Fin (d + 2))
  let ty2 := swap (y1 0).succ (0 : Fin (d + 2))
  let x2 := ext0 x1 * ty2
  let y2 := ext0 y1
  let z2 := t2 * ext0 z1
  have hy2_0_val : y2 0 = 0 := ext0_zero y1
  have hx2_sc : ∀ a b' : Fin (d + 1), x2.SameCycle a.succ b'.succ ↔ x1.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x1 (y1 0) a b'
  have hx2_sc0 : x2.SameCycle (y1 0).succ 0 := ⟨1, by simp [x2, ty2, ext0_zero]⟩
  have hoL_x2_0 : oL x2 0 = q + 2 := by
    rw [← oL_of_sameCycle hx2_sc0, oL_mul_swap_left (ext0 x1) (ext0_not_sameCycle_zero x1 (y1 0)),
      ext0_oL_succ, ext0_oL_zero, hy1_0_val, hoL_x1_yu]
  have hfx2' : fullCycleType x2 = 3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx2; rw [hfx1', hy1_0_val, hoL_x1_yu] at h1
    change fullCycleType x2 + {q + 1} = (3 ::ₘ (q + 1) ::ₘ Multiset.replicate s 1) + {q + 2} at h1
    have h2 : fullCycleType x2 + {q + 1} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q + 1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy2' : fullCycleType y2 = 1 ::ₘ 3 ::ₘ b_rem := by
    rw [hfy2, hfy1']; simp only [← Multiset.singleton_add]; abel
  have hfz2' : fullCycleType z2 = 2 ::ₘ c := by
    have h1 := hfz2; rw [hfz1', hz1_0] at h1
    change fullCycleType z2 + {1} = (1 ::ₘ c) + {2} at h1
    have h2 : fullCycleType z2 + {1} = (2 ::ₘ c) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  -- Step 3: lift_opW at 0
  rcases lift_opW hxyz2 htr2 (0 : Fin (d + 2)) with ⟨hxyz3, htr3, hfx3, hfy3, hfz3, hy3_0, hz3_0, _, _, _, _⟩
  let t3 := swap (0 : Fin (d + 2)).succ (0 : Fin (d + 3))
  let ty3 := swap (y2 0).succ (0 : Fin (d + 3))
  let x3 := ext0 x2 * ty3
  let y3 := ext0 y2 * t3
  let z3 := ext0 z2
  have hy3_0_val : y3 0 = (0 : Fin (d + 2)).succ := by
    change ext0 y2 (t3 0) = (0 : Fin (d + 2)).succ
    rw [show t3 0 = (0 : Fin (d + 2)).succ from swap_apply_right _ _, ext0_succ, hy2_0_val]
  have hx3_sc : ∀ a b' : Fin (d + 2), x3.SameCycle a.succ b'.succ ↔ x2.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x2 (y2 0) a b'
  have hoL_x3_1 : oL x3 (0 : Fin (d + 2)).succ = q + 3 := by
    rw [← hy2_0_val, oL_mul_swap_left (ext0 x2) (ext0_not_sameCycle_zero x2 (y2 0)),
      ext0_oL_succ, ext0_oL_zero, hy2_0_val, hoL_x2_0]
  have hfx3' : fullCycleType x3 = 3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx3; rw [hfx2', hy2_0_val, hoL_x2_0] at h1
    change fullCycleType x3 + {q + 2} = (3 ::ₘ (q + 2) ::ₘ Multiset.replicate s 1) + {q + 3} at h1
    have h2 : fullCycleType x3 + {q + 2} = (3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1) + {q + 2} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy3' : fullCycleType y3 = 3 ::ₘ 2 ::ₘ b_rem := by
    have h1 := hfy3; rw [hfy2', hy2_0] at h1
    change fullCycleType y3 + {1} = (1 ::ₘ 3 ::ₘ b_rem) + {2} at h1
    have h2 : fullCycleType y3 + {1} = (3 ::ₘ 2 ::ₘ b_rem) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz3' : fullCycleType z3 = 1 ::ₘ 2 ::ₘ c := by
    rw [hfz3, hfz2']; simp only [← Multiset.singleton_add]; abel
  have hsc2_0e : x2.SameCycle 0 e.succ.succ := by
    have h1 : x1.SameCycle (y u).succ e.succ := (hx1_sc (y u) e).mpr hxe
    have h2 : x2.SameCycle (y1 0).succ e.succ.succ := by
      rw [hy1_0_val]; exact (hx2_sc (y u).succ e.succ).mpr h1
    exact hx2_sc0.symm.trans h2
  have hsc2_eb : x2.SameCycle e.succ.succ (z⁻¹ e).succ.succ :=
    (hx2_sc e.succ (z⁻¹ e).succ).mpr ((hx1_sc e (z⁻¹ e)).mpr hbridge)
  have hz3_inv_e : z3⁻¹ e.succ.succ.succ = (z⁻¹ e).succ.succ.succ := by
    have hinv3 : z3⁻¹ = ext0 z2⁻¹ := rfl
    have hinv2 : z2⁻¹ = ext0 z1⁻¹ * t2 := by dsimp only [z2]; rw [mul_inv_rev]; simp [t2, ext0_inv]
    have hinv1 : z1⁻¹ = ext0 z⁻¹ := rfl
    rw [hinv3, ext0_succ, hinv2, Perm.mul_apply]
    have hne2 : e.succ.succ ≠ (0 : Fin (d + 1)).succ := fun h =>
      Fin.succ_ne_zero e (Fin.succ_injective _ h)
    rw [swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero e.succ), hinv1, ext0_succ, ext0_succ]
  refine ⟨x3, y3, z3, 0, e.succ.succ.succ, hxyz3, htr3, hfx3', hfy3', hfz3', ?_, ?_, ?_, ?_, hz3_0,
    Fin.succ_ne_zero _⟩
  · rw [hy3_0_val, hoL_x3_1]
  · rw [hy3_0, hy2_0]
  · rw [hy3_0_val]; exact (hx3_sc 0 e.succ.succ).mpr hsc2_0e
  · rw [hz3_inv_e]; exact (hx3_sc e.succ.succ (z⁻¹ e).succ.succ).mpr hsc2_eb

private lemma p3Q_gadgetL2 {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 3) (q + 3) s (3 ::ₘ b) (1 ::ₘ 2 ::ₘ c) := by
  rcases p3Q_gadgetL2_rich h with ⟨x3, y3, z3, u3, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩
  exact ⟨x3, y3, z3, u3, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private lemma p3Q_gadgetL2_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 3 * k) (q + 3 * k) s
      (Multiset.replicate k 3 + b)
      (Multiset.replicate k 1 + Multiset.replicate k 2 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) rfl (by simp) (by simp)
  | succ k ih =>
    have h1 := p3Q_gadgetL2 ih
    exact h1.cast (by omega) (by omega) rfl
      (by rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)
      (by rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)

-- Gadget L1: `p3Q_gadgetL2_rich` + `lift_opB u3`! Adds `4` to `d`, `4` to `q`, `0` to `s`, `1, 3` to `b`, `2, 2` to `c`!
private lemma p3Q_gadgetL1 {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 4) (q + 4) s (1 ::ₘ 3 ::ₘ b) (2 ::ₘ 2 ::ₘ c) := by
  rcases p3Q_gadgetL2_rich h with ⟨x3, y3, z3, u3, e3, hxyz3, htr3, hfx3, hfy3, hfz3,
    hxq3, hyu3, hxe3, hbr3, hzu3, he_ne⟩
  rcases lift_opB hxyz3 htr3 u3 with ⟨hxyz4, htr4, hfx4, hfy4, hfz4, _, _, _, _, _, _⟩
  let t4 := swap u3.succ (0 : Fin (d + 4))
  let ty4 := swap (y3 u3).succ (0 : Fin (d + 4))
  let x4 := ext0 x3 * ty4
  let y4 := ext0 y3
  let z4 := t4 * ext0 z3
  have hx4_sc : ∀ a b' : Fin (d + 3), x4.SameCycle a.succ b'.succ ↔ x3.SameCycle a b' :=
    fun a b' => sameCycle_mul_swap_zero_iff x3 (y3 u3) a b'
  have hfx4' : fullCycleType x4 = 3 ::ₘ (q + 4) ::ₘ Multiset.replicate s 1 := by
    have h1 := hfx4; rw [hfx3, hxq3] at h1
    change fullCycleType x4 + {q + 3} = (3 ::ₘ (q + 3) ::ₘ Multiset.replicate s 1) + {q + 4} at h1
    have h2 : fullCycleType x4 + {q + 3} = (3 ::ₘ (q + 4) ::ₘ Multiset.replicate s 1) + {q + 3} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfy4' : fullCycleType y4 = 1 ::ₘ 3 ::ₘ b := by
    rw [hfy4, hfy3]; simp only [← Multiset.singleton_add]; abel
  have hfz4' : fullCycleType z4 = 2 ::ₘ 2 ::ₘ c := by
    have h1 := hfz4; rw [hfz3, hzu3] at h1
    change fullCycleType z4 + {1} = (1 ::ₘ 2 ::ₘ c) + {2} at h1
    have h2 : fullCycleType z4 + {1} = (2 ::ₘ 2 ::ₘ c) + {1} := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hoL_x4_yu : oL x4 (y4 u3.succ) = q + 4 := by
    rw [show y4 u3.succ = (y3 u3).succ from ext0_succ y3 u3]
    rw [oL_mul_swap_left (ext0 x3) (ext0_not_sameCycle_zero x3 (y3 u3)),
      ext0_oL_succ, ext0_oL_zero, hxq3]
  have hoL_y4_u : oL y4 u3.succ = 2 := by rw [ext0_oL_succ, hyu3]
  have hz4_inv_e : z4⁻¹ e3.succ = (z3⁻¹ e3).succ := by
    have hinv4 : z4⁻¹ = ext0 z3⁻¹ * t4 := by dsimp only [z4]; rw [mul_inv_rev]; simp [t4, ext0_inv]
    have hne : e3.succ ≠ u3.succ := fun h => he_ne (Fin.succ_injective _ h)
    rw [hinv4, Perm.mul_apply, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e3), ext0_succ]
  refine ⟨x4, y4, z4, u3.succ, e3.succ, hxyz4, htr4, hfx4', hfy4', hfz4', hoL_x4_yu, hoL_y4_u, ?_, ?_⟩
  · rw [show y4 u3.succ = (y3 u3).succ from ext0_succ y3 u3]
    exact (hx4_sc (y3 u3) e3).mpr hxe3
  · rw [hz4_inv_e]
    exact (hx4_sc e3 (z3⁻¹ e3)).mpr hbr3

private lemma p3Q_gadgetL1_iter (k : ℕ) {d q s : ℕ} {b c : Multiset ℕ} (h : HasP3Q d q s b c) :
    HasP3Q (d + 4 * k) (q + 4 * k) s
      (Multiset.replicate k 1 + Multiset.replicate k 3 + b)
      (Multiset.replicate (2 * k) 2 + c) := by
  induction k with
  | zero => exact h.cast (by omega) (by omega) rfl (by simp) (by simp)
  | succ k ih =>
    have h1 := p3Q_gadgetL1 ih
    exact h1.cast (by omega) (by omega) rfl
      (by rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel)
      (by
        have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel)

-- Concrete small base verifier (reusing `formPermProd` / `applyPath` / `evalPath` pattern)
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
        intro heq; apply h; simp [formPermProd, hls, heq]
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
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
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
  | cons b ps ih => cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private def evalPathFun {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => fy (evalPathFun fy fz ps v)
  | true :: ps, v => fz (evalPathFun fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
    (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
    evalPath y z ps v = evalPathFun fy fz ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [evalPath, evalPathFun, hy, hz, ih]

private lemma mkP3Q {d q s : ℕ} (hd : 0 < d) (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d)
    (u e : Fin d) (ke kze : ℕ) (paths : Fin d → List Bool)
    (b c : Multiset ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
      Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
      Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
      Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hfy_val : ∀ v : Fin d, formPermProd Ly v = fy v)
    (hfz_val : ∀ v : Fin d, formPermProd Lz v = fz v)
    (hfx_val : ∀ v : Fin d, formPermProd Lx v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v)
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = 3 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hyu_ne : fy u ≠ u)
    (hy2u : fy (fy u) = u)
    (hxq_cyc : (fx^[q]) (fy u) = fy u)
    (hxq_min : ∀ k : Fin q, 0 < k.val → (fx^[k.val]) (fy u) ≠ fy u)
    (hke : (fx^[ke]) (fy u) = e)
    (hkze : fz ((fx^[kze]) (fy u)) = e) :
    HasP3Q d q s b c := by
  let y := formPermProd Ly
  let z := formPermProd Lz
  let x := formPermProd Lx
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hy_u : y u = fy u := hfy_val u
  have hyu_ne' : y u ≠ u := by rw [hy_u]; exact hyu_ne
  have hy2u' : y (y u) = u := by rw [hy_u, hfy_val]; exact hy2u
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx
    rw [hx_inv, mul_assoc, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    intro i j
    have hgi : applyPath y z (paths i) ⟨0, hd⟩ = i := by
      rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
    have hgj : applyPath y z (paths j) ⟨0, hd⟩ = j := by
      rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
    refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
      Subgroup.mul_mem _ (applyPath_mem y z (paths j))
        (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
    change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
    have hinv : (applyPath y z (paths i))⁻¹ i = ⟨0, hd⟩ :=
      ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
    rw [hinv, hgj]
  have hoL_y : oL y u = 2 := by
    have horb : orbSet y u = {u, y u} := by
      ext v; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨n, rfl⟩
        have hp : ∀ k : ℤ, (y ^ k) u = u ∨ (y ^ k) u = y u := by
          intro k; induction k using Int.induction_on with
          | zero => left; simp
          | succ m ih =>
            rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
            rcases ih with h | h
            · right; rw [h]
            · left; rw [h, hy2u']
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
            have hi1 : y⁻¹ u = y u := (Perm.inv_eq_iff_eq).mpr hy2u'.symm
            have hi2 : y⁻¹ (y u) = u := perm_inv_apply y u
            rcases ih with h | h
            · right; rw [h, hi1]
            · left; rw [h, hi2]
        exact hp n
      · rintro (rfl | rfl)
        · exact SameCycle.refl y _
        · exact ⟨1, rfl⟩
    rw [oL, horb, Finset.card_pair hyu_ne'.symm]
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have hmem : 0 ∈ fullCycleType x := by
      rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]; simp
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
    rcases hmem with hct | ⟨_, h1⟩
    · have := two_le_of_mem_cycleType hct; omega
    · omega
  have hoL_x : oL x (y u) = q := by
    have hxq_cyc' : (x^[q]) (y u) = y u := by rw [hy_u, hfx_iter]; exact hxq_cyc
    have hxq_min' : ∀ k : Fin q, 0 < k.val → (x^[k.val]) (y u) ≠ y u := by
      intro k hk; rw [hy_u, hfx_iter]; exact hxq_min k hk
    have hinj : Function.Injective (fun k : Fin q => (x^[k.val]) (y u)) := by
      intro a b hab
      by_contra hne
      have hlt_or : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
      rcases hlt_or with hlt | hlt
      · have hdiff : 0 < b.val - a.val ∧ b.val - a.val < q := by omega
        have h1 : (x^[b.val - a.val]) ((x^[a.val]) (y u)) = (x^[a.val]) (y u) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
        have h2 : (x^[a.val]) ((x^[b.val - a.val]) (y u)) = (x^[a.val]) (y u) := by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
        have h3 : (x^[b.val - a.val]) (y u) = y u := (x.bijective.iterate a.val).1 h2
        exact hxq_min' ⟨b.val - a.val, hdiff.2⟩ hdiff.1 h3
      · have hdiff : 0 < a.val - b.val ∧ a.val - b.val < q := by omega
        have h1 : (x^[a.val - b.val]) ((x^[b.val]) (y u)) = (x^[b.val]) (y u) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
        have h2 : (x^[b.val]) ((x^[a.val - b.val]) (y u)) = (x^[b.val]) (y u) := by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
        have h3 : (x^[a.val - b.val]) (y u) = y u := (x.bijective.iterate b.val).1 h2
        exact hxq_min' ⟨a.val - b.val, hdiff.2⟩ hdiff.1 h3
    have horb : orbSet x (y u) = Finset.univ.image (fun k : Fin q => (x^[k.val]) (y u)) := by
      ext v; simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hv
        obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
        refine ⟨⟨n % q, Nat.mod_lt n hq_pos⟩, ?_⟩
        have hper : ∀ m : ℕ, (x ^ (q * m)) (y u) = y u := by
          have hqpow : (x ^ q) (y u) = y u := by rw [Equiv.Perm.coe_pow]; exact hxq_cyc'
          intro m
          induction m with
          | zero => simp
          | succ k ih =>
            rw [Nat.mul_succ, pow_add, Perm.mul_apply, hqpow, ih]
        have hdiv : n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
        conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
        rw [Equiv.Perm.coe_pow]
      · rintro ⟨k, rfl⟩
        exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
    rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsc_e : x.SameCycle (y u) e :=
    ⟨(ke : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow, hy_u, hfx_iter]; exact hke⟩
  have hsc_ze : x.SameCycle (y u) (z⁻¹ e) := by
    have hzinv : z⁻¹ e = (x^[kze]) (y u) := (Perm.inv_eq_iff_eq).mpr (by
      rw [hy_u, hfx_iter, hfz_val]; exact hkze.symm)
    rw [hzinv]
    exact ⟨(kze : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  refine ⟨x, y, z, u, e, hxyz, htr, ?_, ?_, ?_, hoL_x, hoL_y, hsc_e, hsc_e.symm.trans hsc_ze⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

-- Concrete Base: Base_p3_123 (d=11, p=3, q=7, s=1, b={2,3,3,3}, c={2,2,2,2,2,1})
private lemma base_p3Q_123 :
    HasP3Q 11 7 1 (2 ::ₘ 3 ::ₘ 3 ::ₘ {3}) (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2}) :=
  mkP3Q (d := 11) (q := 7) (s := 1) (by decide)
    [[0, 1], [2, 10, 9], [3, 4, 5], [6, 8, 7]]
    [[0, 5], [1, 6], [3, 4], [7, 9], [8, 10]]
    [[0, 6, 9, 8, 1, 5, 3], [2, 7, 10]]
    ![1, 0, 10, 4, 5, 3, 8, 6, 7, 2, 9] ![5, 6, 2, 4, 3, 0, 1, 9, 10, 7, 8] ![6, 5, 7, 0, 4, 3, 9, 10, 1, 8, 2]
    0 1 0 4
    ![[], [false], [false, true, false, false, true, false], [false, true],
      [false, false, true], [true], [true, false], [false, false, true, false],
      [false, true, false], [true, false, false, true, false], [true, false, true, false]]
    (2 ::ₘ 3 ::ₘ 3 ::ₘ {3}) (1 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma multiset_eq_123 {s : Multiset ℕ} (h : ∀ x ∈ s, x = 1 ∨ x = 2 ∨ x = 3) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 +
      Multiset.replicate (s.count 3) 3 := by
  ext t
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · by_cases ht2 : t = 2
    · subst ht2; simp
    · by_cases ht3 : t = 3
      · subst ht3; simp
      · simp only [if_neg (Ne.symm ht1), if_neg (Ne.symm ht2), if_neg (Ne.symm ht3), add_zero]
        exact Multiset.count_eq_zero.mpr (fun hm => by rcases h t hm with rfl | rfl | rfl <;> contradiction)

-- Branch 2 for p = 3: c ⊆ {1, 2} (with 1 ∈ c) and  ⊆ {1, 2, 3},  = 3 :: q :: replicate s 1, s ≥ 2
private lemma realizable_p3_one12_vs_123 {d q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hs2 : 2 ≤ s) (hsum_card : (2 + s) + b.card + c.card = d + 2)
    (hq_eq : 3 + q + s = d) (h1c : 1 ∈ c)
    (hb123 : ∀ x ∈ b, x = 1 ∨ x = 2 ∨ x = 3) (hc12 : ∀ y ∈ c, y = 1 ∨ y = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set j := b.count 1
  set k := b.count 2
  set l := b.count 3
  set r := c.count 1
  set m := c.count 2
  have hr1 : 1 ≤ r := Multiset.count_pos.mpr h1c
  have hb_eq : b = Multiset.replicate j 1 + Multiset.replicate k 2 + Multiset.replicate l 3 :=
    multiset_eq_123 hb123
  have hc_eq : c = Multiset.replicate r 1 + Multiset.replicate m 2 := by
    have h1 := multiset_eq_123 (fun y hy => by rcases hc12 y hy with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    have hc3 : c.count 3 = 0 := Multiset.count_eq_zero.mpr (fun hm => by rcases hc12 3 hm with h | h <;> omega)
    rw [hc3, Multiset.replicate_zero, add_zero] at h1; exact h1
  have hb_card : b.card = j + k + l := by conv_lhs => rw [hb_eq]; simp
  have hc_card : c.card = r + m := by conv_lhs => rw [hc_eq]; simp
  have hb_sum : j + 2 * k + 3 * l = d := by
    have := congrArg Multiset.sum hb_eq; rw [hb.2.1] at this; simp at this; omega
  have hc_sum : r + 2 * m = d := by
    have := congrArg Multiset.sum hc_eq; rw [hc.2.1] at this; simp at this; omega
  have hl_eq : l = j + r + 2 * s := by omega
  have hm_eq : m = 2 * j + r + 3 * s + k := by omega
  have h1 := p3Q_subdiv_iter k
    (p3Q_gadgetB2_iter (s - 2)
      (p3Q_gadgetL2_iter (r - 1)
        (p3Q_gadgetL1_iter j base_p3Q_123)))
  have h2 := h1.cast (d' := d - 4) (q' := q - 3) (s' := s - 1)
    (b' := 2 ::ₘ (Multiset.replicate j 1 + Multiset.replicate k 2 + Multiset.replicate (l - 2) 3))
    (c' := Multiset.replicate r 1 + Multiset.replicate (m - 2) 2)
    (by omega) (by omega) (by omega)
    (by ext t; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_singleton]; split_ifs <;> omega)
    (by ext t; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_singleton]; split_ifs <;> omega)
  rcases p3Q_gadgetB_raw h2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast (by omega : d - 4 + 4 = d)
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, (by omega : q - 3 + 3 = q), (by omega : s - 1 + 1 = s)]
  · rw [hfy, hb_eq]
    ext t; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
  · rw [hfz, hc_eq]
    ext t; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega

/-! ### Section 4D: Complete `p = 3` Theorem, Star-Peelable `4 ≤ p ≤ q` Family, and Section 5 Main Theorem -/

private lemma ne_zero_of_mem {α : Type*} {s : Multiset α} {a : α} (h : a ∈ s) : s ≠ 0 :=
  fun h0 => Multiset.notMem_zero a (h0 ▸ h)

private lemma mkP3LeafQ {d q s : ℕ} (hd : 0 < d) (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d)
    (u : Fin d) (paths : Fin d → List Bool)
    (b c : Multiset ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
      Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
      Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
      Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hfy_val : ∀ v : Fin d, formPermProd Ly v = fy v)
    (hfz_val : ∀ v : Fin d, formPermProd Lz v = fz v)
    (hfx_val : ∀ v : Fin d, formPermProd Lx v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v)
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = 3 ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = 1 ::ₘ b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hyu_fix : fy u = u)
    (hxq_cyc : (fx^[q]) (fy u) = fy u)
    (hxq_min : ∀ k : Fin q, 0 < k.val → (fx^[k.val]) (fy u) ≠ fy u) :
    HasP3LeafQ d q s b c := by
  let y := formPermProd Ly
  let z := formPermProd Lz
  let x := formPermProd Lx
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hy_u : y u = fy u := hfy_val u
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx
    rw [hx_inv, mul_assoc, inv_mul_cancel]
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    intro i j
    have hgi : applyPath y z (paths i) ⟨0, hd⟩ = i := by
      rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
    have hgj : applyPath y z (paths j) ⟨0, hd⟩ = j := by
      rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
    refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
      Subgroup.mul_mem _ (applyPath_mem y z (paths j))
        (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
    change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
    have hinv : (applyPath y z (paths i))⁻¹ i = ⟨0, hd⟩ :=
      ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
    rw [hinv, hgj]
  have hoL_y : oL y u = 1 := (oL_eq_one_iff y u).mpr (by rw [hy_u]; exact hyu_fix)
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have hmem : 0 ∈ fullCycleType x := by
      rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]; simp
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
    rcases hmem with hct | ⟨_, h1⟩
    · have := two_le_of_mem_cycleType hct; omega
    · omega
  have hoL_x : oL x (y u) = q := by
    have hxq_cyc' : (x^[q]) (y u) = y u := by rw [hy_u, hfx_iter]; exact hxq_cyc
    have hxq_min' : ∀ k : Fin q, 0 < k.val → (x^[k.val]) (y u) ≠ y u := by
      intro k hk; rw [hy_u, hfx_iter]; exact hxq_min k hk
    have hinj : Function.Injective (fun k : Fin q => (x^[k.val]) (y u)) := by
      intro a b hab
      by_contra hne
      have hlt_or : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
      rcases hlt_or with hlt | hlt
      · have hdiff : 0 < b.val - a.val ∧ b.val - a.val < q := by omega
        have h1 : (x^[b.val - a.val]) ((x^[a.val]) (y u)) = (x^[a.val]) (y u) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
        have h2 : (x^[a.val]) ((x^[b.val - a.val]) (y u)) = (x^[a.val]) (y u) := by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
        have h3 : (x^[b.val - a.val]) (y u) = y u := (x.bijective.iterate a.val).1 h2
        exact hxq_min' ⟨b.val - a.val, hdiff.2⟩ hdiff.1 h3
      · have hdiff : 0 < a.val - b.val ∧ a.val - b.val < q := by omega
        have h1 : (x^[a.val - b.val]) ((x^[b.val]) (y u)) = (x^[b.val]) (y u) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
        have h2 : (x^[b.val]) ((x^[a.val - b.val]) (y u)) = (x^[b.val]) (y u) := by
          rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
        have h3 : (x^[a.val - b.val]) (y u) = y u := (x.bijective.iterate b.val).1 h2
        exact hxq_min' ⟨a.val - b.val, hdiff.2⟩ hdiff.1 h3
    have horb : orbSet x (y u) = Finset.univ.image (fun k : Fin q => (x^[k.val]) (y u)) := by
      ext v; simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hv
        obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
        refine ⟨⟨n % q, Nat.mod_lt n hq_pos⟩, ?_⟩
        have hper : ∀ m : ℕ, (x ^ (q * m)) (y u) = y u := by
          have hqpow : (x ^ q) (y u) = y u := by rw [Equiv.Perm.coe_pow]; exact hxq_cyc'
          intro m; induction m with
          | zero => simp
          | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hqpow, ih]
        have hdiv : n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
        conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
        rw [Equiv.Perm.coe_pow]
      · rintro ⟨k, rfl⟩
        exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
    rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨x, y, z, u, hxyz, htr, ?_, ?_, ?_, hoL_y, hoL_x⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

-- Concrete Base_13 (d=10, p=3, q=5, s=2, b={3,3,3,1}, c={3,3,3,1}, white leaf u=0 on Face Q=5)
private lemma base_p3L_13 :
    HasP3LeafQ 10 5 2 (3 ::ₘ 3 ::ₘ {3}) (1 ::ₘ 3 ::ₘ 3 ::ₘ {3}) :=
  mkP3LeafQ (d := 10) (q := 5) (s := 2) (by decide)
    [[1, 9, 8], [2, 6, 7], [3, 4, 5]]
    [[0, 8, 7], [2, 5, 6], [3, 9, 4]]
    [[0, 7, 5, 9, 1], [2, 8, 3]]
    ![0, 9, 6, 4, 5, 3, 7, 2, 1, 8]
    ![8, 1, 5, 9, 3, 6, 2, 0, 7, 4]
    ![7, 0, 8, 2, 4, 9, 6, 5, 3, 1]
    0
    ![[], [false, true], [false, true, true], [true, true, false, false, true],
      [true, false, false, true], [true, false, true, true],
      [false, false, true, true], [true, true], [true], [false, false, true]]
    (3 ::ₘ 3 ::ₘ {3}) (1 ::ₘ 3 ::ₘ 3 ::ₘ {3})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- Branch 1 for p = 3: `b, c ⊆ {1, 3}` with `1 ∈ b ∧ 1 ∈ c`, `a = 3 :: q :: replicate s 1`, `s ≥ 2`
private lemma realizable_p3_subset13 {d q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hs2 : 2 ≤ s) (hsum_card : (2 + s) + b.card + c.card = d + 2)
    (hq_eq : 3 + q + s = d) (h1b : 1 ∈ b) (h1c : 1 ∈ c)
    (hb13 : ∀ x ∈ b, x = 1 ∨ x = 3) (hc13 : ∀ y ∈ c, y = 1 ∨ y = 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmain : ∀ (b c : Multiset ℕ), Branch d b → Branch d c →
      (2 + s) + b.card + c.card = d + 2 → 1 ∈ b → 1 ∈ c →
      (∀ x ∈ b, x = 1 ∨ x = 3) → (∀ y ∈ c, y = 1 ∨ y = 3) →
      c.count 3 ≤ b.count 3 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b c hb hc hsc h1b h1c hb13 hc13 hkc_le
    set jb := b.count 1
    set kb := b.count 3
    set jc := c.count 1
    set kc := c.count 3
    have hjb1 : 1 ≤ jb := Multiset.count_pos.mpr h1b
    have hjc1 : 1 ≤ jc := Multiset.count_pos.mpr h1c
    have hb_eq : b = Multiset.replicate jb 1 + Multiset.replicate kb 3 := multiset_eq_13 hb13
    have hc_eq : c = Multiset.replicate jc 1 + Multiset.replicate kc 3 := multiset_eq_13 hc13
    have hb_card : b.card = jb + kb := by conv_lhs => rw [hb_eq]; simp
    have hc_card : c.card = jc + kc := by conv_lhs => rw [hc_eq]; simp
    have hb_sum : jb + 3 * kb = d := by
      have := congrArg Multiset.sum hb_eq; rw [hb.2.1] at this; simp at this; omega
    have hc_sum : jc + 3 * kc = d := by
      have := congrArg Multiset.sum hc_eq; rw [hc.2.1] at this; simp at this; omega
    set t := kb - kc
    have hjc_eq : jc = jb + 3 * t := by omega
    have hkc_eq : kc = s + t + jb := by omega
    have h1 := p3L_gadget_skew_iter t
      (p3L_gadget_add_11_iter (jb - 1)
        (p3L_gadget_33_digon_iter (s - 2) base_p3L_13))
    have hres : HasP3LeafQ d q s (Multiset.replicate (jb - 1) 1 + Multiset.replicate kb 3) c :=
      h1.cast (by omega) (by omega) (by omega)
        (by
          ext r; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
            Multiset.count_singleton]; split_ifs <;> omega)
        (by
          rw [hc_eq]
          ext r; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate,
            Multiset.count_singleton]; split_ifs <;> omega)
    rcases hres.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, hfz, hxyz, htr⟩
    rw [hfy, hb_eq]
    ext r; simp [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega
  by_cases hle : c.count 3 ≤ b.count 3
  · exact hmain b c hb hc hsum_card h1b h1c hb13 hc13 hle
  · exact realizable_swap_bc (hmain c b hc hb (by omega) h1c h1b hc13 hb13 (by omega))

-- Helper to remove `k` copies of `1` from a multiset with `k ≤ s.count 1`
private lemma multiset_sub_replicate_one {s : Multiset ℕ} {k : ℕ} (hk : k ≤ s.count 1) :
    ∃ r : Multiset ℕ, s = Multiset.replicate k 1 + r := by
  induction k with
  | zero => exact ⟨s, by simp⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨r, hr⟩
    have h1r : 1 ∈ r := by
      have hc := congrArg (Multiset.count 1) hr
      simp only [Multiset.count_add, Multiset.count_replicate_self] at hc
      exact Multiset.count_pos.mp (by omega)
    refine ⟨r.erase 1, ?_⟩
    rw [hr, Multiset.replicate_succ]
    conv_lhs => rw [← Multiset.cons_erase h1r]
    simp only [← Multiset.singleton_add]; abel

-- Family 2: Star-Peelable `4 ≤ p ≤ q` (or `3 ≤ p ≤ q`) with `1 ∈ b ∧ 1 ∈ c`
private lemma realizable_h1_star_side {d p q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hp3 : 3 ≤ p) (hs2 : 2 ≤ s)
    (hsum_card : (2 + s) + b.card + c.card = d + 2) (hq_eq : p + q + s = d)
    (h1b : 1 ∈ b) (hc1_ge : p - 1 ≤ c.count 1) (hvb_ex : ∃ v ∈ b, p + 1 ≤ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hvb_ex with ⟨vb, hvb_in, hvb_ge⟩
  have hvb_le_d : vb ≤ d := hb.2.1 ▸ Multiset.le_sum_of_mem hvb_in
  rcases multiset_sub_replicate_one hc1_ge with ⟨c0, hc_split⟩
  have hc0_card : c0.card + (p - 1) = c.card := by
    have := congrArg Multiset.card hc_split; simp at this; omega
  have hc0_sum : c0.sum + (p - 1) = d := by
    have := congrArg Multiset.sum hc_split; rw [hc.2.1] at this; simp at this; omega
  have hc0_ne : c0 ≠ 0 := by
    intro h0; rw [h0] at hc0_sum hc0_card; simp at hc0_sum hc0_card
    have h1 : d ≤ c.card := by omega
    have h2 : c.card < d := by
      have hpos := hb.1 vb hvb_in
      have h4 : 2 + s ≤ b.card ∨ b.card ≥ 1 := Or.inr (Multiset.card_pos.mpr (ne_zero_of_mem h1b))
      omega
    omega
  have hc0_pos : ∀ y ∈ c0, 0 < y := fun y hy => hc.1 y (hc_split ▸ Multiset.mem_add.mpr (Or.inr hy))
  have hb_card2 : 2 ≤ b.card := by
    have h1_in_ber' : 1 ∈ b.erase vb := (Multiset.mem_erase_of_ne (by omega)).mpr h1b
    have hpos : 1 ≤ (b.erase vb).card := Multiset.card_pos.mpr (ne_zero_of_mem h1_in_ber')
    have hce := congrArg Multiset.card (Multiset.cons_erase hvb_in)
    rw [Multiset.card_cons] at hce; omega
  have hb0_card : (b.erase vb).card = b.card - 1 := by
    rw [Multiset.card_erase_of_mem hvb_in, Nat.pred_eq_sub_one]
  have hb0_sum : (vb - (p - 1)) + (b.erase vb).sum = d - (p - 1) := by
    have h1 := congrArg Multiset.sum (Multiset.cons_erase hvb_in)
    rw [hb.2.1, Multiset.sum_cons] at h1
    have hle1 : p - 1 ≤ vb := by omega
    have hadd : (vb - (p - 1)) + (b.erase vb).sum + (p - 1) = d := by
      calc (vb - (p - 1)) + (b.erase vb).sum + (p - 1)
          = ((vb - (p - 1)) + (p - 1)) + (b.erase vb).sum := by ring
        _ = vb + (b.erase vb).sum := by rw [Nat.sub_add_cancel hle1]
        _ = d := h1
    exact Nat.eq_sub_of_add_eq hadd
  have hc0_sum_sub : c0.sum = d - (p - 1) := Nat.eq_sub_of_add_eq hc0_sum
  have h1_in_ber : 1 ∈ b.erase vb := (Multiset.mem_erase_of_ne (by omega)).mpr h1b
  by_cases hcond : 3 ≤ vb - (p - 1) ∨ ∃ y ∈ c0, 3 ≤ y
  · -- Primary: k2 = 0, k1 = p - 2, m = 1, w0 = vb - (p - 1) >= 2!
    have hg1 : (((vb - (p - 1)) ::ₘ b.erase vb) + c0).gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1_in_ber)))
    have hn_le : (b.erase vb).card + 1 + c0.card ≤ d - (p - 1) := by
      apply Nat.le_sub_of_add_le
      omega
    have hw0_ge2 : 2 ≤ vb - (p - 1) := by
      apply Nat.le_sub_of_add_le
      omega
    have hdim : d - (p - 1) + 1 + (p - 2) + 0 = d := by
      have hle_d : p - 1 ≤ d := by clear * - hp3 hq_eq; omega
      have h1 : 1 + (p - 2 + 0) = p - 1 := by clear * - hp3; omega
      rw [add_assoc, add_assoc, h1, Nat.sub_add_cancel hle_d]
    have hp_eq : 2 + (p - 2) + 0 = p := by clear * - hp3; omega
    have hq_calc : (b.erase vb).card + c0.card = q := by
      clear * - hp3 hb_card2 hb0_card hc0_card hsum_card hq_eq; omega
    have hs_calc : d - (p - 1) + 1 - (q + 2) = s := by
      have hle_d : p - 1 ≤ d := by omega
      have h2 : (d - (p - 1) + 1) + (p - 1) = (q + 2 + s) + (p - 1) := by
        calc (d - (p - 1) + 1) + (p - 1) = (d - (p - 1) + (p - 1)) + 1 := by ring
          _ = d + 1 := by rw [Nat.sub_add_cancel hle_d]
          _ = (q + 2 + s) + (p - 1) := by omega
      have h1 : d - (p - 1) + 1 = q + 2 + s := Nat.add_right_cancel h2
      rw [h1, Nat.add_sub_cancel_left]
    have hvb_eq : vb - (p - 1) + 1 + (p - 2) = vb := by
      have hle1 : p - 1 ≤ vb := by omega
      have h1 : 1 + (p - 2) = p - 1 := by omega
      rw [add_assoc, h1, Nat.sub_add_cancel hle1]
    have hdig := universal_multiTree_digonAt ((b.erase vb).card + 1 + c0.card) rfl hc0_ne
      hw0_ge2
      (fun x hx => hb.1 x (Multiset.mem_of_mem_erase hx)) hc0_pos
      hb0_sum hc0_sum_sub hn_le
      (by rw [hg1, one_mul]; exact le_trans (Nat.sub_le _ 1) hn_le)
      (by rcases hcond with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    have hds := digonAt_to_p_doubleStar (d := d - (p - 1)) (m := 1) (w := vb - (p - 1))
      (k1 := p - 2) (k2 := 0) (b_rem := b.erase vb) (c := c0) (by decide)
      (by simpa [add_assoc, add_comm, add_left_comm] using hn_le) hdig
    rw [hp_eq, hq_calc, hs_calc, hvb_eq, Multiset.replicate_zero, zero_add,
      Multiset.cons_erase hvb_in] at hds
    have hc_eq' : (1 + 0) ::ₘ (Multiset.replicate (p - 2) 1 + c0) = c := by
      rw [hc_split, show p - 1 = (p - 2) + 1 from by omega, Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; abel
    rw [hc_eq'] at hds
    exact realizable_cast hdim hds
  · -- Fallback: vb = p + 1 and c0 ⊆ {1, 2}! Pick vc = 2 ∈ c0, k2 = 1 (1 ∈ b), k1 = p - 3, m = 1, w0 = 3!
    push Not at hcond
    have hvb_eq : vb = p + 1 := by omega
    have h2_in_c0 : 2 ∈ c0 := by
      by_contra h2n
      have hall1 : ∀ y ∈ c0, y = 1 := fun y hy => by
        have hpos := hc0_pos y hy; have hlt := hcond.2 y hy
        have hne : y ≠ 2 := fun h => h2n (h ▸ hy); omega
      have hcs : c0.sum = c0.card := by
        have hrep : c0 = Multiset.replicate c0.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
        conv_lhs => rw [hrep]; simp
      have hc_all1 : c.sum = c.card := by omega
      have h2d : 1 < d - c.card := by
        have := Multiset.card_pos.mpr (ne_zero_of_mem h1b); omega
      omega
    have h2_in_c : 2 ∈ c := hc_split ▸ Multiset.mem_add.mpr (Or.inr h2_in_c0)
    rcases multiset_sub_replicate_one (by omega : p - 3 ≤ c.count 1) with ⟨c1_rem, hc_sp2⟩
    have h2_in_c1 : 2 ∈ c1_rem := by
      have hm := h2_in_c; rw [hc_sp2, Multiset.mem_add, Multiset.mem_replicate] at hm
      rcases hm with ⟨_, h⟩ | h
      · omega
      · exact h
    set c_fin := c1_rem.erase 2
    set b_fin := (b.erase vb).erase 1
    have hc_fin_eq : c = 2 ::ₘ (Multiset.replicate (p - 3) 1 + c_fin) := by
      rw [hc_sp2, ← Multiset.cons_erase h2_in_c1]
      simp only [← Multiset.singleton_add]; abel
    have h1_in_cfin : 1 ∈ c_fin := by
      have hc_cnt := congrArg (Multiset.count 1) hc_fin_eq
      simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate_self,
        show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hc_cnt
      exact Multiset.count_pos.mp (by omega)
    have hc_fin_ne : c_fin ≠ 0 := ne_zero_of_mem h1_in_cfin
    have hbf_card : b_fin.card = b.card - 2 := by
      rw [Multiset.card_erase_of_mem h1_in_ber, hb0_card, Nat.pred_eq_sub_one]; omega
    have hcf_card : c_fin.card + (p - 2) = c.card := by
      have := congrArg Multiset.card hc_fin_eq; simp at this; omega
    have hbf_sum : 3 + b_fin.sum = d - (p - 1) := by
      have h1 := congrArg Multiset.sum (Multiset.cons_erase h1_in_ber)
      rw [Multiset.sum_cons] at h1
      have h2 := congrArg Multiset.sum (Multiset.cons_erase hvb_in)
      rw [hb.2.1, Multiset.sum_cons] at h2
      dsimp only [b_fin]
      apply Nat.eq_sub_of_add_eq
      omega
    have hcf_sum : c_fin.sum = d - (p - 1) := by
      have := congrArg Multiset.sum hc_fin_eq; rw [hc.2.1] at this; simp at this
      apply Nat.eq_sub_of_add_eq
      omega
    have hg1 : ((3 ::ₘ b_fin) + c_fin).gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h1_in_cfin))
    have hn_le2 : b_fin.card + 1 + c_fin.card ≤ d - (p - 1) := by
      apply Nat.le_sub_of_add_le; omega
    have hdim : d - (p - 1) + 1 + (p - 3) + 1 = d := by
      have hle_d : p - 1 ≤ d := by omega
      have h1 : 1 + (p - 3 + 1) = p - 1 := by omega
      rw [add_assoc, add_assoc, h1, Nat.sub_add_cancel hle_d]
    have hp_eq : 2 + (p - 3) + 1 = p := by omega
    have hq_calc : b_fin.card + c_fin.card = q := by omega
    have hs_calc : d - (p - 1) + 1 - (q + 2) = s := by
      have hle_d : p - 1 ≤ d := by omega
      have h2 : (d - (p - 1) + 1) + (p - 1) = (q + 2 + s) + (p - 1) := by
        calc (d - (p - 1) + 1) + (p - 1) = (d - (p - 1) + (p - 1)) + 1 := by ring
          _ = d + 1 := by rw [Nat.sub_add_cancel hle_d]
          _ = (q + 2 + s) + (p - 1) := by omega
      have h1 : d - (p - 1) + 1 = q + 2 + s := Nat.add_right_cancel h2
      rw [h1, Nat.add_sub_cancel_left]
    have hvb_calc : 3 + 1 + (p - 3) = vb := by omega
    have hdig := universal_multiTree_digonAt (b_fin.card + 1 + c_fin.card) rfl hc_fin_ne
      (by decide : 2 ≤ 3)
      (fun x hx => hb.1 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)))
      (fun y hy => hc.1 y (hc_fin_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy))))
      hbf_sum hcf_sum hn_le2
      (by rw [hg1, one_mul]; exact le_trans (Nat.sub_le _ 1) hn_le2) (Or.inl (le_refl 3))
    have hds := digonAt_to_p_doubleStar (d := d - (p - 1)) (m := 1) (w := 3)
      (k1 := p - 3) (k2 := 1) (b_rem := b_fin) (c := c_fin) (by decide)
      (by simpa [add_assoc, add_comm, add_left_comm] using hn_le2) hdig
    rw [hp_eq, hq_calc, hs_calc, hvb_calc] at hds
    have hb_eq' : Multiset.replicate 1 1 + (vb ::ₘ b_fin) = b := by
      rw [Multiset.replicate_one, ← Multiset.cons_erase hvb_in, ← Multiset.cons_erase h1_in_ber]
      simp only [← Multiset.singleton_add, b_fin]; abel
    rw [hb_eq', show 1 + 1 = 2 from rfl, ← hc_fin_eq] at hds
    exact realizable_cast hdim hds

-- Move A helper for p = 3: k1 = 0, k2 = 1, b1 = [1], vc in c (vc >= 2), vb in b (vc < vb), vc <= s + 2
private lemma p3_moveA {d q s vb vc : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hs2 : 2 ≤ s) (hsum_card : (2 + s) + b.card + c.card = d + 2) (hq_eq : 3 + q + s = d)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c)
    (hvb_in : vb ∈ b) (hvc_in : vc ∈ c) (hvc2 : 2 ≤ vc) (hlt : vc < vb) (hvc_le : vc ≤ s + 2)
    (hcond : 3 ≤ vb - vc + 1 ∨ ∃ y ∈ c.erase vc, 3 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1_in_ber : 1 ∈ b.erase vb := (Multiset.mem_erase_of_ne (by omega)).mpr h1b
  have h1_in_cer : 1 ∈ c.erase vc := (Multiset.mem_erase_of_ne (by omega)).mpr h1c
  set b0 := (b.erase vb).erase 1
  set c0 := c.erase vc
  have hc0_ne : c0 ≠ 0 := ne_zero_of_mem h1_in_cer
  have hvb_le_d : vb ≤ d := hb.2.1 ▸ Multiset.le_sum_of_mem hvb_in
  have hvc_le_d : vc ≤ d := hc.2.1 ▸ Multiset.le_sum_of_mem hvc_in
  have hb_card2 : 2 ≤ b.card := by
    have hpos : 1 ≤ (b.erase vb).card := Multiset.card_pos.mpr (ne_zero_of_mem h1_in_ber)
    have hce := congrArg Multiset.card (Multiset.cons_erase hvb_in)
    rw [Multiset.card_cons] at hce; omega
  have hc_card2 : 2 ≤ c.card := by
    have hpos : 1 ≤ (c.erase vc).card := Multiset.card_pos.mpr (ne_zero_of_mem h1_in_cer)
    have hce := congrArg Multiset.card (Multiset.cons_erase hvc_in)
    rw [Multiset.card_cons] at hce; omega
  have hb0_card : b0.card = b.card - 2 := by
    rw [Multiset.card_erase_of_mem h1_in_ber, Multiset.card_erase_of_mem hvb_in,
      Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
  have hc0_card : c0.card = c.card - 1 := by
    rw [Multiset.card_erase_of_mem hvc_in, Nat.pred_eq_sub_one]
  have hb0_sum : (vb - vc + 1) + b0.sum = d - vc := by
    have h1 := congrArg Multiset.sum (Multiset.cons_erase hvb_in)
    have h2 := congrArg Multiset.sum (Multiset.cons_erase h1_in_ber)
    rw [hb.2.1, Multiset.sum_cons] at h1; rw [Multiset.sum_cons] at h2; dsimp only [b0]; omega
  have hc0_sum : c0.sum = d - vc := by
    have := congrArg Multiset.sum (Multiset.cons_erase hvc_in)
    rw [hc.2.1, Multiset.sum_cons] at this; dsimp only [c0]; omega
  have hg1 : (((vb - vc + 1) ::ₘ b0) + c0).gcd = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h1_in_cer))
  have hdig := universal_multiTree_digonAt (b0.card + 1 + c0.card) rfl hc0_ne
    (by omega : 2 ≤ vb - vc + 1)
    (fun x hx => hb.1 x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)))
    (fun y hy => hc.1 y (Multiset.mem_of_mem_erase hy))
    hb0_sum hc0_sum (by omega) (by rw [hg1, one_mul]; omega)
    (by rcases hcond with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
  have hds := digonAt_to_p_doubleStar (d := d - vc) (m := vc - 1) (w := vb - vc + 1)
    (k1 := 0) (k2 := 1) (b_rem := b0) (c := c0) (by omega) (by omega) hdig
  have hdim : d - vc + (vc - 1) + 0 + 1 = d := by omega
  have hp_eq : 2 + 0 + 1 = 3 := rfl
  have hq_calc : b0.card + c0.card = q := by omega
  have hs_calc : d - vc + (vc - 1) - (q + 2) = s := by omega
  have hvb_calc : vb - vc + 1 + (vc - 1) + 0 = vb := by omega
  have hvc_calc : vc - 1 + 1 = vc := by omega
  rw [hp_eq, hq_calc, hs_calc, hvb_calc, hvc_calc, Multiset.replicate_zero, zero_add] at hds
  have hb_eq' : Multiset.replicate 1 1 + (vb ::ₘ b0) = b := by
    rw [Multiset.replicate_one, ← Multiset.cons_erase hvb_in, ← Multiset.cons_erase h1_in_ber]
    simp only [← Multiset.singleton_add, b0]; abel
  rw [hb_eq', Multiset.cons_erase hvc_in] at hds
  exact realizable_cast hdim hds

-- Complete p = 3 (`3 ∈ a`) theorem for H1.R1.H1 (`1 ∈ b ∧ 1 ∈ c`)
private lemma realizable_h1_p3 {d q s : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hs2 : 2 ≤ s) (hb4 : 2 + s ≤ b.card) (hbc : b.card ≤ c.card)
    (hsum_card : (2 + s) + b.card + c.card = d + 2) (hq_eq : 3 + q + s = d)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 3 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h13 : (∀ x ∈ b, x = 1 ∨ x = 3) ∧ (∀ y ∈ c, y = 1 ∨ y = 3)
  · exact realizable_p3_subset13 hb hc hs2 hsum_card hq_eq h1b h1c h13.1 h13.2
  · by_cases h123a : (∀ x ∈ b, x = 1 ∨ x = 2 ∨ x = 3) ∧ (∀ y ∈ c, y = 1 ∨ y = 2)
    · exact realizable_p3_one12_vs_123 hb hc hs2 hsum_card hq_eq h1c h123a.1 h123a.2
    · by_cases h123b : (∀ y ∈ c, y = 1 ∨ y = 2 ∨ y = 3) ∧ (∀ x ∈ b, x = 1 ∨ x = 2)
      · exact realizable_swap_bc (realizable_p3_one12_vs_123 hc hb hs2 (by omega) hq_eq h1b h123b.1 h123b.2)
      · have hb_ge2_ne : b.filter (2 ≤ ·) ≠ 0 := by
          intro h0
          have hall1 : ∀ x ∈ b, x = 1 := fun x hx => by
            have hpos := hb.1 x hx
            have hnot2 : ¬ 2 ≤ x := fun h2 => by
              have := Multiset.mem_filter.mpr ⟨hx, h2⟩; rw [h0] at this; exact Multiset.notMem_zero x this
            omega
          have hbs : b.sum = b.card := by
            have hrep : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
            conv_lhs => rw [hrep]; simp
          rw [hb.2.1] at hbs; omega
        have hc_ge2_ne : c.filter (2 ≤ ·) ≠ 0 := by
          intro h0
          have hall1 : ∀ y ∈ c, y = 1 := fun y hy => by
            have hpos := hc.1 y hy
            have hnot2 : ¬ 2 ≤ y := fun h2 => by
              have := Multiset.mem_filter.mpr ⟨hy, h2⟩; rw [h0] at this; exact Multiset.notMem_zero y this
            omega
          have hcs : c.sum = c.card := by
            have hrep : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
            conv_lhs => rw [hrep]; simp
          rw [hc.2.1] at hcs; omega
        rcases multiset_min_exists hb_ge2_ne with ⟨mb, hmb_f, hmb_le⟩
        rcases multiset_max_exists hb_ge2_ne with ⟨Mb, hMb_f, hMb_ge⟩
        rcases multiset_min_exists hc_ge2_ne with ⟨mc, hmc_f, hmc_le⟩
        rcases multiset_max_exists hc_ge2_ne with ⟨Mc, hMc_f, hMc_ge⟩
        have hmb_in : mb ∈ b := (Multiset.mem_filter.mp hmb_f).1
        have hmb2 : 2 ≤ mb := (Multiset.mem_filter.mp hmb_f).2
        have hMb_in : Mb ∈ b := (Multiset.mem_filter.mp hMb_f).1
        have hMb2 : 2 ≤ Mb := (Multiset.mem_filter.mp hMb_f).2
        have hmc_in : mc ∈ c := (Multiset.mem_filter.mp hmc_f).1
        have hmc2 : 2 ≤ mc := (Multiset.mem_filter.mp hmc_f).2
        have hMc_in : Mc ∈ c := (Multiset.mem_filter.mp hMc_f).1
        have hMc2 : 2 ≤ Mc := (Multiset.mem_filter.mp hMc_f).2
        -- Check Move B (Star-Peelable at p = 3) first!
        by_cases hmb_star : 2 ≤ c.count 1 ∧ 4 ≤ Mb
        · exact realizable_h1_star_side hb hc (le_refl 3) hs2 hsum_card hq_eq h1b
            (by omega) ⟨Mb, hMb_in, by omega⟩
        · by_cases hmc_star : 2 ≤ b.count 1 ∧ 4 ≤ Mc
          · exact realizable_swap_bc (realizable_h1_star_side hc hb (le_refl 3) hs2 (by omega) hq_eq h1c
              (by omega) ⟨Mc, hMc_in, by omega⟩)
          · -- Prove min(mb, mc) <= s + 2!
            have hmin_le : min mb mc ≤ s + 2 := by
              by_contra hlt
              have hmb5 : 5 ≤ mb := by omega
              have hmc5 : 5 ≤ mc := by omega
              have hMb4 : 4 ≤ Mb := le_trans (by omega) (hmb_le Mb hMb_f)
              have hMc4 : 4 ≤ Mc := le_trans (by omega) (hmc_le Mc hMc_f)
              have hcb1 : b.count 1 = 1 := by
                have hpos := Multiset.count_pos.mpr h1b; omega
              have hcc1 : c.count 1 = 1 := by
                have hpos := Multiset.count_pos.mpr h1c; omega
              have hbf_card : (b.filter (2 ≤ ·)).card = b.card - 1 := by
                have hsp := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) b)
                have hnot : (b.filter (fun x => ¬ 2 ≤ x)).card = b.count 1 := by
                  have h1 : b.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (b.count 1) 1 := by
                    ext t; rw [Multiset.count_filter, Multiset.count_replicate]
                    by_cases ht1 : t = 1
                    · subst ht1; simp
                    · simp only [if_neg (Ne.symm ht1)]; split_ifs with h; · rfl
                      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hb.1 t hm; omega)
                  rw [h1, Multiset.card_replicate]
                rw [Multiset.card_add, hnot, hcb1] at hsp; omega
              have hcf_card : (c.filter (2 ≤ ·)).card = c.card - 1 := by
                have hsp := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) c)
                have hnot : (c.filter (fun y => ¬ 2 ≤ y)).card = c.count 1 := by
                  have h1 : c.filter (fun y => ¬ 2 ≤ y) = Multiset.replicate (c.count 1) 1 := by
                    ext t; rw [Multiset.count_filter, Multiset.count_replicate]
                    by_cases ht1 : t = 1
                    · subst ht1; simp
                    · simp only [if_neg (Ne.symm ht1)]; split_ifs with h; · rfl
                      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hc.1 t hm; omega)
                  rw [h1, Multiset.card_replicate]
                rw [Multiset.card_add, hnot, hcc1] at hsp; omega
              have hsb := multiset_sum_ge_mul_card (s := b.filter (2 ≤ ·)) (m := 5)
                (fun x hx => le_trans hmb5 (hmb_le x hx))
              have hsc := multiset_sum_ge_mul_card (s := c.filter (2 ≤ ·)) (m := 5)
                (fun y hy => le_trans hmc5 (hmc_le y hy))
              have hbs_le : (b.filter (2 ≤ ·)).sum + 1 ≤ d := by
                have hsp := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) b)
                have h1m : 1 ∈ b.filter (fun x => ¬ 2 ≤ x) := Multiset.mem_filter.mpr ⟨h1b, by decide⟩
                have h1s := Multiset.le_sum_of_mem h1m
                rw [Multiset.sum_add, hb.2.1] at hsp; omega
              have hcs_le : (c.filter (2 ≤ ·)).sum + 1 ≤ d := by
                have hsp := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) c)
                have h1m : 1 ∈ c.filter (fun y => ¬ 2 ≤ y) := Multiset.mem_filter.mpr ⟨h1c, by decide⟩
                have h1s := Multiset.le_sum_of_mem h1m
                rw [Multiset.sum_add, hc.2.1] at hsp; omega
              rw [hbf_card] at hsb; rw [hcf_card] at hsc
              omega
            -- Try Move A (mc < Mb) or Move A swapped (mb < Mc)!
            by_cases hmc_lt : mc < Mb ∧ mc ≤ s + 2
            · have hcond : 3 ≤ Mb - mc + 1 ∨ ∃ y ∈ c.erase mc, 3 ≤ y := by
                by_contra hno; push Not at hno
                have hmc_eq2 : mc = 2 := by
                  by_contra hne2
                  have hmc3 : 3 ≤ mc := by omega
                  have hMb4 : 4 ≤ Mb := by omega
                  have hcc1 : c.count 1 = 1 := by
                    have hpos := Multiset.count_pos.mpr h1c; omega
                  have h1_cer : 1 ∈ c.erase mc := (Multiset.mem_erase_of_ne (by omega)).mpr h1c
                  have hne_c2 : (c.erase mc).erase 1 ≠ 0 :=
                    Multiset.card_pos.mp (by
                      rw [Multiset.card_erase_of_mem h1_cer, Multiset.card_erase_of_mem hmc_in,
                        Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega)
                  rcases Multiset.exists_mem_of_ne_zero hne_c2 with ⟨y0, hy0⟩
                  have hy0_er : y0 ∈ c.erase mc := Multiset.mem_of_mem_erase hy0
                  have hy0_c : y0 ∈ c := Multiset.mem_of_mem_erase hy0_er
                  have hy0_ne1 : y0 ≠ 1 := by
                    intro heq; subst heq
                    have hcnt := Multiset.count_pos.mpr hy0
                    rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by omega : (1 : ℕ) ≠ mc)] at hcnt
                    omega
                  have hy0_ge2 : 2 ≤ y0 := by have := hc.1 y0 hy0_c; omega
                  have hy0_ge3 : 3 ≤ y0 := le_trans hmc3 (hmc_le y0 (Multiset.mem_filter.mpr ⟨hy0_c, hy0_ge2⟩))
                  have := hno.2 y0 hy0_er; omega
                have hMb_eq3 : Mb = 3 := by omega
                apply h123a
                refine ⟨fun x hx => ?_, fun y hy => ?_⟩
                · have hpos := hb.1 x hx
                  by_cases hx2 : 2 ≤ x
                  · have := hMb_ge x (Multiset.mem_filter.mpr ⟨hx, hx2⟩); omega
                  · omega
                · have hpos := hc.1 y hy
                  by_cases hym : y = mc
                  · omega
                  · have := hno.2 y ((Multiset.mem_erase_of_ne hym).mpr hy); omega
              exact p3_moveA hb hc hs2 hsum_card hq_eq h1b h1c hMb_in hmc_in hmc2 hmc_lt.1 hmc_lt.2 hcond
            · by_cases hmb_lt : mb < Mc ∧ mb ≤ s + 2
              · have hcond : 3 ≤ Mc - mb + 1 ∨ ∃ x ∈ b.erase mb, 3 ≤ x := by
                  by_contra hno; push Not at hno
                  have hmb_eq2 : mb = 2 := by
                    by_contra hne2
                    have hmb3 : 3 ≤ mb := by omega
                    have hMc4 : 4 ≤ Mc := by omega
                    have hcb1 : b.count 1 = 1 := by
                      have hpos := Multiset.count_pos.mpr h1b; omega
                    have h1_ber : 1 ∈ b.erase mb := (Multiset.mem_erase_of_ne (by omega)).mpr h1b
                    have hne_b2 : (b.erase mb).erase 1 ≠ 0 :=
                      Multiset.card_pos.mp (by
                        rw [Multiset.card_erase_of_mem h1_ber, Multiset.card_erase_of_mem hmb_in,
                          Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega)
                    rcases Multiset.exists_mem_of_ne_zero hne_b2 with ⟨x0, hx0⟩
                    have hx0_er : x0 ∈ b.erase mb := Multiset.mem_of_mem_erase hx0
                    have hx0_b : x0 ∈ b := Multiset.mem_of_mem_erase hx0_er
                    have hx0_ne1 : x0 ≠ 1 := by
                      intro heq; subst heq
                      have hcnt := Multiset.count_pos.mpr hx0
                      rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by omega : (1 : ℕ) ≠ mb)] at hcnt
                      omega
                    have hx0_ge2 : 2 ≤ x0 := by have := hb.1 x0 hx0_b; omega
                    have hx0_ge3 : 3 ≤ x0 := le_trans hmb3 (hmb_le x0 (Multiset.mem_filter.mpr ⟨hx0_b, hx0_ge2⟩))
                    have := hno.2 x0 hx0_er; omega
                  have hMc_eq3 : Mc = 3 := by omega
                  apply h123b
                  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
                  · have hpos := hc.1 y hy
                    by_cases hy2 : 2 ≤ y
                    · have := hMc_ge y (Multiset.mem_filter.mpr ⟨hy, hy2⟩); omega
                    · omega
                  · have hpos := hb.1 x hx
                    by_cases hxm : x = mb
                    · omega
                    · have := hno.2 x ((Multiset.mem_erase_of_ne hxm).mpr hx); omega
                exact realizable_swap_bc (p3_moveA hc hb hs2 (by omega) hq_eq h1c h1b hMc_in hmb_in hmb2 hmb_lt.1 hmb_lt.2 hcond)
              · -- All non-1 parts of b and c equal the same constant k >= 2!
                exfalso
                have hmb_le_Mb : mb ≤ Mb := hmb_le Mb hMb_f
                have hmc_le_Mc : mc ≤ Mc := hmc_le Mc hMc_f
                have hall_eq : mb = Mb ∧ Mb = mc ∧ mc = Mc := by omega
                rcases hall_eq with ⟨h1, h2, h3⟩
                by_cases hk2 : mb = 2
                · apply h123a
                  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
                  · have hpos := hb.1 x hx
                    by_cases hx2 : 2 ≤ x
                    · have := hMb_ge x (Multiset.mem_filter.mpr ⟨hx, hx2⟩); omega
                    · omega
                  · have hpos := hc.1 y hy
                    by_cases hy2 : 2 ≤ y
                    · have := hMc_ge y (Multiset.mem_filter.mpr ⟨hy, hy2⟩); omega
                    · omega
                · by_cases hk3 : mb = 3
                  · apply h13
                    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
                    · have hpos := hb.1 x hx
                      by_cases hx2 : 2 ≤ x
                      · have := hmb_le x (Multiset.mem_filter.mpr ⟨hx, hx2⟩)
                        have := hMb_ge x (Multiset.mem_filter.mpr ⟨hx, hx2⟩); omega
                      · omega
                    · have hpos := hc.1 y hy
                      by_cases hy2 : 2 ≤ y
                      · have := hmc_le y (Multiset.mem_filter.mpr ⟨hy, hy2⟩)
                        have := hMc_ge y (Multiset.mem_filter.mpr ⟨hy, hy2⟩); omega
                      · omega
                  · -- mb >= 4: Move B failed => b.count 1 = 1 and c.count 1 = 1!
                    have hk4 : 4 ≤ mb := by omega
                    have hcb1 : b.count 1 = 1 := by
                      have hpos := Multiset.count_pos.mpr h1b; omega
                    have hcc1 : c.count 1 = 1 := by
                      have hpos := Multiset.count_pos.mpr h1c; omega
                    have hbf_card : (b.filter (2 ≤ ·)).card = b.card - 1 := by
                      have hsp := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) b)
                      have hnot : (b.filter (fun x => ¬ 2 ≤ x)).card = b.count 1 := by
                        have h1' : b.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (b.count 1) 1 := by
                          ext t; rw [Multiset.count_filter, Multiset.count_replicate]
                          by_cases ht1 : t = 1
                          · subst ht1; simp
                          · simp only [if_neg (Ne.symm ht1)]; split_ifs with h; · rfl
                            · exact Multiset.count_eq_zero.mpr (fun hm => by have := hb.1 t hm; omega)
                        rw [h1', Multiset.card_replicate]
                      rw [Multiset.card_add, hnot, hcb1] at hsp; omega
                    have hsb := multiset_sum_ge_mul_card (s := b.filter (2 ≤ ·)) (m := 4)
                      (fun x hx => le_trans hk4 (hmb_le x hx))
                    have hbs_le : (b.filter (2 ≤ ·)).sum + 1 ≤ d := by
                      have hsp := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) b)
                      have h1m : 1 ∈ b.filter (fun x => ¬ 2 ≤ x) := Multiset.mem_filter.mpr ⟨h1b, by decide⟩
                      have h1s := Multiset.le_sum_of_mem h1m
                      rw [Multiset.sum_add, hb.2.1] at hsp; omega
                    have hcf_card : (c.filter (2 ≤ ·)).card = c.card - 1 := by
                      have hsp := congrArg Multiset.card (Multiset.filter_add_not (2 ≤ ·) c)
                      have hnot : (c.filter (fun y => ¬ 2 ≤ y)).card = c.count 1 := by
                        have h1' : c.filter (fun y => ¬ 2 ≤ y) = Multiset.replicate (c.count 1) 1 := by
                          ext t; rw [Multiset.count_filter, Multiset.count_replicate]
                          by_cases ht1 : t = 1
                          · subst ht1; simp
                          · simp only [if_neg (Ne.symm ht1)]; split_ifs with h; · rfl
                            · exact Multiset.count_eq_zero.mpr (fun hm => by have := hc.1 t hm; omega)
                        rw [h1', Multiset.card_replicate]
                      rw [Multiset.card_add, hnot, hcc1] at hsp; omega
                    have hsc := multiset_sum_ge_mul_card (s := c.filter (2 ≤ ·)) (m := 4)
                      (fun y hy => le_trans hk4 (by have := hmc_le y hy; omega))
                    have hcs_le : (c.filter (2 ≤ ·)).sum + 1 ≤ d := by
                      have hsp := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) c)
                      have h1m : 1 ∈ c.filter (fun y => ¬ 2 ≤ y) := Multiset.mem_filter.mpr ⟨h1c, by decide⟩
                      have h1s := Multiset.le_sum_of_mem h1m
                      rw [Multiset.sum_add, hc.2.1] at hsp; omega
                    rw [hbf_card] at hsb; rw [hcf_card] at hsc
                    -- 4*(|b|-1) + 1 <= d and 4*(|c|-1) + 1 <= d => 4*(|b|+|c|-2) + 2 <= 2*d
                    -- while |b|+|c| = d - s and d = s + |b| + |c| >= 3*s + 4!
                    -- Wait: 4*(d - s - 2) + 2 <= 2*d => 2*d <= 4*s + 6, while 2*d >= 6*s + 8! Contradiction!
                    omega

-- Helper: decompose a with (a.filter (2 <= .)).card = 2 into p :: q :: replicate s 1 with p <= q
private lemma a_split_r2 {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) :
    ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ a = p ::ₘ q ::ₘ Multiset.replicate (a.count 1) 1 := by
  have hne : a.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_min_exists hne with ⟨p, hp_f, hp_le⟩
  have her_card : ((a.filter (2 ≤ ·)).erase p).card = 1 := by
    rw [Multiset.card_erase_of_mem hp_f, hr2]; rfl
  rcases Multiset.card_eq_one.mp her_card with ⟨q, hq_er⟩
  have hfilt_eq : a.filter (2 ≤ ·) = p ::ₘ {q} := by
    rw [← Multiset.cons_erase hp_f, hq_er]
  have hq_f : q ∈ a.filter (2 ≤ ·) := by rw [hfilt_eq]; simp
  have ha_lt2 : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 x hm; omega)
  refine ⟨p, q, (Multiset.mem_filter.mp hp_f).2, hp_le q hq_f, ?_⟩
  have h1 := Multiset.filter_add_not (2 ≤ ·) a
  rw [hfilt_eq, ha_lt2] at h1
  conv_lhs => rw [← h1]
  simp only [← Multiset.singleton_add]; abel

/-! ### Section 5: Residual Hypotheses (`4 ≤ p ≤ q`, non-star-peelable) and Reduction Main Theorem -/

/-- Genus-0 r = 2 covers with 4 in a (p = 4), 1 in b and 1 in c, and non-star-peelable. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a → 3 ∉ a → 4 ∈ a →
    1 ∈ b ∧ 1 ∈ c →
    ¬ (3 ≤ c.count 1 ∧ ∃ v ∈ b, 5 ≤ v) →
    ¬ (3 ≤ b.count 1 ∧ ∃ v ∈ c, 5 ≤ v) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 r = 2 covers with 5 <= p <= q, 1 in b and 1 in c, 4 <= b.count 1 + c.count 1, non-star-peelable. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a → 3 ∉ a → 4 ∉ a →
    1 ∈ b ∧ 1 ∈ c →
    4 ≤ b.count 1 + c.count 1 →
    (∀ p ∈ a, 5 ≤ p → (∀ q ∈ a, 2 ≤ q → p ≤ q) →
      ¬ (p - 1 ≤ c.count 1 ∧ ∃ v ∈ b, p + 1 ≤ v) ∧
      ¬ (p - 1 ≤ b.count 1 ∧ ∃ v ∈ c, p + 1 ≤ v)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Genus-0 r = 2 covers with 5 <= p <= q, 1 in b and 1 in c, b.count 1 + c.count 1 <= 3. -/
def H3 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 2 →
    2 ∉ a → 3 ∉ a → 4 ∉ a →
    1 ∈ b ∧ 1 ∈ c →
    b.count 1 + c.count 1 ≤ 3 →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hr2 h2a h1bc hal hbl hcl hlcm
  rcases a_split_r2 ha hr2 with ⟨p, q, hp2, hpq, ha_eq⟩
  set s := a.count 1
  have ha_card : a.card = 2 + s := by
    have := congrArg Multiset.card ha_eq; simp at this; omega
  have hq_eq : p + q + s = d := by
    have := congrArg Multiset.sum ha_eq; rw [ha.2.1] at this; simp at this; omega
  have hs2 : 2 ≤ s := by omega
  have hp3 : 3 ≤ p := by
    have hpmem : p ∈ a := by rw [ha_eq]; simp
    have hne : p ≠ 2 := fun h => h2a (h ▸ hpmem)
    omega
  by_cases h3a : 3 ∈ a
  · have hp_eq3 : p = 3 := by
      rw [ha_eq] at h3a
      simp only [Multiset.mem_cons, Multiset.mem_replicate] at h3a
      rcases h3a with rfl | rfl | ⟨_, h⟩ <;> omega
    rw [ha_eq, hp_eq3]
    exact realizable_h1_p3 hb hc hs2 (by omega) hbc (by omega) (by omega) h1bc.1 h1bc.2
  · have hp4 : 4 ≤ p := by
      have hpmem : p ∈ a := by rw [ha_eq]; simp
      have hne : p ≠ 3 := fun h => h3a (h ▸ hpmem)
      omega
    by_cases hstar1 : p - 1 ≤ c.count 1 ∧ ∃ v ∈ b, p + 1 ≤ v
    · rw [ha_eq]
      exact realizable_h1_star_side hb hc (by omega) hs2 (by omega) hq_eq h1bc.1 hstar1.1 hstar1.2
    · by_cases hstar2 : p - 1 ≤ b.count 1 ∧ ∃ v ∈ c, p + 1 ≤ v
      · rw [ha_eq]
        exact realizable_swap_bc (realizable_h1_star_side hc hb (by omega) hs2 (by omega) hq_eq h1bc.2 hstar2.1 hstar2.2)
      · by_cases h4a : 4 ∈ a
        · have hp_eq4 : p = 4 := by
            rw [ha_eq] at h4a
            simp only [Multiset.mem_cons, Multiset.mem_replicate] at h4a
            rcases h4a with rfl | rfl | ⟨_, h⟩ <;> omega
          subst hp_eq4
          exact h1 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hr2 h2a h3a h4a h1bc
            hstar1 hstar2 hal hbl hcl hlcm
        · have hp5 : 5 ≤ p := by
            have hpmem : p ∈ a := by rw [ha_eq]; simp
            have hne : p ≠ 4 := fun h => h4a (h ▸ hpmem)
            omega
          by_cases hcnt4 : 4 ≤ b.count 1 + c.count 1
          · refine h2 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hr2 h2a h3a h4a h1bc hcnt4 ?_ hal hbl hcl hlcm
            intro p' hp'mem hp'5 hp'min
            have hp'_eq : p' = p := by
              have hpmem : p ∈ a := by rw [ha_eq]; simp
              have hle1 : p' ≤ p := hp'min p hpmem (by omega)
              rw [ha_eq] at hp'mem
              simp only [Multiset.mem_cons, Multiset.mem_replicate] at hp'mem
              rcases hp'mem with rfl | rfl | ⟨_, h⟩ <;> omega
            subst hp'_eq
            exact ⟨hstar1, hstar2⟩
          · exact h3 d hd10 a b c ha hb hc ha4 hab hbc hsum hc6 hr2 h2a h3a h4a h1bc
              (by omega) hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
