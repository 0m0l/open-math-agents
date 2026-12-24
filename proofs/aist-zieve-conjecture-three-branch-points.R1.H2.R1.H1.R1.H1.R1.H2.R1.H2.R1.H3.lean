import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Proof of hypothesis H3 of reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Proves H3 (Branch 4C: 3 <= K <= a1 + a2 - 2, exists y in c with 3 <= y, and c != {3, 2, ..., 2})
-- unconditionally for all d >= 8 using ThetaOpp(K) cores, HasTriCore with Hall surplus flow,
-- sliding-window two-arc vertex assignment, two-bin and three-bin capacity-drain packers,
-- and proportional face-degree allocation.

namespace OMA.H2_aist_zieve_three_branch_points

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-! ### Section 1: Orbit lengths, cycle-merge formulas, and Fin extensions -/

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

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b := by
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨-k, by simpa using hk⟩
  · exact ⟨-k, by simpa using hk⟩

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x; simp [mem_orbSet]
  simp [oL, horb]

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

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl
private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) : ext0 p i.succ = (p i).succ := rfl
private lemma ext0_inv {m : ℕ} (p : Perm (Fin m)) : (ext0 p)⁻¹ = ext0 p⁻¹ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  apply Equiv.ext; intro x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  apply Equiv.ext; intro x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) : ext0 (p ^ k) = (ext0 p) ^ k := by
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

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) : (ext0 p).cycleType = p.cycleType := by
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

/-! ### Reusable helpers for `ext0 p * swap a.succ 0` and `swap a.succ 0 * ext0 p` -/

private lemma ext0_mul_swap_facts {m : ℕ} (p : Perm (Fin m)) (a : Fin m) :
    let q := ext0 p * swap a.succ (0 : Fin (m + 1))
    fullCycleType q + {oL p a} = fullCycleType p + {oL p a + 1} ∧
    q.SameCycle a.succ 0 ∧
    oL q 0 = oL p a + 1 ∧
    (∀ i j : Fin m, q.SameCycle i.succ j.succ ↔ p.SameCycle i j) ∧
    (∀ i : Fin m, ¬ p.SameCycle a i → oL q i.succ = oL p i) ∧
    (∀ i : Fin m, p.SameCycle a i → oL q i.succ = oL p i + 1) := by
  intro q
  have hn : ¬ (ext0 p).SameCycle a.succ 0 := ext0_not_sameCycle_zero p a
  have hfc : fullCycleType q + {oL p a} = fullCycleType p + {oL p a + 1} := by
    have h := fullCycleType_mul_swap (ext0 p) hn
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hp : ({oL p a, 1} : Multiset ℕ) = {oL p a} + {1} := rfl
    rw [hp] at h
    simpa [q, add_assoc, add_comm, add_left_comm] using h
  have hsc0 : q.SameCycle a.succ 0 :=
    (sameCycle_mul_swap (ext0 p) hn 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL0 : oL q 0 = oL p a + 1 := by
    rw [← oL_of_sameCycle hsc0, oL_mul_swap_left (ext0 p) hn, ext0_oL_succ, ext0_oL_zero]
  have hsc_ij : ∀ i j : Fin m, q.SameCycle i.succ j.succ ↔ p.SameCycle i j := by
    intro i j
    by_cases hi : p.SameCycle a i
    · have hqi : q.SameCycle a.succ i.succ :=
        (sameCycle_mul_swap (ext0 p) hn i.succ).mpr (Or.inl ((ext0_sameCycle_succ p a i).mpr hi))
      constructor
      · intro hij
        have hqj : q.SameCycle a.succ j.succ := hqi.trans hij
        rcases (sameCycle_mul_swap (ext0 p) hn j.succ).mp hqj with h1 | h2
        · exact hi.symm.trans ((ext0_sameCycle_succ p a j).mp h1)
        · exact (ext0_not_sameCycle_zero p j h2.symm).elim
      · intro hij
        have hqj : q.SameCycle a.succ j.succ :=
          (sameCycle_mul_swap (ext0 p) hn j.succ).mpr
            (Or.inl ((ext0_sameCycle_succ p a j).mpr (hi.trans hij)))
        exact hqi.symm.trans hqj
    · have h1 : ¬ (ext0 p).SameCycle a.succ i.succ := fun h =>
        hi ((ext0_sameCycle_succ p a i).mp h)
      have h2 : ¬ (ext0 p).SameCycle (0 : Fin (m + 1)) i.succ := fun h =>
        ext0_not_sameCycle_zero p i h.symm
      rw [sameCycle_mul_swap_other (ext0 p) h1 h2, ext0_sameCycle_succ]
  refine ⟨hfc, hsc0, hoL0, hsc_ij, ?_, ?_⟩
  · intro i hni
    have h1 : ¬ (ext0 p).SameCycle a.succ i.succ := fun h => hni ((ext0_sameCycle_succ p a i).mp h)
    have h2 : ¬ (ext0 p).SameCycle (0 : Fin (m + 1)) i.succ := fun h =>
      ext0_not_sameCycle_zero p i h.symm
    rw [oL_mul_swap_other (ext0 p) h1 h2, ext0_oL_succ]
  · intro i hi
    have hqi : q.SameCycle a.succ i.succ :=
      (sameCycle_mul_swap (ext0 p) hn i.succ).mpr (Or.inl ((ext0_sameCycle_succ p a i).mpr hi))
    rw [← oL_of_sameCycle hqi, oL_mul_swap_left (ext0 p) hn, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hi]

private lemma ext0_swap_mul_facts {m : ℕ} (p : Perm (Fin m)) (a : Fin m) :
    let q := swap a.succ (0 : Fin (m + 1)) * ext0 p
    fullCycleType q + {oL p a} = fullCycleType p + {oL p a + 1} ∧
    q.SameCycle a.succ 0 ∧
    oL q 0 = oL p a + 1 ∧
    (∀ i j : Fin m, q.SameCycle i.succ j.succ ↔ p.SameCycle i j) ∧
    (∀ i : Fin m, ¬ p.SameCycle a i → oL q i.succ = oL p i) ∧
    (∀ i : Fin m, p.SameCycle a i → oL q i.succ = oL p i + 1) := by
  intro q
  have hn : ¬ (ext0 p).SameCycle a.succ 0 := ext0_not_sameCycle_zero p a
  have hfc : fullCycleType q + {oL p a} = fullCycleType p + {oL p a + 1} := by
    have h := fullCycleType_swap_mul (ext0 p) hn
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hp : ({oL p a, 1} : Multiset ℕ) = {oL p a} + {1} := rfl
    rw [hp] at h
    simpa [q, add_assoc, add_comm, add_left_comm] using h
  have hsc0 : q.SameCycle a.succ 0 :=
    (sameCycle_swap_mul (ext0 p) hn 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL0 : oL q 0 = oL p a + 1 := by
    rw [← oL_of_sameCycle hsc0, oL_swap_mul_left (ext0 p) hn, ext0_oL_succ, ext0_oL_zero]
  have hsc_ij : ∀ i j : Fin m, q.SameCycle i.succ j.succ ↔ p.SameCycle i j := by
    intro i j
    by_cases hi : p.SameCycle a i
    · have hqi : q.SameCycle a.succ i.succ :=
        (sameCycle_swap_mul (ext0 p) hn i.succ).mpr (Or.inl ((ext0_sameCycle_succ p a i).mpr hi))
      constructor
      · intro hij
        have hqj : q.SameCycle a.succ j.succ := hqi.trans hij
        rcases (sameCycle_swap_mul (ext0 p) hn j.succ).mp hqj with h1 | h2
        · exact hi.symm.trans ((ext0_sameCycle_succ p a j).mp h1)
        · exact (ext0_not_sameCycle_zero p j h2.symm).elim
      · intro hij
        have hqj : q.SameCycle a.succ j.succ :=
          (sameCycle_swap_mul (ext0 p) hn j.succ).mpr
            (Or.inl ((ext0_sameCycle_succ p a j).mpr (hi.trans hij)))
        exact hqi.symm.trans hqj
    · have h1 : ¬ (ext0 p).SameCycle a.succ i.succ := fun h =>
        hi ((ext0_sameCycle_succ p a i).mp h)
      have h2 : ¬ (ext0 p).SameCycle (0 : Fin (m + 1)) i.succ := fun h =>
        ext0_not_sameCycle_zero p i h.symm
      rw [sameCycle_swap_mul_other (ext0 p) h1 h2, ext0_sameCycle_succ]
  refine ⟨hfc, hsc0, hoL0, hsc_ij, ?_, ?_⟩
  · intro i hni
    have h1 : ¬ (ext0 p).SameCycle a.succ i.succ := fun h => hni ((ext0_sameCycle_succ p a i).mp h)
    have h2 : ¬ (ext0 p).SameCycle (0 : Fin (m + 1)) i.succ := fun h =>
      ext0_not_sameCycle_zero p i h.symm
    rw [oL_swap_mul_other (ext0 p) h1 h2, ext0_oL_succ]
  · intro i hi
    have hqi : q.SameCycle a.succ i.succ :=
      (sameCycle_swap_mul (ext0 p) hn i.succ).mpr (Or.inl ((ext0_sameCycle_succ p a i).mpr hi))
    rw [← oL_of_sameCycle hqi, oL_swap_mul_left (ext0 p) hn, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hi]

/-! ### Section 2: Face-aware 1-edge lifts (`lift_opW`, `lift_opB`) and 2-edge subdivision -/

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
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧
    (∀ g h : Fin m, x'.SameCycle g.succ h.succ ↔ x.SameCycle g h) ∧
    (∀ g : Fin m, ¬ x.SameCycle (y u) g → oL x' g.succ = oL x g) ∧
    (∀ g : Fin m, x.SameCycle (y u) g → oL x' g.succ = oL x g + 1) ∧
    (∀ g e : Fin m, x'.SameCycle g.succ (y' e.succ) ↔ x.SameCycle g (y e)) ∧
    (∀ g : Fin m, x'.SameCycle g.succ (y' 0) ↔ x.SameCycle g (y u)) ∧
    (∀ i j : Fin m, y'.SameCycle i.succ j.succ ↔ y.SameCycle i j) ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1) ∧
    (∀ i j : Fin m, z'.SameCycle i.succ j.succ ↔ z.SameCycle i j) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e) ∧
    (∀ e : Fin m, ¬ z'.SameCycle 0 e.succ) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    apply Equiv.ext
    intro v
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
  rcases ext0_mul_swap_facts x (y u) with ⟨hfx, hxsc0, _, hx_ij, hx_ne, hx_se⟩
  rcases ext0_mul_swap_facts y u with ⟨hfy, _, hy0, hy_ij, hy_ne, hy_se⟩
  have hface_e : ∀ g e : Fin m, x'.SameCycle g.succ (y' e.succ) ↔ x.SameCycle g (y e) := by
    intro g e
    by_cases he : e = u
    · subst he
      have hyu : y' e.succ = 0 := by change ext0 y (t e.succ) = 0; simp [t, ext0_zero]
      rw [hyu]
      exact ⟨fun h => (hx_ij g (y e)).mp (h.trans hxsc0.symm),
        fun h => ((hx_ij g (y e)).mpr h).trans hxsc0⟩
    · have hne : e.succ ≠ u.succ := fun h => he (Fin.succ_injective _ h)
      have hye : y' e.succ = (y e).succ := by
        change ext0 y (t e.succ) = (y e).succ
        rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e), ext0_succ]
      rw [hye]
      exact hx_ij g (y e)
  have hface_0 : ∀ g : Fin m, x'.SameCycle g.succ (y' 0) ↔ x.SameCycle g (y u) := by
    intro g
    have hy0' : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    rw [hy0']
    exact hx_ij g (y u)
  exact ⟨hmul, htr', hfx, hfy, ext0_fullCycleType z, hy0, ext0_oL_zero z,
    hx_ij, hx_ne, hx_se, hface_e, hface_0, hy_ij, hy_ne, hy_se,
    fun i j => ext0_sameCycle_succ z i j, fun e => ext0_oL_succ z e,
    fun e h => ext0_not_sameCycle_zero z e h.symm⟩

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
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧
    (∀ g h : Fin m, x'.SameCycle g.succ h.succ ↔ x.SameCycle g h) ∧
    (∀ g : Fin m, ¬ x.SameCycle (y u) g → oL x' g.succ = oL x g) ∧
    (∀ g : Fin m, x.SameCycle (y u) g → oL x' g.succ = oL x g + 1) ∧
    (∀ g e : Fin m, x'.SameCycle g.succ (y' e.succ) ↔ x.SameCycle g (y e)) ∧
    (∀ g : Fin m, x'.SameCycle g.succ (y' 0) ↔ x.SameCycle g (y u)) ∧
    (∀ i j : Fin m, y'.SameCycle i.succ j.succ ↔ y.SameCycle i j) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e) ∧
    (∀ e : Fin m, ¬ y'.SameCycle 0 e.succ) ∧
    (∀ i j : Fin m, z'.SameCycle i.succ j.succ ↔ z.SameCycle i j) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    apply Equiv.ext
    intro v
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
  rcases ext0_mul_swap_facts x (y u) with ⟨hfx, hxsc0, _, hx_ij, hx_ne, hx_se⟩
  rcases ext0_swap_mul_facts z u with ⟨hfz, _, hz0, hz_ij, hz_ne, hz_se⟩
  have hface_0 : ∀ g : Fin m, x'.SameCycle g.succ (y' 0) ↔ x.SameCycle g (y u) := by
    intro g
    have hy0' : y' 0 = 0 := ext0_zero y
    rw [hy0']
    exact ⟨fun h => (hx_ij g (y u)).mp (h.trans hxsc0.symm),
      fun h => ((hx_ij g (y u)).mpr h).trans hxsc0⟩
  exact ⟨hmul, htr', hfx, ext0_fullCycleType y, hfz, ext0_oL_zero y, hz0,
    hx_ij, hx_ne, hx_se, fun g e => hx_ij g (y e), hface_0,
    fun i j => ext0_sameCycle_succ y i j, fun e => ext0_oL_succ y e,
    fun e h => ext0_not_sameCycle_zero y e h.symm,
    hz_ij, hz_ne, hz_se⟩

/-! ### 2-Edge Subdivision (`ext2`, `lift_subdiv_core`, `lift_subdiv_dock`) -/

private def ext2 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 2)) := ext0 (ext0 p)
private lemma ext2_zero {m : ℕ} (p : Perm (Fin m)) : ext2 p 0 = 0 := rfl
private lemma ext2_one_pt {m : ℕ} (p : Perm (Fin m)) : ext2 p 1 = 1 := rfl
private lemma ext2_succ2 {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext2 p i.succ.succ = (p i).succ.succ := rfl
private lemma ext2_mul {m : ℕ} (p q : Perm (Fin m)) : ext2 (p * q) = ext2 p * ext2 q := by
  simp [ext2, ext0_mul]
private lemma ext2_inv {m : ℕ} (p : Perm (Fin m)) : (ext2 p)⁻¹ = ext2 p⁻¹ := rfl
private lemma ext2_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext2 p) = fullCycleType p + {1, 1} := by
  simp only [ext2, ext0_fullCycleType, add_assoc]; rfl
private lemma ext2_sameCycle_succ2 {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext2 p).SameCycle i.succ.succ j.succ.succ ↔ p.SameCycle i j := by
  simp [ext2, ext0_sameCycle_succ]
private lemma ext2_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext2 p).SameCycle i.succ.succ 0 := ext0_not_sameCycle_zero (ext0 p) i.succ
private lemma ext2_not_sameCycle_one {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext2 p).SameCycle i.succ.succ 1 := by
  intro h
  exact ext0_not_sameCycle_zero p i ((ext0_sameCycle_succ (ext0 p) i.succ 0).mp h)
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

/-! ### Section 3: List/Multiset helpers and Single-Face Forest Constructor (`grow_face`) -/

private lemma list_forall2_refl {α : Type*} {r : α → α → Prop} (hr : ∀ x, r x x) :
    ∀ l : List α, List.Forall₂ r l l
  | [] => List.Forall₂.nil
  | a :: t => List.Forall₂.cons (hr a) (list_forall2_refl hr t)

private lemma multiset_sum_le_two_card {M : Multiset ℕ} (h : ∀ x ∈ M, x ≤ 2) :
    M.sum ≤ 2 * M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ 2 := h a (by simp)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp; omega

private lemma multiset_ne_zero_of_mem {α : Type*} {a : α} {s : Multiset α} (h : a ∈ s) :
    s ≠ 0 := fun h0 => by rw [h0] at h; simp at h

private lemma cycleType_swap_eq {α : Type*} [Fintype α] [DecidableEq α] {a b : α} (h : a ≠ b) :
    (swap a b).cycleType = {2} := by
  rw [(isCycle_swap h).cycleType, card_support_swap h]

private lemma mcons_eq_add {α : Type*} (a : α) (s : Multiset α) :
    a ::ₘ s = {a} + s := (Multiset.singleton_add a s).symm

private lemma mcoe_cons {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

private lemma pairwise_map_swap {α : Type*} {p : Perm α} {L : List (α × α)}
    (hpw : L.Pairwise (fun a b => ¬ p.SameCycle a.1 b.1))
    (hsc : ∀ a ∈ L, p.SameCycle a.1 a.2) :
    (L.map Prod.swap).Pairwise (fun a b => ¬ p.SameCycle a.1 b.1) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hpw.2 (fun x hx => hsc x (List.mem_cons_of_mem a hx))⟩
    intro b hb hbc
    rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
    have ha := hsc a List.mem_cons_self
    have hc' := hsc c (List.mem_cons_of_mem a hc)
    exact hpw.1 c hc (ha.trans (hbc.trans hc'.symm))

private lemma list_map_update_one {α : Type*} {p : Perm α} {L : List α} {u : α}
    (hmem : u ∈ L) (hpw : L.Pairwise (fun a b => ¬ p.SameCycle a b))
    {f f' : α → ℕ} (hu : f' u = f u + 1)
    (hother : ∀ v ∈ L, ¬ p.SameCycle u v → f' v = f v) :
    (L.map f' : Multiset ℕ) + {f u} = (L.map f : Multiset ℕ) + {f u + 1} := by
  induction L with
  | nil => simp at hmem
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hmem with rfl | ht
    · have hmap : t.map f' = t.map f := by
        apply List.map_congr_left
        intro v hv
        exact hother v (List.mem_cons_of_mem u hv) (hpw.1 v hv)
      simp only [List.map_cons, mcoe_cons, hmap, hu, mcons_eq_add]
      abel
    · have hne : ¬ p.SameCycle u a := fun h => hpw.1 u ht h.symm
      have ha : f' a = f a := hother a (List.mem_cons_self) hne
      have hih := ih ht hpw.2 (fun v hv hnv => hother v (List.mem_cons_of_mem a hv) hnv)
      simp only [List.map_cons, mcoe_cons, ha]
      calc f a ::ₘ ↑(t.map f') + {f u} = f a ::ₘ (↑(t.map f') + {f u}) := by simp only [mcons_eq_add]; abel
        _ = f a ::ₘ (↑(t.map f) + {f u + 1}) := by rw [hih]
        _ = f a ::ₘ ↑(t.map f) + {f u + 1} := by simp only [mcons_eq_add]; abel

private lemma list_forall2_le_sum {l1 l2 : List ℕ} (h : List.Forall₂ (· ≤ ·) l1 l2) :
    l1.sum ≤ l2.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp; omega

private lemma list_forall2_eq_of_sum_eq {l1 l2 : List ℕ} (h : List.Forall₂ (· ≤ ·) l1 l2)
    (hsum : l1.sum = l2.sum) : l1 = l2 := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hab hrest ih =>
    have hle := list_forall2_le_sum hrest
    simp only [List.sum_cons] at hsum
    have heq : a = b := by omega
    rw [heq, ih (by omega)]

private lemma list_forall2_dec {l1 l2 : List ℕ} (h : List.Forall₂ (· ≤ ·) l1 l2)
    (hlt : l1.sum < l2.sum) :
    ∃ (l2' : List ℕ) (k : ℕ) (R : Multiset ℕ),
      List.Forall₂ (· ≤ ·) l1 l2' ∧ l2'.sum + 1 = l2.sum ∧
      (l2' : Multiset ℕ) = k ::ₘ R ∧ (l2 : Multiset ℕ) = (k + 1) ::ₘ R := by
  induction h with
  | nil => simp at hlt
  | @cons a b t1 t2 hab hrest ih =>
    by_cases hlt_ab : a < b
    · refine ⟨(b - 1) :: t2, b - 1, (t2 : Multiset ℕ),
        List.Forall₂.cons (by omega) hrest, by simp; omega, rfl, ?_⟩
      simp only [mcoe_cons]
      rw [show b - 1 + 1 = b by omega]
    · have heq : a = b := by omega
      simp only [List.sum_cons] at hlt
      rcases ih (by omega) with ⟨t2', k, R, hf, hsum, ht2', ht2⟩
      refine ⟨b :: t2', k, b ::ₘ R, List.Forall₂.cons hab hf, by simp; omega, ?_, ?_⟩
      · simp only [mcoe_cons, ht2', Multiset.cons_swap]
      · simp only [mcoe_cons, ht2, Multiset.cons_swap]

private lemma list_forall2_inc {l1 l2 : List ℕ} (h : List.Forall₂ (· ≤ ·) l1 l2)
    (hlt : l1.sum < l2.sum) :
    ∃ (l1' : List ℕ) (k : ℕ) (R : Multiset ℕ),
      List.Forall₂ (· ≤ ·) l1' l2 ∧ l1'.sum = l1.sum + 1 ∧
      (l1 : Multiset ℕ) = k ::ₘ R ∧ (l1' : Multiset ℕ) = (k + 1) ::ₘ R := by
  induction h with
  | nil => simp at hlt
  | @cons a b t1 t2 hab hrest ih =>
    by_cases hlt_ab : a < b
    · refine ⟨(a + 1) :: t1, a, (t1 : Multiset ℕ),
        List.Forall₂.cons (by omega) hrest, by simp; omega, rfl, rfl⟩
    · simp only [List.sum_cons] at hlt
      rcases ih (by omega) with ⟨t1', k, R, hf, hsum, ht1, ht1'⟩
      refine ⟨a :: t1', k, a ::ₘ R, List.Forall₂.cons hab hf, by simp; omega, ?_, ?_⟩
      · simp only [mcoe_cons, ht1, Multiset.cons_swap]
      · simp only [mcoe_cons, ht1', Multiset.cons_swap]

private lemma multiset_sum_ge_card {M : Multiset ℕ} (h : ∀ x ∈ M, 1 ≤ x) : M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := h a (by simp)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp; omega

private lemma multiset_sum_ge_two_card {M : Multiset ℕ} (h : ∀ x ∈ M, 2 ≤ x) :
    2 * M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 2 ≤ a := h a (by simp)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp; omega

private lemma multiset_sum_eq_card_of_all_one {M : Multiset ℕ} (h : ∀ x ∈ M, x = 1) :
    M.sum = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a = 1 := h a (by simp)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp [ha]; omega

/-! ### Section 4: `lift_opW_star`, `HasTriCore`, Multi-Arc Subdivision, and 4 Base Maps -/

private def finShift : (k : ℕ) → {m : ℕ} → Fin m → Fin (m + k)
  | 0, _, i => i
  | k + 1, _, i => (finShift k i).succ

private lemma finShift_injective (k : ℕ) {m : ℕ} : Function.Injective (@finShift k m) := by
  induction k with
  | zero => intro a b h; exact h
  | succ k ih => intro a b h; exact ih (Fin.succ_injective _ h)

private lemma lift_opW_star {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (x' y' z' : Perm (Fin (m + k))),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + k} ∧
      fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} + Multiset.replicate (k - 1) 1 ∧
      fullCycleType z' = fullCycleType z + {k} ∧
      (∀ g h : Fin m, x'.SameCycle (finShift k g) (finShift k h) ↔ x.SameCycle g h) ∧
      (∀ g : Fin m, ¬ x.SameCycle (y u) g → oL x' (finShift k g) = oL x g) ∧
      (∀ g : Fin m, x.SameCycle (y u) g → oL x' (finShift k g) = oL x g + k) ∧
      (∀ g e : Fin m, x'.SameCycle (finShift k g) (y' (finShift k e)) ↔ x.SameCycle g (y e)) ∧
      (∀ i j : Fin m, y'.SameCycle (finShift k i) (finShift k j) ↔ y.SameCycle i j) ∧
      (∀ e : Fin m, ¬ y.SameCycle u e → oL y' (finShift k e) = oL y e) ∧
      (∀ e : Fin m, y.SameCycle u e → oL y' (finShift k e) = oL y e + 1) ∧
      (∀ i j : Fin m, z'.SameCycle (finShift k i) (finShift k j) ↔ z.SameCycle i j) ∧
      (∀ e : Fin m, oL z' (finShift k e) = oL z e) := by
  have haux : ∀ r : ℕ, ∃ (x' y' z' : Perm (Fin (m + (r + 1)))) (b0 : Fin (m + (r + 1))),
      x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
      fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + (r + 1)} ∧
      fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} + Multiset.replicate r 1 ∧
      fullCycleType z' = fullCycleType z + {r + 1} ∧
      oL z' b0 = r + 1 ∧ (∀ e : Fin m, ¬ z'.SameCycle b0 (finShift (r + 1) e)) ∧
      (∀ g : Fin m, x'.SameCycle (finShift (r + 1) g) (y' b0) ↔ x.SameCycle g (y u)) ∧
      (∀ g h : Fin m, x'.SameCycle (finShift (r + 1) g) (finShift (r + 1) h) ↔ x.SameCycle g h) ∧
      (∀ g : Fin m, ¬ x.SameCycle (y u) g → oL x' (finShift (r + 1) g) = oL x g) ∧
      (∀ g : Fin m, x.SameCycle (y u) g → oL x' (finShift (r + 1) g) = oL x g + (r + 1)) ∧
      (∀ g e : Fin m, x'.SameCycle (finShift (r + 1) g) (y' (finShift (r + 1) e)) ↔ x.SameCycle g (y e)) ∧
      (∀ i j : Fin m, y'.SameCycle (finShift (r + 1) i) (finShift (r + 1) j) ↔ y.SameCycle i j) ∧
      (∀ e : Fin m, ¬ y.SameCycle u e → oL y' (finShift (r + 1) e) = oL y e) ∧
      (∀ e : Fin m, y.SameCycle u e → oL y' (finShift (r + 1) e) = oL y e + 1) ∧
      (∀ i j : Fin m, z'.SameCycle (finShift (r + 1) i) (finShift (r + 1) j) ↔ z.SameCycle i j) ∧
      (∀ e : Fin m, oL z' (finShift (r + 1) e) = oL z e) := by
    intro r
    induction r with
    | zero =>
      rcases lift_opW hxyz htr u with
        ⟨hmul, htr', hfx', hfy', hfz', _, hoz0, hx_ij, hx_ne, hx_se, hface_e, hface_0,
         hy_ij, hy_ne, hy_se, hz_ij, hz_oL, hz_not0⟩
      exact ⟨_, _, _, 0, hmul, htr', hfx', by simpa using hfy', hfz', hoz0, hz_not0, hface_0,
        hx_ij, hx_ne, hx_se, hface_e, hy_ij, hy_ne, hy_se, hz_ij, hz_oL⟩
    | succ r ih =>
      rcases ih with ⟨x1, y1, z1, b0, hxyz1, htr1, hfx1, hfy1, hfz1, hob0, hnb0, hfb0,
        hx1_ij, hx1_ne, hx1_se, hface1, hy1_ij, hy1_ne, hy1_se, hz1_ij, hz1_oL⟩
      rcases lift_opB hxyz1 htr1 b0 with
        ⟨hmul, htr2, hfx2, hfy2, hfz2, _, _, hx2_ij, hx2_ne, hx2_se, hface2, _,
         hy2_ij, hy2_oL, _, hz2_ij, hz2_ne, hz2_se⟩
      have hsc_b0 : x1.SameCycle (y1 b0) (finShift (r + 1) (y u)) :=
        ((hfb0 (y u)).mpr (SameCycle.refl x (y u))).symm
      have ho_yb0 : oL x1 (y1 b0) = oL x (y u) + (r + 1) := by
        rw [oL_of_sameCycle hsc_b0, hx1_se (y u) (SameCycle.refl x (y u))]
      refine ⟨_, _, _, b0.succ, hmul, htr2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ho_yb0] at hfx2
        have hsum := congrArg (· + {oL x (y u)}) hfx2
        have h1 : fullCycleType (ext0 x1 * swap (y1 b0).succ (0 : Fin (m + (r + 1) + 1))) +
            {oL x (y u)} + {oL x (y u) + (r + 1)} =
            (fullCycleType x + {oL x (y u) + (r + 1 + 1)}) + {oL x (y u) + (r + 1)} := by
          calc _ = fullCycleType (ext0 x1 * swap (y1 b0).succ (0 : Fin (m + (r + 1) + 1))) +
                {oL x (y u) + (r + 1)} + {oL x (y u)} := by abel
            _ = (fullCycleType x1 + {oL x (y u) + (r + 1) + 1}) + {oL x (y u)} := hsum
            _ = (fullCycleType x1 + {oL x (y u)}) + {oL x (y u) + (r + 1 + 1)} := by
              rw [show oL x (y u) + (r + 1) + 1 = oL x (y u) + (r + 1 + 1) by omega]; abel
            _ = (fullCycleType x + {oL x (y u) + (r + 1)}) + {oL x (y u) + (r + 1 + 1)} := by rw [hfx1]
            _ = _ := by abel
        exact add_right_cancel h1
      · rw [hfy2]
        calc fullCycleType y1 + {1} + {oL y u} = (fullCycleType y1 + {oL y u}) + {1} := by abel
          _ = fullCycleType y + {oL y u + 1} + Multiset.replicate r 1 + {1} := by rw [hfy1]
          _ = fullCycleType y + {oL y u + 1} + Multiset.replicate (r + 1) 1 := by
            rw [Multiset.replicate_succ, mcons_eq_add]; abel
      · rw [hob0, hfz1] at hfz2
        have h1 : fullCycleType (swap b0.succ (0 : Fin (m + (r + 1) + 1)) * ext0 z1) + {r + 1} =
            (fullCycleType z + {r + 1 + 1}) + {r + 1} := by
          calc _ = fullCycleType z + {r + 1} + {r + 1 + 1} := hfz2
            _ = _ := by abel
        exact add_right_cancel h1
      · rw [hz2_se b0 (SameCycle.refl z1 b0), hob0]
      · intro e hsc; exact hnb0 e ((hz2_ij b0 (finShift (r + 1) e)).mp hsc)
      · intro g; exact (hface2 (finShift (r + 1) g) b0).trans (hfb0 g)
      · intro g h; exact (hx2_ij (finShift (r + 1) g) (finShift (r + 1) h)).trans (hx1_ij g h)
      · intro g hg
        have hne : ¬ x1.SameCycle (y1 b0) (finShift (r + 1) g) := fun h =>
          hg ((hx1_ij (y u) g).mp (hsc_b0.symm.trans h))
        exact (hx2_ne (finShift (r + 1) g) hne).trans (hx1_ne g hg)
      · intro g hg
        have hse : x1.SameCycle (y1 b0) (finShift (r + 1) g) :=
          hsc_b0.trans ((hx1_ij (y u) g).mpr hg)
        have h1 : oL (ext0 x1 * swap (y1 b0).succ 0) (finShift (r + 1) g).succ = oL x g + (r + 1 + 1) := by
          rw [hx2_se (finShift (r + 1) g) hse, hx1_se g hg]; omega
        exact h1
      · intro g e; exact (hface2 (finShift (r + 1) g) (finShift (r + 1) e)).trans (hface1 g e)
      · intro i j; exact (hy2_ij (finShift (r + 1) i) (finShift (r + 1) j)).trans (hy1_ij i j)
      · intro e he; exact (hy2_oL (finShift (r + 1) e)).trans (hy1_ne e he)
      · intro e he; exact (hy2_oL (finShift (r + 1) e)).trans (hy1_se e he)
      · intro i j; exact (hz2_ij (finShift (r + 1) i) (finShift (r + 1) j)).trans (hz1_ij i j)
      · intro e; exact (hz2_ne (finShift (r + 1) e) (hnb0 e)).trans (hz1_oL e)
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rcases haux r with ⟨x', y', z', _, hmul, htr', hfx', hfy', hfz', _, _, _,
    hx_ij, hx_ne, hx_se, hface, hy_ij, hy_ne, hy_se, hz_ij, hz_oL⟩
  exact ⟨x', y', z', hmul, htr', hfx', by simpa using hfy', hfz',
    hx_ij, hx_ne, hx_se, hface, hy_ij, hy_ne, hy_se, hz_ij, hz_oL⟩

/-! ### `HasTriCore`: Symmetric 3-Face Core with 4 White & 4 Black Incidence Buckets -/

private def HasTriCore (d f1 f2 f3 : ℕ)
    (W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g1 g2 g3 : Fin d)
    (wAll : List (Fin d × Fin d × Fin d)) (w12 w13 w23 : List (Fin d × Fin d))
    (bAll : List (Fin d × Fin d × Fin d)) (b12 b13 b23 : List (Fin d × Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    ¬ x.SameCycle g1 g2 ∧ ¬ x.SameCycle g1 g3 ∧ ¬ x.SameCycle g2 g3 ∧
    oL x g1 = f1 ∧ oL x g2 = f2 ∧ oL x g3 = f3 ∧
    fullCycleType x = {f1, f2, f3} ∧
    (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).Pairwise
      (fun u v => ¬ y.SameCycle u v) ∧
    (∀ p ∈ wAll, y.SameCycle p.1 p.2.1 ∧ y.SameCycle p.1 p.2.2 ∧
      x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2.1) ∧ x.SameCycle g3 (y p.2.2)) ∧
    (∀ p ∈ w12, y.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2)) ∧
    (∀ p ∈ w13, y.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (∀ p ∈ w23, y.SameCycle p.1 p.2 ∧ x.SameCycle g2 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (wAll.map (fun p => oL y p.1) : Multiset ℕ) = W_all ∧
    (w12.map (fun p => oL y p.1) : Multiset ℕ) = W_12 ∧
    (w13.map (fun p => oL y p.1) : Multiset ℕ) = W_13 ∧
    (w23.map (fun p => oL y p.1) : Multiset ℕ) = W_23 ∧
    fullCycleType y = W_all + W_12 + W_13 + W_23 + bFix ∧
    (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).Pairwise
      (fun u v => ¬ z.SameCycle u v) ∧
    (∀ p ∈ bAll, z.SameCycle p.1 p.2.1 ∧ z.SameCycle p.1 p.2.2 ∧
      x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2.1) ∧ x.SameCycle g3 (y p.2.2)) ∧
    (∀ p ∈ b12, z.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2)) ∧
    (∀ p ∈ b13, z.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (∀ p ∈ b23, z.SameCycle p.1 p.2 ∧ x.SameCycle g2 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (bAll.map (fun p => oL z p.1) : Multiset ℕ) = B_all ∧
    (b12.map (fun p => oL z p.1) : Multiset ℕ) = B_12 ∧
    (b13.map (fun p => oL z p.1) : Multiset ℕ) = B_13 ∧
    (b23.map (fun p => oL z p.1) : Multiset ℕ) = B_23 ∧
    fullCycleType z = B_all + B_12 + B_13 + B_23 + cFix

/-! ### Pairwise permutation helpers for `tri_rot` and `tri_swap12` -/

private lemma pairwise_append_comm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {l1 l2 : List α}
    (h : (l1 ++ l2).Pairwise r) : (l2 ++ l1).Pairwise r := by
  rw [List.pairwise_append] at h ⊢
  exact ⟨h.2.1, h.1, fun a ha b hb => hsym b a (h.2.2 b hb a ha)⟩

private lemma pairwise_four_rot {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {l0 l1 l2 l3 : List α}
    (h : (l0 ++ l1 ++ l2 ++ l3).Pairwise r) :
    (l0 ++ l3 ++ l1 ++ l2).Pairwise r := by
  have h1 : (l0 ++ (l1 ++ l2 ++ l3)).Pairwise r := by simpa [List.append_assoc] using h
  rw [List.pairwise_append] at h1
  have h2 : (l3 ++ (l1 ++ l2)).Pairwise r := by
    have := pairwise_append_comm hsym (l1 := l1 ++ l2) (l2 := l3) h1.2.1
    simpa [List.append_assoc] using this
  have h3 : (l0 ++ (l3 ++ (l1 ++ l2))).Pairwise r := by
    rw [List.pairwise_append]
    refine ⟨h1.1, h2, fun a ha b hb => ?_⟩
    apply h1.2.2 a ha b
    simp only [List.mem_append] at hb ⊢
    tauto
  simpa [List.append_assoc] using h3

private lemma pairwise_four_swap23 {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {l0 l1 l2 l3 : List α}
    (h : (l0 ++ l1 ++ l2 ++ l3).Pairwise r) :
    (l0 ++ l1 ++ l3 ++ l2).Pairwise r := by
  have h1 : ((l0 ++ l1) ++ (l2 ++ l3)).Pairwise r := by simpa [List.append_assoc] using h
  rw [List.pairwise_append] at h1
  have h2 : (l3 ++ l2).Pairwise r := pairwise_append_comm hsym h1.2.1
  have h3 : ((l0 ++ l1) ++ (l3 ++ l2)).Pairwise r := by
    rw [List.pairwise_append]
    refine ⟨h1.1, h2, fun a ha b hb => ?_⟩
    apply h1.2.2 a ha b
    simp only [List.mem_append] at hb ⊢
    tauto
  simpa [List.append_assoc] using h3

private lemma pairwise_sameCycle_congr {α : Type*} {p : Perm α} {l1 l2 : List α}
    (h : List.Forall₂ (fun a b => p.SameCycle a b) l1 l2)
    (hpw : l1.Pairwise (fun a b => ¬ p.SameCycle a b)) :
    l2.Pairwise (fun a b => ¬ p.SameCycle a b) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a b t1 t2 hab hrest ih =>
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨?_, ih hpw.2⟩
    intro c hc hbc
    have hmem : ∃ a' ∈ t1, p.SameCycle a' c := by
      clear hpw ih hab
      induction hrest with
      | nil => simp at hc
      | cons hx hr ih' =>
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨_, List.mem_cons_self, hx⟩
        · rcases ih' hc' with ⟨a', ha', ha'c⟩
          exact ⟨a', List.mem_cons_of_mem _ ha', ha'c⟩
    rcases hmem with ⟨a', ha', ha'c⟩
    exact hpw.1 a' ha' (hab.trans (hbc.trans ha'c.symm))

private lemma forall2_append {α β : Type*} {r : α → β → Prop} {l1 l2 : List α} {m1 m2 : List β}
    (h1 : List.Forall₂ r l1 m1) (h2 : List.Forall₂ r l2 m2) :
    List.Forall₂ r (l1 ++ l2) (m1 ++ m2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private lemma forall2_map_sameCycle {α β : Type*} {p : Perm β} {f g : α → β} {L : List α}
    (h : ∀ a ∈ L, p.SameCycle (f a) (g a)) :
    List.Forall₂ (fun x y => p.SameCycle x y) (L.map f) (L.map g) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a t ih =>
    exact List.Forall₂.cons (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

private lemma tri_rot {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore d f2 f3 f1 W_all W_23 W_12 W_13 B_all B_23 B_12 B_13 bFix cFix := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  let rot3 : Fin d × Fin d × Fin d → Fin d × Fin d × Fin d := fun p => (p.2.1, p.2.2, p.1)
  have hfx' : fullCycleType x = {f2, f3, f1} := by
    rw [hfx]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfy' : fullCycleType y = W_all + W_23 + W_12 + W_13 + bFix := by rw [hfy]; abel
  have hfz' : fullCycleType z = B_all + B_23 + B_12 + B_13 + cFix := by rw [hfz]; abel
  refine ⟨x, y, z, g2, g3, g1, wAll.map rot3, w23, w12.map Prod.swap, w13.map Prod.swap,
    bAll.map rot3, b23, b12.map Prod.swap, b13.map Prod.swap,
    hxyz, htr, h23, fun h => h12 h.symm, fun h => h13 h.symm, ho2, ho3, ho1, hfx',
    ?_, ?_, ?_, ?_, ?_, ?_, hmW_23, ?_, ?_, hfy',
    ?_, ?_, ?_, ?_, ?_, ?_, hmB_23, ?_, ?_, hfz'⟩
  · have hrot := pairwise_four_rot (fun a b hab h => hab h.symm) hwpw
    apply pairwise_sameCycle_congr _ hrot
    refine forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hwAll p hp).1)
    · exact list_forall2_refl (SameCycle.refl y) _
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hw12 p hp).1)
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hw13 p hp).1)
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm.trans h2, h1.symm, h4, h5, h3⟩
  · exact hw23
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw13 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ rot3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hwAll a ha).1).symm)
    rw [this, hmW_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ Prod.swap) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hw12 a ha).1).symm)
    rw [this, hmW_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ Prod.swap) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hw13 a ha).1).symm)
    rw [this, hmW_13]
  · have hrot := pairwise_four_rot (fun a b hab h => hab h.symm) hbpw
    apply pairwise_sameCycle_congr _ hrot
    refine forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hbAll p hp).1)
    · exact list_forall2_refl (SameCycle.refl z) _
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hb12 p hp).1)
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hb13 p hp).1)
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm.trans h2, h1.symm, h4, h5, h3⟩
  · exact hb23
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb13 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ rot3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hbAll a ha).1).symm)
    rw [this, hmB_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ Prod.swap) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hb12 a ha).1).symm)
    rw [this, hmB_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ Prod.swap) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hb13 a ha).1).symm)
    rw [this, hmB_13]

private lemma tri_swap12 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore d f2 f1 f3 W_all W_12 W_23 W_13 B_all B_12 B_23 B_13 bFix cFix := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  let sw3 : Fin d × Fin d × Fin d → Fin d × Fin d × Fin d := fun p => (p.2.1, p.1, p.2.2)
  have hfx' : fullCycleType x = {f2, f1, f3} := by
    rw [hfx]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfy' : fullCycleType y = W_all + W_12 + W_23 + W_13 + bFix := by rw [hfy]; abel
  have hfz' : fullCycleType z = B_all + B_12 + B_23 + B_13 + cFix := by rw [hfz]; abel
  refine ⟨x, y, z, g2, g1, g3, wAll.map sw3, w12.map Prod.swap, w23, w13,
    bAll.map sw3, b12.map Prod.swap, b23, b13,
    hxyz, htr, fun h => h12 h.symm, h23, h13, ho2, ho1, ho3, hfx',
    ?_, ?_, ?_, hw23, hw13, ?_, ?_, hmW_23, hmW_13, hfy',
    ?_, ?_, ?_, hb23, hb13, ?_, ?_, hmB_23, hmB_13, hfz'⟩
  · have hsw := pairwise_four_swap23 (fun a b hab h => hab h.symm) hwpw
    apply pairwise_sameCycle_congr _ hsw
    refine forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hwAll p hp).1)
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hw12 p hp).1)
    · exact list_forall2_refl (SameCycle.refl y) _
    · exact list_forall2_refl (SameCycle.refl y) _
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm, h1.symm.trans h2, h4, h3, h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ sw3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hwAll a ha).1).symm)
    rw [this, hmW_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ Prod.swap) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hw12 a ha).1).symm)
    rw [this, hmW_12]
  · have hsw := pairwise_four_swap23 (fun a b hab h => hab h.symm) hbpw
    apply pairwise_sameCycle_congr _ hsw
    refine forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hbAll p hp).1)
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hb12 p hp).1)
    · exact list_forall2_refl (SameCycle.refl z) _
    · exact list_forall2_refl (SameCycle.refl z) _
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm, h1.symm.trans h2, h4, h3, h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ sw3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hbAll a ha).1).symm)
    rw [this, hmB_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ Prod.swap) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hb12 a ha).1).symm)
    rw [this, hmB_12]

private lemma tri_to_realizable {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {f1, f2, f3} ∧
      fullCycleType y = W_all + W_12 + W_13 + W_23 + bFix ∧
      fullCycleType z = B_all + B_12 + B_13 + B_23 + cFix ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, _, _, _, _, _, _, _, hxyz, htr,
    _, _, _, _, _, _, hfx, _, _, _, _, _, _, _, _, _, hfy,
    _, _, _, _, _, _, _, _, _, hfz⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-! ### `tri_opW_f1` and `tri_opB_f1`: Growing Stars and Leaves in Face 1 -/

private lemma list_map_const_of_ne {α : Type*} {p : Perm α} {L : List α} {u : α}
    (hne : ∀ v ∈ L, ¬ p.SameCycle u v) {f f' : α → ℕ}
    (hother : ∀ v ∈ L, ¬ p.SameCycle u v → f' v = f v) :
    L.map f' = L.map f :=
  List.map_congr_left (fun v hv => hother v hv (hne v hv))

private lemma pairwise_append_disjoint_left {α : Type*} {r : α → α → Prop} {l1 l2 : List α}
    (h : (l1 ++ l2).Pairwise r) {a : α} (ha : a ∈ l1) : ∀ b ∈ l2, r a b := by
  rw [List.pairwise_append] at h; exact fun b hb => h.2.2 a ha b hb

private lemma pairwise_append_disjoint_right {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {l1 l2 : List α}
    (h : (l1 ++ l2).Pairwise r) {b : α} (hb : b ∈ l2) : ∀ a ∈ l1, r b a := by
  rw [List.pairwise_append] at h; exact fun a ha => hsym a b (h.2.2 a ha b hb)

private lemma tri_opW_all_f1 {d f1 f2 f3 w k : ℕ} (hk : 1 ≤ k)
    {W_rest W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 (w ::ₘ W_rest) W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore (d + k) (f1 + k) f2 f3 ((w + 1) ::ₘ W_rest) W_12 W_13 W_23
      B_all B_12 B_13 B_23 (bFix + Multiset.replicate (k - 1) 1) (k ::ₘ cFix) := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  have hwmem : w ∈ (wAll.map (fun p => oL y p.1) : Multiset ℕ) := by rw [hmW_all]; simp
  rw [Multiset.mem_coe, List.mem_map] at hwmem
  rcases hwmem with ⟨pr, hpr_mem, hpr_len⟩
  rcases lift_opW_star hxyz htr pr.1 k hk with
    ⟨x', y', z', hmul, htr', hfx', hfy', hfz',
     hx_ij, hx_ne, hx_se, hface, hy_ij, hy_ne, hy_se, hz_ij, hz_oL⟩
  let sh := @finShift k d
  let sh3 : Fin d × Fin d × Fin d → Fin (d + k) × Fin (d + k) × Fin (d + k) :=
    fun p => (sh p.1, sh p.2.1, sh p.2.2)
  let sh2 : Fin d × Fin d → Fin (d + k) × Fin (d + k) := fun p => (sh p.1, sh p.2)
  have huf : x.SameCycle g1 (y pr.1) := (hwAll pr hpr_mem).2.2.1
  have hofx : oL x (y pr.1) = f1 := by rw [← oL_of_sameCycle huf, ho1]
  have hwpw_all : (wAll.map (·.1)).Pairwise (fun u v => ¬ y.SameCycle u v) :=
    hwpw.sublist (by
      have s1 := List.sublist_append_left (wAll.map (·.1)) (w12.map (·.1))
      have s2 := List.sublist_append_left (wAll.map (·.1) ++ w12.map (·.1)) (w13.map (·.1))
      have s3 := List.sublist_append_left (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1)) (w23.map (·.1))
      exact s1.trans (s2.trans s3))
  have hpr_mem1 : pr.1 ∈ wAll.map (·.1) := List.mem_map.mpr ⟨pr, hpr_mem, rfl⟩
  have hne_rest : ∀ v ∈ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1), ¬ y.SameCycle pr.1 v := by
    have hsplit : (wAll.map (·.1) ++ (w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1))).Pairwise
        (fun u v => ¬ y.SameCycle u v) := by simpa [List.append_assoc] using hwpw
    exact pairwise_append_disjoint_left hsplit hpr_mem1
  have hfx_eq : fullCycleType x' = {f1 + k, f2, f3} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {f1} = ({f1 + k, f2, f3} : Multiset ℕ) + {f1} := by
      calc fullCycleType x' + {f1} = {f1, f2, f3} + {f1 + k} := hfx'
        _ = {f1 + k, f2, f3} + {f1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = ((w + 1) ::ₘ W_rest) + W_12 + W_13 + W_23 + (bFix + Multiset.replicate (k - 1) 1) := by
    rw [hpr_len, hfy] at hfy'
    have h1 : fullCycleType y' + {w} =
        (((w + 1) ::ₘ W_rest) + W_12 + W_13 + W_23 + (bFix + Multiset.replicate (k - 1) 1)) + {w} := by
      calc fullCycleType y' + {w} = ((w ::ₘ W_rest) + W_12 + W_13 + W_23 + bFix) + {w + 1} + Multiset.replicate (k - 1) 1 := hfy'
        _ = _ := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfz_eq : fullCycleType z' = B_all + B_12 + B_13 + B_23 + (k ::ₘ cFix) := by
    rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  refine ⟨x', y', z', sh g1, sh g2, sh g3, wAll.map sh3, w12.map sh2, w13.map sh2, w23.map sh2,
    bAll.map sh3, b12.map sh2, b13.map sh2, b23.map sh2, hmul, htr',
    fun h => h12 ((hx_ij g1 g2).mp h), fun h => h13 ((hx_ij g1 g3).mp h), fun h => h23 ((hx_ij g2 g3).mp h),
    by rw [hx_se g1 huf.symm, ho1],
    by rw [hx_ne g2 (fun h => h12 (huf.trans h)), ho2],
    by rw [hx_ne g3 (fun h => h13 (huf.trans h)), ho3],
    hfx_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfy_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfz_eq⟩
  · have hm : (wAll.map sh3).map (·.1) ++ (w12.map sh2).map (·.1) ++
        (w13.map sh2).map (·.1) ++ (w23.map sh2).map (·.1) =
        (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hy_ij a b).mp h)) hwpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hy_ij _ _).mpr h1, (hy_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · have hupd := list_map_update_one hpr_mem1 hwpw_all (f := oL y) (f' := fun v => oL y' (sh v))
      (hy_se pr.1 (SameCycle.refl y pr.1)) (fun v _ hnv => hy_ne v hnv)
    have heq1 : (wAll.map sh3).map (fun p => oL y' p.1) = (wAll.map (·.1)).map (fun v => oL y' (sh v)) := by
      simp [List.map_map, sh3, Function.comp]
    have heq2 : (wAll.map (·.1)).map (oL y) = wAll.map (fun p => oL y p.1) := by
      simp [List.map_map, Function.comp]
    rw [heq1]; rw [heq2, hmW_all, hpr_len] at hupd
    have h1 : (((wAll.map (·.1)).map (fun v => oL y' (sh v))) : Multiset ℕ) + {w} =
        ((w + 1) ::ₘ W_rest) + {w} := by
      calc _ = w ::ₘ W_rest + {w + 1} := hupd
        _ = (w + 1) ::ₘ W_rest + {w} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => hy_ne p.1 (hne_rest p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmW_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => hy_ne p.1 (hne_rest p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmW_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => hy_ne p.1 (hne_rest p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmW_23]
  · have hm : (bAll.map sh3).map (·.1) ++ (b12.map sh2).map (·.1) ++
        (b13.map sh2).map (·.1) ++ (b23.map sh2).map (·.1) =
        (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hz_ij a b).mp h)) hbpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hz_ij _ _).mpr h1, (hz_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_23]


private lemma tri_swap23 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore d f1 f3 f2 W_all W_13 W_12 W_23 B_all B_13 B_12 B_23 bFix cFix :=
  tri_rot (tri_rot (tri_swap12 (tri_rot h)))

private lemma tri_opW_12_f1 {d f1 f2 f3 w k : ℕ} (hk : 1 ≤ k)
    {W_all W_rest W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all (w ::ₘ W_rest) W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore (d + k) (f1 + k) f2 f3 W_all ((w + 1) ::ₘ W_rest) W_13 W_23
      B_all B_12 B_13 B_23 (bFix + Multiset.replicate (k - 1) 1) (k ::ₘ cFix) := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  have hwmem : w ∈ (w12.map (fun p => oL y p.1) : Multiset ℕ) := by rw [hmW_12]; simp
  rw [Multiset.mem_coe, List.mem_map] at hwmem
  rcases hwmem with ⟨pr, hpr_mem, hpr_len⟩
  rcases lift_opW_star hxyz htr pr.1 k hk with
    ⟨x', y', z', hmul, htr', hfx', hfy', hfz',
     hx_ij, hx_ne, hx_se, hface, hy_ij, hy_ne, hy_se, hz_ij, hz_oL⟩
  let sh := @finShift k d
  let sh3 : Fin d × Fin d × Fin d → Fin (d + k) × Fin (d + k) × Fin (d + k) :=
    fun p => (sh p.1, sh p.2.1, sh p.2.2)
  let sh2 : Fin d × Fin d → Fin (d + k) × Fin (d + k) := fun p => (sh p.1, sh p.2)
  have huf : x.SameCycle g1 (y pr.1) := (hw12 pr hpr_mem).2.1
  have hofx : oL x (y pr.1) = f1 := by rw [← oL_of_sameCycle huf, ho1]
  have hwpw_12 : (w12.map (·.1)).Pairwise (fun u v => ¬ y.SameCycle u v) :=
    hwpw.sublist (by
      have s1 := List.sublist_append_right (wAll.map (·.1)) (w12.map (·.1))
      have s2 := List.sublist_append_left (wAll.map (·.1) ++ w12.map (·.1)) (w13.map (·.1))
      have s3 := List.sublist_append_left (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1)) (w23.map (·.1))
      exact s1.trans (s2.trans s3))
  have hpr_mem1 : pr.1 ∈ w12.map (·.1) := List.mem_map.mpr ⟨pr, hpr_mem, rfl⟩
  have hne_all : ∀ v ∈ wAll.map (·.1), ¬ y.SameCycle pr.1 v := by
    have hsub : (wAll.map (·.1) ++ w12.map (·.1)).Pairwise (fun u v => ¬ y.SameCycle u v) :=
      hwpw.sublist (by
        have s2 := List.sublist_append_left (wAll.map (·.1) ++ w12.map (·.1)) (w13.map (·.1))
        have s3 := List.sublist_append_left (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1)) (w23.map (·.1))
        exact s2.trans s3)
    exact pairwise_append_disjoint_right (fun a b hab h => hab h.symm) hsub hpr_mem1
  have hne_1323 : ∀ v ∈ w13.map (·.1) ++ w23.map (·.1), ¬ y.SameCycle pr.1 v := by
    have hsplit : ((wAll.map (·.1) ++ w12.map (·.1)) ++ (w13.map (·.1) ++ w23.map (·.1))).Pairwise
        (fun u v => ¬ y.SameCycle u v) := by simpa [List.append_assoc] using hwpw
    exact pairwise_append_disjoint_left hsplit (List.mem_append_right _ hpr_mem1)
  have hfx_eq : fullCycleType x' = {f1 + k, f2, f3} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {f1} = ({f1 + k, f2, f3} : Multiset ℕ) + {f1} := by
      calc fullCycleType x' + {f1} = {f1, f2, f3} + {f1 + k} := hfx'
        _ = {f1 + k, f2, f3} + {f1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = W_all + ((w + 1) ::ₘ W_rest) + W_13 + W_23 + (bFix + Multiset.replicate (k - 1) 1) := by
    rw [hpr_len, hfy] at hfy'
    have h1 : fullCycleType y' + {w} =
        (W_all + ((w + 1) ::ₘ W_rest) + W_13 + W_23 + (bFix + Multiset.replicate (k - 1) 1)) + {w} := by
      calc fullCycleType y' + {w} = (W_all + (w ::ₘ W_rest) + W_13 + W_23 + bFix) + {w + 1} + Multiset.replicate (k - 1) 1 := hfy'
        _ = _ := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfz_eq : fullCycleType z' = B_all + B_12 + B_13 + B_23 + (k ::ₘ cFix) := by
    rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  refine ⟨x', y', z', sh g1, sh g2, sh g3, wAll.map sh3, w12.map sh2, w13.map sh2, w23.map sh2,
    bAll.map sh3, b12.map sh2, b13.map sh2, b23.map sh2, hmul, htr',
    fun h => h12 ((hx_ij g1 g2).mp h), fun h => h13 ((hx_ij g1 g3).mp h), fun h => h23 ((hx_ij g2 g3).mp h),
    by rw [hx_se g1 huf.symm, ho1],
    by rw [hx_ne g2 (fun h => h12 (huf.trans h)), ho2],
    by rw [hx_ne g3 (fun h => h13 (huf.trans h)), ho3],
    hfx_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfy_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfz_eq⟩
  · have hm : (wAll.map sh3).map (·.1) ++ (w12.map sh2).map (·.1) ++
        (w13.map sh2).map (·.1) ++ (w23.map sh2).map (·.1) =
        (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hy_ij a b).mp h)) hwpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hy_ij _ _).mpr h1, (hy_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => hy_ne p.1 (hne_all p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    rw [this, hmW_all]
  · have hupd := list_map_update_one hpr_mem1 hwpw_12 (f := oL y) (f' := fun v => oL y' (sh v))
      (hy_se pr.1 (SameCycle.refl y pr.1)) (fun v _ hnv => hy_ne v hnv)
    have heq1 : (w12.map sh2).map (fun p => oL y' p.1) = (w12.map (·.1)).map (fun v => oL y' (sh v)) := by
      simp [List.map_map, sh2, Function.comp]
    have heq2 : (w12.map (·.1)).map (oL y) = w12.map (fun p => oL y p.1) := by
      simp [List.map_map, Function.comp]
    rw [heq1]; rw [heq2, hmW_12, hpr_len] at hupd
    have h1 : (((w12.map (·.1)).map (fun v => oL y' (sh v))) : Multiset ℕ) + {w} =
        ((w + 1) ::ₘ W_rest) + {w} := by
      calc _ = w ::ₘ W_rest + {w + 1} := hupd
        _ = (w + 1) ::ₘ W_rest + {w} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => hy_ne p.1 (hne_1323 p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmW_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => hy_ne p.1 (hne_1323 p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmW_23]
  · have hm : (bAll.map sh3).map (·.1) ++ (b12.map sh2).map (·.1) ++
        (b13.map sh2).map (·.1) ++ (b23.map sh2).map (·.1) =
        (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hz_ij a b).mp h)) hbpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hz_ij _ _).mpr h1, (hz_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_23]

private lemma tri_opW_13_f1 {d f1 f2 f3 w k : ℕ} (hk : 1 ≤ k)
    {W_all W_12 W_rest W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 (w ::ₘ W_rest) W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore (d + k) (f1 + k) f2 f3 W_all W_12 ((w + 1) ::ₘ W_rest) W_23
      B_all B_12 B_13 B_23 (bFix + Multiset.replicate (k - 1) 1) (k ::ₘ cFix) :=
  tri_swap23 (tri_opW_12_f1 hk (tri_swap23 h))

private lemma tri_opB_all_f1 {d f1 f2 f3 v : ℕ}
    {W_all W_12 W_13 W_23 B_rest B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 (v ::ₘ B_rest) B_12 B_13 B_23 bFix cFix) :
    HasTriCore (d + 1) (f1 + 1) f2 f3 W_all W_12 W_13 W_23
      ((v + 1) ::ₘ B_rest) B_12 B_13 B_23 (1 ::ₘ bFix) cFix := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  have hbmem : v ∈ (bAll.map (fun p => oL z p.1) : Multiset ℕ) := by rw [hmB_all]; simp
  rw [Multiset.mem_coe, List.mem_map] at hbmem
  rcases hbmem with ⟨pr, hpr_mem, hpr_len⟩
  rcases lift_opB hxyz htr pr.1 with
    ⟨hmul, htr', hfx', hfy', hfz', _, _, hx_ij, hx_ne, hx_se, hface, _,
     hy_ij, hy_oL, _, hz_ij, hz_ne, hz_se⟩
  let x' := ext0 x * swap (y pr.1).succ (0 : Fin (d + 1))
  let y' := ext0 y
  let z' := swap pr.1.succ (0 : Fin (d + 1)) * ext0 z
  let sh := @Fin.succ d
  let sh3 : Fin d × Fin d × Fin d → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) :=
    fun p => (sh p.1, sh p.2.1, sh p.2.2)
  let sh2 : Fin d × Fin d → Fin (d + 1) × Fin (d + 1) := fun p => (sh p.1, sh p.2)
  have huf : x.SameCycle g1 (y pr.1) := (hbAll pr hpr_mem).2.2.1
  have hofx : oL x (y pr.1) = f1 := by rw [← oL_of_sameCycle huf, ho1]
  have hbpw_all : (bAll.map (·.1)).Pairwise (fun u v => ¬ z.SameCycle u v) :=
    hbpw.sublist (by
      have s1 := List.sublist_append_left (bAll.map (·.1)) (b12.map (·.1))
      have s2 := List.sublist_append_left (bAll.map (·.1) ++ b12.map (·.1)) (b13.map (·.1))
      have s3 := List.sublist_append_left (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1)) (b23.map (·.1))
      exact s1.trans (s2.trans s3))
  have hpr_mem1 : pr.1 ∈ bAll.map (·.1) := List.mem_map.mpr ⟨pr, hpr_mem, rfl⟩
  have hne_rest : ∀ u ∈ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1), ¬ z.SameCycle pr.1 u := by
    have hsplit : (bAll.map (·.1) ++ (b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1))).Pairwise
        (fun a b => ¬ z.SameCycle a b) := by simpa [List.append_assoc] using hbpw
    exact pairwise_append_disjoint_left hsplit hpr_mem1
  have hfx_eq : fullCycleType x' = {f1 + 1, f2, f3} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {f1} = ({f1 + 1, f2, f3} : Multiset ℕ) + {f1} := by
      calc fullCycleType x' + {f1} = {f1, f2, f3} + {f1 + 1} := hfx'
        _ = {f1 + 1, f2, f3} + {f1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = W_all + W_12 + W_13 + W_23 + (1 ::ₘ bFix) := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = ((v + 1) ::ₘ B_rest) + B_12 + B_13 + B_23 + cFix := by
    rw [hpr_len, hfz] at hfz'
    have h1 : fullCycleType z' + {v} = (((v + 1) ::ₘ B_rest) + B_12 + B_13 + B_23 + cFix) + {v} := by
      calc fullCycleType z' + {v} = ((v ::ₘ B_rest) + B_12 + B_13 + B_23 + cFix) + {v + 1} := hfz'
        _ = _ := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  refine ⟨x', y', z', sh g1, sh g2, sh g3, wAll.map sh3, w12.map sh2, w13.map sh2, w23.map sh2,
    bAll.map sh3, b12.map sh2, b13.map sh2, b23.map sh2, hmul, htr',
    fun h => h12 ((hx_ij g1 g2).mp h), fun h => h13 ((hx_ij g1 g3).mp h), fun h => h23 ((hx_ij g2 g3).mp h),
    by rw [hx_se g1 huf.symm, ho1],
    by rw [hx_ne g2 (fun h => h12 (huf.trans h)), ho2],
    by rw [hx_ne g3 (fun h => h13 (huf.trans h)), ho3],
    hfx_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfy_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfz_eq⟩
  · have hm : (wAll.map sh3).map (·.1) ++ (w12.map sh2).map (·.1) ++
        (w13.map sh2).map (·.1) ++ (w23.map sh2).map (·.1) =
        (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hy_ij a b).mp h)) hwpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hy_ij _ _).mpr h1, (hy_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_23]
  · have hm : (bAll.map sh3).map (·.1) ++ (b12.map sh2).map (·.1) ++
        (b13.map sh2).map (·.1) ++ (b23.map sh2).map (·.1) =
        (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hz_ij a b).mp h)) hbpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hz_ij _ _).mpr h1, (hz_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · have hupd := list_map_update_one hpr_mem1 hbpw_all (f := oL z) (f' := fun u => oL z' (sh u))
      (hz_se pr.1 (SameCycle.refl z pr.1)) (fun u _ hnu => hz_ne u hnu)
    have heq1 : (bAll.map sh3).map (fun p => oL z' p.1) = (bAll.map (·.1)).map (fun u => oL z' (sh u)) := by
      simp [List.map_map, sh3, Function.comp]
    have heq2 : (bAll.map (·.1)).map (oL z) = bAll.map (fun p => oL z p.1) := by
      simp [List.map_map, Function.comp]
    rw [heq1]; rw [heq2, hmB_all, hpr_len] at hupd
    have h1 : (((bAll.map (·.1)).map (fun u => oL z' (sh u))) : Multiset ℕ) + {v} =
        ((v + 1) ::ₘ B_rest) + {v} := by
      calc _ = v ::ₘ B_rest + {v + 1} := hupd
        _ = (v + 1) ::ₘ B_rest + {v} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => hz_ne p.1 (hne_rest p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmB_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => hz_ne p.1 (hne_rest p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmB_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => hz_ne p.1 (hne_rest p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmB_23]

private lemma tri_opB_12_f1 {d f1 f2 f3 v : ℕ}
    {W_all W_12 W_13 W_23 B_all B_rest B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all (v ::ₘ B_rest) B_13 B_23 bFix cFix) :
    HasTriCore (d + 1) (f1 + 1) f2 f3 W_all W_12 W_13 W_23
      B_all ((v + 1) ::ₘ B_rest) B_13 B_23 (1 ::ₘ bFix) cFix := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  have hbmem : v ∈ (b12.map (fun p => oL z p.1) : Multiset ℕ) := by rw [hmB_12]; simp
  rw [Multiset.mem_coe, List.mem_map] at hbmem
  rcases hbmem with ⟨pr, hpr_mem, hpr_len⟩
  rcases lift_opB hxyz htr pr.1 with
    ⟨hmul, htr', hfx', hfy', hfz', _, _, hx_ij, hx_ne, hx_se, hface, _,
     hy_ij, hy_oL, _, hz_ij, hz_ne, hz_se⟩
  let x' := ext0 x * swap (y pr.1).succ (0 : Fin (d + 1))
  let y' := ext0 y
  let z' := swap pr.1.succ (0 : Fin (d + 1)) * ext0 z
  let sh := @Fin.succ d
  let sh3 : Fin d × Fin d × Fin d → Fin (d + 1) × Fin (d + 1) × Fin (d + 1) :=
    fun p => (sh p.1, sh p.2.1, sh p.2.2)
  let sh2 : Fin d × Fin d → Fin (d + 1) × Fin (d + 1) := fun p => (sh p.1, sh p.2)
  have huf : x.SameCycle g1 (y pr.1) := (hb12 pr hpr_mem).2.1
  have hofx : oL x (y pr.1) = f1 := by rw [← oL_of_sameCycle huf, ho1]
  have hbpw_12 : (b12.map (·.1)).Pairwise (fun u v => ¬ z.SameCycle u v) :=
    hbpw.sublist (by
      have s1 := List.sublist_append_right (bAll.map (·.1)) (b12.map (·.1))
      have s2 := List.sublist_append_left (bAll.map (·.1) ++ b12.map (·.1)) (b13.map (·.1))
      have s3 := List.sublist_append_left (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1)) (b23.map (·.1))
      exact s1.trans (s2.trans s3))
  have hpr_mem1 : pr.1 ∈ b12.map (·.1) := List.mem_map.mpr ⟨pr, hpr_mem, rfl⟩
  have hne_all : ∀ u ∈ bAll.map (·.1), ¬ z.SameCycle pr.1 u := by
    have hsub : (bAll.map (·.1) ++ b12.map (·.1)).Pairwise (fun a b => ¬ z.SameCycle a b) :=
      hbpw.sublist (by
        have s2 := List.sublist_append_left (bAll.map (·.1) ++ b12.map (·.1)) (b13.map (·.1))
        have s3 := List.sublist_append_left (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1)) (b23.map (·.1))
        exact s2.trans s3)
    exact pairwise_append_disjoint_right (fun a b hab h => hab h.symm) hsub hpr_mem1
  have hne_1323 : ∀ u ∈ b13.map (·.1) ++ b23.map (·.1), ¬ z.SameCycle pr.1 u := by
    have hsplit : ((bAll.map (·.1) ++ b12.map (·.1)) ++ (b13.map (·.1) ++ b23.map (·.1))).Pairwise
        (fun a b => ¬ z.SameCycle a b) := by simpa [List.append_assoc] using hbpw
    exact pairwise_append_disjoint_left hsplit (List.mem_append_right _ hpr_mem1)
  have hfx_eq : fullCycleType x' = {f1 + 1, f2, f3} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {f1} = ({f1 + 1, f2, f3} : Multiset ℕ) + {f1} := by
      calc fullCycleType x' + {f1} = {f1, f2, f3} + {f1 + 1} := hfx'
        _ = {f1 + 1, f2, f3} + {f1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = W_all + W_12 + W_13 + W_23 + (1 ::ₘ bFix) := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = B_all + ((v + 1) ::ₘ B_rest) + B_13 + B_23 + cFix := by
    rw [hpr_len, hfz] at hfz'
    have h1 : fullCycleType z' + {v} = (B_all + ((v + 1) ::ₘ B_rest) + B_13 + B_23 + cFix) + {v} := by
      calc fullCycleType z' + {v} = (B_all + (v ::ₘ B_rest) + B_13 + B_23 + cFix) + {v + 1} := hfz'
        _ = _ := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  refine ⟨x', y', z', sh g1, sh g2, sh g3, wAll.map sh3, w12.map sh2, w13.map sh2, w23.map sh2,
    bAll.map sh3, b12.map sh2, b13.map sh2, b23.map sh2, hmul, htr',
    fun h => h12 ((hx_ij g1 g2).mp h), fun h => h13 ((hx_ij g1 g3).mp h), fun h => h23 ((hx_ij g2 g3).mp h),
    by rw [hx_se g1 huf.symm, ho1],
    by rw [hx_ne g2 (fun h => h12 (huf.trans h)), ho2],
    by rw [hx_ne g3 (fun h => h13 (huf.trans h)), ho3],
    hfx_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfy_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfz_eq⟩
  · have hm : (wAll.map sh3).map (·.1) ++ (w12.map sh2).map (·.1) ++
        (w13.map sh2).map (·.1) ++ (w23.map sh2).map (·.1) =
        (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hy_ij a b).mp h)) hwpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hy_ij _ _).mpr h1, (hy_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_12]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ sh2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_23]
  · have hm : (bAll.map sh3).map (·.1) ++ (b12.map sh2).map (·.1) ++
        (b13.map sh2).map (·.1) ++ (b23.map sh2).map (·.1) =
        (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map sh := by
      simp [List.map_append, List.map_map, sh3, sh2, Function.comp_def]
    rw [hm]
    exact List.Pairwise.map _ (fun a b hab h => hab ((hz_ij a b).mp h)) hbpw
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hz_ij _ _).mpr h1, (hz_ij _ _).mpr h2, (hface _ _).mpr h3, (hface _ _).mpr h4, (hface _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface _ _).mpr h2, (hface _ _).mpr h3⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => hz_ne p.1 (hne_all p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    rw [this, hmB_all]
  · have hupd := list_map_update_one hpr_mem1 hbpw_12 (f := oL z) (f' := fun u => oL z' (sh u))
      (hz_se pr.1 (SameCycle.refl z pr.1)) (fun u _ hnu => hz_ne u hnu)
    have heq1 : (b12.map sh2).map (fun p => oL z' p.1) = (b12.map (·.1)).map (fun u => oL z' (sh u)) := by
      simp [List.map_map, sh2, Function.comp]
    have heq2 : (b12.map (·.1)).map (oL z) = b12.map (fun p => oL z p.1) := by
      simp [List.map_map, Function.comp]
    rw [heq1]; rw [heq2, hmB_12, hpr_len] at hupd
    have h1 : (((b12.map (·.1)).map (fun u => oL z' (sh u))) : Multiset ℕ) + {v} =
        ((v + 1) ::ₘ B_rest) + {v} := by
      calc _ = v ::ₘ B_rest + {v + 1} := hupd
        _ = (v + 1) ::ₘ B_rest + {v} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => hz_ne p.1 (hne_1323 p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmB_13]
  · rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ sh2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => hz_ne p.1 (hne_1323 p.1 (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])))
    rw [this, hmB_23]

private lemma tri_opB_13_f1 {d f1 f2 f3 v : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_rest B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 (v ::ₘ B_rest) B_23 bFix cFix) :
    HasTriCore (d + 1) (f1 + 1) f2 f3 W_all W_12 W_13 W_23
      B_all B_12 ((v + 1) ::ₘ B_rest) B_23 (1 ::ₘ bFix) cFix :=
  tri_swap23 (tri_opB_12_f1 (tri_swap23 h))

/-! ### Growing lists of stars & leaves in Face 1 + Hall flow `realize_star_pack` -/

private lemma tri_grow_W_all_f1 {d f1 f2 f3 : ℕ}
    {W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (S : List ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∀ (w0 wg : List ℕ), List.Forall₂ (· ≤ ·) w0 wg → wg.sum - w0.sum = S.length →
    HasTriCore d f1 f2 f3 (w0 : Multiset ℕ) W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix →
    HasTriCore (d + S.sum) (f1 + S.sum) f2 f3 (wg : Multiset ℕ) W_12 W_13 W_23
      B_all B_12 B_13 B_23 (bFix + Multiset.replicate (S.sum - S.length) 1) ((S : Multiset ℕ) + cFix) := by
  induction S generalizing d f1 bFix cFix with
  | nil =>
    intro w0 wg hwf hlen hbase
    have hle := list_forall2_le_sum hwf
    have heq := list_forall2_eq_of_sum_eq hwf (by simp at hlen; omega)
    subst heq; simpa using hbase
  | cons k t ih =>
    intro w0 wg hwf hlen hbase
    have hk : 1 ≤ k := hS k List.mem_cons_self
    have ht : ∀ u ∈ t, 1 ≤ u := fun u hu => hS u (List.mem_cons_of_mem k hu)
    have hle := list_forall2_le_sum hwf
    have hlt : w0.sum < wg.sum := by simp at hlen; omega
    rcases list_forall2_inc hwf hlt with ⟨w1, w, R, hwf1, hsum1, hw0, hw1⟩
    have hstep := tri_opW_all_f1 hk (hw0 ▸ hbase)
    rw [← hw1] at hstep
    have hrec := ih ht w1 wg hwf1 (by simp at hlen; omega) hstep
    have ht_ge : t.length ≤ t.sum := by
      have : (t : Multiset ℕ).card ≤ (t : Multiset ℕ).sum := multiset_sum_ge_card (by simpa using ht)
      simpa using this
    have hdim : d + k + t.sum = d + (k :: t).sum := by simp; omega
    have hf1 : f1 + k + t.sum = f1 + (k :: t).sum := by simp; omega
    have hrep : bFix + Multiset.replicate (k - 1) 1 + Multiset.replicate (t.sum - t.length) 1 =
        bFix + Multiset.replicate ((k :: t).sum - (k :: t).length) 1 := by
      rw [add_assoc, ← Multiset.replicate_add]
      congr 2; simp; omega
    have hc : (t : Multiset ℕ) + (k ::ₘ cFix) = ((k :: t : List ℕ) : Multiset ℕ) + cFix := by
      simp only [mcoe_cons, mcons_eq_add]; abel
    rw [hdim, hf1, hrep, hc] at hrec
    exact hrec

private lemma tri_grow_W_12_f1 {d f1 f2 f3 : ℕ}
    {W_all W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (S : List ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∀ (w0 wg : List ℕ), List.Forall₂ (· ≤ ·) w0 wg → wg.sum - w0.sum = S.length →
    HasTriCore d f1 f2 f3 W_all (w0 : Multiset ℕ) W_13 W_23 B_all B_12 B_13 B_23 bFix cFix →
    HasTriCore (d + S.sum) (f1 + S.sum) f2 f3 W_all (wg : Multiset ℕ) W_13 W_23
      B_all B_12 B_13 B_23 (bFix + Multiset.replicate (S.sum - S.length) 1) ((S : Multiset ℕ) + cFix) := by
  induction S generalizing d f1 bFix cFix with
  | nil =>
    intro w0 wg hwf hlen hbase
    have hle := list_forall2_le_sum hwf
    have heq := list_forall2_eq_of_sum_eq hwf (by simp at hlen; omega)
    subst heq; simpa using hbase
  | cons k t ih =>
    intro w0 wg hwf hlen hbase
    have hk : 1 ≤ k := hS k List.mem_cons_self
    have ht : ∀ u ∈ t, 1 ≤ u := fun u hu => hS u (List.mem_cons_of_mem k hu)
    have hle := list_forall2_le_sum hwf
    have hlt : w0.sum < wg.sum := by simp at hlen; omega
    rcases list_forall2_inc hwf hlt with ⟨w1, w, R, hwf1, hsum1, hw0, hw1⟩
    have hstep := tri_opW_12_f1 hk (hw0 ▸ hbase)
    rw [← hw1] at hstep
    have hrec := ih ht w1 wg hwf1 (by simp at hlen; omega) hstep
    have ht_ge : t.length ≤ t.sum := by
      have : (t : Multiset ℕ).card ≤ (t : Multiset ℕ).sum := multiset_sum_ge_card (by simpa using ht)
      simpa using this
    have hdim : d + k + t.sum = d + (k :: t).sum := by simp; omega
    have hf1 : f1 + k + t.sum = f1 + (k :: t).sum := by simp; omega
    have hrep : bFix + Multiset.replicate (k - 1) 1 + Multiset.replicate (t.sum - t.length) 1 =
        bFix + Multiset.replicate ((k :: t).sum - (k :: t).length) 1 := by
      rw [add_assoc, ← Multiset.replicate_add]
      congr 2; simp; omega
    have hc : (t : Multiset ℕ) + (k ::ₘ cFix) = ((k :: t : List ℕ) : Multiset ℕ) + cFix := by
      simp only [mcoe_cons, mcons_eq_add]; abel
    rw [hdim, hf1, hrep, hc] at hrec
    exact hrec

private lemma tri_grow_W_13_f1 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (S : List ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (w0 wg : List ℕ)
    (hwf : List.Forall₂ (· ≤ ·) w0 wg) (hlen : wg.sum - w0.sum = S.length)
    (hbase : HasTriCore d f1 f2 f3 W_all W_12 (w0 : Multiset ℕ) W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasTriCore (d + S.sum) (f1 + S.sum) f2 f3 W_all W_12 (wg : Multiset ℕ) W_23
      B_all B_12 B_13 B_23 (bFix + Multiset.replicate (S.sum - S.length) 1) ((S : Multiset ℕ) + cFix) :=
  tri_swap23 (tri_grow_W_12_f1 S hS w0 wg hwf hlen (tri_swap23 hbase))

private lemma tri_grow_B_all_f1 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (r : ℕ) :
    ∀ (b0 bg : List ℕ), List.Forall₂ (· ≤ ·) b0 bg → bg.sum - b0.sum = r →
    HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 (b0 : Multiset ℕ) B_12 B_13 B_23 bFix cFix →
    HasTriCore (d + r) (f1 + r) f2 f3 W_all W_12 W_13 W_23
      (bg : Multiset ℕ) B_12 B_13 B_23 (bFix + Multiset.replicate r 1) cFix := by
  induction r generalizing d f1 bFix with
  | zero =>
    intro b0 bg hbf hlen hbase
    have hle := list_forall2_le_sum hbf
    have heq := list_forall2_eq_of_sum_eq hbf (by omega)
    subst heq; simpa using hbase
  | succ r ih =>
    intro b0 bg hbf hlen hbase
    have hle := list_forall2_le_sum hbf
    rcases list_forall2_inc hbf (by omega) with ⟨b1, v, R, hbf1, hsum1, hb0, hb1⟩
    have hstep := tri_opB_all_f1 (hb0 ▸ hbase)
    rw [← hb1] at hstep
    have hrec := ih b1 bg hbf1 (by omega) hstep
    have hdim : d + 1 + r = d + (r + 1) := by omega
    have hf1 : f1 + 1 + r = f1 + (r + 1) := by omega
    have hb : (1 ::ₘ bFix) + Multiset.replicate r 1 = bFix + Multiset.replicate (r + 1) 1 := by
      rw [Multiset.replicate_succ, mcons_eq_add, mcons_eq_add]; abel
    rw [hdim, hf1, hb] at hrec
    exact hrec

private lemma tri_grow_B_12_f1 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_13 B_23 bFix cFix : Multiset ℕ}
    (r : ℕ) :
    ∀ (b0 bg : List ℕ), List.Forall₂ (· ≤ ·) b0 bg → bg.sum - b0.sum = r →
    HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all (b0 : Multiset ℕ) B_13 B_23 bFix cFix →
    HasTriCore (d + r) (f1 + r) f2 f3 W_all W_12 W_13 W_23
      B_all (bg : Multiset ℕ) B_13 B_23 (bFix + Multiset.replicate r 1) cFix := by
  induction r generalizing d f1 bFix with
  | zero =>
    intro b0 bg hbf hlen hbase
    have hle := list_forall2_le_sum hbf
    have heq := list_forall2_eq_of_sum_eq hbf (by omega)
    subst heq; simpa using hbase
  | succ r ih =>
    intro b0 bg hbf hlen hbase
    have hle := list_forall2_le_sum hbf
    rcases list_forall2_inc hbf (by omega) with ⟨b1, v, R, hbf1, hsum1, hb0, hb1⟩
    have hstep := tri_opB_12_f1 (hb0 ▸ hbase)
    rw [← hb1] at hstep
    have hrec := ih b1 bg hbf1 (by omega) hstep
    have hdim : d + 1 + r = d + (r + 1) := by omega
    have hf1 : f1 + 1 + r = f1 + (r + 1) := by omega
    have hb : (1 ::ₘ bFix) + Multiset.replicate r 1 = bFix + Multiset.replicate (r + 1) 1 := by
      rw [Multiset.replicate_succ, mcons_eq_add, mcons_eq_add]; abel
    rw [hdim, hf1, hb] at hrec
    exact hrec

private lemma tri_grow_B_13_f1 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_23 bFix cFix : Multiset ℕ}
    (r : ℕ) (b0 bg : List ℕ) (hbf : List.Forall₂ (· ≤ ·) b0 bg) (hlen : bg.sum - b0.sum = r)
    (hbase : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 (b0 : Multiset ℕ) B_23 bFix cFix) :
    HasTriCore (d + r) (f1 + r) f2 f3 W_all W_12 W_13 W_23
      B_all B_12 (bg : Multiset ℕ) B_23 (bFix + Multiset.replicate r 1) cFix :=
  tri_swap23 (tri_grow_B_12_f1 r b0 bg hbf hlen (tri_swap23 hbase))

/-! ### List surplus splitting & Hall flow distribution -/

-- Clean direct induction on List.Forall₂ (· ≤ ·):
private lemma list_forall2_interp {l0 l2 : List ℕ} (h : List.Forall₂ (· ≤ ·) l0 l2) :
    ∀ t : ℕ, t ≤ l2.sum - l0.sum →
    ∃ l1 : List ℕ, List.Forall₂ (· ≤ ·) l0 l1 ∧ List.Forall₂ (· ≤ ·) l1 l2 ∧
      l1.sum - l0.sum = t ∧ l2.sum - l1.sum = (l2.sum - l0.sum) - t := by
  induction h with
  | nil =>
    intro t ht; simp at ht; subst ht
    exact ⟨[], List.Forall₂.nil, List.Forall₂.nil, rfl, rfl⟩
  | @cons a b r0 r2 hab hrest ih =>
    intro t ht
    have hle := list_forall2_le_sum hrest
    simp only [List.sum_cons] at ht ⊢
    let d1 := min t (b - a)
    rcases ih (t - d1) (by omega) with ⟨r1, h01, h12, hs1, hs2⟩
    have hle01 := list_forall2_le_sum h01
    have hle12 := list_forall2_le_sum h12
    refine ⟨(a + d1) :: r1, List.Forall₂.cons (by omega) h01, List.Forall₂.cons (by omega) h12, ?_, ?_⟩
    · simp only [List.sum_cons]; omega
    · simp only [List.sum_cons]; omega

private lemma distribute_hall_4 (u1 u2 u3 r_all r_12 r_13 r_23 : ℕ)
    (hsum : u1 + u2 + u3 = r_all + r_12 + r_13 + r_23)
    (h1 : u1 ≤ r_all + r_12 + r_13)
    (h2 : u2 ≤ r_all + r_12 + r_23)
    (h3 : u3 ≤ r_all + r_13 + r_23) :
    ∃ a1 a2 a3 d12_1 d12_2 d13_1 d13_3 d23_2 d23_3 : ℕ,
      a1 + a2 + a3 = r_all ∧
      d12_1 + d12_2 = r_12 ∧
      d13_1 + d13_3 = r_13 ∧
      d23_2 + d23_3 = r_23 ∧
      a1 + d12_1 + d13_1 = u1 ∧
      a2 + d12_2 + d23_2 = u2 ∧
      a3 + d13_3 + d23_3 = u3 := by
  have hstep1 : ∃ d12_1 d12_2 : ℕ,
      d12_1 + d12_2 = r_12 ∧ d12_1 ≤ u1 ∧ d12_2 ≤ u2 ∧
      u1 - d12_1 ≤ r_all + r_13 ∧ u2 - d12_2 ≤ r_all + r_23 := by
    refine ⟨max (u1 - (r_all + r_13)) (r_12 - u2), r_12 - max (u1 - (r_all + r_13)) (r_12 - u2),
      by omega, by omega, by omega, by omega, by omega⟩
  rcases hstep1 with ⟨d12_1, d12_2, hd12, hu1_12, hu2_12, h1p, h2p⟩
  obtain ⟨u1p, hu1p⟩ : ∃ x, x = u1 - d12_1 := ⟨_, rfl⟩
  obtain ⟨u2p, hu2p⟩ : ∃ x, x = u2 - d12_2 := ⟨_, rfl⟩
  have hsum1 : u1p + u2p + u3 = r_all + r_13 + r_23 := by omega
  have h1p' : u1p ≤ r_all + r_13 := by omega
  have h2p' : u2p ≤ r_all + r_23 := by omega
  have hstep2 : ∃ d13_1 d13_3 : ℕ,
      d13_1 + d13_3 = r_13 ∧ d13_1 ≤ u1p ∧ d13_3 ≤ u3 ∧ u1p - d13_1 ≤ r_all := by
    refine ⟨max (u1p - r_all) (r_13 - u3), r_13 - max (u1p - r_all) (r_13 - u3),
      by omega, by omega, by omega, by omega⟩
  rcases hstep2 with ⟨d13_1, d13_3, hd13, hu1_13, hu3_13, h1pp⟩
  obtain ⟨a1, ha1⟩ : ∃ x, x = u1p - d13_1 := ⟨_, rfl⟩
  obtain ⟨u3p, hu3p⟩ : ∃ x, x = u3 - d13_3 := ⟨_, rfl⟩
  have hsum2 : u2p + u3p = (r_all - a1) + r_23 := by omega
  have hstep3 : ∃ d23_2 d23_3 : ℕ, d23_2 + d23_3 = r_23 ∧ d23_2 ≤ u2p ∧ d23_3 ≤ u3p := by
    refine ⟨min u2p r_23, r_23 - min u2p r_23, by omega, by omega, by omega⟩
  rcases hstep3 with ⟨d23_2, d23_3, hd23, hu2_23, hu3_23⟩
  exact ⟨a1, u2p - d23_2, u3p - d23_3, d12_1, d12_2, d13_1, d13_3, d23_2, d23_3,
    by omega, hd12, hd13, hd23, by omega, by omega, by omega⟩

private lemma list_split_exact (L : List ℕ) (k : ℕ) (hk : k ≤ L.length) :
    ∃ L1 L2 : List ℕ, L1.length = k ∧ (L1 : Multiset ℕ) + (L2 : Multiset ℕ) = (L : Multiset ℕ) ∧
      L1.sum + L2.sum = L.sum ∧ (∀ x ∈ L1, x ∈ L) ∧ (∀ x ∈ L2, x ∈ L) := by
  refine ⟨L.take k, L.drop k, by simp [hk], ?_, ?_,
    fun x hx => List.mem_of_mem_take hx, fun x hx => List.mem_of_mem_drop hx⟩
  · rw [Multiset.coe_add, List.take_append_drop]
  · rw [← List.sum_append, List.take_append_drop]

private lemma tri_grow_face1 {d f1 f2 f3 : ℕ}
    {wAll0 wAll1 w120 w121 w130 w131 bAll0 bAll1 b120 b121 b130 b131 : List ℕ}
    {W_23 B_23 bFix cFix : Multiset ℕ}
    (S : List ℕ) (hS : ∀ x ∈ S, 1 ≤ x)
    (hwAll : List.Forall₂ (· ≤ ·) wAll0 wAll1)
    (hw12 : List.Forall₂ (· ≤ ·) w120 w121)
    (hw13 : List.Forall₂ (· ≤ ·) w130 w131)
    (hbAll : List.Forall₂ (· ≤ ·) bAll0 bAll1)
    (hb12 : List.Forall₂ (· ≤ ·) b120 b121)
    (hb13 : List.Forall₂ (· ≤ ·) b130 b131)
    (lB : ℕ)
    (hWlen : S.length = (wAll1.sum - wAll0.sum) + (w121.sum - w120.sum) + (w131.sum - w130.sum))
    (hBlen : lB = (bAll1.sum - bAll0.sum) + (b121.sum - b120.sum) + (b131.sum - b130.sum))
    (hbase : HasTriCore d f1 f2 f3
      (wAll0 : Multiset ℕ) (w120 : Multiset ℕ) (w130 : Multiset ℕ) W_23
      (bAll0 : Multiset ℕ) (b120 : Multiset ℕ) (b130 : Multiset ℕ) B_23 bFix cFix) :
    HasTriCore (d + S.sum + lB) (f1 + S.sum + lB) f2 f3
      (wAll1 : Multiset ℕ) (w121 : Multiset ℕ) (w131 : Multiset ℕ) W_23
      (bAll1 : Multiset ℕ) (b121 : Multiset ℕ) (b131 : Multiset ℕ) B_23
      (bFix + Multiset.replicate ((S.sum - S.length) + lB) 1) ((S : Multiset ℕ) + cFix) := by
  rcases list_split_exact S (wAll1.sum - wAll0.sum) (by omega) with
    ⟨Sa, Sr, hSa_l, hSa_m, hSa_s, hSa_in, hSr_in⟩
  have hSr_l : Sr.length = (w121.sum - w120.sum) + (w131.sum - w130.sum) := by
    have := congrArg Multiset.card hSa_m; simp at this; omega
  rcases list_split_exact Sr (w121.sum - w120.sum) (by omega) with
    ⟨Sb, Sc, hSb_l, hSb_m, hSb_s, hSb_in, hSc_in⟩
  have hSc_l : Sc.length = w131.sum - w130.sum := by
    have := congrArg Multiset.card hSb_m; simp at this; omega
  have hSa_ge : Sa.length ≤ Sa.sum := by
    have := multiset_sum_ge_card (M := (Sa : Multiset ℕ)) (by simpa using fun x hx => hS x (hSa_in x hx))
    simpa using this
  have hSb_ge : Sb.length ≤ Sb.sum := by
    have := multiset_sum_ge_card (M := (Sb : Multiset ℕ)) (by simpa using fun x hx => hS x (hSr_in x (hSb_in x hx)))
    simpa using this
  have hSc_ge : Sc.length ≤ Sc.sum := by
    have := multiset_sum_ge_card (M := (Sc : Multiset ℕ)) (by simpa using fun x hx => hS x (hSr_in x (hSc_in x hx)))
    simpa using this
  have hdim : d + Sa.sum + Sb.sum + Sc.sum + (bAll1.sum - bAll0.sum) +
      (b121.sum - b120.sum) + (b131.sum - b130.sum) = d + S.sum + lB := by omega
  have hf1 : f1 + Sa.sum + Sb.sum + Sc.sum + (bAll1.sum - bAll0.sum) +
      (b121.sum - b120.sum) + (b131.sum - b130.sum) = f1 + S.sum + lB := by omega
  have hrep : bFix + Multiset.replicate (Sa.sum - Sa.length) 1 +
      Multiset.replicate (Sb.sum - Sb.length) 1 + Multiset.replicate (Sc.sum - Sc.length) 1 +
      Multiset.replicate (bAll1.sum - bAll0.sum) 1 + Multiset.replicate (b121.sum - b120.sum) 1 +
      Multiset.replicate (b131.sum - b130.sum) 1 =
      bFix + Multiset.replicate ((S.sum - S.length) + lB) 1 := by
    simp only [add_assoc, ← Multiset.replicate_add]
    congr 2; omega
  have hc : (Sc : Multiset ℕ) + ((Sb : Multiset ℕ) + ((Sa : Multiset ℕ) + cFix)) =
      (S : Multiset ℕ) + cFix := by
    have h1 : (Sa : Multiset ℕ) + (Sb : Multiset ℕ) + (Sc : Multiset ℕ) = (S : Multiset ℕ) := by
      rw [add_assoc, hSb_m, hSa_m]
    rw [← h1]; abel
  have h1 := tri_grow_W_all_f1 Sa (fun x hx => hS x (hSa_in x hx)) wAll0 wAll1 hwAll hSa_l.symm hbase
  have h2 := tri_grow_W_12_f1 Sb (fun x hx => hS x (hSr_in x (hSb_in x hx))) w120 w121 hw12 hSb_l.symm h1
  have h3 := tri_grow_W_13_f1 Sc (fun x hx => hS x (hSr_in x (hSc_in x hx))) w130 w131 hw13 hSc_l.symm h2
  have h4 := tri_grow_B_all_f1 (bAll1.sum - bAll0.sum) bAll0 bAll1 hbAll rfl h3
  have h5 := tri_grow_B_12_f1 (b121.sum - b120.sum) b120 b121 hb12 rfl h4
  have h6 := tri_grow_B_13_f1 (b131.sum - b130.sum) b130 b131 hb13 rfl h5
  rw [hdim, hf1, hrep, hc] at h6
  exact h6

private lemma realize_star_pack {d f1 f2 f3 : ℕ}
    {wAll0 w120 w130 w230 bAll0 b120 b130 b230 : List ℕ}
    {bFix cFix : Multiset ℕ}
    (hbase : HasTriCore d f1 f2 f3
      (wAll0 : Multiset ℕ) (w120 : Multiset ℕ) (w130 : Multiset ℕ) (w230 : Multiset ℕ)
      (bAll0 : Multiset ℕ) (b120 : Multiset ℕ) (b130 : Multiset ℕ) (b230 : Multiset ℕ)
      bFix cFix)
    (wAllT w12T w13T w23T bAllT b12T b13T b23T : List ℕ)
    (hwAll : List.Forall₂ (· ≤ ·) wAll0 wAllT)
    (hw12 : List.Forall₂ (· ≤ ·) w120 w12T)
    (hw13 : List.Forall₂ (· ≤ ·) w130 w13T)
    (hw23 : List.Forall₂ (· ≤ ·) w230 w23T)
    (hbAll : List.Forall₂ (· ≤ ·) bAll0 bAllT)
    (hb12 : List.Forall₂ (· ≤ ·) b120 b12T)
    (hb13 : List.Forall₂ (· ≤ ·) b130 b13T)
    (hb23 : List.Forall₂ (· ≤ ·) b230 b23T)
    (S1 S2 S3 : List ℕ) (hS1 : ∀ x ∈ S1, 1 ≤ x) (hS2 : ∀ x ∈ S2, 1 ≤ x) (hS3 : ∀ x ∈ S3, 1 ≤ x)
    (lB1 lB2 lB3 : ℕ)
    (hWsum : S1.length + S2.length + S3.length =
      (wAllT.sum - wAll0.sum) + (w12T.sum - w120.sum) + (w13T.sum - w130.sum) + (w23T.sum - w230.sum))
    (hW1 : S1.length ≤ (wAllT.sum - wAll0.sum) + (w12T.sum - w120.sum) + (w13T.sum - w130.sum))
    (hW2 : S2.length ≤ (wAllT.sum - wAll0.sum) + (w12T.sum - w120.sum) + (w23T.sum - w230.sum))
    (hW3 : S3.length ≤ (wAllT.sum - wAll0.sum) + (w13T.sum - w130.sum) + (w23T.sum - w230.sum))
    (hBsum : lB1 + lB2 + lB3 =
      (bAllT.sum - bAll0.sum) + (b12T.sum - b120.sum) + (b13T.sum - b130.sum) + (b23T.sum - b230.sum))
    (hB1 : lB1 ≤ (bAllT.sum - bAll0.sum) + (b12T.sum - b120.sum) + (b13T.sum - b130.sum))
    (hB2 : lB2 ≤ (bAllT.sum - bAll0.sum) + (b12T.sum - b120.sum) + (b23T.sum - b230.sum))
    (hB3 : lB3 ≤ (bAllT.sum - bAll0.sum) + (b13T.sum - b130.sum) + (b23T.sum - b230.sum)) :
    HasTriCore (d + (S1.sum + lB1) + (S2.sum + lB2) + (S3.sum + lB3))
      (f1 + S1.sum + lB1) (f2 + S2.sum + lB2) (f3 + S3.sum + lB3)
      (wAllT : Multiset ℕ) (w12T : Multiset ℕ) (w13T : Multiset ℕ) (w23T : Multiset ℕ)
      (bAllT : Multiset ℕ) (b12T : Multiset ℕ) (b13T : Multiset ℕ) (b23T : Multiset ℕ)
      (bFix + Multiset.replicate ((S1.sum - S1.length) + (S2.sum - S2.length) + (S3.sum - S3.length) + (lB1 + lB2 + lB3)) 1)
      ((S1 : Multiset ℕ) + (S2 : Multiset ℕ) + (S3 : Multiset ℕ) + cFix) := by
  rcases distribute_hall_4 S1.length S2.length S3.length
      (wAllT.sum - wAll0.sum) (w12T.sum - w120.sum) (w13T.sum - w130.sum) (w23T.sum - w230.sum)
      hWsum hW1 hW2 hW3 with
    ⟨wa1, wa2, wa3, w12_1, w12_2, w13_1, w13_3, w23_2, w23_3,
     hwa, hw12s, hw13s, hw23s, huW1, huW2, huW3⟩
  rcases distribute_hall_4 lB1 lB2 lB3
      (bAllT.sum - bAll0.sum) (b12T.sum - b120.sum) (b13T.sum - b130.sum) (b23T.sum - b230.sum)
      hBsum hB1 hB2 hB3 with
    ⟨ba1, ba2, ba3, b12_1, b12_2, b13_1, b13_3, b23_2, b23_3,
     hba, hb12s, hb13s, hb23s, huB1, huB2, huB3⟩
  rcases list_forall2_interp hwAll wa1
      (by rw [← hwa]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) with
    ⟨wAll1, hwA01, hwA1T, hwsA1, hwsA1r⟩
  rcases list_forall2_interp hwA1T wa2
      (by rw [hwsA1r, ← hwa, add_assoc, Nat.add_sub_cancel_left]; exact Nat.le_add_right _ _) with
    ⟨wAll2, hwA12, hwA2T, hwsA2, hwsA3⟩
  rcases list_forall2_interp hw12 w12_1 (by rw [← hw12s]; exact Nat.le_add_right _ _) with
    ⟨w12_m, hw12_01, hw12_1T, hws12_1, hws12_2⟩
  rcases list_forall2_interp hw13 w13_1 (by rw [← hw13s]; exact Nat.le_add_right _ _) with
    ⟨w13_m, hw13_01, hw13_1T, hws13_1, hws13_3⟩
  rcases list_forall2_interp hw23 w23_2 (by rw [← hw23s]; exact Nat.le_add_right _ _) with
    ⟨w23_m, hw23_02, hw23_2T, hws23_2, hws23_3⟩
  rcases list_forall2_interp hbAll ba1
      (by rw [← hba]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) with
    ⟨bAll1, hbA01, hbA1T, hbsA1, hbsA1r⟩
  rcases list_forall2_interp hbA1T ba2
      (by rw [hbsA1r, ← hba, add_assoc, Nat.add_sub_cancel_left]; exact Nat.le_add_right _ _) with
    ⟨bAll2, hbA12, hbA2T, hbsA2, hbsA3⟩
  rcases list_forall2_interp hb12 b12_1 (by rw [← hb12s]; exact Nat.le_add_right _ _) with
    ⟨b12_m, hb12_01, hb12_1T, hbs12_1, hbs12_2⟩
  rcases list_forall2_interp hb13 b13_1 (by rw [← hb13s]; exact Nat.le_add_right _ _) with
    ⟨b13_m, hb13_01, hb13_1T, hbs13_1, hbs13_3⟩
  rcases list_forall2_interp hb23 b23_2 (by rw [← hb23s]; exact Nat.le_add_right _ _) with
    ⟨b23_m, hb23_02, hb23_2T, hbs23_2, hbs23_3⟩
  have hW1_eq : S1.length = (wAll1.sum - wAll0.sum) + (w12_m.sum - w120.sum) + (w13_m.sum - w130.sum) := by
    rw [← huW1, hwsA1, hws12_1, hws13_1]
  have hB1_eq : lB1 = (bAll1.sum - bAll0.sum) + (b12_m.sum - b120.sum) + (b13_m.sum - b130.sum) := by
    rw [← huB1, hbsA1, hbs12_1, hbs13_1]
  have hw12_2_eq : w12T.sum - w12_m.sum = w12_2 := by rw [hws12_2, ← hw12s, Nat.add_sub_cancel_left]
  have hb12_2_eq : b12T.sum - b12_m.sum = b12_2 := by rw [hbs12_2, ← hb12s, Nat.add_sub_cancel_left]
  have hW2_eq : S2.length = (wAll2.sum - wAll1.sum) + (w23_m.sum - w230.sum) + (w12T.sum - w12_m.sum) := by
    rw [← huW2, hwsA2, hws23_2, hw12_2_eq]; ac_rfl
  have hB2_eq : lB2 = (bAll2.sum - bAll1.sum) + (b23_m.sum - b230.sum) + (b12T.sum - b12_m.sum) := by
    rw [← huB2, hbsA2, hbs23_2, hb12_2_eq]; ac_rfl
  have hwa3_eq : wAllT.sum - wAll2.sum = wa3 := by
    rw [hwsA3, hwsA1r, ← hwa, add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hw13_3_eq : w13T.sum - w13_m.sum = w13_3 := by rw [hws13_3, ← hw13s, Nat.add_sub_cancel_left]
  have hw23_3_eq : w23T.sum - w23_m.sum = w23_3 := by rw [hws23_3, ← hw23s, Nat.add_sub_cancel_left]
  have hW3_eq : S3.length = (wAllT.sum - wAll2.sum) + (w13T.sum - w13_m.sum) + (w23T.sum - w23_m.sum) := by
    rw [← huW3, hwa3_eq, hw13_3_eq, hw23_3_eq]
  have hba3_eq : bAllT.sum - bAll2.sum = ba3 := by
    rw [hbsA3, hbsA1r, ← hba, add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hb13_3_eq : b13T.sum - b13_m.sum = b13_3 := by rw [hbs13_3, ← hb13s, Nat.add_sub_cancel_left]
  have hb23_3_eq : b23T.sum - b23_m.sum = b23_3 := by rw [hbs23_3, ← hb23s, Nat.add_sub_cancel_left]
  have hB3_eq : lB3 = (bAllT.sum - bAll2.sum) + (b13T.sum - b13_m.sum) + (b23T.sum - b23_m.sum) := by
    rw [← huB3, hba3_eq, hb13_3_eq, hb23_3_eq]
  have hdim_eq : d + S1.sum + lB1 + S2.sum + lB2 + S3.sum + lB3 =
      d + (S1.sum + lB1) + (S2.sum + lB2) + (S3.sum + lB3) := by ac_rfl
  have hb_eq :
      bFix + Multiset.replicate ((S1.sum - S1.length) + lB1) 1 +
        Multiset.replicate ((S2.sum - S2.length) + lB2) 1 +
        Multiset.replicate ((S3.sum - S3.length) + lB3) 1 =
      bFix + Multiset.replicate ((S1.sum - S1.length) + (S2.sum - S2.length) + (S3.sum - S3.length) + (lB1 + lB2 + lB3)) 1 := by
    simp only [add_assoc, ← Multiset.replicate_add]
    congr 2; ac_rfl
  have hc_eq : (S3 : Multiset ℕ) + ((S2 : Multiset ℕ) + ((S1 : Multiset ℕ) + cFix)) =
      (S1 : Multiset ℕ) + (S2 : Multiset ℕ) + (S3 : Multiset ℕ) + cFix := by ac_rfl
  have hf1 := tri_grow_face1 S1 hS1 hwA01 hw12_01 hw13_01 hbA01 hb12_01 hb13_01 lB1 hW1_eq hB1_eq hbase
  have hf2 := tri_grow_face1 S2 hS2 hwA12 hw23_02 hw12_1T hbA12 hb23_02 hb12_1T lB2 hW2_eq hB2_eq (tri_rot hf1)
  have hf3 := tri_grow_face1 S3 hS3 hwA2T hw13_1T hw23_2T hbA2T hb13_1T hb23_2T lB3 hW3_eq hB3_eq (tri_rot hf2)
  have hfin := tri_rot hf3
  rw [hdim_eq, hb_eq, hc_eq] at hfin
  exact hfin

/-! ### Multi-Arc Subdivision (`HasSubdivTriCore`, `subdiv12_iter`) & 5 Base Maps -/

private def HasSubdivTriCore (has12 : Bool) (d f1 f2 f3 : ℕ)
    (W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g1 g2 g3 e12 e13 e23 : Fin d)
    (wAll : List (Fin d × Fin d × Fin d)) (w12 w13 w23 : List (Fin d × Fin d))
    (bAll : List (Fin d × Fin d × Fin d)) (b12 b13 b23 : List (Fin d × Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    ¬ x.SameCycle g1 g2 ∧ ¬ x.SameCycle g1 g3 ∧ ¬ x.SameCycle g2 g3 ∧
    oL x g1 = f1 ∧ oL x g2 = f2 ∧ oL x g3 = f3 ∧
    fullCycleType x = {f1, f2, f3} ∧
    (has12 = true → x.SameCycle g2 (y e12) ∧ x.SameCycle g1 e12) ∧
    ((x.SameCycle g1 (y e13) ∧ x.SameCycle g3 e13) ∨ (x.SameCycle g3 (y e13) ∧ x.SameCycle g1 e13)) ∧
    ((x.SameCycle g2 (y e23) ∧ x.SameCycle g3 e23) ∨ (x.SameCycle g3 (y e23) ∧ x.SameCycle g2 e23)) ∧
    (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).Pairwise
      (fun u v => ¬ y.SameCycle u v) ∧
    (∀ p ∈ wAll, y.SameCycle p.1 p.2.1 ∧ y.SameCycle p.1 p.2.2 ∧
      x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2.1) ∧ x.SameCycle g3 (y p.2.2)) ∧
    (∀ p ∈ w12, y.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2)) ∧
    (∀ p ∈ w13, y.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (∀ p ∈ w23, y.SameCycle p.1 p.2 ∧ x.SameCycle g2 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (wAll.map (fun p => oL y p.1) : Multiset ℕ) = W_all ∧
    (w12.map (fun p => oL y p.1) : Multiset ℕ) = W_12 ∧
    (w13.map (fun p => oL y p.1) : Multiset ℕ) = W_13 ∧
    (w23.map (fun p => oL y p.1) : Multiset ℕ) = W_23 ∧
    fullCycleType y = W_all + W_12 + W_13 + W_23 ∧
    (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).Pairwise
      (fun u v => ¬ z.SameCycle u v) ∧
    (∀ p ∈ bAll, z.SameCycle p.1 p.2.1 ∧ z.SameCycle p.1 p.2.2 ∧
      x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2.1) ∧ x.SameCycle g3 (y p.2.2)) ∧
    (∀ p ∈ b12, z.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g2 (y p.2)) ∧
    (∀ p ∈ b13, z.SameCycle p.1 p.2 ∧ x.SameCycle g1 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (∀ p ∈ b23, z.SameCycle p.1 p.2 ∧ x.SameCycle g2 (y p.1) ∧ x.SameCycle g3 (y p.2)) ∧
    (bAll.map (fun p => oL z p.1) : Multiset ℕ) = B_all ∧
    (b12.map (fun p => oL z p.1) : Multiset ℕ) = B_12 ∧
    (b13.map (fun p => oL z p.1) : Multiset ℕ) = B_13 ∧
    (b23.map (fun p => oL z p.1) : Multiset ℕ) = B_23 ∧
    fullCycleType z = B_all + B_12 + B_13 + B_23

private lemma subdiv_to_triCore {has12 : Bool} {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore has12 d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 0 0 := by
  rcases h with ⟨x, y, z, g1, g2, g3, _, _, _, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx, _, _, _,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  exact ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, by simpa using hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, by simpa using hfz⟩

-- Core algebraic facts for lift_subdiv at edge u separating faces (fA = face(u), fB = face(y u)):
private lemma lift_subdiv_facts {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) (hne_face : ¬ x.SameCycle u (y u)) :
    let u' : Fin (m + 2) := u.succ.succ
    let y' := ext2 y * swap (0 : Fin (m + 2)) 1
    let z' := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
    let x' := (y' * z')⁻¹
    let shB : Fin m → Fin (m + 2) := fun v => if v = u then 1 else v.succ.succ
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    (∀ g h : Fin m, x'.SameCycle g.succ.succ h.succ.succ ↔ x.SameCycle g h) ∧
    (∀ g : Fin m, x.SameCycle u g → oL x' g.succ.succ = oL x g + 1) ∧
    (∀ g : Fin m, x.SameCycle (y u) g → oL x' g.succ.succ = oL x g + 1) ∧
    (∀ g : Fin m, ¬ x.SameCycle u g → ¬ x.SameCycle (y u) g → oL x' g.succ.succ = oL x g) ∧
    (∀ g e : Fin m, x'.SameCycle g.succ.succ (y' e.succ.succ) ↔ x.SameCycle g (y e)) ∧
    (∀ g : Fin m, x'.SameCycle g.succ.succ (y' 0) ↔ x.SameCycle g u) ∧
    (∀ g : Fin m, x'.SameCycle g.succ.succ (y' 1) ↔ x.SameCycle g (y u)) ∧
    (∀ g : Fin m, x'.SameCycle g.succ.succ 0 ↔ x.SameCycle g (y u)) ∧
    (∀ g : Fin m, x'.SameCycle g.succ.succ 1 ↔ x.SameCycle g u) ∧
    (∀ g v : Fin m, x'.SameCycle g.succ.succ (y' (shB v)) ↔ x.SameCycle g (y v)) ∧
    (∀ i j : Fin m, y'.SameCycle i.succ.succ j.succ.succ ↔ y.SameCycle i j) ∧
    (∀ i : Fin m, oL y' i.succ.succ = oL y i) ∧
    (∀ i : Fin m, ¬ y'.SameCycle 0 i.succ.succ) ∧
    y'.SameCycle 0 1 ∧ oL y' 0 = 2 ∧
    (∀ i j : Fin m, z'.SameCycle (shB i) (shB j) ↔ z.SameCycle i j) ∧
    (∀ i : Fin m, oL z' (shB i) = oL z i) ∧
    (∀ i : Fin m, ¬ z'.SameCycle 0 (shB i)) ∧
    z'.SameCycle 0 u' ∧ oL z' 0 = 2 := by
  intro u' y' z' x' shB
  rcases lift_subdiv_core hxyz htr u with ⟨hmul, htr', hfy', hfz', hw'_eq⟩
  have hxy_z : x (y u) = z⁻¹ u := by
    have h1 : x * y = z⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
    exact congrArg (fun p : Perm (Fin m) => p u) h1
  have hsc_zu : x.SameCycle (y u) (z⁻¹ u) := ⟨1, by simpa using hxy_z⟩
  have hne_zu : ¬ x.SameCycle u (z⁻¹ u) := fun h => hne_face (h.trans hsc_zu.symm)
  have hx_inv : (y * z)⁻¹ = x := by
    have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    rw [h1, inv_inv]
  have hw_eq : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
  let w := y * z
  have hsc_w : ∀ a b : Fin m, w.SameCycle a b ↔ x.SameCycle a b := by
    intro a b; dsimp only [w]; rw [hw_eq]; exact sameCycle_inv
  have hoL_w : ∀ a : Fin m, oL w a = oL x a := by
    intro a
    have : orbSet w a = orbSet x a := by ext b; simp [mem_orbSet, hsc_w]
    simp [oL, this]
  let w1 := ext2 w * swap (z⁻¹ u).succ.succ (0 : Fin (m + 2))
  have hw'_def : y' * z' = w1 * swap u' 1 := hw'_eq
  have hn1 : ¬ (ext2 w).SameCycle (z⁻¹ u).succ.succ 0 := ext2_not_sameCycle_zero w (z⁻¹ u)
  have hsc_w1_zu0 : w1.SameCycle (z⁻¹ u).succ.succ 0 :=
    (sameCycle_mul_swap (ext2 w) hn1 0).mpr (Or.inr (SameCycle.refl _ _))
  have hsc_w1_ij : ∀ g h : Fin m, w1.SameCycle g.succ.succ h.succ.succ ↔ x.SameCycle g h := by
    intro g h
    by_cases hg : x.SameCycle (z⁻¹ u) g
    · have hg' : (ext2 w).SameCycle (z⁻¹ u).succ.succ g.succ.succ :=
        (ext2_sameCycle_succ2 w _ _).mpr ((hsc_w _ _).mpr hg)
      have h1 : w1.SameCycle (z⁻¹ u).succ.succ g.succ.succ :=
        (sameCycle_mul_swap (ext2 w) hn1 g.succ.succ).mpr (Or.inl hg')
      constructor
      · intro hgh
        have h2 := (sameCycle_mul_swap (ext2 w) hn1 h.succ.succ).mp (h1.trans hgh)
        rcases h2 with h2a | h2b
        · exact hg.symm.trans ((hsc_w _ _).mp ((ext2_sameCycle_succ2 w _ _).mp h2a))
        · exact False.elim (ext2_not_sameCycle_zero w h h2b.symm)
      · intro hgh
        have hh' : (ext2 w).SameCycle (z⁻¹ u).succ.succ h.succ.succ :=
          (ext2_sameCycle_succ2 w _ _).mpr ((hsc_w _ _).mpr (hg.trans hgh))
        exact h1.symm.trans ((sameCycle_mul_swap (ext2 w) hn1 h.succ.succ).mpr (Or.inl hh'))
    · have hna : ¬ (ext2 w).SameCycle (z⁻¹ u).succ.succ g.succ.succ := fun h =>
        hg ((hsc_w _ _).mp ((ext2_sameCycle_succ2 w _ _).mp h))
      have hnb : ¬ (ext2 w).SameCycle 0 g.succ.succ := fun h =>
        ext2_not_sameCycle_zero w g h.symm
      rw [sameCycle_mul_swap_other (ext2 w) hna hnb, ext2_sameCycle_succ2, hsc_w]
  have hne_w1_u1 : ¬ w1.SameCycle u' 1 := by
    intro h
    have hna : ¬ (ext2 w).SameCycle (z⁻¹ u).succ.succ u' := fun h1 =>
      hne_zu ((hsc_w _ _).mp ((ext2_sameCycle_succ2 w _ _).mp h1)).symm
    have hnb : ¬ (ext2 w).SameCycle 0 u' := fun h1 => ext2_not_sameCycle_zero w u h1.symm
    exact ext2_not_sameCycle_one w u ((sameCycle_mul_swap_other (ext2 w) hna hnb).mp h)
  have hsc_w1_1 : ∀ g : Fin m, ¬ w1.SameCycle 1 g.succ.succ := by
    intro g h
    have hna : ¬ (ext2 w).SameCycle (z⁻¹ u).succ.succ 1 := fun h1 =>
      ext2_not_sameCycle_one w (z⁻¹ u) h1
    have hnb : ¬ (ext2 w).SameCycle 0 1 := ext2_not_sameCycle_zero_one w
    exact ext2_not_sameCycle_one w g ((sameCycle_mul_swap_other (ext2 w) hna hnb).mp h).symm
  have hoL_w1_ne : ∀ g : Fin m, ¬ x.SameCycle (z⁻¹ u) g → oL w1 g.succ.succ = oL x g := by
    intro g hg
    have hna : ¬ (ext2 w).SameCycle (z⁻¹ u).succ.succ g.succ.succ := fun h =>
      hg ((hsc_w _ _).mp ((ext2_sameCycle_succ2 w _ _).mp h))
    have hnb : ¬ (ext2 w).SameCycle 0 g.succ.succ := fun h => ext2_not_sameCycle_zero w g h.symm
    rw [oL_mul_swap_other (ext2 w) hna hnb, ext2_oL_succ2, hoL_w]
  have hoL_w1_se : ∀ g : Fin m, x.SameCycle (z⁻¹ u) g → oL w1 g.succ.succ = oL x g + 1 := by
    intro g hg
    have hsc : w1.SameCycle (z⁻¹ u).succ.succ g.succ.succ := (hsc_w1_ij _ _).mpr hg
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext2 w) hn1, ext2_oL_succ2, ext2_oL_zero, hoL_w, oL_of_sameCycle hg]
  have hoL_w1_1 : oL w1 1 = 1 := by
    have hna : ¬ (ext2 w).SameCycle (z⁻¹ u).succ.succ 1 := ext2_not_sameCycle_one w (z⁻¹ u)
    have hnb : ¬ (ext2 w).SameCycle 0 1 := ext2_not_sameCycle_zero_one w
    rw [oL_mul_swap_other (ext2 w) hna hnb, ext2_oL_one]
  -- Now multiply w1 by swap u' 1 to get y' * z' = x'⁻¹!
  have hsc_x'_w : ∀ a b : Fin (m + 2), x'.SameCycle a b ↔ (w1 * swap u' 1).SameCycle a b := by
    intro a b; change (y' * z')⁻¹.SameCycle a b ↔ _; rw [hw'_def]; exact sameCycle_inv
  have hoL_x'_w : ∀ a : Fin (m + 2), oL x' a = oL (w1 * swap u' 1) a := by
    intro a; have : orbSet x' a = orbSet (w1 * swap u' 1) a := by ext b; simp [mem_orbSet, hsc_x'_w]
    simp [oL, this]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    have h1 := fullCycleType_mul_swap (ext2 w) hn1
    have h2 := fullCycleType_mul_swap w1 hne_w1_u1
    have hfw : fullCycleType w = fullCycleType x := by dsimp only [w]; rw [hw_eq, fullCycleType_inv]
    have hfx'_eq : fullCycleType x' = fullCycleType (w1 * swap u' 1) := by
      change fullCycleType (y' * z')⁻¹ = _; rw [fullCycleType_inv, hw'_def]
    rw [ext2_fullCycleType, hfw, ext2_oL_succ2, ext2_oL_zero, hoL_w, ← oL_of_sameCycle hsc_zu] at h1
    rw [← hfx'_eq, hoL_w1_ne u (fun h => hne_zu h.symm), hoL_w1_1] at h2
    have hsum : fullCycleType x' + {oL x u, oL x (y u)} + {1, 1} =
        (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + {1, 1} := by
      calc fullCycleType x' + {oL x u, oL x (y u)} + {1, 1}
        = (fullCycleType x' + {oL x u, 1}) + {oL x (y u), 1} := by
            simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        _ = (fullCycleType w1 + {oL x u + 1}) + {oL x (y u), 1} := by rw [h2]
        _ = (fullCycleType w1 + {oL x (y u), 1}) + {oL x u + 1} := by abel
        _ = (fullCycleType x + {1, 1} + {oL x (y u) + 1}) + {oL x u + 1} := by rw [h1]
        _ = (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + {1, 1} := by
            simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel hsum
  have hx_ij : ∀ g h : Fin m, x'.SameCycle g.succ.succ h.succ.succ ↔ x.SameCycle g h := by
    intro g h
    rw [hsc_x'_w]
    by_cases hg : x.SameCycle u g
    · have hg' : w1.SameCycle u' g.succ.succ := (hsc_w1_ij u g).mpr hg
      have h1 : (w1 * swap u' 1).SameCycle u' g.succ.succ :=
        (sameCycle_mul_swap w1 hne_w1_u1 g.succ.succ).mpr (Or.inl hg')
      constructor
      · intro hgh
        have h2 := (sameCycle_mul_swap w1 hne_w1_u1 h.succ.succ).mp (h1.trans hgh)
        rcases h2 with h2a | h2b
        · exact hg.symm.trans ((hsc_w1_ij u h).mp h2a)
        · exact False.elim (hsc_w1_1 h h2b)
      · intro hgh
        have hh' : w1.SameCycle u' h.succ.succ := (hsc_w1_ij u h).mpr (hg.trans hgh)
        exact h1.symm.trans ((sameCycle_mul_swap w1 hne_w1_u1 h.succ.succ).mpr (Or.inl hh'))
    · have hna : ¬ w1.SameCycle u' g.succ.succ := fun h => hg ((hsc_w1_ij u g).mp h)
      have hnb : ¬ w1.SameCycle 1 g.succ.succ := hsc_w1_1 g
      rw [sameCycle_mul_swap_other w1 hna hnb, hsc_w1_ij]
  have hx_se_u : ∀ g : Fin m, x.SameCycle u g → oL x' g.succ.succ = oL x g + 1 := by
    intro g hg
    rw [hoL_x'_w]
    have hsc : (w1 * swap u' 1).SameCycle u' g.succ.succ := (hsc_x'_w _ _).mp ((hx_ij u g).mpr hg)
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left w1 hne_w1_u1, hoL_w1_ne u (fun h => hne_zu h.symm),
      hoL_w1_1, oL_of_sameCycle hg]
  have hx_se_yu : ∀ g : Fin m, x.SameCycle (y u) g → oL x' g.succ.succ = oL x g + 1 := by
    intro g hg
    rw [hoL_x'_w]
    have hnu : ¬ x.SameCycle u g := fun h => hne_face (h.trans hg.symm)
    have hna : ¬ w1.SameCycle u' g.succ.succ := fun h => hnu ((hsc_w1_ij u g).mp h)
    have hnb : ¬ w1.SameCycle 1 g.succ.succ := hsc_w1_1 g
    rw [oL_mul_swap_other w1 hna hnb, hoL_w1_se g (hsc_zu.symm.trans hg)]
  have hx_ne : ∀ g : Fin m, ¬ x.SameCycle u g → ¬ x.SameCycle (y u) g → oL x' g.succ.succ = oL x g := by
    intro g h1 h2
    rw [hoL_x'_w]
    have hna : ¬ w1.SameCycle u' g.succ.succ := fun h => h1 ((hsc_w1_ij u g).mp h)
    have hnb : ¬ w1.SameCycle 1 g.succ.succ := hsc_w1_1 g
    rw [oL_mul_swap_other w1 hna hnb, hoL_w1_ne g (fun h => h2 (hsc_zu.trans h))]
  have hx_0 : ∀ g : Fin m, x'.SameCycle g.succ.succ 0 ↔ x.SameCycle g (y u) := by
    intro g
    have h0_sc : x'.SameCycle (z⁻¹ u).succ.succ 0 := by
      rw [hsc_x'_w]
      have hna : ¬ w1.SameCycle u' (z⁻¹ u).succ.succ := fun h => hne_zu ((hsc_w1_ij _ _).mp h)
      have hnb : ¬ w1.SameCycle 1 (z⁻¹ u).succ.succ := hsc_w1_1 (z⁻¹ u)
      exact (sameCycle_mul_swap_other w1 hna hnb).mpr hsc_w1_zu0
    constructor
    · intro h; exact ((hx_ij g (z⁻¹ u)).mp (h.trans h0_sc.symm)).trans hsc_zu.symm
    · intro h; exact ((hx_ij g (z⁻¹ u)).mpr (h.trans hsc_zu)).trans h0_sc
  have hx_1 : ∀ g : Fin m, x'.SameCycle g.succ.succ 1 ↔ x.SameCycle g u := by
    intro g
    have h1_sc : x'.SameCycle u' 1 := by
      rw [hsc_x'_w]; exact (sameCycle_mul_swap w1 hne_w1_u1 1).mpr (Or.inr (SameCycle.refl _ _))
    constructor
    · intro h; exact (hx_ij g u).mp (h.trans h1_sc.symm)
    · intro h; exact ((hx_ij g u).mpr h).trans h1_sc
  have hy'_0 : y' 0 = 1 := by change ext2 y (swap 0 1 0) = 1; rw [swap_apply_left, ext2_one_pt]
  have hy'_1 : y' 1 = 0 := by change ext2 y (swap 0 1 1) = 0; rw [swap_apply_right, ext2_zero]
  have hy'_e : ∀ e : Fin m, y' e.succ.succ = (y e).succ.succ := by
    intro e
    have he0 : e.succ.succ ≠ 0 := Fin.succ_ne_zero e.succ
    have he1 : e.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero e (Fin.succ_injective _ h)
    change ext2 y (swap 0 1 e.succ.succ) = (y e).succ.succ
    rw [swap_apply_of_ne_of_ne he0 he1, ext2_succ2]
  have hy_ij : ∀ i j : Fin m, y'.SameCycle i.succ.succ j.succ.succ ↔ y.SameCycle i j := by
    intro i j
    have hna : ¬ (ext2 y).SameCycle 0 i.succ.succ := fun h => ext2_not_sameCycle_zero y i h.symm
    have hnb : ¬ (ext2 y).SameCycle 1 i.succ.succ := fun h => ext2_not_sameCycle_one y i h.symm
    exact (sameCycle_mul_swap_other (ext2 y) hna hnb).trans (ext2_sameCycle_succ2 y i j)
  have hy_oL : ∀ i : Fin m, oL y' i.succ.succ = oL y i := by
    intro i
    have hna : ¬ (ext2 y).SameCycle 0 i.succ.succ := fun h => ext2_not_sameCycle_zero y i h.symm
    have hnb : ¬ (ext2 y).SameCycle 1 i.succ.succ := fun h => ext2_not_sameCycle_one y i h.symm
    rw [oL_mul_swap_other (ext2 y) hna hnb, ext2_oL_succ2]
  have hy_not0 : ∀ i : Fin m, ¬ y'.SameCycle 0 i.succ.succ := by
    intro i h
    rcases (sameCycle_mul_swap (ext2 y) (ext2_not_sameCycle_zero_one y) i.succ.succ).mp h with h1 | h2
    · exact ext2_not_sameCycle_zero y i h1.symm
    · exact ext2_not_sameCycle_one y i h2.symm
  have hy_01 : y'.SameCycle 0 1 :=
    (sameCycle_mul_swap (ext2 y) (ext2_not_sameCycle_zero_one y) 1).mpr (Or.inr (SameCycle.refl _ _))
  have hy_oL0 : oL y' 0 = 2 := by
    rw [oL_mul_swap_left (ext2 y) (ext2_not_sameCycle_zero_one y), ext2_oL_zero, ext2_oL_one]
  -- Now z' facts via conjugation by swap u' 1!
  let s1 := swap u' (1 : Fin (m + 2))
  let z1 := s1 * ext2 z * s1
  have hu0 : u' ≠ 0 := Fin.succ_ne_zero u.succ
  have hu1 : u' ≠ 1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have h01 : (0 : Fin (m + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
  have hshB_eq : ∀ v : Fin m, shB v = s1 v.succ.succ := by
    intro v; dsimp only [shB, s1]
    by_cases hv : v = u
    · subst hv; simp [u']
    · have hne1 : v.succ.succ ≠ u' := fun h => hv (Fin.succ_injective _ (Fin.succ_injective _ h))
      have hne2 : v.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero v (Fin.succ_injective _ h)
      rw [if_neg hv, swap_apply_of_ne_of_ne hne1 hne2]
  have hz1_u : z1 u' = u' := by
    change s1 (ext2 z (s1 u')) = u'; simp [s1, ext2_one_pt]
  have hz1_0 : z1 0 = 0 := by
    change s1 (ext2 z (s1 0)) = 0
    rw [swap_apply_of_ne_of_ne hu0.symm h01, ext2_zero, swap_apply_of_ne_of_ne hu0.symm h01]
  have hnz1_u0 : ¬ z1.SameCycle u' 0 := fun h => hu0 (h.eq_of_left hz1_u)
  have hz1_sc : ∀ i j : Fin m, z1.SameCycle (shB i) (shB j) ↔ z.SameCycle i j := by
    intro i j
    rw [hshB_eq i, hshB_eq j]
    have hconj : z1 = s1 * ext2 z * s1⁻¹ := by simp [z1, s1]
    rw [hconj]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : (ext2 z ^ k) i.succ.succ = j.succ.succ := by
        rw [conj_zpow] at hk
        have := congrArg s1 hk
        simpa [s1] using this
      exact (ext2_sameCycle_succ2 z i j).mp ⟨k, h1⟩
    · intro h
      rcases (ext2_sameCycle_succ2 z i j).mpr h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]; change s1 ((ext2 z ^ k) (s1⁻¹ (s1 i.succ.succ))) = s1 j.succ.succ
      simp [s1, hk]
  have hz1_ne_u : ∀ i : Fin m, ¬ z1.SameCycle u' (shB i) := by
    intro i h
    have heq := h.eq_of_left hz1_u
    rw [hshB_eq] at heq
    have : s1 (s1 i.succ.succ) = s1 u' := congrArg s1 heq.symm
    simp only [s1, swap_apply_self, swap_apply_left] at this
    exact Fin.succ_ne_zero i (Fin.succ_injective _ this)
  have hz1_ne_0 : ∀ i : Fin m, ¬ z1.SameCycle 0 (shB i) := by
    intro i h
    have heq := h.eq_of_left hz1_0
    rw [hshB_eq] at heq
    have : s1 (s1 i.succ.succ) = s1 0 := congrArg s1 heq.symm
    rw [swap_apply_self, swap_apply_of_ne_of_ne hu0.symm h01] at this
    exact Fin.succ_ne_zero i.succ this
  have hz_ij : ∀ i j : Fin m, z'.SameCycle (shB i) (shB j) ↔ z.SameCycle i j := by
    intro i j
    exact (sameCycle_swap_mul_other z1 (hz1_ne_u i) (hz1_ne_0 i)).trans (hz1_sc i j)
  have hz_oL : ∀ i : Fin m, oL z' (shB i) = oL z i := by
    intro i
    rw [oL_swap_mul_other z1 (hz1_ne_u i) (hz1_ne_0 i)]
    have hbij : orbSet z1 (shB i) = (orbSet z i).image shB := by
      ext v
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hv
        have hv1 : (s1 v) ≠ 0 ∧ (s1 v) ≠ 1 := by
          constructor
          · intro h0
            have hv0 : v = 0 := by
              have := congrArg s1 h0
              rw [swap_apply_self, swap_apply_of_ne_of_ne hu0.symm h01] at this; exact this
            exact hz1_ne_0 i (hv0 ▸ hv.symm)
          · intro h1
            have hvu : v = u' := by
              have := congrArg s1 h1
              rw [swap_apply_self, swap_apply_right] at this; exact this
            exact hz1_ne_u i (hvu ▸ hv.symm)
        obtain ⟨j, hj⟩ : ∃ j : Fin m, j.succ.succ = s1 v := by
          have hgen : ∀ x : Fin (m + 2), x ≠ 0 → x ≠ 1 → ∃ j : Fin m, j.succ.succ = x := by
            intro x
            refine Fin.cases (fun h _ => (h rfl).elim) (fun a _ => ?_) x
            refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ⟨j, rfl⟩) a
          exact hgen (s1 v) hv1.1 hv1.2
        have hvj : v = shB j := by rw [hshB_eq, hj, swap_apply_self]
        exact ⟨j, (hz1_sc i j).mp (hvj ▸ hv), hvj.symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact (hz1_sc i j).mpr hj
    have hinj : Function.Injective shB := fun a b hab => by
      rw [hshB_eq, hshB_eq] at hab
      exact Fin.succ_injective _ (Fin.succ_injective _ (s1.injective hab))
    simp only [oL, hbij, Finset.card_image_of_injective _ hinj]
  have hz_not0 : ∀ i : Fin m, ¬ z'.SameCycle 0 (shB i) := by
    intro i h
    have h0u : z'.SameCycle u' 0 := (sameCycle_swap_mul z1 hnz1_u0 0).mpr (Or.inr (SameCycle.refl _ _))
    rcases (sameCycle_swap_mul z1 hnz1_u0 (shB i)).mp (h0u.trans h) with h1 | h2
    · exact hz1_ne_u i h1
    · exact hz1_ne_0 i h2
  have hz_0u : z'.SameCycle 0 u' :=
    ((sameCycle_swap_mul z1 hnz1_u0 0).mpr (Or.inr (SameCycle.refl _ _))).symm
  have hz_oL0 : oL z' 0 = 2 := by
    rw [oL_of_sameCycle hz_0u, oL_swap_mul_left z1 hnz1_u0,
      (oL_eq_one_iff z1 u').mpr hz1_u, (oL_eq_one_iff z1 0).mpr hz1_0]
  refine ⟨hmul, htr', hfy', hfz', hfx', hx_ij, hx_se_u, hx_se_yu, hx_ne,
    fun g e => by rw [hy'_e]; exact hx_ij g (y e),
    fun g => by rw [hy'_0]; exact hx_1 g,
    fun g => by rw [hy'_1]; exact hx_0 g,
    hx_0, hx_1,
    fun g v => by
      dsimp only [shB]; split_ifs with hv
      · subst hv; rw [hy'_1]; exact hx_0 g
      · rw [hy'_e]; exact hx_ij g (y v),
    hy_ij, hy_oL, hy_not0, hy_01, hy_oL0,
    hz_ij, hz_oL, hz_not0, hz_0u, hz_oL0⟩

private lemma subdiv_step_12 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore true d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasSubdivTriCore true (d + 2) (f1 + 1) (f2 + 1) f3 W_all (2 ::ₘ W_12) W_13 W_23
      B_all (2 ::ₘ B_12) B_13 B_23 := by
  rcases h with ⟨x, y, z, g1, g2, g3, e12, e13, e23, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx, he12, he13, he23,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  rcases he12 rfl with ⟨he12_y, he12_s⟩
  have hne_f : ¬ x.SameCycle e12 (y e12) := fun hsc => h12 (he12_s.trans (hsc.trans he12_y.symm))
  rcases lift_subdiv_facts hxyz htr e12 hne_f with
    ⟨hmul, htr', hfy', hfz', hfx', hx_ij, hx_su, hx_syu, hx_ne, hface_e, hface_0, hface_1,
     hx_0, hx_1, hface_B, hy_ij, hy_oL, hy_not0, hy_01, hy_oL0,
     hz_ij, hz_oL, hz_not0, hz_0u, hz_oL0⟩
  let u' : Fin (d + 2) := e12.succ.succ
  let y' := ext2 y * swap (0 : Fin (d + 2)) 1
  let z' := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
  let x' := (y' * z')⁻¹
  let shW : Fin d → Fin (d + 2) := fun v => v.succ.succ
  let shB : Fin d → Fin (d + 2) := fun v => if v = e12 then 1 else v.succ.succ
  let shW3 : Fin d × Fin d × Fin d → Fin (d + 2) × Fin (d + 2) × Fin (d + 2) :=
    fun p => (shW p.1, shW p.2.1, shW p.2.2)
  let shW2 : Fin d × Fin d → Fin (d + 2) × Fin (d + 2) := fun p => (shW p.1, shW p.2)
  let shB3 : Fin d × Fin d × Fin d → Fin (d + 2) × Fin (d + 2) × Fin (d + 2) :=
    fun p => (shB p.1, shB p.2.1, shB p.2.2)
  let shB2 : Fin d × Fin d → Fin (d + 2) × Fin (d + 2) := fun p => (shB p.1, shB p.2)
  have ho_u : oL x e12 = f1 := by rw [← oL_of_sameCycle he12_s, ho1]
  have ho_yu : oL x (y e12) = f2 := by rw [← oL_of_sameCycle he12_y, ho2]
  have hfx_eq : fullCycleType x' = {f1 + 1, f2 + 1, f3} := by
    rw [ho_u, ho_yu, hfx] at hfx'
    have h1 : fullCycleType x' + {f1, f2} = ({f1 + 1, f2 + 1, f3} : Multiset ℕ) + {f1, f2} := by
      calc fullCycleType x' + {f1, f2} = {f1, f2, f3} + {f1 + 1, f2 + 1} := hfx'
        _ = {f1 + 1, f2 + 1, f3} + {f1, f2} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = W_all + (2 ::ₘ W_12) + W_13 + W_23 := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = B_all + (2 ::ₘ B_12) + B_13 + B_23 := by
    rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  refine ⟨x', y', z', shW g1, shW g2, shW g3, 1, shW e13, shW e23,
    wAll.map shW3, (0, 1) :: w12.map shW2, w13.map shW2, w23.map shW2,
    bAll.map shB3, (0, u') :: b12.map shB2, b13.map shB2, b23.map shB2,
    hmul, htr',
    fun h => h12 ((hx_ij g1 g2).mp h), fun h => h13 ((hx_ij g1 g3).mp h), fun h => h23 ((hx_ij g2 g3).mp h),
    by rw [hx_su g1 he12_s.symm, ho1],
    by rw [hx_syu g2 he12_y.symm, ho2],
    by rw [hx_ne g3 (fun h => h13 (he12_s.trans h)) (fun h => h23 (he12_y.trans h)), ho3],
    hfx_eq,
    fun _ => ⟨(hface_1 g2).mpr he12_y, (hx_1 g1).mpr he12_s⟩,
    he13.imp (fun h => ⟨(hface_e g1 e13).mpr h.1, (hx_ij g3 e13).mpr h.2⟩)
      (fun h => ⟨(hface_e g3 e13).mpr h.1, (hx_ij g1 e13).mpr h.2⟩),
    he23.imp (fun h => ⟨(hface_e g2 e23).mpr h.1, (hx_ij g3 e23).mpr h.2⟩)
      (fun h => ⟨(hface_e g3 e23).mpr h.1, (hx_ij g2 e23).mpr h.2⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfy_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfz_eq⟩
  · -- w pairwise
    have hpw_map : ((wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map shW).Pairwise
        (fun a b => ¬ y'.SameCycle a b) :=
      List.Pairwise.map _ (fun a b hab h => hab ((hy_ij a b).mp h)) hwpw
    have h1 : (wAll.map shW3).map (·.1) ++ ((0, 1) :: w12.map shW2).map (·.1) ++
        (w13.map shW2).map (·.1) ++ (w23.map shW2).map (·.1) =
        (wAll.map (·.1)).map shW ++ (0 :: ((w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map shW)) := by
      simp [List.map_cons, List.map_append, List.map_map, shW3, shW2, Function.comp_def, List.append_assoc]
    rw [h1]
    apply pairwise_append_comm (fun a b hab h => hab h.symm)
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map] at hb
      rcases hb with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> exact hy_not0 v
    · apply pairwise_append_comm (fun a b hab h => hab h.symm)
      simpa [List.map_append, List.append_assoc] using hpw_map
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hy_ij _ _).mpr h1, (hy_ij _ _).mpr h2, (hface_e _ _).mpr h3, (hface_e _ _).mpr h4, (hface_e _ _).mpr h5⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hy_01, (hface_0 g1).mpr he12_s, (hface_1 g2).mpr he12_y⟩
    · rcases List.mem_map.mp hp' with ⟨a, ha, rfl⟩
      rcases hw12 a ha with ⟨h1, h2, h3⟩
      exact ⟨(hy_ij _ _).mpr h1, (hface_e _ _).mpr h2, (hface_e _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface_e _ _).mpr h2, (hface_e _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface_e _ _).mpr h2, (hface_e _ _).mpr h3⟩
  · rw [List.map_map]; have : List.map ((fun p => oL y' p.1) ∘ shW3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_all]
  · simp only [List.map_cons, List.map_map, mcoe_cons, hy_oL0]
    congr 1; have : List.map ((fun p => oL y' p.1) ∘ shW2) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_12]
  · rw [List.map_map]; have : List.map ((fun p => oL y' p.1) ∘ shW2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_13]
  · rw [List.map_map]; have : List.map ((fun p => oL y' p.1) ∘ shW2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_23]
  · -- b pairwise
    have hpw_map : ((bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map shB).Pairwise
        (fun a b => ¬ z'.SameCycle a b) :=
      List.Pairwise.map _ (fun a b hab h => hab ((hz_ij a b).mp h)) hbpw
    have h1 : (bAll.map shB3).map (·.1) ++ ((0, u') :: b12.map shB2).map (·.1) ++
        (b13.map shB2).map (·.1) ++ (b23.map shB2).map (·.1) =
        (bAll.map (·.1)).map shB ++ (0 :: ((b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map shB)) := by
      simp [List.map_cons, List.map_append, List.map_map, shB3, shB2, Function.comp_def, List.append_assoc]
    rw [h1]
    apply pairwise_append_comm (fun a b hab h => hab h.symm)
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map] at hb
      rcases hb with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> exact hz_not0 v
    · apply pairwise_append_comm (fun a b hab h => hab h.symm)
      simpa [List.map_append, List.append_assoc] using hpw_map
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hz_ij _ _).mpr h1, (hz_ij _ _).mpr h2, (hface_B _ _).mpr h3, (hface_B _ _).mpr h4, (hface_B _ _).mpr h5⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hz_0u, (hface_0 g1).mpr he12_s, (hface_e g2 e12).mpr he12_y⟩
    · rcases List.mem_map.mp hp' with ⟨a, ha, rfl⟩
      rcases hb12 a ha with ⟨h1, h2, h3⟩
      exact ⟨(hz_ij _ _).mpr h1, (hface_B _ _).mpr h2, (hface_B _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb13 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface_B _ _).mpr h2, (hface_B _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface_B _ _).mpr h2, (hface_B _ _).mpr h3⟩
  · rw [List.map_map]; have : List.map ((fun p => oL z' p.1) ∘ shB3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_all]
  · simp only [List.map_cons, List.map_map, mcoe_cons, hz_oL0]
    congr 1; have : List.map ((fun p => oL z' p.1) ∘ shB2) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_12]
  · rw [List.map_map]; have : List.map ((fun p => oL z' p.1) ∘ shB2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_13]
  · rw [List.map_map]; have : List.map ((fun p => oL z' p.1) ∘ shB2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_23]

private lemma subdiv_step_13 {has12 : Bool} {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore has12 d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasSubdivTriCore has12 (d + 2) (f1 + 1) f2 (f3 + 1) W_all W_12 (2 ::ₘ W_13) W_23
      B_all B_12 (2 ::ₘ B_13) B_23 := by
  rcases h with ⟨x, y, z, g1, g2, g3, e12, e13, e23, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx, he12, he13, he23,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  have hne_f : ¬ x.SameCycle e13 (y e13) := by
    rcases he13 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fun hsc => h13 (h1.trans (hsc.symm.trans h2.symm))
    · exact fun hsc => h13 (h2.trans (hsc.trans h1.symm))
  rcases lift_subdiv_facts hxyz htr e13 hne_f with
    ⟨hmul, htr', hfy', hfz', hfx', hx_ij, hx_su, hx_syu, hx_ne, hface_e, hface_0, hface_1,
     hx_0, hx_1, hface_B, hy_ij, hy_oL, hy_not0, hy_01, hy_oL0,
     hz_ij, hz_oL, hz_not0, hz_0u, hz_oL0⟩
  let u' : Fin (d + 2) := e13.succ.succ
  let y' := ext2 y * swap (0 : Fin (d + 2)) 1
  let z' := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
  let x' := (y' * z')⁻¹
  let shW : Fin d → Fin (d + 2) := fun v => v.succ.succ
  let shB : Fin d → Fin (d + 2) := fun v => if v = e13 then 1 else v.succ.succ
  let shW3 : Fin d × Fin d × Fin d → Fin (d + 2) × Fin (d + 2) × Fin (d + 2) :=
    fun p => (shW p.1, shW p.2.1, shW p.2.2)
  let shW2 : Fin d × Fin d → Fin (d + 2) × Fin (d + 2) := fun p => (shW p.1, shW p.2)
  let shB3 : Fin d × Fin d × Fin d → Fin (d + 2) × Fin (d + 2) × Fin (d + 2) :=
    fun p => (shB p.1, shB p.2.1, shB p.2.2)
  let shB2 : Fin d × Fin d → Fin (d + 2) × Fin (d + 2) := fun p => (shB p.1, shB p.2)
  have hfx_eq : fullCycleType x' = {f1 + 1, f2, f3 + 1} := by
    rcases he13 with ⟨he13_y, he13_s⟩ | ⟨he13_y, he13_s⟩
    · have ho_u : oL x e13 = f3 := by rw [← oL_of_sameCycle he13_s, ho3]
      have ho_yu : oL x (y e13) = f1 := by rw [← oL_of_sameCycle he13_y, ho1]
      rw [ho_u, ho_yu, hfx] at hfx'
      have h1 : fullCycleType x' + {f3, f1} = ({f1 + 1, f2, f3 + 1} : Multiset ℕ) + {f3, f1} := by
        calc fullCycleType x' + {f3, f1} = {f1, f2, f3} + {f3 + 1, f1 + 1} := hfx'
          _ = {f1 + 1, f2, f3 + 1} + {f3, f1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      exact add_right_cancel h1
    · have ho_u : oL x e13 = f1 := by rw [← oL_of_sameCycle he13_s, ho1]
      have ho_yu : oL x (y e13) = f3 := by rw [← oL_of_sameCycle he13_y, ho3]
      rw [ho_u, ho_yu, hfx] at hfx'
      have h1 : fullCycleType x' + {f1, f3} = ({f1 + 1, f2, f3 + 1} : Multiset ℕ) + {f1, f3} := by
        calc fullCycleType x' + {f1, f3} = {f1, f2, f3} + {f1 + 1, f3 + 1} := hfx'
          _ = {f1 + 1, f2, f3 + 1} + {f1, f3} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      exact add_right_cancel h1
  have ho1' : oL x' (shW g1) = f1 + 1 := by
    rcases he13 with ⟨he13_y, _⟩ | ⟨_, he13_s⟩
    · rw [hx_syu g1 he13_y.symm, ho1]
    · rw [hx_su g1 he13_s.symm, ho1]
  have ho2' : oL x' (shW g2) = f2 := by
    rcases he13 with ⟨he13_y, he13_s⟩ | ⟨he13_y, he13_s⟩
    · rw [hx_ne g2 (fun h => h23 (h.symm.trans he13_s.symm)) (fun h => h12 (he13_y.trans h)), ho2]
    · rw [hx_ne g2 (fun h => h12 (he13_s.trans h)) (fun h => h23 (h.symm.trans he13_y.symm)), ho2]
  have ho3' : oL x' (shW g3) = f3 + 1 := by
    rcases he13 with ⟨_, he13_s⟩ | ⟨he13_y, _⟩
    · rw [hx_su g3 he13_s.symm, ho3]
    · rw [hx_syu g3 he13_y.symm, ho3]
  have he13' : (x'.SameCycle (shW g1) (y' 1) ∧ x'.SameCycle (shW g3) 1) ∨
      (x'.SameCycle (shW g3) (y' 1) ∧ x'.SameCycle (shW g1) 1) :=
    he13.imp (fun h => ⟨(hface_1 g1).mpr h.1, (hx_1 g3).mpr h.2⟩)
      (fun h => ⟨(hface_1 g3).mpr h.1, (hx_1 g1).mpr h.2⟩)
  have hwNew_ex : ∃ wNew : Fin (d + 2) × Fin (d + 2),
      y'.SameCycle 0 wNew.1 ∧ y'.SameCycle wNew.1 wNew.2 ∧
      x'.SameCycle (shW g1) (y' wNew.1) ∧ x'.SameCycle (shW g3) (y' wNew.2) := by
    rcases he13 with ⟨he13_y, he13_s⟩ | ⟨he13_y, he13_s⟩
    · exact ⟨(1, 0), hy_01, hy_01.symm, (hface_1 g1).mpr he13_y, (hface_0 g3).mpr he13_s⟩
    · exact ⟨(0, 1), SameCycle.refl _ _, hy_01, (hface_0 g1).mpr he13_s, (hface_1 g3).mpr he13_y⟩
  have hbNew_ex : ∃ bNew : Fin (d + 2) × Fin (d + 2),
      z'.SameCycle 0 bNew.1 ∧ z'.SameCycle bNew.1 bNew.2 ∧
      x'.SameCycle (shW g1) (y' bNew.1) ∧ x'.SameCycle (shW g3) (y' bNew.2) := by
    rcases he13 with ⟨he13_y, he13_s⟩ | ⟨he13_y, he13_s⟩
    · exact ⟨(u', 0), hz_0u, hz_0u.symm, (hface_e g1 e13).mpr he13_y, (hface_0 g3).mpr he13_s⟩
    · exact ⟨(0, u'), SameCycle.refl _ _, hz_0u, (hface_0 g1).mpr he13_s, (hface_e g3 e13).mpr he13_y⟩
  rcases hwNew_ex with ⟨wNew, hwNew_0, hwNew_sc, hwNew_1, hwNew_3⟩
  rcases hbNew_ex with ⟨bNew, hbNew_0, hbNew_sc, hbNew_1, hbNew_3⟩
  have hfy_eq : fullCycleType y' = W_all + W_12 + (2 ::ₘ W_13) + W_23 := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = B_all + B_12 + (2 ::ₘ B_13) + B_23 := by
    rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  refine ⟨x', y', z', shW g1, shW g2, shW g3, shW e12, 1, shW e23,
    wAll.map shW3, w12.map shW2, wNew :: w13.map shW2, w23.map shW2,
    bAll.map shB3, b12.map shB2, bNew :: b13.map shB2, b23.map shB2,
    hmul, htr',
    fun h => h12 ((hx_ij g1 g2).mp h), fun h => h13 ((hx_ij g1 g3).mp h), fun h => h23 ((hx_ij g2 g3).mp h),
    ho1', ho2', ho3', hfx_eq,
    fun h => ⟨(hface_e g2 e12).mpr (he12 h).1, (hx_ij g1 e12).mpr (he12 h).2⟩,
    he13',
    he23.imp (fun h => ⟨(hface_e g2 e23).mpr h.1, (hx_ij g3 e23).mpr h.2⟩)
      (fun h => ⟨(hface_e g3 e23).mpr h.1, (hx_ij g2 e23).mpr h.2⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfy_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfz_eq⟩
  · -- w pairwise
    have hpw_map : ((wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).map shW).Pairwise
        (fun a b => ¬ y'.SameCycle a b) :=
      List.Pairwise.map _ (fun a b hab h => hab ((hy_ij a b).mp h)) hwpw
    have h1 : (wAll.map shW3).map (·.1) ++ (w12.map shW2).map (·.1) ++
        (wNew :: w13.map shW2).map (·.1) ++ (w23.map shW2).map (·.1) =
        ((wAll.map (·.1) ++ w12.map (·.1)).map shW) ++ (wNew.1 :: ((w13.map (·.1) ++ w23.map (·.1)).map shW)) := by
      simp [List.map_cons, List.map_append, List.map_map, shW3, shW2, Function.comp_def, List.append_assoc]
    rw [h1]
    apply pairwise_append_comm (fun a b hab h => hab h.symm)
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map] at hb
      rcases hb with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> exact fun h => hy_not0 v (hwNew_0.trans h)
    · apply pairwise_append_comm (fun a b hab h => hab h.symm)
      simpa [List.map_append, List.append_assoc] using hpw_map
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hy_ij _ _).mpr h1, (hy_ij _ _).mpr h2, (hface_e _ _).mpr h3, (hface_e _ _).mpr h4, (hface_e _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface_e _ _).mpr h2, (hface_e _ _).mpr h3⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hwNew_sc, hwNew_1, hwNew_3⟩
    · rcases List.mem_map.mp hp' with ⟨a, ha, rfl⟩
      rcases hw13 a ha with ⟨h1, h2, h3⟩
      exact ⟨(hy_ij _ _).mpr h1, (hface_e _ _).mpr h2, (hface_e _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij _ _).mpr h1, (hface_e _ _).mpr h2, (hface_e _ _).mpr h3⟩
  · rw [List.map_map]; have : List.map ((fun p => oL y' p.1) ∘ shW3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_all]
  · rw [List.map_map]; have : List.map ((fun p => oL y' p.1) ∘ shW2) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_12]
  · simp only [List.map_cons, List.map_map, mcoe_cons]
    have ho_wNew : oL y' wNew.1 = 2 := by rw [← oL_of_sameCycle hwNew_0, hy_oL0]
    have hm13 : List.map ((fun p => oL y' p.1) ∘ shW2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [ho_wNew, hm13, hmW_13]
  · rw [List.map_map]; have : List.map ((fun p => oL y' p.1) ∘ shW2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p _ => hy_oL p.1)
    rw [this, hmW_23]
  · -- b pairwise
    have hpw_map : ((bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).map shB).Pairwise
        (fun a b => ¬ z'.SameCycle a b) :=
      List.Pairwise.map _ (fun a b hab h => hab ((hz_ij a b).mp h)) hbpw
    have h1 : (bAll.map shB3).map (·.1) ++ (b12.map shB2).map (·.1) ++
        (bNew :: b13.map shB2).map (·.1) ++ (b23.map shB2).map (·.1) =
        ((bAll.map (·.1) ++ b12.map (·.1)).map shB) ++ (bNew.1 :: ((b13.map (·.1) ++ b23.map (·.1)).map shB)) := by
      simp [List.map_cons, List.map_append, List.map_map, shB3, shB2, Function.comp_def, List.append_assoc]
    rw [h1]
    apply pairwise_append_comm (fun a b hab h => hab h.symm)
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map] at hb
      rcases hb with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> exact fun h => hz_not0 v (hbNew_0.trans h)
    · apply pairwise_append_comm (fun a b hab h => hab h.symm)
      simpa [List.map_append, List.append_assoc] using hpw_map
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(hz_ij _ _).mpr h1, (hz_ij _ _).mpr h2, (hface_B _ _).mpr h3, (hface_B _ _).mpr h4, (hface_B _ _).mpr h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface_B _ _).mpr h2, (hface_B _ _).mpr h3⟩
  · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hbNew_sc, hbNew_1, hbNew_3⟩
    · rcases List.mem_map.mp hp' with ⟨a, ha, rfl⟩
      rcases hb13 a ha with ⟨h1, h2, h3⟩
      exact ⟨(hz_ij _ _).mpr h1, (hface_B _ _).mpr h2, (hface_B _ _).mpr h3⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb23 a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij _ _).mpr h1, (hface_B _ _).mpr h2, (hface_B _ _).mpr h3⟩
  · rw [List.map_map]; have : List.map ((fun p => oL z' p.1) ∘ shB3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_all]
  · rw [List.map_map]; have : List.map ((fun p => oL z' p.1) ∘ shB2) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_12]
  · simp only [List.map_cons, List.map_map, mcoe_cons]
    have ho_bNew : oL z' bNew.1 = 2 := by rw [← oL_of_sameCycle hbNew_0, hz_oL0]
    have hm13 : List.map ((fun p => oL z' p.1) ∘ shB2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [ho_bNew, hm13, hmB_13]
  · rw [List.map_map]; have : List.map ((fun p => oL z' p.1) ∘ shB2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p _ => hz_oL p.1)
    rw [this, hmB_23]

private lemma subdiv_swap12 {has12 : Bool} {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore has12 d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasSubdivTriCore false d f2 f1 f3 W_all W_12 W_23 W_13 B_all B_12 B_23 B_13 := by
  rcases h with ⟨x, y, z, g1, g2, g3, e12, e13, e23, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, h12, h13, h23, ho1, ho2, ho3, hfx, _, he13, he23,
    hwpw, hwAll, hw12, hw13, hw23, hmW_all, hmW_12, hmW_13, hmW_23, hfy,
    hbpw, hbAll, hb12, hb13, hb23, hmB_all, hmB_12, hmB_13, hmB_23, hfz⟩
  let sw3 : Fin d × Fin d × Fin d → Fin d × Fin d × Fin d := fun p => (p.2.1, p.1, p.2.2)
  have hfx' : fullCycleType x = {f2, f1, f3} := by
    rw [hfx]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfy' : fullCycleType y = W_all + W_12 + W_23 + W_13 := by rw [hfy]; abel
  have hfz' : fullCycleType z = B_all + B_12 + B_23 + B_13 := by rw [hfz]; abel
  refine ⟨x, y, z, g2, g1, g3, e12, e23, e13, wAll.map sw3, w12.map Prod.swap, w23, w13,
    bAll.map sw3, b12.map Prod.swap, b23, b13,
    hxyz, htr, fun h => h12 h.symm, h23, h13, ho2, ho1, ho3, hfx',
    (fun h => by cases h), he23, he13,
    ?_, ?_, ?_, hw23, hw13, ?_, ?_, hmW_23, hmW_13, hfy',
    ?_, ?_, ?_, hb23, hb13, ?_, ?_, hmB_23, hmB_13, hfz'⟩
  · have hsw := pairwise_four_swap23 (fun a b hab h => hab h.symm) hwpw
    apply pairwise_sameCycle_congr _ hsw
    refine forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hwAll p hp).1)
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hw12 p hp).1)
    · exact list_forall2_refl (SameCycle.refl y) _
    · exact list_forall2_refl (SameCycle.refl y) _
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm, h1.symm.trans h2, h4, h3, h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hw12 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ sw3) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hwAll a ha).1).symm)
    rw [this, hmW_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL y p.1) ∘ Prod.swap) w12 = w12.map (fun p => oL y p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hw12 a ha).1).symm)
    rw [this, hmW_12]
  · have hsw := pairwise_four_swap23 (fun a b hab h => hab h.symm) hbpw
    apply pairwise_sameCycle_congr _ hsw
    refine forall2_append (forall2_append (forall2_append ?_ ?_) ?_) ?_
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hbAll p hp).1)
    · rw [List.map_map]; exact forall2_map_sameCycle (fun p hp => (hb12 p hp).1)
    · exact list_forall2_refl (SameCycle.refl z) _
    · exact list_forall2_refl (SameCycle.refl z) _
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbAll a ha with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.symm, h1.symm.trans h2, h4, h3, h5⟩
  · intro p hp; rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hb12 a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ sw3) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hbAll a ha).1).symm)
    rw [this, hmB_all]
  · rw [List.map_map]
    have : List.map ((fun p => oL z p.1) ∘ Prod.swap) b12 = b12.map (fun p => oL z p.1) :=
      List.map_congr_left (fun a ha => (oL_of_sameCycle (hb12 a ha).1).symm)
    rw [this, hmB_12]

private lemma subdiv_iter_12 (k : ℕ) {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore true d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasSubdivTriCore true (d + 2 * k) (f1 + k) (f2 + k) f3
      W_all (W_12 + Multiset.replicate k 2) W_13 W_23
      B_all (B_12 + Multiset.replicate k 2) B_13 B_23 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := subdiv_step_12 ih
    have hdim : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
    have hf1 : f1 + k + 1 = f1 + (k + 1) := by omega
    have hf2 : f2 + k + 1 = f2 + (k + 1) := by omega
    have hW : 2 ::ₘ (W_12 + Multiset.replicate k 2) = W_12 + Multiset.replicate (k + 1) 2 := by
      rw [Multiset.replicate_succ, mcons_eq_add, mcons_eq_add]; abel
    have hB : 2 ::ₘ (B_12 + Multiset.replicate k 2) = B_12 + Multiset.replicate (k + 1) 2 := by
      rw [Multiset.replicate_succ, mcons_eq_add, mcons_eq_add]; abel
    rw [hdim, hf1, hf2, hW, hB] at h1
    exact h1

private lemma subdiv_iter_13 (k : ℕ) {has12 : Bool} {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore has12 d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasSubdivTriCore has12 (d + 2 * k) (f1 + k) f2 (f3 + k)
      W_all W_12 (W_13 + Multiset.replicate k 2) W_23
      B_all B_12 (B_13 + Multiset.replicate k 2) B_23 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := subdiv_step_13 ih
    have hdim : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
    have hf1 : f1 + k + 1 = f1 + (k + 1) := by omega
    have hf3 : f3 + k + 1 = f3 + (k + 1) := by omega
    have hW : 2 ::ₘ (W_13 + Multiset.replicate k 2) = W_13 + Multiset.replicate (k + 1) 2 := by
      rw [Multiset.replicate_succ, mcons_eq_add, mcons_eq_add]; abel
    have hB : 2 ::ₘ (B_13 + Multiset.replicate k 2) = B_13 + Multiset.replicate (k + 1) 2 := by
      rw [Multiset.replicate_succ, mcons_eq_add, mcons_eq_add]; abel
    rw [hdim, hf1, hf3, hW, hB] at h1
    exact h1

private lemma subdiv_iter_23 (k : ℕ) {has12 : Bool} {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 : Multiset ℕ}
    (h : HasSubdivTriCore has12 d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23) :
    HasSubdivTriCore false (d + 2 * k) f1 (f2 + k) (f3 + k)
      W_all W_12 W_13 (W_23 + Multiset.replicate k 2)
      B_all B_12 B_13 (B_23 + Multiset.replicate k 2) :=
  subdiv_swap12 (subdiv_iter_13 k (subdiv_swap12 h))

/-! ### The 5 Tiny Base Maps (`ThetaOpp`, `Fig8`, `ThetaSame`, `DumbEven22`, `DumbEvenLeaf`) -/

private lemma base_thetaOpp :
    HasSubdivTriCore true 3 1 1 1 {3} 0 0 0 {3} 0 0 0 := by
  let x : Perm (Fin 3) := 1
  let y : Perm (Fin 3) := swap (0 : Fin 3) 1 * swap (1 : Fin 3) 2
  let z : Perm (Fin 3) := y⁻¹
  have hxyz : x * y * z = 1 := by simp [x, z]
  have hy_val : y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 3)))
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have h0 : ∀ j : Fin 3, ∃ g ∈ G, g 0 = j := by
      intro j; fin_cases j
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩; rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hfx : fullCycleType x = {1, 1, 1} := by simp [x, fullCycleType]
  have hysc : ∀ i j : Fin 3, y.SameCycle i j := fun i j => by
    have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
    have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
    fin_cases i <;> fin_cases j
    · exact SameCycle.refl _ _
    · exact h01
    · exact h01.trans h12
    · exact h01.symm
    · exact SameCycle.refl _ _
    · exact h12
    · exact (h01.trans h12).symm
    · exact h12.symm
    · exact SameCycle.refl _ _
  have hy_cyc : y.IsCycle := ⟨0, by simp [hy_val.1], fun a _ => hysc 0 a⟩
  have hsupp_y : y.support = Finset.univ := by ext i; fin_cases i <;> simp [mem_support, hy_val]
  have hfy : fullCycleType y = {3} := by
    have hct : y.cycleType = {3} := by rw [hy_cyc.cycleType, hsupp_y]; simp
    simp [fullCycleType, hct]
  have hfz : fullCycleType z = {3} := by rw [show z = y⁻¹ from rfl, fullCycleType_inv, hfy]
  have hoy : ∀ i : Fin 3, oL y i = 3 := fun i => by
    have : orbSet y i = Finset.univ := by ext j; simp [mem_orbSet, hysc]
    simp [oL, this]
  have hoz : ∀ i : Fin 3, oL z i = 3 := fun i => by
    rw [show z = y⁻¹ from rfl, oL_inv]; exact hoy i
  have hzsc : ∀ i j : Fin 3, z.SameCycle i j := fun i j => sameCycle_inv.mpr (hysc i j)
  have hx1 : ∀ i : Fin 3, oL x i = 1 := fun i => (oL_eq_one_iff x i).mpr rfl
  have hxne : ∀ i j : Fin 3, i ≠ j → ¬ x.SameCycle i j := fun i j hij h => hij (h.eq_of_left rfl)
  refine ⟨x, y, z, 0, 1, 2, 0, 2, 1, [(2, 0, 1)], [], [], [], [(2, 0, 1)], [], [], [],
    hxyz, htr, hxne 0 1 (by decide), hxne 0 2 (by decide), hxne 1 2 (by decide),
    hx1 0, hx1 1, hx1 2, hfx,
    fun _ => ⟨by rw [hy_val.1], SameCycle.refl _ _⟩,
    Or.inl ⟨by rw [hy_val.2.2], SameCycle.refl _ _⟩,
    Or.inr ⟨by rw [hy_val.2.1], SameCycle.refl _ _⟩,
    by simp, ?_, by simp, by simp, by simp, by simp [hoy], by simp, by simp, by simp, by simp [hfy],
    by simp, ?_, by simp, by simp, by simp, by simp [hoz], by simp, by simp, by simp, by simp [hfz]⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨hysc 2 0, hysc 2 1, by rw [hy_val.2.2], by rw [hy_val.1], by rw [hy_val.2.1]⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨hzsc 2 0, hzsc 2 1, by rw [hy_val.2.2], by rw [hy_val.1], by rw [hy_val.2.1]⟩

/-! ### Section 5: Core Wrappers, Multiset Helpers, and Combinatorial Lemmas -/

private lemma multiset_filter_ge2_split (M : Multiset ℕ) (hpos : ∀ x ∈ M, 1 ≤ x) :
    M = M.filter (2 ≤ ·) + Multiset.replicate (M.count 1) 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hs := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    by_cases ha1 : a = 1
    · subst ha1
      rw [Multiset.filter_cons_of_neg s (by omega), Multiset.count_cons_self, Multiset.replicate_succ]
      conv_lhs => rw [hs]
      simp only [mcons_eq_add]; abel
    · have ha2 : 2 ≤ a := by omega
      rw [Multiset.filter_cons_of_pos s ha2, Multiset.count_cons_of_ne (by omega : 1 ≠ a)]
      conv_lhs => rw [hs]
      simp only [mcons_eq_add]; abel

private def excess (M : Multiset ℕ) : ℕ := (M.map (fun x => x - 2)).sum

private lemma excess_identity (M : Multiset ℕ) (hpos : ∀ x ∈ M, 1 ≤ x) :
    M.sum + M.count 1 = 2 * M.card + excess M := by
  induction M using Multiset.induction_on with
  | empty => simp [excess]
  | cons a s ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hs := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    simp only [excess, Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.count_cons] at hs ⊢
    by_cases ha1 : a = 1
    · subst ha1; simp at *; omega
    · have hne : (1 : ℕ) ≠ a := fun h => ha1 h.symm
      simp [hne]; omega

private lemma excess_eq_count3_of_le3 (M : Multiset ℕ) (hle : ∀ x ∈ M, x ≤ 3) :
    excess M = M.count 3 := by
  induction M using Multiset.induction_on with
  | empty => simp [excess]
  | cons a s ih =>
    have ha : a ≤ 3 := hle a (by simp)
    have hs := ih (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    simp only [excess, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons] at hs ⊢
    by_cases ha3 : a = 3
    · subst ha3; simp; omega
    · have hne : (3 : ℕ) ≠ a := fun h => ha3 h.symm
      have hsub : a - 2 = 0 := by omega
      simp [hne, hsub, hs]

private lemma exists_ne_of_gcd_one {M : Multiset ℕ} (hgcd : M.gcd = 1) (hne : M ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) : ∃ x ∈ M, x ≠ k := by
  by_contra hall
  push Not at hall
  have hdvd : k ∣ M.gcd := Multiset.dvd_gcd.mpr (fun x hx => by rw [hall x hx])
  rw [hgcd] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private def toDesc (M : Multiset ℕ) : List ℕ := M.sort (· ≥ ·)

private lemma toDesc_coe (M : Multiset ℕ) : (toDesc M : Multiset ℕ) = M :=
  Multiset.sort_eq M (· ≥ ·)

private lemma toDesc_pairwise (M : Multiset ℕ) : (toDesc M).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort M (· ≥ ·)

private lemma toDesc_length (M : Multiset ℕ) : (toDesc M).length = M.card := by
  simpa using congrArg Multiset.card (toDesc_coe M)

private lemma toDesc_sum (M : Multiset ℕ) : (toDesc M).sum = M.sum := by
  simpa using congrArg Multiset.sum (toDesc_coe M)

private lemma mem_toDesc {M : Multiset ℕ} {x : ℕ} : x ∈ toDesc M ↔ x ∈ M := by
  rw [← Multiset.mem_coe, toDesc_coe]

private lemma list_take_drop_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) (k : ℕ) :
    ∀ x ∈ L.take k, ∀ y ∈ L.drop k, y ≤ x := by
  have h1 : (L.take k ++ L.drop k).Pairwise (· ≥ ·) := by rwa [List.take_append_drop]
  exact (List.pairwise_append.mp h1).2.2

private lemma list_head_ge_all {a : ℕ} {t : List ℕ} (hpw : (a :: t).Pairwise (· ≥ ·)) :
    ∀ x ∈ a :: t, x ≤ a := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact le_rfl
  · exact (List.pairwise_cons.mp hpw).1 x ht

private lemma forall2_le_refl (L : List ℕ) : List.Forall₂ (· ≤ ·) L L := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons le_rfl ih

private lemma list_sum_le_of_forall2 {l1 l2 : List ℕ} (h : List.Forall₂ (· ≤ ·) l1 l2) :
    l1.sum ≤ l2.sum := by
  induction h with
  | nil => simp
  | cons hle _ ih => simp; omega

private lemma mul2_le_of_mul_le {m x k r : ℕ} (hm : 0 < m) (h1 : m * x ≤ k * r) (h2 : 2 * k ≤ m) :
    2 * x ≤ r := by
  have h3 : m * (2 * x) ≤ m * r := by
    calc m * (2 * x) = 2 * (m * x) := by ring
      _ ≤ 2 * (k * r) := Nat.mul_le_mul_left 2 h1
      _ = (2 * k) * r := by ring
      _ ≤ m * r := Nat.mul_le_mul_right r h2
  exact Nat.le_of_mul_le_mul_left h3 hm

private lemma mul2_le_succ_of_mul_le {m x k r : ℕ} (hm : 0 < m) (h1 : m * x ≤ k * (r + 2))
    (h2 : 2 * k + 1 ≤ m) : 2 * x ≤ r + 1 := by
  have h3 : m * (2 * x) < m * (r + 2) := by
    calc m * (2 * x) = 2 * (m * x) := by ring
      _ ≤ 2 * (k * (r + 2)) := Nat.mul_le_mul_left 2 h1
      _ = (2 * k) * (r + 2) := by ring
      _ < (2 * k + 1) * (r + 2) := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ m * (r + 2) := Nat.mul_le_mul_right (r + 2) h2
  have := Nat.lt_of_mul_lt_mul_left h3; omega

private lemma forall2_replicate_two {m : ℕ} {L : List ℕ} (hlen : L.length = m)
    (hge : ∀ x ∈ L, 2 ≤ x) : List.Forall₂ (· ≤ ·) (List.replicate m 2) L := by
  induction L generalizing m with
  | nil => subst hlen; simp
  | cons a t ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      rw [List.replicate_succ]
      exact List.Forall₂.cons (hge a List.mem_cons_self)
        (ih (by simpa using hlen) (fun x hx => hge x (List.mem_cons_of_mem a hx)))

private lemma forall2_cons_replicate_two {c0 m : ℕ} {L : List ℕ} (hlen : L.length = m) (hm : 1 ≤ m)
    (hge : ∀ x ∈ L, 2 ≤ x) (hhead : ∀ a t, L = a :: t → c0 ≤ a) :
    List.Forall₂ (· ≤ ·) (c0 :: List.replicate (m - 1) 2) L := by
  cases L with
  | nil => simp at hlen; omega
  | cons a t =>
    exact List.Forall₂.cons (hhead a t rfl)
      (forall2_replicate_two (by simp at hlen; omega) (fun x hx => hge x (List.mem_cons_of_mem a hx)))

private lemma toDesc_take_ge2 {M : Multiset ℕ} {k : ℕ} (hk : k ≤ (M.filter (2 ≤ ·)).card) :
    ∀ x ∈ (toDesc M).take k, 2 ≤ x := by
  have hlen : ((toDesc M).take k).length = k := List.length_take_of_le (by
    rw [toDesc_length]; exact hk.trans (Multiset.card_le_card (Multiset.filter_le _ _)))
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x, hx_mem, hx_lt⟩
  have hdrop : ∀ y ∈ (toDesc M).drop k, y < 2 := fun y hy =>
    lt_of_le_of_lt (list_take_drop_ge (toDesc_pairwise M) k x hx_mem y hy) hx_lt
  have hfilt_drop : ((toDesc M).drop k : Multiset ℕ).filter (2 ≤ ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro y hy
    have := hdrop y (Multiset.mem_coe.mp hy); omega
  have hsplit : M = ((toDesc M).take k : Multiset ℕ) + ((toDesc M).drop k : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hcard_filt : (M.filter (2 ≤ ·)).card = (((toDesc M).take k : Multiset ℕ).filter (2 ≤ ·)).card := by
    conv_lhs => rw [hsplit]
    rw [Multiset.filter_add, hfilt_drop, add_zero]
  have hlt_card : (((toDesc M).take k : Multiset ℕ).filter (2 ≤ ·)).card < k := by
    have hlt_sub : (((toDesc M).take k : Multiset ℕ).filter (2 ≤ ·)) < ((toDesc M).take k : Multiset ℕ) := by
      refine lt_of_le_of_ne (Multiset.filter_le _ _) ?_
      intro heq
      have hx_in : x ∈ (((toDesc M).take k : Multiset ℕ).filter (2 ≤ ·)) := by
        rw [heq]; exact Multiset.mem_coe.mpr hx_mem
      have := (Multiset.mem_filter.mp hx_in).2; omega
    have hcard_lt := Multiset.card_lt_card hlt_sub
    simpa [hlen] using hcard_lt
  omega

private lemma toDesc_drop_eq_ones {M : Multiset ℕ} (hpos : ∀ x ∈ M, 1 ≤ x) :
    let w2 := (M.filter (2 ≤ ·)).card
    ((toDesc M).take w2 : Multiset ℕ) = M.filter (2 ≤ ·) ∧
    ((toDesc M).drop w2 : Multiset ℕ) = Multiset.replicate (M.count 1) 1 := by
  intro w2
  have hge := toDesc_take_ge2 (M := M) (k := w2) le_rfl
  have hsplit : M = ((toDesc M).take w2 : Multiset ℕ) + ((toDesc M).drop w2 : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hf_take : ((toDesc M).take w2 : Multiset ℕ).filter (2 ≤ ·) = ((toDesc M).take w2 : Multiset ℕ) := by
    rw [Multiset.filter_eq_self]
    intro x hx; exact hge x (Multiset.mem_coe.mp hx)
  have htake_len : (((toDesc M).take w2 : Multiset ℕ)).card = w2 := by
    rw [Multiset.coe_card, List.length_take_of_le (by rw [toDesc_length]; exact Multiset.card_le_card (Multiset.filter_le _ _))]
  have hf_drop : ((toDesc M).drop w2 : Multiset ℕ).filter (2 ≤ ·) = 0 := by
    have h1 : (M.filter (2 ≤ ·)).card = w2 + (((toDesc M).drop w2 : Multiset ℕ).filter (2 ≤ ·)).card := by
      conv_lhs => rw [hsplit]
      rw [Multiset.filter_add, hf_take, Multiset.card_add, htake_len]
    exact Multiset.card_eq_zero.mp (by omega)
  have htake_eq : ((toDesc M).take w2 : Multiset ℕ) = M.filter (2 ≤ ·) := by
    conv_rhs => rw [hsplit]
    rw [Multiset.filter_add, hf_take, hf_drop, add_zero]
  have hdrop_eq : ((toDesc M).drop w2 : Multiset ℕ) = Multiset.replicate (M.count 1) 1 := by
    have hms := multiset_filter_ge2_split M hpos
    rw [← htake_eq] at hms
    exact add_left_cancel (hsplit.symm.trans hms)
  exact ⟨htake_eq, hdrop_eq⟩

private lemma toDesc_head_ge_of_exists {M : Multiset ℕ} {c : ℕ} (hex : ∃ x ∈ M, c ≤ x)
    {a : ℕ} {t : List ℕ} (h : toDesc M = a :: t) : c ≤ a := by
  rcases hex with ⟨x, hx_mem, hcx⟩
  have hxa : x ≤ a := list_head_ge_all (h ▸ toDesc_pairwise M) x (h ▸ mem_toDesc.mpr hx_mem)
  omega

private lemma core_thetaOpp (k12 k13 k23 : ℕ) :
    HasTriCore (3 + 2 * k12 + 2 * k13 + 2 * k23)
      (1 + k12 + k13) (1 + k12 + k23) (1 + k13 + k23)
      ([3] : List ℕ) (List.replicate k12 2) (List.replicate k13 2) (List.replicate k23 2)
      ([3] : List ℕ) (List.replicate k12 2) (List.replicate k13 2) (List.replicate k23 2) 0 0 := by
  have h1 := subdiv_iter_12 k12 base_thetaOpp
  have h2 := subdiv_iter_13 k13 h1
  have h3 := subdiv_iter_23 k23 h2
  have h4 := subdiv_to_triCore h3
  simpa only [zero_add, Multiset.coe_replicate, Multiset.coe_singleton, Nat.add_assoc] using h4

private lemma realize_star_pack_bundle {d0 f1 f2 f3 d : ℕ}
    {wAll0 w120 w130 w230 bAll0 b120 b130 b230 : List ℕ}
    {bFix cFix a b c : Multiset ℕ}
    (hbase : HasTriCore d0 f1 f2 f3
      (wAll0 : Multiset ℕ) (w120 : Multiset ℕ) (w130 : Multiset ℕ) (w230 : Multiset ℕ)
      (bAll0 : Multiset ℕ) (b120 : Multiset ℕ) (b130 : Multiset ℕ) (b230 : Multiset ℕ)
      bFix cFix)
    (wAllT w12T w13T w23T bAllT b12T b13T b23T : List ℕ)
    (hwAll : List.Forall₂ (· ≤ ·) wAll0 wAllT)
    (hw12 : List.Forall₂ (· ≤ ·) w120 w12T)
    (hw13 : List.Forall₂ (· ≤ ·) w130 w13T)
    (hw23 : List.Forall₂ (· ≤ ·) w230 w23T)
    (hbAll : List.Forall₂ (· ≤ ·) bAll0 bAllT)
    (hb12 : List.Forall₂ (· ≤ ·) b120 b12T)
    (hb13 : List.Forall₂ (· ≤ ·) b130 b13T)
    (hb23 : List.Forall₂ (· ≤ ·) b230 b23T)
    (B1 B2 B3 : List ℕ) (hB1 : ∀ x ∈ B1, 1 ≤ x) (hB2 : ∀ x ∈ B2, 1 ≤ x) (hB3 : ∀ x ∈ B3, 1 ≤ x)
    (lW1 lW2 lW3 lB1 lB2 lB3 : ℕ)
    (hWsum : (B1.length + lW1) + (B2.length + lW2) + (B3.length + lW3) =
      (wAllT.sum - wAll0.sum) + (w12T.sum - w120.sum) + (w13T.sum - w130.sum) + (w23T.sum - w230.sum))
    (hW1 : B1.length + lW1 ≤ (wAllT.sum - wAll0.sum) + (w12T.sum - w120.sum) + (w13T.sum - w130.sum))
    (hW2 : B2.length + lW2 ≤ (wAllT.sum - wAll0.sum) + (w12T.sum - w120.sum) + (w23T.sum - w230.sum))
    (hW3 : B3.length + lW3 ≤ (wAllT.sum - wAll0.sum) + (w13T.sum - w130.sum) + (w23T.sum - w230.sum))
    (hBsum : lB1 + lB2 + lB3 =
      (bAllT.sum - bAll0.sum) + (b12T.sum - b120.sum) + (b13T.sum - b130.sum) + (b23T.sum - b230.sum))
    (hB1c : lB1 ≤ (bAllT.sum - bAll0.sum) + (b12T.sum - b120.sum) + (b13T.sum - b130.sum))
    (hB2c : lB2 ≤ (bAllT.sum - bAll0.sum) + (b12T.sum - b120.sum) + (b23T.sum - b230.sum))
    (hB3c : lB3 ≤ (bAllT.sum - bAll0.sum) + (b13T.sum - b130.sum) + (b23T.sum - b230.sum))
    (hd : d0 + (B1.sum + lW1 + lB1) + (B2.sum + lW2 + lB2) + (B3.sum + lW3 + lB3) = d)
    (ha : a = {f1 + (B1.sum + lW1) + lB1, f2 + (B2.sum + lW2) + lB2, f3 + (B3.sum + lW3) + lB3})
    (hb : b = (wAllT : Multiset ℕ) + (w12T : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) +
      (bFix + Multiset.replicate ((B1.sum - B1.length) + (B2.sum - B2.length) + (B3.sum - B3.length) + (lB1 + lB2 + lB3)) 1))
    (hc : c = (bAllT : Multiset ℕ) + (b12T : Multiset ℕ) + (b13T : Multiset ℕ) + (b23T : Multiset ℕ) +
      ((B1 : Multiset ℕ) + (B2 : Multiset ℕ) + (B3 : Multiset ℕ) + Multiset.replicate (lW1 + lW2 + lW3) 1 + cFix)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let S1 := B1 ++ List.replicate lW1 1
  let S2 := B2 ++ List.replicate lW2 1
  let S3 := B3 ++ List.replicate lW3 1
  have hS1 : ∀ x ∈ S1, 1 ≤ x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hB1 x h
    · rw [(List.mem_replicate.mp h).2]
  have hS2 : ∀ x ∈ S2, 1 ≤ x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hB2 x h
    · rw [(List.mem_replicate.mp h).2]
  have hS3 : ∀ x ∈ S3, 1 ≤ x := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hB3 x h
    · rw [(List.mem_replicate.mp h).2]
  have hlen1 : S1.length = B1.length + lW1 := by simp [S1]
  have hlen2 : S2.length = B2.length + lW2 := by simp [S2]
  have hlen3 : S3.length = B3.length + lW3 := by simp [S3]
  have hsum1 : S1.sum = B1.sum + lW1 := by simp [S1]
  have hsum2 : S2.sum = B2.sum + lW2 := by simp [S2]
  have hsum3 : S3.sum = B3.sum + lW3 := by simp [S3]
  have hsub1 : S1.sum - S1.length = B1.sum - B1.length := by rw [hsum1, hlen1]; omega
  have hsub2 : S2.sum - S2.length = B2.sum - B2.length := by rw [hsum2, hlen2]; omega
  have hsub3 : S3.sum - S3.length = B3.sum - B3.length := by rw [hsum3, hlen3]; omega
  have h1 := realize_star_pack hbase wAllT w12T w13T w23T bAllT b12T b13T b23T
    hwAll hw12 hw13 hw23 hbAll hb12 hb13 hb23 S1 S2 S3 hS1 hS2 hS3 lB1 lB2 lB3
    (by rw [hlen1, hlen2, hlen3]; exact hWsum)
    (by rw [hlen1]; exact hW1) (by rw [hlen2]; exact hW2) (by rw [hlen3]; exact hW3)
    hBsum hB1c hB2c hB3c
  have h2 := tri_to_realizable h1
  have hScoe : (S1 : Multiset ℕ) + (S2 : Multiset ℕ) + (S3 : Multiset ℕ) + cFix =
      (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + (B3 : Multiset ℕ) +
      Multiset.replicate (lW1 + lW2 + lW3) 1 + cFix := by
    simp only [S1, S2, S3, ← Multiset.coe_add, Multiset.coe_replicate]
    rw [Multiset.replicate_add, Multiset.replicate_add]
    abel
  have hd' : d0 + (S1.sum + lB1) + (S2.sum + lB2) + (S3.sum + lB3) = d := by
    rw [hsum1, hsum2, hsum3]; exact hd
  have h3 := realizable_cast hd' h2
  rw [hsub1, hsub2, hsub3, hsum1, hsum2, hsum3, hScoe, ← ha, ← hb, ← hc] at h3
  exact h3

private def exL (L : List ℕ) : ℕ := (L.map (fun x => x - 2)).sum

private lemma exL_append (A B : List ℕ) : exL (A ++ B) = exL A + exL B := by
  simp [exL, List.map_append, List.sum_append]

private lemma exL_sum_add (L : List ℕ) (hge : ∀ x ∈ L, 2 ≤ x) :
    exL L + 2 * L.length = L.sum := by
  induction L with
  | nil => simp [exL]
  | cons a t ih =>
    have ha := hge a List.mem_cons_self
    have ht := ih (fun x hx => hge x (List.mem_cons_of_mem a hx))
    simp only [exL, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
    omega

private lemma exL_eq_excess (L : List ℕ) : exL L = excess (L : Multiset ℕ) := by
  induction L with
  | nil => simp [exL, excess]
  | cons a t ih =>
    simp only [exL, excess, List.map_cons, List.sum_cons, mcoe_cons, Multiset.map_cons,
      Multiset.sum_cons] at ih ⊢
    omega

private lemma exL_take_drop_avg {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) (m : ℕ) :
    (L.take m).length * exL (L.drop m) ≤ (L.drop m).length * exL (L.take m) := by
  have hge := list_take_drop_ge hpw m
  have h1 : ∀ A B : List ℕ, (∀ x ∈ A, ∀ y ∈ B, y ≤ x) → A.length * exL B ≤ B.length * exL A := by
    intro A B hab
    induction A with
    | nil => simp
    | cons a t ih =>
      have ht := ih (fun x hx y hy => hab x (List.mem_cons_of_mem a hx) y hy)
      have haB : exL B ≤ B.length * (a - 2) := by
        clear ht ih
        induction B with
        | nil => simp [exL]
        | cons b s ihb =>
          have hba : b ≤ a := hab a List.mem_cons_self b List.mem_cons_self
          have hba2 : b - 2 ≤ a - 2 := by omega
          have hs := ihb (fun x hx y hy => hab x hx y (List.mem_cons_of_mem b hy))
          simp only [exL, List.map_cons, List.sum_cons, List.length_cons] at hs ⊢
          nlinarith
      simp only [exL, List.length_cons, List.map_cons, List.sum_cons] at ht haB ⊢
      nlinarith
  exact h1 (L.take m) (L.drop m) hge

private lemma exL_drop_avg {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {k : ℕ} (hk : k ≤ L.length) :
    L.length * exL (L.drop (L.length - k)) ≤ k * exL L := by
  have h1 := exL_take_drop_avg hpw (L.length - k)
  have htl : (L.take (L.length - k)).length = L.length - k := List.length_take_of_le (by omega)
  have hdl : (L.drop (L.length - k)).length = k := by rw [List.length_drop]; omega
  have hsum : exL L = exL (L.take (L.length - k)) + exL (L.drop (L.length - k)) := by
    conv_lhs => rw [← List.take_append_drop (L.length - k) L]
    exact exL_append _ _
  rw [htl, hdl] at h1
  have hadd : (L.length - k) + k = L.length := by omega
  nlinarith

private lemma exL_two_smallest_sum {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {k0 k1 : ℕ}
    (hlen : L.length = k0 + k1) :
    exL (L.drop k1) + exL (L.drop k0) ≤ exL L := by
  by_cases h0 : L.length = 0
  · have hL : L = [] := List.eq_nil_of_length_eq_zero h0
    subst hL; simp [exL]
  · have h1 := exL_drop_avg hpw (k := k0) (by omega)
    have h2 := exL_drop_avg hpw (k := k1) (by omega)
    have heq1 : L.length - k0 = k1 := by omega
    have heq2 : L.length - k1 = k0 := by omega
    rw [heq1] at h1; rw [heq2] at h2
    have h3 : L.length * (exL (L.drop k1) + exL (L.drop k0)) ≤ L.length * exL L := by
      have : (k0 + k1) * exL L = L.length * exL L := by rw [hlen]
      nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

private lemma assign_two_arcs {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ L, 2 ≤ x) {H k0 k1 W_bonus R u0 u1 : ℕ}
    (hle : ∀ x ∈ L, x ≤ H) (hlen : L.length = k0 + k1)
    (hR : exL L + W_bonus = R) (hWb : H - 3 ≤ W_bonus)
    (hu : u0 + u1 ≤ R)
    (h0 : exL (L.drop k1) + u0 ≤ R) (h1 : exL (L.drop k0) + u1 ≤ R) :
    ∃ A B : List ℕ, A.length = k0 ∧ B.length = k1 ∧
      (A : Multiset ℕ) + (B : Multiset ℕ) = (L : Multiset ℕ) ∧
      (∀ x ∈ A, 2 ≤ x) ∧ (∀ x ∈ B, 2 ≤ x) ∧
      exL A + u0 ≤ R ∧ exL B + u1 ≤ R := by
  let A : ℕ → List ℕ := fun t => L.take t ++ (L.drop k1).take (k0 - t)
  let B : ℕ → List ℕ := fun t => (L.take k1).drop t ++ (L.drop k1).drop (k0 - t)
  have hpart : ∀ t, t ≤ min k0 k1 →
      (A t).length = k0 ∧ (B t).length = k1 ∧
      ((A t : Multiset ℕ) + (B t : Multiset ℕ) = (L : Multiset ℕ)) ∧
      (∀ x ∈ A t, 2 ≤ x) ∧ (∀ x ∈ B t, 2 ≤ x) ∧
      exL (A t) + exL (B t) = exL L := by
    intro t ht
    have htk1 : t ≤ k1 := le_trans ht (min_le_right _ _)
    have htk0 : t ≤ k0 := le_trans ht (min_le_left _ _)
    have hdrop_len : (L.drop k1).length = k0 := by rw [List.length_drop]; omega
    have htake_len : (L.take k1).length = k1 := List.length_take_of_le (by omega)
    have hAl : (A t).length = k0 := by
      simp only [A, List.length_append, List.length_take, hdrop_len]; omega
    have hBl : (B t).length = k1 := by
      simp only [B, List.length_append, List.length_drop, htake_len, hdrop_len]; omega
    have hcoe : (A t : Multiset ℕ) + (B t : Multiset ℕ) = (L : Multiset ℕ) := by
      have h1' : ((L.take t : Multiset ℕ) + ((L.take k1).drop t : Multiset ℕ)) = (L.take k1 : Multiset ℕ) := by
        rw [Multiset.coe_add]
        have : L.take t = (L.take k1).take t := by rw [List.take_take, Nat.min_eq_left htk1]
        rw [this, List.take_append_drop]
      have h2' : (((L.drop k1).take (k0 - t) : Multiset ℕ) + ((L.drop k1).drop (k0 - t) : Multiset ℕ)) = (L.drop k1 : Multiset ℕ) := by
        rw [Multiset.coe_add, List.take_append_drop]
      have h3' : (L.take k1 : Multiset ℕ) + (L.drop k1 : Multiset ℕ) = (L : Multiset ℕ) := by
        rw [Multiset.coe_add, List.take_append_drop]
      simp only [A, B, ← Multiset.coe_add]
      calc ((L.take t : Multiset ℕ) + ((L.drop k1).take (k0 - t) : Multiset ℕ)) +
            (((L.take k1).drop t : Multiset ℕ) + ((L.drop k1).drop (k0 - t) : Multiset ℕ))
          = ((L.take t : Multiset ℕ) + ((L.take k1).drop t : Multiset ℕ)) +
            (((L.drop k1).take (k0 - t) : Multiset ℕ) + ((L.drop k1).drop (k0 - t) : Multiset ℕ)) := by abel
        _ = (L.take k1 : Multiset ℕ) + (L.drop k1 : Multiset ℕ) := by rw [h1', h2']
        _ = (L : Multiset ℕ) := h3'
    have hgeA : ∀ x ∈ A t, 2 ≤ x := fun x hx => hge x (by
      have : x ∈ (L : Multiset ℕ) := by rw [← hcoe]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))
      exact Multiset.mem_coe.mp this)
    have hgeB : ∀ x ∈ B t, 2 ≤ x := fun x hx => hge x (by
      have : x ∈ (L : Multiset ℕ) := by rw [← hcoe]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))
      exact Multiset.mem_coe.mp this)
    have hex : exL (A t) + exL (B t) = exL L := by
      have hsum : (A t).sum + (B t).sum = L.sum := by
        have := congrArg Multiset.sum hcoe; simpa using this
      have h1s := exL_sum_add (A t) hgeA
      have h2s := exL_sum_add (B t) hgeB
      have hLs := exL_sum_add L hge
      rw [hAl] at h1s; rw [hBl] at h2s; rw [hlen] at hLs; omega
    exact ⟨hAl, hBl, hcoe, hgeA, hgeB, hex⟩
  have hB_end : B (min k0 k1) = L.drop k0 := by
    by_cases hle01 : k0 ≤ k1
    · simp only [B, Nat.min_eq_left hle01, Nat.sub_self, List.drop_zero]
      have h1' : (L.take k1).drop k0 = (L.drop k0).take (k1 - k0) := List.drop_take
      rw [h1']
      have h2' : L.drop k1 = (L.drop k0).drop (k1 - k0) := by rw [List.drop_drop]; congr 1; omega
      rw [h2', List.take_append_drop]
    · simp only [B, Nat.min_eq_right (le_of_not_ge hle01)]
      have h1' : (L.take k1).drop k1 = [] := List.drop_eq_nil_of_le (by simp)
      rw [h1', List.nil_append, List.drop_drop]
      congr 1; omega
  have hstep : ∀ t, t < min k0 k1 → exL (A (t + 1)) ≤ exL (A t) + (H - 2) := by
    intro t ht
    have htk0 : t < k0 := lt_of_lt_of_le ht (min_le_left _ _)
    have htk1 : t < k1 := lt_of_lt_of_le ht (min_le_right _ _)
    have htL : t < L.length := by omega
    have htake_s : L.take (t + 1) = L.take t ++ [L[t]] := List.take_succ_eq_append_getElem htL
    have hle_drop : exL ((L.drop k1).take (k0 - (t + 1))) ≤ exL ((L.drop k1).take (k0 - t)) := by
      have hsub : k0 - t = (k0 - (t + 1)) + 1 := by omega
      have hidx : k0 - (t + 1) < (L.drop k1).length := by rw [List.length_drop]; omega
      rw [hsub, List.take_succ_eq_append_getElem hidx, exL_append]; omega
    have hLt_le : L[t] ≤ H := hle L[t] (List.getElem_mem htL)
    simp only [A, htake_s, exL_append]
    have h1' : exL [L[t]] = L[t] - 2 := by simp [exL]
    rw [h1']; omega
  have hfind : ∀ m, m ≤ min k0 k1 → exL (B m) + u1 ≤ R →
      ∃ t ≤ m, exL (A t) + u0 ≤ R ∧ exL (B t) + u1 ≤ R := by
    intro m
    induction m with
    | zero =>
      intro _ hB0
      refine ⟨0, le_rfl, ?_, hB0⟩
      have hA0 : A 0 = L.drop k1 := by
        simp only [A, List.take_zero, List.nil_append, Nat.sub_zero]
        exact List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [hA0]; exact h0
    | succ m ih =>
      intro hm hBm1
      by_cases hBm : exL (B m) + u1 ≤ R
      · rcases ih (by omega) hBm with ⟨t, htm, hAt, hBt⟩
        exact ⟨t, by omega, hAt, hBt⟩
      · refine ⟨m + 1, le_rfl, ?_, hBm1⟩
        have hsum_m : exL (A m) + exL (B m) = exL L := (hpart m (by omega)).2.2.2.2.2
        have hst : exL (A (m + 1)) ≤ exL (A m) + (H - 2) := hstep m (by omega)
        have harith : ∀ a0 a1 b0 eL : ℕ,
            a0 + b0 = eL → eL + W_bonus = R → H - 3 ≤ W_bonus →
            a1 ≤ a0 + (H - 2) → u0 + u1 ≤ R → ¬ (b0 + u1 ≤ R) → a1 + u0 ≤ R := by
          clear hpart hB_end hstep ih A B hBm hBm1 hsum_m hst
          intros; omega
        exact harith _ _ _ _ hsum_m hR hWb hst hu hBm
  have hBend_ok : exL (B (min k0 k1)) + u1 ≤ R := by rw [hB_end]; exact h1
  rcases hfind (min k0 k1) le_rfl hBend_ok with ⟨t, htm, hAt, hBt⟩
  rcases hpart t htm with ⟨hAl, hBl, hcoe, hgeA, hgeB, _⟩
  exact ⟨A t, B t, hAl, hBl, hcoe, hgeA, hgeB, hAt, hBt⟩

private lemma greedy_pack_3_ok {R : ℕ} :
    ∀ (items : List ℕ) (s0 s1 s2 : ℕ),
      (∀ x ∈ items, 2 * x ≤ R + 2) →
      items.sum + R = s0 + s1 + s2 →
      ∃ B0 B1 B2 : List ℕ,
        (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) ∧
        B0.sum ≤ s0 ∧ B1.sum ≤ s1 ∧ B2.sum ≤ s2 := by
  intro items
  induction items with
  | nil =>
    intro s0 s1 s2 _ _
    exact ⟨[], [], [], by simp, by simp, by simp, by simp⟩
  | cons x t ih =>
    intro s0 s1 s2 hle hsum
    have hx : 2 * x ≤ R + 2 := hle x List.mem_cons_self
    have hsum' : x + t.sum + R = s0 + s1 + s2 := by simpa using hsum
    have hmax : x ≤ s0 ∨ x ≤ s1 ∨ x ≤ s2 := by omega
    rcases hmax with h0 | h1 | h2
    · rcases ih (s0 - x) s1 s2 (fun y hy => hle y (List.mem_cons_of_mem x hy)) (by omega) with
        ⟨B0, B1, B2, hperm, hb0, hb1, hb2⟩
      refine ⟨x :: B0, B1, B2, ?_, by simp; omega, hb1, hb2⟩
      simp only [mcoe_cons, mcons_eq_add]
      rw [← hperm]; abel
    · rcases ih s0 (s1 - x) s2 (fun y hy => hle y (List.mem_cons_of_mem x hy)) (by omega) with
        ⟨B0, B1, B2, hperm, hb0, hb1, hb2⟩
      refine ⟨B0, x :: B1, B2, ?_, hb0, by simp; omega, hb2⟩
      simp only [mcoe_cons, mcons_eq_add]
      rw [← hperm]; abel
    · rcases ih s0 s1 (s2 - x) (fun y hy => hle y (List.mem_cons_of_mem x hy)) (by omega) with
        ⟨B0, B1, B2, hperm, hb0, hb1, hb2⟩
      refine ⟨B0, B1, x :: B2, ?_, hb0, hb1, by simp; omega⟩
      simp only [mcoe_cons, mcons_eq_add]
      rw [← hperm]; abel

private lemma split_three_bounds {n1c e0 e1 e2 lo0 lo1 hi0 hi1 : ℕ}
    (hle0 : lo0 ≤ hi0) (hle1 : lo1 ≤ hi1)
    (hhi0 : hi0 ≤ e0) (hhi1 : hi1 ≤ e1)
    (hlo : lo0 + lo1 ≤ n1c) (hhi : n1c ≤ hi0 + hi1 + e2) :
    ∃ l0 l1 l2 : ℕ, l0 + l1 + l2 = n1c ∧
      lo0 ≤ l0 ∧ l0 ≤ hi0 ∧ lo1 ≤ l1 ∧ l1 ≤ hi1 ∧ l2 ≤ e2 := by
  let r0 := min (n1c - lo0 - lo1) (hi0 - lo0)
  let l0 := lo0 + r0
  let rem1 := n1c - l0 - lo1
  let r1 := min rem1 (hi1 - lo1)
  let l1 := lo1 + r1
  let l2 := n1c - l0 - l1
  exact ⟨l0, l1, l2, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma split_three_simple {n1c e0 e1 e2 : ℕ} (h : n1c ≤ e0 + e1 + e2) :
    ∃ l0 l1 l2 : ℕ, l0 + l1 + l2 = n1c ∧ l0 ≤ e0 ∧ l1 ≤ e1 ∧ l2 ≤ e2 := by
  rcases split_three_bounds (n1c := n1c) (e0 := e0) (e1 := e1) (e2 := e2)
      (lo0 := 0) (lo1 := 0) (hi0 := e0) (hi1 := e1)
      (by omega) (by omega) le_rfl le_rfl (by omega) h with
    ⟨l0, l1, l2, hsum, _, h0, _, h1, h2⟩
  exact ⟨l0, l1, l2, hsum, h0, h1, h2⟩

private lemma pick_lW_2 {e0 e1 e2 kk0 kk1 kk2 n1c RW RB w0 w1 b0 b1 : ℕ}
    (he : e0 + e1 + e2 = RB + n1c) (hkk : kk0 + kk1 + kk2 + n1c = RW)
    (hwsum : w0 + w1 ≤ RW) (hbsum : b0 + b1 ≤ RB)
    (h1 : w0 + kk0 ≤ RW) (h2 : w1 + kk1 ≤ RW)
    (h3 : b0 ≤ e1 + e2) (h4 : b1 ≤ e0 + e2)
    (h5 : w0 + b0 ≤ e1 + kk1 + e2 + kk2) (h6 : w1 + b1 ≤ e0 + kk0 + e2 + kk2) :
    ∃ lW0 lW1 lW2 lB0 lB1 lB2 : ℕ,
      lW0 + lB0 = e0 ∧ lW1 + lB1 = e1 ∧ lW2 + lB2 = e2 ∧
      lW0 + lW1 + lW2 = n1c ∧ lB0 + lB1 + lB2 = RB ∧
      kk0 + lW0 + w0 ≤ RW ∧ kk1 + lW1 + w1 ≤ RW ∧
      lB0 + b0 ≤ RB ∧ lB1 + b1 ≤ RB := by
  let lo0 := e0 - (RB - b0)
  let lo1 := e1 - (RB - b1)
  let hi0 := min e0 (RW - w0 - kk0)
  let hi1 := min e1 (RW - w1 - kk1)
  rcases split_three_bounds (n1c := n1c) (e0 := e0) (e1 := e1) (e2 := e2)
      (lo0 := lo0) (lo1 := lo1) (hi0 := hi0) (hi1 := hi1)
      (by omega) (by omega) (min_le_left _ _) (min_le_left _ _) (by omega) (by omega) with
    ⟨lW0, lW1, lW2, hWsum, hlo0, hhi0, hlo1, hhi1, hl2⟩
  refine ⟨lW0, lW1, lW2, e0 - lW0, e1 - lW1, e2 - lW2,
    by omega, by omega, by omega, hWsum, by omega, by omega, by omega, by omega, by omega⟩

private lemma branch_ge2_facts {d : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card) :
    let K := (b.filter (2 ≤ ·)).card
    let k2c := (c.filter (2 ≤ ·)).card
    let n1b := b.count 1
    let n1c := c.count 1
    K + n1b = b.card ∧ k2c + n1c = c.card ∧
    1 ≤ n1b + n1c ∧ 2 * K + 2 ≤ d ∧
    1 ≤ K ∧ ∃ x ∈ b, 3 ≤ x := by
  intro K k2c n1b n1c
  have hbs := multiset_filter_ge2_split b hb.1
  have hcs := multiset_filter_ge2_split c hc.1
  have hbcard : K + n1b = b.card := by
    have := congrArg Multiset.card hbs; simpa [K, n1b] using this.symm
  have hccard : k2c + n1c = c.card := by
    have := congrArg Multiset.card hcs; simpa [k2c, n1c] using this.symm
  have hn1 : 1 ≤ n1b + n1c := by
    rcases h1bc with h | h
    · have := Multiset.count_pos.mpr h; omega
    · have := Multiset.count_pos.mpr h; omega
  have h2K : 2 * K + 2 ≤ d := by omega
  have hMb : ∃ x ∈ b, 3 ≤ x := by
    by_contra hle2
    push Not at hle2
    have hsum_le : b.sum ≤ 2 * K + n1b := by
      have hex0 : excess b = 0 := by
        simp only [excess, Multiset.sum_eq_zero_iff, Multiset.mem_map]
        rintro y ⟨x, hx, rfl⟩
        have := hle2 x hx; omega
      have hid := excess_identity b hb.1
      omega
    have := hb.2.1; omega
  have hK1 : 1 ≤ K := by
    rcases hMb with ⟨x, hxb, hx3⟩
    have hx_in : x ∈ b.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hxb, by omega⟩
    exact Multiset.card_pos.mpr (by intro h0; rw [h0] at hx_in; simp at hx_in)
  exact ⟨hbcard, hccard, hn1, h2K, hK1, hMb⟩



/-! ### Section 6: Shared Branch 4 Helpers (`ThetaOpp`, `pack2_inv_ok`, `pack3_inv_ok`) -/

private lemma exL_ge_mul_of_ge {m : ℕ} : ∀ (L : List ℕ), (∀ x ∈ L, m ≤ x) → L.length * (m - 2) ≤ exL L
  | [], _ => by simp [exL]
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have ht := exL_ge_mul_of_ge t (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [exL, List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul] at ht ⊢
    omega

private lemma exL_drop_le (L : List ℕ) (k : ℕ) : exL (L.drop k) ≤ exL L := by
  have h := exL_append (L.take k) (L.drop k)
  rw [List.take_append_drop] at h; omega

private lemma exL_drop_bounds {H K kz k0 k1 R : ℕ} {L : List ℕ}
    (hpw : L.Pairwise (· ≥ ·)) (hle : ∀ x ∈ L, x ≤ H)
    (hlen : L.length = kz + k0 + k1) (hK : K = 1 + kz + k0 + k1)
    (hR : (H - 3) + exL L = R) :
    let w0 := exL ((L.drop kz).drop k1)
    let w1 := exL ((L.drop kz).drop k0)
    (K - 1) * w0 ≤ k0 * R ∧ K * w0 ≤ k0 * (R + 1) ∧
    (K - 1) * w1 ≤ k1 * R ∧ K * w1 ≤ k1 * (R + 1) ∧
    w0 + w1 ≤ exL (L.drop kz) := by
  intro w0 w1
  have h1 : ∀ (j : ℕ), j ≤ K - 1 → (K - 1) * exL (L.drop (K - 1 - j)) ≤ j * R ∧
      K * exL (L.drop (K - 1 - j)) ≤ j * (R + 1) := by
    intro j hj
    have havgL := exL_drop_avg hpw (k := j) (by omega)
    rw [hlen] at havgL
    have heq1 : kz + k0 + k1 = K - 1 := by omega
    rw [heq1] at havgL
    have hle1 : (K - 1) * exL (L.drop (K - 1 - j)) ≤ j * R :=
      havgL.trans (Nat.mul_le_mul_left j (by omega))
    have hpwH : (H :: L).Pairwise (· ≥ ·) := List.pairwise_cons.mpr ⟨hle, hpw⟩
    have havgH := exL_drop_avg hpwH (k := j) (by simp [hlen]; omega)
    have hlenH : (H :: L).length = K := by simp [hlen]; omega
    have hdropH : (H :: L).drop (K - j) = L.drop (K - 1 - j) := by
      have hpos : K - j = (K - 1 - j) + 1 := by omega
      rw [hpos]; simp [List.drop_succ_cons]
    have hexH : exL (H :: L) ≤ R + 1 := by
      simp only [exL, List.map_cons, List.sum_cons] at *; omega
    rw [hlenH, hdropH] at havgH
    exact ⟨hle1, havgH.trans (Nat.mul_le_mul_left j hexH)⟩
  have h0eq : (L.drop kz).drop k1 = L.drop (K - 1 - k0) := by
    rw [List.drop_drop]; congr 1; omega
  have h1eq : (L.drop kz).drop k0 = L.drop (K - 1 - k1) := by
    rw [List.drop_drop]; congr 1; omega
  have hb0 := h1 k0 (by omega)
  have hb1 := h1 k1 (by omega)
  rw [← h0eq] at hb0; rw [← h1eq] at hb1
  have hpwD : (L.drop kz).Pairwise (· ≥ ·) := hpw.sublist (List.drop_sublist _ _)
  have hlenD : (L.drop kz).length = k0 + k1 := by rw [List.length_drop, hlen]; omega
  have hsum := exL_two_smallest_sum hpwD hlenD
  exact ⟨hb0.1, hb0.2, hb1.1, hb1.2, hsum⟩

private lemma thetaOpp_realize {d at0 at1 at2 f0 f1 f2 K n1b n1c W1 C1 : ℕ}
    {a b c : Multiset ℕ} {wb cb items B0 B1 B2 wb_z w13T w23T cb_z b13T b23T : List ℕ}
    {k0 k1 kz RW RB lW0 lW1 lW2 lB0 lB1 lB2 : ℕ}
    (ha_eq : a = {at0, at1, at2})
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate n1c 1))
    (hd : at0 + at1 + at2 = d)
    (hK : 2 ≤ K) (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1)
    (hf0_lo : 1 ≤ f0) (hf1_lo : 1 ≤ f1) (hf2_lo : 1 ≤ f2)
    (hf0_hi : f0 ≤ at0 ∧ f0 ≤ K) (hf1_hi : f1 ≤ at1 ∧ f1 ≤ K) (hf2_hi : f2 ≤ at2 ∧ f2 ≤ K)
    (hk0 : k0 = K - f0) (hk1 : k1 = K - f1) (hkz : kz = K - f2)
    (hk_sum : k0 + k1 + kz = K - 1)
    (hwb_z_len : wb_z.length = kz) (hwb_z_ge2 : ∀ x ∈ wb_z, 2 ≤ x)
    (hw13_len : w13T.length = k1) (hw13_ge2 : ∀ x ∈ w13T, 2 ≤ x)
    (hw23_len : w23T.length = k0) (hw23_ge2 : ∀ x ∈ w23T, 2 ≤ x)
    (hwb_m : (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) = (wb : Multiset ℕ))
    (hcb_z_len : cb_z.length = kz) (hcb_z_ge2 : ∀ x ∈ cb_z, 2 ≤ x)
    (hb13_len : b13T.length = k1) (hb13_ge2 : ∀ x ∈ b13T, 2 ≤ x)
    (hb23_len : b23T.length = k0) (hb23_ge2 : ∀ x ∈ b23T, 2 ≤ x)
    (hcb_m : (cb_z : Multiset ℕ) + (b13T : Multiset ℕ) + (b23T : Multiset ℕ) = (cb : Multiset ℕ))
    (hB_m : (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ))
    (hB0_ge2 : ∀ x ∈ B0, 2 ≤ x) (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hB2_ge2 : ∀ x ∈ B2, 2 ≤ x)
    (hRW_eq : (W1 - 3) + (exL wb_z + exL w13T + exL w23T) = RW)
    (hRB_eq : (C1 - 3) + (exL cb_z + exL b13T + exL b23T) = RB)
    (hn1b_eq : n1b = (B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) + RB)
    (hWsum : (B0.length + lW0) + (B1.length + lW1) + (B2.length + lW2) = RW)
    (hW0_ok : exL w23T + (B0.length + lW0) ≤ RW)
    (hW1_ok : exL w13T + (B1.length + lW1) ≤ RW)
    (hW2_ok : exL wb_z + (B2.length + lW2) ≤ RW)
    (hBsum : lB0 + lB1 + lB2 = RB)
    (hB0_ok : exL b23T + lB0 ≤ RB)
    (hB1_ok : exL b13T + lB1 ≤ RB)
    (hB2_ok : exL cb_z + lB2 ≤ RB)
    (hlW_sum : lW0 + lW1 + lW2 = n1c)
    (hf0_eq : f0 + (B0.sum + lW0) + lB0 = at0)
    (hf1_eq : f1 + (B1.sum + lW1) + lB1 = at1)
    (hf2_eq : f2 + (B2.sum + lW2) + lB2 = at2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hwz_s : wb_z.sum - 2 * kz = exL wb_z := by
    have := exL_sum_add wb_z hwb_z_ge2; rw [hwb_z_len] at this; omega
  have hw13_s : w13T.sum - 2 * k1 = exL w13T := by
    have := exL_sum_add w13T hw13_ge2; rw [hw13_len] at this; omega
  have hw23_s : w23T.sum - 2 * k0 = exL w23T := by
    have := exL_sum_add w23T hw23_ge2; rw [hw23_len] at this; omega
  have hbz_s : cb_z.sum - 2 * kz = exL cb_z := by
    have := exL_sum_add cb_z hcb_z_ge2; rw [hcb_z_len] at this; omega
  have hb13_s : b13T.sum - 2 * k1 = exL b13T := by
    have := exL_sum_add b13T hb13_ge2; rw [hb13_len] at this; omega
  have hb23_s : b23T.sum - 2 * k0 = exL b23T := by
    have := exL_sum_add b23T hb23_ge2; rw [hb23_len] at this; omega
  have hf0_c : 1 + kz + k1 = f0 :=
    (by intros; omega : ∀ k0 k1 kz K f0, 2 ≤ K → 1 ≤ f0 → f0 ≤ K → k0 = K - f0 →
      k0 + k1 + kz = K - 1 → 1 + kz + k1 = f0) k0 k1 kz K f0 hK hf0_lo hf0_hi.2 hk0 hk_sum
  have hf1_c : 1 + kz + k0 = f1 :=
    (by intros; omega : ∀ k0 k1 kz K f1, 2 ≤ K → 1 ≤ f1 → f1 ≤ K → k1 = K - f1 →
      k0 + k1 + kz = K - 1 → 1 + kz + k0 = f1) k0 k1 kz K f1 hK hf1_lo hf1_hi.2 hk1 hk_sum
  have hf2_c : 1 + k1 + k0 = f2 :=
    (by intros; omega : ∀ k0 k1 kz K f2, 2 ≤ K → 1 ≤ f2 → f2 ≤ K → kz = K - f2 →
      k0 + k1 + kz = K - 1 → 1 + k1 + k0 = f2) k0 k1 kz K f2 hK hf2_lo hf2_hi.2 hkz hk_sum
  have hcore := core_thetaOpp kz k1 k0
  have hb_eq' : b = (([W1] : List ℕ) : Multiset ℕ) + (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) +
      (0 + Multiset.replicate ((B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) +
        (lB0 + lB1 + lB2)) 1) := by
    rw [hb_eq, hBsum, ← hn1b_eq, ← hwb_m]
    simp only [Multiset.coe_singleton, zero_add, mcons_eq_add]; abel
  have hc_eq' : c = (([C1] : List ℕ) : Multiset ℕ) + (cb_z : Multiset ℕ) + (b13T : Multiset ℕ) + (b23T : Multiset ℕ) +
      ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate (lW0 + lW1 + lW2) 1 + 0) := by
    rw [hc_eq, hlW_sum, ← hcb_m, ← hB_m]
    simp only [Multiset.coe_singleton, add_zero, mcons_eq_add]; abel
  have hdt : 3 + 2 * kz + 2 * k1 + 2 * k0 + (B0.sum + lW0 + lB0) + (B1.sum + lW1 + lB1) + (B2.sum + lW2 + lB2) = d :=
    (by intros; omega : ∀ kz k1 k0 f0 f1 f2 s0 s1 s2 a0 a1 a2 d,
      1 + kz + k1 = f0 → 1 + kz + k0 = f1 → 1 + k1 + k0 = f2 →
      f0 + s0 = a0 → f1 + s1 = a1 → f2 + s2 = a2 → a0 + a1 + a2 = d →
      3 + 2 * kz + 2 * k1 + 2 * k0 + s0 + s1 + s2 = d)
      kz k1 k0 f0 f1 f2 (B0.sum + lW0 + lB0) (B1.sum + lW1 + lB1) (B2.sum + lW2 + lB2)
      at0 at1 at2 d hf0_c hf1_c hf2_c (by omega) (by omega) (by omega) hd
  exact realize_star_pack_bundle hcore
    [W1] wb_z w13T w23T [C1] cb_z b13T b23T
    (List.Forall₂.cons hW1 List.Forall₂.nil)
    (forall2_replicate_two hwb_z_len hwb_z_ge2)
    (forall2_replicate_two hw13_len hw13_ge2)
    (forall2_replicate_two hw23_len hw23_ge2)
    (List.Forall₂.cons hC1 List.Forall₂.nil)
    (forall2_replicate_two hcb_z_len hcb_z_ge2)
    (forall2_replicate_two hb13_len hb13_ge2)
    (forall2_replicate_two hb23_len hb23_ge2)
    B0 B1 B2
    (fun x hx => le_trans (by decide) (hB0_ge2 x hx))
    (fun x hx => le_trans (by decide) (hB1_ge2 x hx))
    (fun x hx => le_trans (by decide) (hB2_ge2 x hx))
    lW0 lW1 lW2 lB0 lB1 lB2
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm kz 2, Nat.mul_comm k1 2, Nat.mul_comm k0 2, hwz_s, hw13_s, hw23_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → e = f → e = a + b + c + d)
          (W1 - 3) (exL wb_z) (exL w13T) (exL w23T) _ RW hRW_eq hWsum)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm kz 2, Nat.mul_comm k1 2, hwz_s, hw13_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → d + e ≤ f → e ≤ a + b + c)
          (W1 - 3) (exL wb_z) (exL w13T) (exL w23T) _ RW hRW_eq hW0_ok)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm kz 2, Nat.mul_comm k0 2, hwz_s, hw23_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → c + e ≤ f → e ≤ a + b + d)
          (W1 - 3) (exL wb_z) (exL w13T) (exL w23T) _ RW hRW_eq hW1_ok)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm k1 2, Nat.mul_comm k0 2, hw13_s, hw23_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → b + e ≤ f → e ≤ a + c + d)
          (W1 - 3) (exL wb_z) (exL w13T) (exL w23T) _ RW hRW_eq hW2_ok)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm kz 2, Nat.mul_comm k1 2, Nat.mul_comm k0 2, hbz_s, hb13_s, hb23_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → e = f → e = a + b + c + d)
          (C1 - 3) (exL cb_z) (exL b13T) (exL b23T) _ RB hRB_eq hBsum)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm kz 2, Nat.mul_comm k1 2, hbz_s, hb13_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → d + e ≤ f → e ≤ a + b + c)
          (C1 - 3) (exL cb_z) (exL b13T) (exL b23T) _ RB hRB_eq hB0_ok)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm kz 2, Nat.mul_comm k0 2, hbz_s, hb23_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → c + e ≤ f → e ≤ a + b + d)
          (C1 - 3) (exL cb_z) (exL b13T) (exL b23T) _ RB hRB_eq hB1_ok)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        rw [Nat.mul_comm k1 2, Nat.mul_comm k0 2, hb13_s, hb23_s]
        exact (by intros; omega : ∀ a b c d e f, a + (b + c + d) = f → b + e ≤ f → e ≤ a + c + d)
          (C1 - 3) (exL cb_z) (exL b13T) (exL b23T) _ RB hRB_eq hB2_ok)
    hdt
    (by rw [hf0_c, hf1_c, hf2_c, hf0_eq, hf1_eq, hf2_eq, ha_eq])
    hb_eq' hc_eq'

private lemma thetaOpp_exec {d at0 at1 at2 f0 f1 f2 K n1b n1c W1 C1 : ℕ}
    {a b c : Multiset ℕ} {wb cb items B0 B1 B2 : List ℕ}
    (ha_eq : a = {at0, at1, at2})
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate n1c 1))
    (hd : at0 + at1 + at2 = d)
    (hK : 2 ≤ K) (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hitems_ge2 : ∀ x ∈ items, 2 ≤ x)
    (hRW_def : (W1 - 3) + exL wb = items.length + n1c)
    (hn1b_def : n1b = (items.sum - items.length) + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + items.sum + ((C1 - 3) + exL cb) + n1c = d)
    (hf0_lo : 1 ≤ f0) (hf1_lo : 1 ≤ f1) (hf2_lo : 1 ≤ f2)
    (hf0_hi : f0 ≤ at0 ∧ f0 ≤ K) (hf1_hi : f1 ≤ at1 ∧ f1 ≤ K) (hf2_hi : f2 ≤ at2 ∧ f2 ≤ K)
    (hf_sum : f0 + f1 + f2 = 2 * K + 1)
    (hz : f2 = K ∨ f2 = at2)
    (hB_m : (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ))
    (hB0_le : B0.sum ≤ at0 - f0) (hB1_le : B1.sum ≤ at1 - f1) (hB2_le : B2.sum ≤ at2 - f2)
    (h1 : exL ((wb.drop (K - f2)).drop (K - f1)) + B0.length ≤ items.length + n1c)
    (h2 : exL ((wb.drop (K - f2)).drop (K - f0)) + B1.length ≤ items.length + n1c)
    (h3 : exL ((cb.drop (K - f2)).drop (K - f1)) ≤ ((at1 - f1) - B1.sum) + ((at2 - f2) - B2.sum))
    (h4 : exL ((cb.drop (K - f2)).drop (K - f0)) ≤ ((at0 - f0) - B0.sum) + ((at2 - f2) - B2.sum))
    (h5 : exL ((wb.drop (K - f2)).drop (K - f1)) + exL ((cb.drop (K - f2)).drop (K - f1)) ≤
      ((at1 - f1) - B1.sum) + B1.length + ((at2 - f2) - B2.sum) + B2.length)
    (h6 : exL ((wb.drop (K - f2)).drop (K - f0)) + exL ((cb.drop (K - f2)).drop (K - f0)) ≤
      ((at0 - f0) - B0.sum) + B0.length + ((at2 - f2) - B2.sum) + B2.length) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨k0, hk0⟩ : ∃ v, v = K - f0 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v, v = K - f1 := ⟨_, rfl⟩
  obtain ⟨kz, hkz⟩ : ∃ v, v = K - f2 := ⟨_, rfl⟩
  obtain ⟨RW, hRW⟩ : ∃ v, v = items.length + n1c := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (C1 - 3) + exL cb := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ v, v = (at0 - f0) - B0.sum := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ v, v = (at1 - f1) - B1.sum := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ v, v = (at2 - f2) - B2.sum := ⟨_, rfl⟩
  have hB0_ge2 : ∀ x ∈ B0, 2 ≤ x := fun x hx => hitems_ge2 x (Multiset.mem_coe.mp (by
    rw [← hB_m]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))))
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => hitems_ge2 x (Multiset.mem_coe.mp (by
    rw [← hB_m]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => hitems_ge2 x (Multiset.mem_coe.mp (by
    rw [← hB_m]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hB_len : B0.length + B1.length + B2.length = items.length := by
    have := congrArg Multiset.card hB_m; simpa [Nat.add_assoc] using this
  have hB_sum : B0.sum + B1.sum + B2.sum = items.sum := by
    have := congrArg Multiset.sum hB_m; simpa [Nat.add_assoc] using this
  have hB0_sl : B0.length ≤ B0.sum := by have := exL_sum_add B0 hB0_ge2; omega
  have hB1_sl : B1.length ≤ B1.sum := by have := exL_sum_add B1 hB1_ge2; omega
  have hB2_sl : B2.length ≤ B2.sum := by have := exL_sum_add B2 hB2_ge2; omega
  have hn1b_eq : n1b = (B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) + RB := by
    rw [hn1b_def, ← hRB]
    exact (by intros; omega : ∀ s0 s1 s2 l0 l1 l2 ts tl rb,
      l0 ≤ s0 → l1 ≤ s1 → l2 ≤ s2 → l0 + l1 + l2 = tl → s0 + s1 + s2 = ts →
      (ts - tl) + rb = (s0 - l0) + (s1 - l1) + (s2 - l2) + rb)
      B0.sum B1.sum B2.sum B0.length B1.length B2.length items.sum items.length RB
      hB0_sl hB1_sl hB2_sl hB_len hB_sum
  have he_sum : e0 + e1 + e2 = RB + n1c := by
    rw [he0, he1, he2, hRB]
    exact (by intros; omega : ∀ a0 a1 a2 f0 f1 f2 b0 b1 b2 bs K rb nc d,
      f0 ≤ a0 → f1 ≤ a1 → f2 ≤ a2 → b0 ≤ a0 - f0 → b1 ≤ a1 - f1 → b2 ≤ a2 - f2 →
      a0 + a1 + a2 = d → f0 + f1 + f2 = 2 * K + 1 → b0 + b1 + b2 = bs →
      (2 * K + 1) + bs + rb + nc = d → (a0 - f0 - b0) + (a1 - f1 - b1) + (a2 - f2 - b2) = rb + nc)
      at0 at1 at2 f0 f1 f2 B0.sum B1.sum B2.sum items.sum K ((C1 - 3) + exL cb) n1c d
      hf0_hi.1 hf1_hi.1 hf2_hi.1 hB0_le hB1_le hB2_le hd hf_sum hB_sum hd_c
  have hk_sum : k0 + k1 + kz = K - 1 := by
    rw [hk0, hk1, hkz]
    exact (by intros; omega : ∀ f0 f1 f2 K, f0 ≤ K → f1 ≤ K → f2 ≤ K → f0 + f1 + f2 = 2 * K + 1 →
      (K - f0) + (K - f1) + (K - f2) = K - 1) f0 f1 f2 K hf0_hi.2 hf1_hi.2 hf2_hi.2 hf_sum
  obtain ⟨wb_z, hwb_z_def⟩ : ∃ v, v = wb.take kz := ⟨_, rfl⟩
  obtain ⟨Lw, hLw_def⟩ : ∃ v, v = wb.drop kz := ⟨_, rfl⟩
  obtain ⟨cb_z, hcb_z_def⟩ : ∃ v, v = cb.take kz := ⟨_, rfl⟩
  obtain ⟨Lb, hLb_def⟩ : ∃ v, v = cb.drop kz := ⟨_, rfl⟩
  have hLw_len : Lw.length = k0 + k1 := by
    rw [hLw_def, List.length_drop, hwb_len]
    exact (by intros; omega : ∀ k0 k1 kz K, k0 + k1 + kz = K - 1 → K - 1 - kz = k0 + k1) k0 k1 kz K hk_sum
  have hLb_len : Lb.length = k0 + k1 := by
    rw [hLb_def, List.length_drop, hcb_len]
    exact (by intros; omega : ∀ k0 k1 kz K, k0 + k1 + kz = K - 1 → K - 1 - kz = k0 + k1) k0 k1 kz K hk_sum
  have hLw_pw : Lw.Pairwise (· ≥ ·) := hLw_def ▸ hwb_pw.sublist (List.drop_sublist _ _)
  have hLb_pw : Lb.Pairwise (· ≥ ·) := hLb_def ▸ hcb_pw.sublist (List.drop_sublist _ _)
  have hLw_ge2 : ∀ x ∈ Lw, 2 ≤ x := fun x hx => hwb_ge2 x (List.mem_of_mem_drop (hLw_def ▸ hx))
  have hLb_ge2 : ∀ x ∈ Lb, 2 ≤ x := fun x hx => hcb_ge2 x (List.mem_of_mem_drop (hLb_def ▸ hx))
  have hLw_le : ∀ x ∈ Lw, x ≤ W1 := fun x hx => hwb_le x (List.mem_of_mem_drop (hLw_def ▸ hx))
  have hLb_le : ∀ x ∈ Lb, x ≤ C1 := fun x hx => hcb_le x (List.mem_of_mem_drop (hLb_def ▸ hx))
  have hkz_le : kz ≤ K - 1 := (by intros; omega : ∀ k0 k1 kz K, k0 + k1 + kz = K - 1 → kz ≤ K - 1) k0 k1 kz K hk_sum
  have hwb_z_len : wb_z.length = kz := by rw [hwb_z_def]; exact List.length_take_of_le (hwb_len ▸ hkz_le)
  have hcb_z_len : cb_z.length = kz := by rw [hcb_z_def]; exact List.length_take_of_le (hcb_len ▸ hkz_le)
  have hwb_z_ge2 : ∀ x ∈ wb_z, 2 ≤ x := fun x hx => hwb_ge2 x (List.mem_of_mem_take (hwb_z_def ▸ hx))
  have hcb_z_ge2 : ∀ x ∈ cb_z, 2 ≤ x := fun x hx => hcb_ge2 x (List.mem_of_mem_take (hcb_z_def ▸ hx))
  obtain ⟨w0, hw0_def⟩ : ∃ v, v = exL (Lw.drop k1) := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ v, v = exL (Lw.drop k0) := ⟨_, rfl⟩
  obtain ⟨b0, hb0_def⟩ : ∃ v, v = exL (Lb.drop k1) := ⟨_, rfl⟩
  obtain ⟨b1, hb1_def⟩ : ∃ v, v = exL (Lb.drop k0) := ⟨_, rfl⟩
  have hwb_split : exL wb_z + exL Lw = exL wb := by
    rw [hwb_z_def, hLw_def, ← exL_append, List.take_append_drop]
  have hcb_split : exL cb_z + exL Lb = exL cb := by
    rw [hcb_z_def, hLb_def, ← exL_append, List.take_append_drop]
  have hRW_tot : (W1 - 3) + exL wb = RW := by rw [hRW]; exact hRW_def
  have hw01 : w0 + w1 ≤ RW := by
    have h1 := exL_two_smallest_sum hLw_pw hLw_len; rw [← hw0_def, ← hw1_def] at h1
    exact (by intros; omega : ∀ w0 w1 lw wz wb w1_3 rw, w0 + w1 ≤ lw → wz + lw = wb → w1_3 + wb = rw → w0 + w1 ≤ rw)
      w0 w1 (exL Lw) (exL wb_z) (exL wb) (W1 - 3) RW h1 hwb_split hRW_tot
  have hb01 : b0 + b1 ≤ RB := by
    have h1 := exL_two_smallest_sum hLb_pw hLb_len; rw [← hb0_def, ← hb1_def] at h1
    exact (by intros; omega : ∀ b0 b1 lb bz cb c1_3 rb, b0 + b1 ≤ lb → bz + lb = cb → rb = c1_3 + cb → b0 + b1 ≤ rb)
      b0 b1 (exL Lb) (exL cb_z) (exL cb) (C1 - 3) RB h1 hcb_split hRB
  have h1' : w0 + B0.length ≤ RW := by rw [hw0_def, hLw_def, hk1, hkz, hRW]; exact h1
  have h2' : w1 + B1.length ≤ RW := by rw [hw1_def, hLw_def, hk0, hkz, hRW]; exact h2
  have h3' : b0 ≤ e1 + e2 := by rw [hb0_def, hLb_def, hk1, hkz, he1, he2]; exact h3
  have h4' : b1 ≤ e0 + e2 := by rw [hb1_def, hLb_def, hk0, hkz, he0, he2]; exact h4
  have h5' : w0 + b0 ≤ e1 + B1.length + e2 + B2.length := by
    rw [hw0_def, hb0_def, hLw_def, hLb_def, hk1, hkz, he1, he2]; exact h5
  have h6' : w1 + b1 ≤ e0 + B0.length + e2 + B2.length := by
    rw [hw1_def, hb1_def, hLw_def, hLb_def, hk0, hkz, he0, he2]; exact h6
  rcases pick_lW_2 he_sum (by rw [hB_len, hRW]) hw01 hb01 h1' h2' h3' h4' h5' h6' with
    ⟨lW0, lW1, lW2, lB0, lB1, lB2, he0', he1', he2', hlW_sum, hlB_sum, hW0_u, hW1_u, hB0_u, hB1_u⟩
  have hWsum : (B0.length + lW0) + (B1.length + lW1) + (B2.length + lW2) = RW :=
    (by intros; omega : ∀ a b c d e f g h r, a + b + c = g → d + e + f = h → r = g + h →
      (a + d) + (b + e) + (c + f) = r) B0.length B1.length B2.length lW0 lW1 lW2 items.length n1c RW hB_len hlW_sum hRW
  have hW2_ok : exL wb_z + (B2.length + lW2) ≤ RW := by
    rcases hz with hf2K | hf2a2
    · have hkz0 : kz = 0 := by rw [hkz, hf2K, Nat.sub_self]
      have hnil : wb_z = [] := by rw [hwb_z_def, hkz0]; simp
      rw [hnil]; simp only [exL, List.map_nil, List.sum_nil, zero_add]
      exact (by intros; omega : ∀ a b c r, a + b + c = r → c ≤ r) _ _ _ RW hWsum
    · have hs20 : at2 - f2 = 0 := by rw [hf2a2, Nat.sub_self]
      have hB20 : B2.sum = 0 := Nat.eq_zero_of_le_zero (hs20 ▸ hB2_le)
      have hB2l : B2.length = 0 := Nat.eq_zero_of_le_zero (hB20 ▸ hB2_sl)
      have he20 : e2 = 0 := by rw [he2, hs20]; simp
      have hlW20 : lW2 = 0 := Nat.eq_zero_of_le_zero (he20 ▸ (he2' ▸ Nat.le_add_right lW2 lB2))
      rw [hB2l, hlW20]
      exact (by intros; omega : ∀ wz lw wb w1_3 rw, wz + lw = wb → w1_3 + wb = rw → wz + (0 + 0) ≤ rw)
        (exL wb_z) (exL Lw) (exL wb) (W1 - 3) RW hwb_split hRW_tot
  have hB2_ok : exL cb_z + lB2 ≤ RB := by
    rcases hz with hf2K | hf2a2
    · have hkz0 : kz = 0 := by rw [hkz, hf2K, Nat.sub_self]
      have hnil : cb_z = [] := by rw [hcb_z_def, hkz0]; simp
      rw [hnil]; simp only [exL, List.map_nil, List.sum_nil, zero_add]
      exact (by intros; omega : ∀ a b c r, a + b + c = r → c ≤ r) _ _ _ RB hlB_sum
    · have hs20 : at2 - f2 = 0 := by rw [hf2a2, Nat.sub_self]
      have he20 : e2 = 0 := by rw [he2, hs20]; simp
      have hlB20 : lB2 = 0 := Nat.eq_zero_of_le_zero (he20 ▸ (he2' ▸ Nat.le_add_left lB2 lW2))
      rw [hlB20]
      exact (by intros; omega : ∀ bz lb cb c1_3 rb, bz + lb = cb → rb = c1_3 + cb → bz + 0 ≤ rb)
        (exL cb_z) (exL Lb) (exL cb) (C1 - 3) RB hcb_split hRB
  have hLw_r : exL Lw + ((W1 - 3) + exL wb_z) = RW :=
    (by intros; omega : ∀ wz lw wb w1_3 rw, wz + lw = wb → w1_3 + wb = rw → lw + (w1_3 + wz) = rw)
      (exL wb_z) (exL Lw) (exL wb) (W1 - 3) RW hwb_split hRW_tot
  have hLb_r : exL Lb + ((C1 - 3) + exL cb_z) = RB :=
    (by intros; omega : ∀ bz lb cb c1_3 rb, bz + lb = cb → rb = c1_3 + cb → lb + (c1_3 + bz) = rb)
      (exL cb_z) (exL Lb) (exL cb) (C1 - 3) RB hcb_split hRB
  rcases assign_two_arcs hLw_pw hLw_ge2 (H := W1) (k0 := k0) (k1 := k1)
      (W_bonus := (W1 - 3) + exL wb_z) (R := RW)
      (u0 := B0.length + lW0) (u1 := B1.length + lW1)
      hLw_le hLw_len hLw_r (Nat.le_add_right _ _)
      ((by intros; omega : ∀ a b c r, a + b + c = r → a + b ≤ r) _ _ _ RW hWsum)
      (by rw [← hw0_def, Nat.add_comm]; exact hW0_u) (by rw [← hw1_def, Nat.add_comm]; exact hW1_u) with
    ⟨w23T, w13T, hw23_len, hw13_len, hwAB_coe, hw23_ge2, hw13_ge2, hw23_ex, hw13_ex⟩
  rcases assign_two_arcs hLb_pw hLb_ge2 (H := C1) (k0 := k0) (k1 := k1)
      (W_bonus := (C1 - 3) + exL cb_z) (R := RB) (u0 := lB0) (u1 := lB1)
      hLb_le hLb_len hLb_r (Nat.le_add_right _ _)
      ((by intros; omega : ∀ a b c r, a + b + c = r → a + b ≤ r) _ _ _ RB hlB_sum)
      (by rw [← hb0_def, Nat.add_comm]; exact hB0_u) (by rw [← hb1_def, Nat.add_comm]; exact hB1_u) with
    ⟨b23T, b13T, hb23_len, hb13_len, hbAB_coe, hb23_ge2, hb13_ge2, hb23_ex, hb13_ex⟩
  have hwb_m : (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) = (wb : Multiset ℕ) := by
    have h1' : (wb_z : Multiset ℕ) + (Lw : Multiset ℕ) = (wb : Multiset ℕ) := by
      rw [hwb_z_def, hLw_def, Multiset.coe_add, List.take_append_drop]
    rw [← h1', ← hwAB_coe]; abel
  have hcb_m : (cb_z : Multiset ℕ) + (b13T : Multiset ℕ) + (b23T : Multiset ℕ) = (cb : Multiset ℕ) := by
    have h1' : (cb_z : Multiset ℕ) + (Lb : Multiset ℕ) = (cb : Multiset ℕ) := by
      rw [hcb_z_def, hLb_def, Multiset.coe_add, List.take_append_drop]
    rw [← h1', ← hbAB_coe]; abel
  have hRW_eq : (W1 - 3) + (exL wb_z + exL w13T + exL w23T) = RW := by
    have h1s : w23T.sum + w13T.sum = Lw.sum := by have := congrArg Multiset.sum hwAB_coe; simpa using this
    have h2s := exL_sum_add Lw hLw_ge2
    have h3s := exL_sum_add w13T hw13_ge2
    have h4s := exL_sum_add w23T hw23_ge2
    rw [hLw_len] at h2s; rw [hw13_len] at h3s; rw [hw23_len] at h4s
    exact (by intros; omega : ∀ a b c d e f g h i j k, a + 2 * b = c → d + 2 * e = f →
      g + 2 * (e + b) = f + c → h + g = i → j + i = k → j + (h + a + d) = k)
      (exL w13T) k1 w13T.sum (exL w23T) k0 w23T.sum (exL Lw) (exL wb_z) (exL wb) (W1 - 3) RW
      h3s h4s (h1s ▸ h2s) hwb_split hRW_tot
  have hRB_eq : (C1 - 3) + (exL cb_z + exL b13T + exL b23T) = RB := by
    have h1s : b23T.sum + b13T.sum = Lb.sum := by have := congrArg Multiset.sum hbAB_coe; simpa using this
    have h2s := exL_sum_add Lb hLb_ge2
    have h3s := exL_sum_add b13T hb13_ge2
    have h4s := exL_sum_add b23T hb23_ge2
    rw [hLb_len] at h2s; rw [hb13_len] at h3s; rw [hb23_len] at h4s
    exact (by intros; omega : ∀ a b c d e f g h i j k, a + 2 * b = c → d + 2 * e = f →
      g + 2 * (e + b) = f + c → h + g = i → k = j + i → j + (h + a + d) = k)
      (exL b13T) k1 b13T.sum (exL b23T) k0 b23T.sum (exL Lb) (exL cb_z) (exL cb) (C1 - 3) RB
      h3s h4s (h1s ▸ h2s) hcb_split hRB
  have hf0_eq : f0 + (B0.sum + lW0) + lB0 = at0 :=
    (by intros; omega : ∀ f a b e lw lb, f ≤ a → b ≤ a - f → e = a - f - b → lw + lb = e → f + (b + lw) + lb = a)
      f0 at0 B0.sum e0 lW0 lB0 hf0_hi.1 hB0_le he0 he0'
  have hf1_eq : f1 + (B1.sum + lW1) + lB1 = at1 :=
    (by intros; omega : ∀ f a b e lw lb, f ≤ a → b ≤ a - f → e = a - f - b → lw + lb = e → f + (b + lw) + lb = a)
      f1 at1 B1.sum e1 lW1 lB1 hf1_hi.1 hB1_le he1 he1'
  have hf2_eq : f2 + (B2.sum + lW2) + lB2 = at2 :=
    (by intros; omega : ∀ f a b e lw lb, f ≤ a → b ≤ a - f → e = a - f - b → lw + lb = e → f + (b + lw) + lb = a)
      f2 at2 B2.sum e2 lW2 lB2 hf2_hi.1 hB2_le he2 he2'
  exact thetaOpp_realize ha_eq hb_eq hc_eq hd hK hW1 hC1 hf0_lo hf1_lo hf2_lo hf0_hi hf1_hi hf2_hi
    hk0 hk1 hkz hk_sum hwb_z_len hwb_z_ge2 hw13_len hw13_ge2 hw23_len hw23_ge2 hwb_m
    hcb_z_len hcb_z_ge2 hb13_len hb13_ge2 hb23_len hb23_ge2 hcb_m
    hB_m hB0_ge2 hB1_ge2 hB2_ge2 hRW_eq hRB_eq hn1b_eq hWsum hw23_ex hw13_ex hW2_ok
    hlB_sum hb23_ex hb13_ex hB2_ok hlW_sum hf0_eq hf1_eq hf2_eq


private lemma sum_ge_of_pairwise_ge {A B : List ℕ} (hle : ∀ x ∈ A, ∀ y ∈ B, y ≤ x)
    (hlen : B.length ≤ A.length) : B.sum ≤ A.sum := by
  induction B generalizing A with
  | nil => simp
  | cons b s ih =>
    cases A with
    | nil => simp at hlen
    | cons a t =>
      have hab : b ≤ a := hle a List.mem_cons_self b List.mem_cons_self
      have hst := ih (fun x hx y hy => hle x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem b hy))
        (by simp at hlen; omega)
      simp; omega

private lemma sum_drop_le_sum_take {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {a : ℕ} (ha : a ≤ L.length) :
    (L.drop a).sum ≤ (L.take (L.length - a)).sum := by
  obtain ⟨r, hr⟩ : ∃ v, v = L.length - a := ⟨_, rfl⟩
  rw [← hr]
  by_cases hra : r ≤ a
  · have hge : ∀ x ∈ L.take r, ∀ y ∈ L.drop a, y ≤ x := fun x hx y hy => by
      have hx' : x ∈ L.take a := by
        have hsub : L.take r = (L.take a).take r := by rw [List.take_take, Nat.min_eq_left hra]
        rw [hsub] at hx; exact List.mem_of_mem_take hx
      exact list_take_drop_ge hpw a x hx' y hy
    exact sum_ge_of_pairwise_ge hge (by rw [List.length_drop, List.length_take, ← hr, Nat.min_eq_left (by omega)])
  · have har : a ≤ r := by omega
    have hsplit1 : L.take r = L.take a ++ (L.drop a).take (r - a) := by
      have h1 := List.take_append_drop a (L.take r)
      rw [List.take_take, Nat.min_eq_left har, List.drop_take] at h1
      exact h1.symm
    have hsplit2 : L.drop a = (L.drop a).take (r - a) ++ L.drop r := by
      have h1 := List.take_append_drop (r - a) (L.drop a)
      rw [List.drop_drop, Nat.add_sub_cancel' har] at h1
      exact h1.symm
    have hge : ∀ x ∈ L.take a, ∀ y ∈ L.drop r, y ≤ x := fun x hx y hy => by
      have hx' : x ∈ L.take r := by
        have hsub : L.take a = (L.take r).take a := by rw [List.take_take, Nat.min_eq_left har]
        rw [hsub] at hx; exact List.mem_of_mem_take hx
      exact list_take_drop_ge hpw r x hx' y hy
    have hle := sum_ge_of_pairwise_ge hge (by rw [List.length_drop, List.length_take, Nat.min_eq_left ha]; omega)
    have hs1 : (L.take r).sum = (L.take a).sum + ((L.drop a).take (r - a)).sum := by
      conv_lhs => rw [hsplit1]
      exact List.sum_append
    have hs2 : (L.drop a).sum = ((L.drop a).take (r - a)).sum + (L.drop r).sum := by
      conv_lhs => rw [hsplit2]
      exact List.sum_append
    omega

private lemma sum_le_mul_take {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {k : ℕ}
    (hk : 1 ≤ k) (h3k : L.length ≤ 3 * k) : L.sum ≤ 3 * (L.take k).sum := by
  by_cases h1 : L.length ≤ k
  · rw [List.take_of_length_le h1]; omega
  · have hsp1 : L.sum = (L.take k).sum + (L.drop k).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hle1 : ∀ x ∈ L.take k, ∀ y ∈ (L.drop k).take k, y ≤ x := fun x hx y hy =>
      list_take_drop_ge hpw k x hx y (List.mem_of_mem_take hy)
    have hle2 : ∀ x ∈ L.take k, ∀ y ∈ (L.drop k).drop k, y ≤ x := fun x hx y hy =>
      list_take_drop_ge hpw k x hx y (List.mem_of_mem_drop hy)
    have htk_len : (L.take k).length = k := List.length_take_of_le (by omega)
    have h2 : ((L.drop k).take k).sum ≤ (L.take k).sum :=
      sum_ge_of_pairwise_ge hle1 (by rw [htk_len, List.length_take]; omega)
    have h3 : ((L.drop k).drop k).sum ≤ (L.take k).sum :=
      sum_ge_of_pairwise_ge hle2 (by rw [htk_len, List.length_drop, List.length_drop]; omega)
    have hsp2 : (L.drop k).sum = ((L.drop k).take k).sum + ((L.drop k).drop k).sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega

private lemma sum_sub_len_le_mul_take {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : 1 ≤ k) (h3k : L.length ≤ 3 * k) :
    L.sum - L.length ≤ 3 * ((L.take k).sum - min k L.length) := by
  let L1 := L.map (fun x => x - 1)
  have hpw1 : L1.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]; exact hpw.imp (fun {x y} hxy => by omega)
  have hsum_sub : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → (A.map (fun x => x - 1)).sum = A.sum - A.length := by
    intro A hA
    induction A with
    | nil => simp
    | cons y t ih =>
      have hy := hA y List.mem_cons_self
      have ht := ih (fun x hx => hA x (List.mem_cons_of_mem y hx))
      have hts : t.length ≤ t.sum := by have := exL_sum_add t (fun x hx => hA x (List.mem_cons_of_mem y hx)); omega
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ht ⊢; omega
  have h1 := sum_le_mul_take hpw1 hk (by simp [L1]; exact h3k)
  have h2 : L1.sum = L.sum - L.length := hsum_sub L hge
  have h3 : (L1.take k).sum = (L.take k).sum - min k L.length := by
    rw [← List.map_take, hsum_sub (L.take k) (fun x hx => hge x (List.mem_of_mem_take hx)), List.length_take]
  rw [h2, h3] at h1; exact h1

private lemma sum_take_mono (L : List ℕ) {a b : ℕ} (hab : a ≤ b) : (L.take a).sum ≤ (L.take b).sum := by
  have h : L.take b = L.take a ++ (L.take b).drop a := by
    have h1 := List.take_append_drop a (L.take b)
    rw [List.take_take, Nat.min_eq_left hab] at h1; exact h1.symm
  rw [h, List.sum_append]; omega

private lemma sum_take_add_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {m : ℕ}
    (hge : ∀ x ∈ L, m ≤ x) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : L.length + 1 ≤ a + b) (hne : L ≠ []) :
    L.sum + m ≤ (L.take a).sum + (L.take b).sum := by
  by_cases haL : L.length ≤ a
  · rw [List.take_of_length_le haL]
    have htake1 : L.take 1 = [L[0]'(List.length_pos_of_ne_nil hne)] := by
      cases L with
      | nil => exact absurd rfl hne
      | cons y t => simp
    have h1 : m ≤ (L.take 1).sum := by
      rw [htake1]; simp; exact hge _ (List.getElem_mem _)
    have h2 : (L.take 1).sum ≤ (L.take b).sum := sum_take_mono L hb
    omega
  · have ha_lt : a < L.length := by omega
    set r := L.length - a
    have hr_lt : r < L.length := by omega
    have hrb : r + 1 ≤ b := by omega
    have hdrop : (L.drop a).sum ≤ (L.take r).sum := sum_drop_le_sum_take hpw (le_of_lt ha_lt)
    have hstep : (L.take (r + 1)).sum = (L.take r).sum + L[r] := by
      rw [List.take_succ_eq_append_getElem hr_lt, List.sum_append]; simp
    have hLr : m ≤ L[r] := hge _ (List.getElem_mem hr_lt)
    have hmono := sum_take_mono L hrb
    have hsplit : (L.take a).sum + (L.drop a).sum = L.sum := by
      rw [← List.sum_append, List.take_append_drop]
    omega

private lemma sum_take_sub_len_add_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ L, 2 ≤ x) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : L.length + 1 ≤ a + b) (hne : L ≠ []) :
    (L.sum - L.length) + 1 ≤ ((L.take a).sum - min a L.length) + ((L.take b).sum - min b L.length) := by
  let L1 := L.map (fun x => x - 1)
  have hpw1 : L1.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact hpw.imp (fun {x y} hxy => by omega)
  have hge1 : ∀ y ∈ L1, 1 ≤ y := fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have := hge x hx; omega
  have hlen1 : L1.length = L.length := List.length_map _
  have hne1 : L1 ≠ [] := by intro h; rw [List.map_eq_nil_iff] at h; exact hne h
  have hsum_sub : ∀ (A : List ℕ), (∀ x ∈ A, 1 ≤ x) → (A.map (fun x => x - 1)).sum = A.sum - A.length := by
    have hle_sum : ∀ (B : List ℕ), (∀ x ∈ B, 1 ≤ x) → B.length ≤ B.sum := by
      intro B hB
      induction B with
      | nil => simp
      | cons z s ihs =>
        have hz := hB z List.mem_cons_self
        have hs := ihs (fun x hx => hB x (List.mem_cons_of_mem z hx))
        simp; omega
    intro A hA
    induction A with
    | nil => simp
    | cons y t ih =>
      have hy := hA y List.mem_cons_self
      have ht := ih (fun x hx => hA x (List.mem_cons_of_mem y hx))
      have hlen_le := hle_sum t (fun x hx => hA x (List.mem_cons_of_mem y hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ht ⊢; omega
  have h1 := sum_take_add_ge hpw1 hge1 ha hb (by rw [hlen1]; exact hab) hne1
  have hL1_s : L1.sum = L.sum - L.length := hsum_sub L (fun x hx => by have := hge x hx; omega)
  have ha_s : (L1.take a).sum = (L.take a).sum - min a L.length := by
    rw [← List.map_take, hsum_sub (L.take a) (fun x hx => by have := hge x (List.mem_of_mem_take hx); omega),
      List.length_take]
  have hb_s : (L1.take b).sum = (L.take b).sum - min b L.length := by
    rw [← List.map_take, hsum_sub (L.take b) (fun x hx => by have := hge x (List.mem_of_mem_take hx); omega),
      List.length_take]
  rw [hL1_s, ha_s, hb_s] at h1; exact h1

private lemma sum_take_ge_len_mul2 {L : List ℕ} (hge : ∀ x ∈ L, 2 ≤ x) (k : ℕ) :
    2 * min k L.length ≤ (L.take k).sum := by
  have h1 : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → 2 * A.length ≤ A.sum := fun A hA => by
    have := exL_sum_add A hA; omega
  have h2 := h1 (L.take k) (fun x hx => hge x (List.mem_of_mem_take hx))
  rw [List.length_take] at h2; exact h2

private lemma pack2_inv_ok {R M RB0 RB1 RB01 C0 C1 : ℕ}
    (hC0R : C0 ≤ R) (hC1R : C1 ≤ R) :
    ∀ (items : List ℕ) (s0 s1 K0 K1 S0 S1 : ℕ),
      items.Pairwise (· ≥ ·) →
      (∀ x ∈ items, 2 ≤ x ∧ x ≤ M) →
      s0 + s1 = items.sum + R →
      items.length ≤ K0 + K1 →
      (∀ hne : items ≠ [], R + items.getLast hne ≤ C0 + C1 + 1) →
      R + M ≤ C0 + C1 + 3 →
      R + items.length + RB01 ≤ S0 + S1 →
      S0 = K0 + RB0 → S1 = K1 + RB1 →
      R + K1 + RB01 ≤ C0 + S1 → R + K0 + RB01 ≤ C1 + S0 →
      (M ≤ RB01 + 3 ∨ M ≤ 3) →
      (∀ hne : items ≠ [], items.getLast hne ≤ RB01 + 2) →
      (∀ hne : items ≠ [], items.getLast hne ≤ C0 + 1) → M ≤ C0 + 3 →
      (∀ hne : items ≠ [], items.getLast hne ≤ C1 + 1) → M ≤ C1 + 3 →
      (∀ hne : items ≠ [], items.getLast hne ≤ RB0 + 2) → M ≤ RB0 + 3 →
      (∀ hne : items ≠ [], items.getLast hne ≤ RB1 + 2) → M ≤ RB1 + 3 →
      (∀ hne : items ≠ [], items.getLast hne ≤ R + 1) → M ≤ R + 3 →
      s0 ≤ C0 + (items.take K0).sum →
      s1 ≤ C1 + (items.take K1).sum →
      s0 + min K0 items.length ≤ S0 + (items.take K0).sum →
      s1 + min K1 items.length ≤ S1 + (items.take K1).sum →
      ∃ B0 B1 : List ℕ,
        (B0 : Multiset ℕ) + (B1 : Multiset ℕ) = (items : Multiset ℕ) ∧
        B0.sum ≤ s0 ∧ B1.sum ≤ s1 ∧
        s0 - B0.sum ≤ C0 ∧ s1 - B1.sum ≤ C1 ∧
        B0.length ≤ K0 ∧ B1.length ≤ K1 ∧
        (s0 - B0.sum) + B0.length ≤ S0 ∧ (s1 - B1.sum) + B1.length ≤ S1 := by
  intro items
  induction items with
  | nil =>
    intro s0 s1 K0 K1 S0 S1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0C h1C h0S h1S
    simp at h0C h1C h0S h1S
    exact ⟨[], [], by simp, Nat.zero_le _, Nat.zero_le _, h0C, h1C, Nat.zero_le _, Nat.zero_le _,
      by simpa using h0S, by simpa using h1S⟩
  | cons x t ih =>
    intro s0 s1 K0 K1 S0 S1 hpw hbounds hsum hKsum hlast hCsum hSsum hS0 hS1 hCS1 hCS0
      hRB01 hlast_RB01 hlast_C0 hC0M hlast_C1 hC1M hlast_R0 hR0M hlast_R1 hR1M hlast_R hRM
      h0C h1C h0S h1S
    have hx_b := hbounds x List.mem_cons_self
    have ht_pw : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpw).2
    have ht_b : ∀ y ∈ t, 2 ≤ y ∧ y ≤ M := fun y hy => hbounds y (List.mem_cons_of_mem x hy)
    have ht_ge2 : ∀ y ∈ t, 2 ≤ y := fun y hy => (ht_b y hy).1
    have hsum' : s0 + s1 = x + t.sum + R := by simpa using hsum
    have hKsum' : t.length + 1 ≤ K0 + K1 := by simpa using hKsum
    have hSsum' : R + (t.length + 1) + RB01 ≤ S0 + S1 := by simpa using hSsum
    have hlast_eq : ∀ hne : t ≠ [], t.getLast hne = (x :: t).getLast (List.cons_ne_nil x t) :=
      fun hne => (List.getLast_cons hne).symm
    have ht_last : ∀ hne : t ≠ [], R + t.getLast hne ≤ C0 + C1 + 1 := fun hne => by
      rw [hlast_eq hne]; exact hlast _
    have ht_lRB01 : ∀ hne : t ≠ [], t.getLast hne ≤ RB01 + 2 := fun hne => by rw [hlast_eq hne]; exact hlast_RB01 _
    have ht_lC0 : ∀ hne : t ≠ [], t.getLast hne ≤ C0 + 1 := fun hne => by rw [hlast_eq hne]; exact hlast_C0 _
    have ht_lC1 : ∀ hne : t ≠ [], t.getLast hne ≤ C1 + 1 := fun hne => by rw [hlast_eq hne]; exact hlast_C1 _
    have ht_lR0 : ∀ hne : t ≠ [], t.getLast hne ≤ RB0 + 2 := fun hne => by rw [hlast_eq hne]; exact hlast_R0 _
    have ht_lR1 : ∀ hne : t ≠ [], t.getLast hne ≤ RB1 + 2 := fun hne => by rw [hlast_eq hne]; exact hlast_R1 _
    have ht_lR : ∀ hne : t ≠ [], t.getLast hne ≤ R + 1 := fun hne => by rw [hlast_eq hne]; exact hlast_R _
    -- Check if Bin 0 works:
    by_cases hcan0 : x ≤ s0 ∧ 1 ≤ K0 ∧ s1 ≤ C1 + (t.take K1).sum ∧ s1 + min K1 t.length ≤ S1 + (t.take K1).sum
    · rcases hcan0 with ⟨hx0, hK0p, h1Ct, h1St⟩
      have htake0 : ((x :: t).take K0).sum = x + (t.take (K0 - 1)).sum := by
        cases K0 with
        | zero => omega
        | succ k => simp
      have hmin0 : min K0 (x :: t).length = 1 + min (K0 - 1) t.length := by
        simp only [List.length_cons]; omega
      rw [htake0] at h0C h0S; rw [hmin0] at h0S
      rcases ih (s0 - x) s1 (K0 - 1) K1 (S0 - 1) S1 ht_pw ht_b (by omega) (by omega)
          ht_last hCsum (by omega) (by omega) hS1 hCS1 (by omega) hRB01 ht_lRB01
          ht_lC0 hC0M ht_lC1 hC1M ht_lR0 hR0M ht_lR1 hR1M ht_lR hRM
          (by omega) h1Ct (by omega) h1St with
        ⟨B0, B1, hperm, hb0, hb1, he0, he1, hk0, hk1, hs0, hs1⟩
      refine ⟨x :: B0, B1, ?_, by simp; omega, hb1, by simp; omega, he1, by simp; omega, hk1,
        by simp; omega, hs1⟩
      simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
    · -- Otherwise Bin 1 MUST work!
      have hcan1 : x ≤ s1 ∧ 1 ≤ K1 ∧ s0 ≤ C0 + (t.take K0).sum ∧ s0 + min K0 t.length ≤ S0 + (t.take K0).sum := by
        have hK0_zero_ok : K0 = 0 → s0 ≤ C0 + (t.take K0).sum ∧ s0 + min K0 t.length ≤ S0 + (t.take K0).sum := by
          intro h0; subst h0; simp at h0C h0S ⊢; exact ⟨h0C, h0S⟩
        have hK1_zero_ok : K1 = 0 → s1 ≤ C1 + (t.take K1).sum ∧ s1 + min K1 t.length ≤ S1 + (t.take K1).sum := by
          intro h1; subst h1; simp at h1C h1S ⊢; exact ⟨h1C, h1S⟩
        by_contra hnot1
        push Not at hcan0 hnot1
        -- Case split on t = [] vs t ≠ []:
        by_cases htnil : t = []
        · subst htnil
          simp only [List.take_nil, List.sum_nil, List.length_nil, Nat.min_zero, add_zero] at hsum' hKsum' hSsum' hcan0 hnot1
          have hxlast : x = ([x] : List ℕ).getLast (List.cons_ne_nil x []) := rfl
          have h1 := hlast (List.cons_ne_nil x []); rw [← hxlast] at h1
          have h2 := hlast_RB01 (List.cons_ne_nil x []); rw [← hxlast] at h2
          have h3 := hlast_C0 (List.cons_ne_nil x []); rw [← hxlast] at h3
          have h4 := hlast_C1 (List.cons_ne_nil x []); rw [← hxlast] at h4
          have h5 := hlast_R0 (List.cons_ne_nil x []); rw [← hxlast] at h5
          have h6 := hlast_R1 (List.cons_ne_nil x []); rw [← hxlast] at h6
          have h7 := hlast_R (List.cons_ne_nil x []); rw [← hxlast] at h7
          have hK00 : K0 = 0 → s0 ≤ C0 ∧ s0 ≤ S0 := fun h => by have := hK0_zero_ok h; simpa using this
          have hK10 : K1 = 0 → s1 ≤ C1 ∧ s1 ≤ S1 := fun h => by have := hK1_zero_ok h; simpa using this
          by_cases hx0 : x ≤ s0
          · by_cases hK0p : 1 ≤ K0
            · have hf0 := hcan0 hx0 hK0p
              by_cases hx1 : x ≤ s1
              · by_cases hK1p : 1 ≤ K1
                · have hf1 := hnot1 hx1 hK1p
                  clear ih hpw hbounds hsum hKsum hSsum hlast hlast_RB01 hlast_C0 hlast_C1 hlast_R0 hlast_R1 hlast_R
                    h0C h1C h0S h1S hcan0 hnot1 hK0_zero_ok hK1_zero_ok hlast_eq ht_last ht_lRB01 ht_lC0 ht_lC1 ht_lR0 ht_lR1 ht_lR
                    ht_pw ht_b ht_ge2
                  omega
                · have hK1z : K1 = 0 := by omega
                  have := hK10 hK1z; omega
              · by_cases hK1p : 1 ≤ K1
                · clear ih hpw hbounds hsum hKsum hSsum hlast hlast_RB01 hlast_C0 hlast_C1 hlast_R0 hlast_R1 hlast_R
                    h0C h1C h0S h1S hcan0 hnot1 hK0_zero_ok hK1_zero_ok hlast_eq ht_last ht_lRB01 ht_lC0 ht_lC1 ht_lR0 ht_lR1 ht_lR
                    ht_pw ht_b ht_ge2
                  omega
                · have hK1z : K1 = 0 := by omega
                  have := hK10 hK1z; omega
            · have hK0z : K0 = 0 := by omega
              have hK1p : 1 ≤ K1 := by omega
              have := hK00 hK0z
              by_cases hx1 : x ≤ s1
              · have := hnot1 hx1 hK1p; omega
              · omega
          · by_cases hx1 : x ≤ s1
            · by_cases hK1p : 1 ≤ K1
              · have hf1 := hnot1 hx1 hK1p
                by_cases hK0p : 1 ≤ K0
                · clear ih hpw hbounds hsum hKsum hSsum hlast hlast_RB01 hlast_C0 hlast_C1 hlast_R0 hlast_R1 hlast_R
                    h0C h1C h0S h1S hcan0 hnot1 hK0_zero_ok hK1_zero_ok hlast_eq ht_last ht_lRB01 ht_lC0 ht_lC1 ht_lR0 ht_lR1 ht_lR
                    ht_pw ht_b ht_ge2
                  omega
                · have hK0z : K0 = 0 := by omega
                  have := hK00 hK0z; omega
              · have hK1z : K1 = 0 := by omega
                have := hK10 hK1z; omega
            · omega
        · -- t ≠ []: t.sum ≥ 2, sum_take_add_ge gives +2 and sum_take_sub_len_add_ge gives +1!
          have ht_pos : 1 ≤ t.length := List.length_pos_of_ne_nil htnil
          have ht_sum2 : 2 ≤ t.sum := by have := exL_sum_add t ht_ge2; omega
          have hT0_ge : 2 * min K0 t.length ≤ (t.take K0).sum := sum_take_ge_len_mul2 ht_ge2 K0
          have hT1_ge : 2 * min K1 t.length ≤ (t.take K1).sum := sum_take_ge_len_mul2 ht_ge2 K1
          have hT0_ge2 : 1 ≤ K0 → 2 ≤ (t.take K0).sum := fun h => by omega
          have hT1_ge2 : 1 ≤ K1 → 2 ≤ (t.take K1).sum := fun h => by omega
          have hadd2 : 1 ≤ K0 → 1 ≤ K1 → t.sum + 2 ≤ (t.take K0).sum + (t.take K1).sum := fun h0 h1 =>
            sum_take_add_ge ht_pw ht_ge2 h0 h1 hKsum' htnil
          have hadd1 : 1 ≤ K0 → 1 ≤ K1 → (t.sum - t.length) + 1 ≤
              ((t.take K0).sum - min K0 t.length) + ((t.take K1).sum - min K1 t.length) := fun h0 h1 =>
            sum_take_sub_len_add_ge ht_pw ht_ge2 h0 h1 hKsum' htnil
          have ht_ls : t.length ≤ t.sum := by have := exL_sum_add t ht_ge2; omega
          by_cases hx0 : x ≤ s0
          · by_cases hK0p : 1 ≤ K0
            · have hf0 := hcan0 hx0 hK0p
              by_cases hx1 : x ≤ s1
              · by_cases hK1p : 1 ≤ K1
                · have hf1 := hnot1 hx1 hK1p
                  have ha2 := hadd2 hK0p hK1p
                  have ha1 := hadd1 hK0p hK1p
                  clear ih hpw hbounds hsum hKsum hSsum hlast hlast_RB01 hlast_C0 hlast_C1 hlast_R0 hlast_R1 hlast_R
                    h0C h1C h0S h1S hcan0 hnot1 hK0_zero_ok hK1_zero_ok hlast_eq ht_last ht_lRB01 ht_lC0 ht_lC1 ht_lR0 ht_lR1 ht_lR
                    ht_pw ht_b ht_ge2 hadd2 hadd1
                  omega
                · have hK1z : K1 = 0 := by omega
                  have := hK1_zero_ok hK1z; omega
              · by_cases hK1p : 1 ≤ K1
                · have h12 := hT1_ge2 hK1p
                  clear ih hpw hbounds hsum hKsum hSsum hlast hlast_RB01 hlast_C0 hlast_C1 hlast_R0 hlast_R1 hlast_R
                    h0C h1C h0S h1S hcan0 hnot1 hK0_zero_ok hK1_zero_ok hlast_eq ht_last ht_lRB01 ht_lC0 ht_lC1 ht_lR0 ht_lR1 ht_lR
                    ht_pw ht_b ht_ge2 hadd2 hadd1
                  omega
                · have hK1z : K1 = 0 := by omega
                  have := hK1_zero_ok hK1z; omega
            · have hK0z : K0 = 0 := by omega
              have hK1p : 1 ≤ K1 := by omega
              have h0z := hK0_zero_ok hK0z
              rw [hK0z, List.take_zero, List.sum_nil, add_zero] at h0z
              by_cases hx1 : x ≤ s1
              · have := hnot1 hx1 hK1p; omega
              · omega
          · by_cases hx1 : x ≤ s1
            · by_cases hK1p : 1 ≤ K1
              · have hf1 := hnot1 hx1 hK1p
                by_cases hK0p : 1 ≤ K0
                · have h02 := hT0_ge2 hK0p
                  clear ih hpw hbounds hsum hKsum hSsum hlast hlast_RB01 hlast_C0 hlast_C1 hlast_R0 hlast_R1 hlast_R
                    h0C h1C h0S h1S hcan0 hnot1 hK0_zero_ok hK1_zero_ok hlast_eq ht_last ht_lRB01 ht_lC0 ht_lC1 ht_lR0 ht_lR1 ht_lR
                    ht_pw ht_b ht_ge2 hadd2 hadd1
                  omega
                · have hK0z : K0 = 0 := by omega
                  have := hK0_zero_ok hK0z; omega
              · have hK1z : K1 = 0 := by omega
                have h1z := hK1_zero_ok hK1z
                rw [hK1z, List.take_zero, List.sum_nil, add_zero] at h1z
                omega
            · omega
      rcases hcan1 with ⟨hx1, hK1p, h0Ct, h0St⟩
      have htake1 : ((x :: t).take K1).sum = x + (t.take (K1 - 1)).sum := by
        cases K1 with
        | zero => omega
        | succ k => simp
      have hmin1 : min K1 (x :: t).length = 1 + min (K1 - 1) t.length := by
        simp only [List.length_cons]; omega
      rw [htake1] at h1C h1S; rw [hmin1] at h1S
      rcases ih s0 (s1 - x) K0 (K1 - 1) S0 (S1 - 1) ht_pw ht_b (by omega) (by omega)
          ht_last hCsum (by omega) hS0 (by omega) (by omega) hCS0 hRB01 ht_lRB01
          ht_lC0 hC0M ht_lC1 hC1M ht_lR0 hR0M ht_lR1 hR1M ht_lR hRM
          h0Ct (by omega) h0St (by omega) with
        ⟨B0, B1, hperm, hb0, hb1, he0, he1, hk0, hk1, hs0, hs1⟩
      refine ⟨B0, x :: B1, ?_, hb0, by simp; omega, he0, by simp; omega, hk0, by simp; omega,
        hs0, by simp; omega⟩
      simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel

private lemma pack3_phase2 {R M RB0 RB1 C0 C1 : ℕ}
    (h2M : 2 * M ≤ R + 3) (hR0 : RB0 + M ≤ R + 2) (hR1 : RB1 + M ≤ R + 2) :
    ∀ (items : List ℕ) (s0 s1 s2 K0 K1 S0 S1 : ℕ),
      (∀ x ∈ items, 2 ≤ x ∧ x ≤ M) →
      (∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      s0 + s1 + s2 = items.sum + R →
      items.length ≤ K0 + K1 →
      S0 = K0 + RB0 → S1 = K1 + RB1 →
      s0 ≤ C0 → s1 ≤ C1 → s0 ≤ S0 → s1 ≤ S1 →
      ∃ B0 B1 B2 : List ℕ,
        (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) ∧
        B0.sum ≤ s0 ∧ B1.sum ≤ s1 ∧ B2.sum ≤ s2 ∧
        s0 - B0.sum ≤ C0 ∧ s1 - B1.sum ≤ C1 ∧
        B0.length ≤ K0 ∧ B1.length ≤ K1 ∧
        (s0 - B0.sum) + B0.length ≤ S0 ∧ (s1 - B1.sum) + B1.length ≤ S1 := by
  intro items
  induction items with
  | nil =>
    intro s0 s1 s2 K0 K1 S0 S1 _ _ _ _ _ _ h0C h1C h0S h1S
    exact ⟨[], [], [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0C, h1C,
      Nat.zero_le _, Nat.zero_le _, by simpa using h0S, by simpa using h1S⟩
  | cons x t ih =>
    intro s0 s1 s2 K0 K1 S0 S1 hbounds hlast hsum hKsum hS0 hS1 h0C h1C h0S h1S
    have hx := hbounds x List.mem_cons_self
    have ht_b : ∀ y ∈ t, 2 ≤ y ∧ y ≤ M := fun y hy => hbounds y (List.mem_cons_of_mem x hy)
    have ht_last : ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M := fun hne => by
      have h1 := hlast (List.cons_ne_nil x t)
      rw [List.getLast_cons hne] at h1; exact h1
    have hsum' : s0 + s1 + s2 = x + t.sum + R := by simpa using hsum
    have hKsum' : t.length + 1 ≤ K0 + K1 := by simpa using hKsum
    by_cases h2 : x ≤ s2
    · rcases ih s0 s1 (s2 - x) K0 K1 S0 S1 ht_b ht_last (by omega) (by omega) hS0 hS1 h0C h1C h0S h1S with
        ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, he1, hk0, hk1, hs0, hs1⟩
      refine ⟨B0, B1, x :: B2, ?_, hb0, hb1, by simp; omega, he0, he1, hk0, hk1, hs0, hs1⟩
      simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
    · by_cases h0 : x ≤ s0 ∧ 1 ≤ K0
      · rcases ih (s0 - x) s1 s2 (K0 - 1) K1 (S0 - 1) S1 ht_b ht_last (by omega) (by omega)
            (by omega) hS1 (by omega) h1C (by omega) h1S with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, he1, hk0, hk1, hs0, hs1⟩
        refine ⟨x :: B0, B1, B2, ?_, by simp; omega, hb1, hb2, by simp; omega, he1,
          by simp; omega, hk1, by simp; omega, hs1⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
      · have h1 : x ≤ s1 ∧ 1 ≤ K1 := by
          have ht_cases : t = [] ∨ 2 ≤ t.sum := by
            cases t with
            | nil => exact Or.inl rfl
            | cons y s =>
              have := ht_b y List.mem_cons_self; exact Or.inr (by simp; omega)
          rcases ht_cases with rfl | ht2
          · have hxl : x + 1 ≤ M := hlast (List.cons_ne_nil x [])
            by_cases hK0z : K0 = 0
            · have : s0 ≤ RB0 := by omega
              omega
            · omega
          · by_cases hK0z : K0 = 0
            · have : s0 ≤ RB0 := by omega
              omega
            · omega
        rcases ih s0 (s1 - x) s2 K0 (K1 - 1) S0 (S1 - 1) ht_b ht_last (by omega) (by omega)
            hS0 (by omega) h0C (by omega) h0S (by omega) with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, he1, hk0, hk1, hs0, hs1⟩
        refine ⟨B0, x :: B1, B2, ?_, hb0, by simp; omega, hb2, he0, by simp; omega,
          hk0, by simp; omega, hs0, by simp; omega⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel

private lemma pack3_inv_ok {R M RB0 RB1 RB01 C0 C1 : ℕ}
    (h2M : 2 * M ≤ R + 3) (hR0 : RB0 + M ≤ R + 2) (hR1 : RB1 + M ≤ R + 2)
    (hC0M : M ≤ C0 + 1) (hC1M : M ≤ C1 + 1)
    (hRB0M : M ≤ RB0 + 2) (hRB1M : M ≤ RB1 + 2)
    (hCC : R + M ≤ C0 + C1 + 3) (hRB01 : M ≤ RB01 + 3 ∨ M ≤ 3) :
    ∀ (items : List ℕ) (s0 s1 s2 K0 K1 S0 S1 : ℕ),
      items.Pairwise (· ≥ ·) →
      (∀ x ∈ items, 2 ≤ x ∧ x ≤ M) →
      (∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      1 ≤ s2 →
      s0 + s1 + s2 = items.sum + R →
      items.length ≤ K0 + K1 →
      R + items.length + RB01 ≤ S0 + S1 →
      S0 = K0 + RB0 → S1 = K1 + RB1 →
      R + K1 + RB01 ≤ C0 + S1 → R + K0 + RB01 ≤ C1 + S0 →
      s0 ≤ C0 + (items.take K0).sum →
      s1 ≤ C1 + (items.take K1).sum →
      s0 + min K0 items.length ≤ S0 + (items.take K0).sum →
      s1 + min K1 items.length ≤ S1 + (items.take K1).sum →
      ∃ B0 B1 B2 : List ℕ,
        (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) ∧
        B0.sum ≤ s0 ∧ B1.sum ≤ s1 ∧ B2.sum ≤ s2 ∧
        s0 - B0.sum ≤ C0 ∧ s1 - B1.sum ≤ C1 ∧
        B0.length ≤ K0 ∧ B1.length ≤ K1 ∧
        (s0 - B0.sum) + B0.length ≤ S0 ∧ (s1 - B1.sum) + B1.length ≤ S1 := by
  intro items
  induction items with
  | nil =>
    intro s0 s1 s2 K0 K1 S0 S1 _ _ _ _ _ _ _ _ _ _ _ h0C h1C h0S h1S
    simp at h0C h1C h0S h1S
    exact ⟨[], [], [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0C, h1C,
      Nat.zero_le _, Nat.zero_le _, by simpa using h0S, by simpa using h1S⟩
  | cons x t ih =>
    intro s0 s1 s2 K0 K1 S0 S1 hpw hbounds hlast hs2 hsum hKsum hSsum hS0 hS1 hCS1 hCS0
      h0C h1C h0S h1S
    by_cases hdone : s0 ≤ C0 ∧ s1 ≤ C1 ∧ s0 ≤ S0 ∧ s1 ≤ S1
    · exact pack3_phase2 h2M hR0 hR1 (x :: t) s0 s1 s2 K0 K1 S0 S1 hbounds hlast hsum hKsum
        hS0 hS1 hdone.1 hdone.2.1 hdone.2.2.1 hdone.2.2.2
    · have hx := hbounds x List.mem_cons_self
      have ht_pw : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hpw).2
      have ht_b : ∀ y ∈ t, 2 ≤ y ∧ y ≤ M := fun y hy => hbounds y (List.mem_cons_of_mem x hy)
      have ht_ge2 : ∀ y ∈ t, 2 ≤ y := fun y hy => (ht_b y hy).1
      have ht_last : ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M := fun hne => by
        have h1 := hlast (List.cons_ne_nil x t)
        rw [List.getLast_cons hne] at h1; exact h1
      have hsum' : s0 + s1 + s2 = x + t.sum + R := by simpa using hsum
      have hKsum' : t.length + 1 ≤ K0 + K1 := by simpa using hKsum
      have hSsum' : R + (t.length + 1) + RB01 ≤ S0 + S1 := by simpa using hSsum
      -- Need to drain either Bin 0 or Bin 1!
      by_cases hcan0 : (C0 < s0 ∨ S0 < s0) ∧ s1 ≤ C1 + (t.take K1).sum ∧ s1 + min K1 t.length ≤ S1 + (t.take K1).sum
      · rcases hcan0 with ⟨hneed0, h1Ct, h1St⟩
        have hK0p : 1 ≤ K0 := by
          by_contra h0; have hK0z : K0 = 0 := by omega
          subst hK0z; simp at h0C h0S; omega
        have hx0 : x ≤ s0 := by omega
        have htake0 : ((x :: t).take K0).sum = x + (t.take (K0 - 1)).sum := by
          cases K0 with | zero => omega | succ k => simp
        have hmin0 : min K0 (x :: t).length = 1 + min (K0 - 1) t.length := by
          simp only [List.length_cons]; omega
        rw [htake0] at h0C h0S; rw [hmin0] at h0S
        rcases ih (s0 - x) s1 s2 (K0 - 1) K1 (S0 - 1) S1 ht_pw ht_b ht_last hs2 (by omega)
            (by omega) (by omega) (by omega) hS1 hCS1 (by omega) (by omega) h1Ct (by omega) h1St with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, he1, hk0, hk1, hs0, hs1⟩
        refine ⟨x :: B0, B1, B2, ?_, by simp; omega, hb1, hb2, by simp; omega, he1,
          by simp; omega, hk1, by simp; omega, hs1⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
      · -- Otherwise Bin 1 MUST be drainable and preserve Bin 0!
        have hcan1 : (C1 < s1 ∨ S1 < s1) ∧ s0 ≤ C0 + (t.take K0).sum ∧ s0 + min K0 t.length ≤ S0 + (t.take K0).sum := by
          have hneed01 : (C0 < s0 ∨ S0 < s0) ∨ (C1 < s1 ∨ S1 < s1) := by
            by_contra h; push Not at h; exact hdone ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
          by_contra hnot1
          push Not at hcan0 hnot1
          have hneed0 : C0 < s0 ∨ S0 < s0 := by
            by_cases h0 : C0 < s0 ∨ S0 < s0
            · exact h0
            · rcases hneed01 with h | h1
              · exact absurd h h0
              · have hf1 := hnot1 h1
                -- s0 <= C0 and s0 <= S0, so s0 <= C0 + (t.take K0).sum and s0 + min K0 t.length <= S0 + (t.take K0).sum!
                have hT0 := sum_take_ge_len_mul2 ht_ge2 K0
                push Not at h0
                have : s0 ≤ C0 + (t.take K0).sum := by omega
                have : s0 + min K0 t.length ≤ S0 + (t.take K0).sum := by omega
                omega
          have hf0 := hcan0 hneed0
          have hneed1 : C1 < s1 ∨ S1 < s1 := by
            by_contra h1; push Not at h1
            have hT1 := sum_take_ge_len_mul2 ht_ge2 K1
            have : s1 ≤ C1 + (t.take K1).sum := by omega
            have : s1 + min K1 t.length ≤ S1 + (t.take K1).sum := by omega
            omega
          have hf1 := hnot1 hneed1
          have hK0p : 1 ≤ K0 := by
            by_contra h0; have hK0z : K0 = 0 := by omega
            subst hK0z; simp at h0C h0S; omega
          have hK1p : 1 ≤ K1 := by
            by_contra h1; have hK1z : K1 = 0 := by omega
            subst hK1z; simp at h1C h1S; omega
          by_cases htnil : t = []
          · subst htnil
            simp only [List.take_nil, List.sum_nil, List.length_nil, Nat.min_zero, add_zero] at hsum' hKsum' hSsum' hf0 hf1
            have hxl : x + 1 ≤ M := hlast (List.cons_ne_nil x [])
            clear ih hpw hbounds hsum hKsum hSsum hlast h0C h1C h0S h1S hcan0 hnot1 ht_pw ht_b ht_ge2 ht_last hdone
            omega
          · have ht_ls : t.length ≤ t.sum := by have := exL_sum_add t ht_ge2; omega
            have hT0 := sum_take_ge_len_mul2 ht_ge2 K0
            have hT1 := sum_take_ge_len_mul2 ht_ge2 K1
            have ha2 := sum_take_add_ge ht_pw ht_ge2 hK0p hK1p hKsum' htnil
            have ha1 := sum_take_sub_len_add_ge ht_pw ht_ge2 hK0p hK1p hKsum' htnil
            clear ih hpw hbounds hsum hKsum hSsum hlast h0C h1C h0S h1S hcan0 hnot1 ht_pw ht_b ht_ge2 ht_last hdone
            omega
        rcases hcan1 with ⟨hneed1, h0Ct, h0St⟩
        have hK1p : 1 ≤ K1 := by
          by_contra h1; have hK1z : K1 = 0 := by omega
          subst hK1z; simp at h1C h1S; omega
        have hx1 : x ≤ s1 := by omega
        have htake1 : ((x :: t).take K1).sum = x + (t.take (K1 - 1)).sum := by
          cases K1 with | zero => omega | succ k => simp
        have hmin1 : min K1 (x :: t).length = 1 + min (K1 - 1) t.length := by
          simp only [List.length_cons]; omega
        rw [htake1] at h1C h1S; rw [hmin1] at h1S
        rcases ih s0 (s1 - x) s2 K0 (K1 - 1) S0 (S1 - 1) ht_pw ht_b ht_last hs2 (by omega)
            (by omega) (by omega) hS0 (by omega) (by omega) hCS0 h0Ct (by omega) h0St (by omega) with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, he1, hk0, hk1, hs0, hs1⟩
        refine ⟨B0, x :: B1, B2, ?_, hb0, by simp; omega, hb2, he0, by simp; omega,
          hk0, by simp; omega, hs0, by simp; omega⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel


/-! ### Section 6C: Branch 4C (`3 <= K <= a1 + a2 - 2`, `3 <= C1`, `c != [3, 2, ..., 2]`) -/

private lemma sum_le_two_take {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {k : ℕ}
    (h2k : L.length ≤ 2 * k) : L.sum ≤ 2 * (L.take k).sum := by
  by_cases h1 : L.length ≤ k
  · rw [List.take_of_length_le h1]; omega
  · have hsp : L.sum = (L.take k).sum + (L.drop k).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hle : ∀ x ∈ L.take k, ∀ y ∈ L.drop k, y ≤ x := list_take_drop_ge hpw k
    have htk : (L.take k).length = k := List.length_take_of_le (by omega)
    have h2 : (L.drop k).sum ≤ (L.take k).sum :=
      sum_ge_of_pairwise_ge hle (by rw [htk, List.length_drop]; omega)
    omega

private lemma sum_sub_len_le_two_take {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (h2k : L.length ≤ 2 * k) :
    L.sum - L.length ≤ 2 * ((L.take k).sum - min k L.length) := by
  let L1 := L.map (fun x => x - 1)
  have hpw1 : L1.Pairwise (· ≥ ·) := by rw [List.pairwise_map]; exact hpw.imp (fun {x y} hxy => by omega)
  have hsum_sub : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → (A.map (fun x => x - 1)).sum = A.sum - A.length := by
    intro A hA; induction A with | nil => simp | cons y t ih =>
      have hy := hA y List.mem_cons_self; have ht := ih (fun x hx => hA x (List.mem_cons_of_mem y hx))
      have hts : t.length ≤ t.sum := by have := exL_sum_add t (fun x hx => hA x (List.mem_cons_of_mem y hx)); omega
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ht ⊢; omega
  have h1 := sum_le_two_take hpw1 (by simp [L1]; exact h2k)
  have h2 : L1.sum = L.sum - L.length := hsum_sub L hge
  have h3 : (L1.take k).sum = (L.take k).sum - min k L.length := by
    rw [← List.map_take, hsum_sub (L.take k) (fun x hx => hge x (List.mem_of_mem_take hx)), List.length_take]
  rw [h2, h3] at h1; exact h1

private lemma prop_f_scale_bounds {K lo_f a1 a2 a3 SR : ℕ}
    (hK : 3 ≤ K) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (h2a1 : K + 2 ≤ 2 * a1) (ha3K : K ≤ a3) (hKle : K ≤ a1 + a2 - 2)
    (hsum : a1 + a2 + a3 = 2 * K + 1 + SR)
    (hlo : lo_f = 2 ∨ (5 ≤ K ∧ lo_f = 3))
    (hgcd : Nat.gcd a1 (Nat.gcd a2 a3) = 1) :
    let q := (K * a1) / (a1 + a2)
    let f0 := max lo_f (q + 1)
    let f1 := K + 1 - f0
    lo_f ≤ f0 ∧ f0 ≤ a1 ∧ f0 ≤ K - 1 ∧
    lo_f ≤ f1 ∧ f1 ≤ a2 ∧ f1 ≤ K - 1 ∧
    f0 + f1 = K + 1 ∧
    (K - 1) * (a1 - f0) < (f0 - 1) * SR + (K - 1) ∧
    (K - 1) * (a2 - f1) < (f1 - 1) * SR + (K - 1) := by
  dsimp only
  obtain ⟨q, hq⟩ : ∃ v, v = (K * a1) / (a1 + a2) := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ v, v = max lo_f (q + 1) := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ v, v = K + 1 - f0 := ⟨_, rfl⟩
  rw [← hq, ← hf0, ← hf1]
  have hq_mul : (a1 + a2) * q ≤ K * a1 := by rw [hq, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hq_lt : K * a1 < (a1 + a2) * (q + 1) := by
    have := Nat.lt_div_mul_add (a := K * a1) (b := a1 + a2) (by omega)
    rw [← hq] at this; ring_nf at this ⊢; omega
  have hq_le : 2 * q ≤ K := by
    have : (a1 + a2) * (2 * q) ≤ (a1 + a2) * K := by
      have h1 : 2 * (K * a1) ≤ K * (a1 + a2) := by
        have := Nat.mul_le_mul_left K (by omega : 2 * a1 ≤ a1 + a2); ring_nf at this ⊢; omega
      have h2 : (a1 + a2) * (2 * q) = 2 * ((a1 + a2) * q) := by ring
      rw [h2, Nat.mul_comm (a1 + a2) K]; omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hq_lt_a1 : q + 1 ≤ a1 := by
    have : (a1 + a2) * q < (a1 + a2) * a1 := by
      have : K * a1 < (a1 + a2) * a1 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hlo_b : 2 ≤ lo_f ∧ 2 * lo_f ≤ K + 1 ∧ lo_f ≤ a1 := by rcases hlo with rfl | ⟨hK5, rfl⟩ <;> omega
  have hf0_b : lo_f ≤ f0 ∧ f0 ≤ a1 ∧ f0 ≤ K - 1 := by omega
  have hf1_b : lo_f ≤ f1 ∧ f1 ≤ a2 ∧ f1 ≤ K - 1 := by
    have hKq : K - q ≤ a2 := by
      by_cases hKa2 : K ≤ a2; omega
      have : (a1 + a2) * (K - a2) < (a1 + a2) * (q + 1) := by
        have h1 : (a1 + a2) * (K - a2) + (a1 + a2) * a2 = (a1 + a2) * K := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : K * a1 + K * a2 = (a1 + a2) * K := by ring
        have h3 : (K + 1) * a2 ≤ (a1 + a2) * a2 := Nat.mul_le_mul_right a2 (by omega)
        have h4 : (K + 1) * a2 = K * a2 + a2 := by ring
        clear * - h1 h2 h3 h4 hq_lt; omega
      have := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this); omega
    omega
  have hf01 : f0 + f1 = K + 1 := by omega
  have hne_all : ¬ (a1 = a2 ∧ a2 = a3) := by
    rintro ⟨h1, h2⟩; rw [h1, h2, Nat.gcd_self, Nat.gcd_self] at hgcd; omega
  have hsc0 : (K - 1) * (a1 - f0) < (f0 - 1) * SR + (K - 1) := by
    have hf0_a : K * a1 < f0 * (a1 + a2) := by
      have : (a1 + a2) * (q + 1) ≤ (a1 + a2) * f0 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_comm (a1 + a2) f0] at this; omega
    have h_id : (K - 1) * (a1 - f0) + (f0 * (a1 + a2) - K * a1) + (a3 - a2) + (f0 - 2) * (a3 - K) + K =
        (f0 - 1) * SR + (K - 1) + 2 * f0 := by
      have h1 : (K - 1) * (a1 - f0) + (K - 1) * f0 = (K - 1) * a1 := by rw [← Nat.mul_add, Nat.sub_add_cancel hf0_b.2.1]
      have h2 : (f0 * (a1 + a2) - K * a1) + K * a1 = f0 * (a1 + a2) := Nat.sub_add_cancel (le_of_lt hf0_a)
      have h3 : (a3 - a2) + a2 = a3 := Nat.sub_add_cancel h23
      have h4 : (f0 - 2) * (a3 - K) + (f0 - 2) * K = (f0 - 2) * a3 := by rw [← Nat.mul_add, Nat.sub_add_cancel ha3K]
      have h5 : (f0 - 1) * SR + (f0 - 1) * (2 * K + 1) = (f0 - 1) * (a1 + a2 + a3) := by rw [← Nat.mul_add, hsum, Nat.add_comm]
      have h6 : (K - 1) * a1 + a1 = K * a1 := by
        calc (K - 1) * a1 + a1 = (K - 1) * a1 + 1 * a1 := by rw [one_mul]
          _ = ((K - 1) + 1) * a1 := by rw [← Nat.add_mul]
          _ = K * a1 := by congr 1; omega
      have h7 : (K - 1) * f0 + f0 = K * f0 := by
        calc (K - 1) * f0 + f0 = (K - 1) * f0 + 1 * f0 := by rw [one_mul]
          _ = ((K - 1) + 1) * f0 := by rw [← Nat.add_mul]
          _ = K * f0 := by congr 1; omega
      have h8 : (f0 - 1) * (a1 + a2 + a3) + (a1 + a2 + a3) = f0 * (a1 + a2 + a3) := by
        calc _ = (f0 - 1) * (a1 + a2 + a3) + 1 * (a1 + a2 + a3) := by rw [one_mul]
          _ = ((f0 - 1) + 1) * (a1 + a2 + a3) := by rw [← Nat.add_mul]
          _ = f0 * (a1 + a2 + a3) := by congr 1; omega
      have h9 : (f0 - 2) * a3 + 2 * a3 = f0 * a3 := by
        calc _ = ((f0 - 2) + 2) * a3 := by rw [← Nat.add_mul]
          _ = f0 * a3 := by congr 1; omega
      have h10 : (f0 - 2) * K + 2 * K = f0 * K := by
        calc _ = ((f0 - 2) + 2) * K := by rw [← Nat.add_mul]
          _ = f0 * K := by congr 1; omega
      have h11 : (f0 - 1) * (2 * K + 1) + (2 * K + 1) = f0 * (2 * K + 1) := by
        calc _ = (f0 - 1) * (2 * K + 1) + 1 * (2 * K + 1) := by rw [one_mul]
          _ = ((f0 - 1) + 1) * (2 * K + 1) := by rw [← Nat.add_mul]
          _ = f0 * (2 * K + 1) := by congr 1; omega
      have h12 : f0 * (a1 + a2 + a3) = f0 * (a1 + a2) + f0 * a3 := by ring
      have h13 : f0 * (2 * K + 1) = 2 * (K * f0) + f0 := by ring
      have h14 : f0 * K = K * f0 := Nat.mul_comm _ _
      clear * - h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hK hf0_b; omega
    by_cases h2f : 2 * f0 ≤ K
    · clear * - h_id hf0_a h2f; omega
    · have hgap : 2 * f0 < K + (f0 * (a1 + a2) - K * a1) := by
        have h1 : 2 * f0 ≤ K + 2 := by clear * - hf0 hq_le hlo_b; omega
        have h2 : 2 * (f0 * (a1 + a2)) ≥ (K + 1) * (a1 + a2) := by
          have := Nat.mul_le_mul_right (a1 + a2) (by omega : K + 1 ≤ 2 * f0); ring_nf at this ⊢; omega
        have h3 : (K + 1) * (a1 + a2) = K * a1 + K * a2 + a1 + a2 := by ring
        have h4 : K * a1 ≤ K * a2 := Nat.mul_le_mul_left K h12
        clear * - h1 h2 h3 h4 h2a1 h12 hf0_a hK; omega
      clear * - h_id hgap; omega
  have hsc1 : (K - 1) * (a2 - f1) < (f1 - 1) * SR + (K - 1) := by
    obtain ⟨s0, hs0⟩ : ∃ v, v = a1 - f0 := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ v, v = a2 - f1 := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ v, v = a3 - K := ⟨_, rfl⟩
    have hss : s0 + s1 + s2 = SR := by clear * - hs0 hs1 hs2 hsum hf0_b hf1_b ha3K hf01; omega
    have hs1_le : s1 ≤ s2 + (K - f1) := by clear * - hs1 hs2 h23 ha3K hf1_b; omega
    have hred : (K - f1) * s1 < (f1 - 1) * (s0 + s2) + (K - 1) → (K - 1) * s1 < (f1 - 1) * SR + (K - 1) := by
      intro h
      have h1 : (K - f1) * s1 + (f1 - 1) * s1 = (K - 1) * s1 := by
        rw [← Nat.add_mul]; congr 1; clear * - hf1_b hlo_b; omega
      have h2 : (f1 - 1) * SR = (f1 - 1) * s1 + (f1 - 1) * (s0 + s2) := by rw [← hss]; ring
      clear * - h h1 h2; omega
    rw [← hs1]; apply hred
    by_cases h2f1 : K + 1 ≤ 2 * f1
    · by_cases hs0_ge : K - f1 ≤ s0
      · have h1 : (K - f1) * s1 ≤ (f1 - 1) * s1 := Nat.mul_le_mul_right s1 (by clear * - h2f1; omega)
        have h2 : (f1 - 1) * s1 ≤ (f1 - 1) * (s0 + s2) := Nat.mul_le_mul_left _ (by clear * - hs1_le hs0_ge; omega)
        clear * - h1 h2 hK; omega
      · by_cases hcl : lo_f ≤ q + 1
        · have hf0_eq : f0 = q + 1 := by clear * - hf0 hcl; omega
          have hf1_eq : f1 = K - q := by clear * - hf1 hf0_eq hq_le; omega
          have hfa : (K - f1) * a2 ≤ f1 * a1 := by
            have h1 : (K - f1) * a1 + (K - f1) * a2 = (K - f1) * (a1 + a2) := (Nat.mul_add _ _ _).symm
            have h2 : (K - f1) * (a1 + a2) = (a1 + a2) * q := by rw [Nat.mul_comm]; congr 1; clear * - hf1_eq hq_le; omega
            have h3 : (K - f1) * a1 + f1 * a1 = K * a1 := by rw [← Nat.add_mul, Nat.sub_add_cancel (by clear * - hf1_b; omega)]
            clear * - h1 h2 h3 hq_mul; omega
          have hfs : (K - f1) * s1 ≤ f1 * s0 + f1 := by
            have h1 : (K - f1) * s1 + (K - f1) * f1 = (K - f1) * a2 := by rw [hs1, ← Nat.mul_add, Nat.sub_add_cancel hf1_b.2.1]
            have h2 : f1 * s0 + f1 * f0 = f1 * a1 := by rw [hs0, ← Nat.mul_add, Nat.sub_add_cancel hf0_b.2.1]
            have h3 : f1 * f0 = (K - f1) * f1 + f1 := by
              have : f0 = (K - f1) + 1 := by clear * - hf01 hf1_b; omega
              rw [this, Nat.mul_add, mul_one, Nat.mul_comm]
            clear * - hfa h1 h2 h3; omega
          have hsub : f1 * s0 = (f1 - 1) * s0 + s0 := by
            calc f1 * s0 = ((f1 - 1) + 1) * s0 := by congr 1; clear * - hf1_b hlo_b; omega
              _ = (f1 - 1) * s0 + s0 := by rw [Nat.add_mul, one_mul]
          by_cases hlt : s0 + f1 < (f1 - 1) * s2 + (K - 1)
          · rw [Nat.mul_add]; clear * - hfs hsub hlt; omega
          · have hs2_0 : s2 = 0 := by
              by_contra hs2p
              have : 1 * (f1 - 1) ≤ s2 * (f1 - 1) := Nat.mul_le_mul_right _ (by clear * - hs2p; omega)
              rw [Nat.mul_comm s2 (f1 - 1), one_mul] at this; clear * - this hlt hs0_ge hf1_b hlo_b; omega
            have hs1_le' : s1 ≤ K - f1 := by clear * - hs1_le hs2_0; omega
            have h1 : (K - f1) * s1 ≤ (K - f1) * (K - f1) := Nat.mul_le_mul_left _ hs1_le'
            have h2 : (K - f1) * (K - f1) < f1 * (K - f1) := Nat.mul_lt_mul_of_pos_right (by clear * - h2f1; omega) (by clear * - hf1_b hK; omega)
            have h3 : f1 * (K - f1) = (f1 - 1) * s0 + (K - 1) := by
              have hs0_eq : s0 = K - 1 - f1 := by clear * - hs0_ge hlt hs2_0; omega
              have h3a : (f1 - 1) * s0 + s0 = f1 * s0 := by clear * - hsub; omega
              have h3b : f1 * s0 + f1 = f1 * (K - f1) := by
                rw [← Nat.mul_add_one]; congr 1; clear * - hs0_eq hf1_b hK; omega
              clear * - h3a h3b hs0_eq hf1_b hK; omega
            rw [hs2_0, add_zero]; clear * - h1 h2 h3; omega
        · -- Clamped: f0 = lo_f, s0 < K - f1 = lo_f - 1!
          have hf0_eq : f0 = lo_f := by clear * - hf0 hcl; omega
          have h2s0 : 2 * f1 ≤ 2 * s0 + K := by clear * - hs0 hf01 h2a1 hf0_b; omega
          rcases hlo with rfl | ⟨hK5, rfl⟩
          · clear * - hf0_eq hf01 hs0_ge h2s0 hK; omega
          · have hK56 : K = 5 ∨ K = 6 := by clear * - hf0_eq hf01 hs0_ge h2s0 hK5; omega
            rcases hK56 with rfl | rfl
            · have hf1_eq : f1 = 3 := by clear * - hf0_eq hf01; omega
              rw [hf1_eq] at hs1_le h2s0 ⊢; clear * - h2s0 hs1_le; omega
            · have hf1_eq : f1 = 4 := by clear * - hf0_eq hf01; omega
              rw [hf1_eq] at hs1_le h2s0 ⊢; clear * - h2s0 hs1_le; omega
    · -- 2 * f1 = K (K even, q = K / 2, a1 = a2 < a3!)
      have h2f1_eq : 2 * f1 = K := by clear * - h2f1 hf0 hf1 hq_le hlo_b; omega
      have hq_eq : 2 * q = K := by clear * - h2f1_eq hf0 hf1 hq_le hlo_b; omega
      have ha12 : a1 = a2 := by
        have h1 : (a1 + a2) * (2 * q) ≤ 2 * (K * a1) := by
          have := Nat.mul_le_mul_left 2 hq_mul; ring_nf at this ⊢; omega
        rw [hq_eq] at h1
        have h2 : (a1 + a2) * K ≤ (2 * a1) * K := by ring_nf at h1 ⊢; omega
        have := Nat.le_of_mul_le_mul_right h2 (by clear * - hK; omega)
        clear * - this h12; omega
      have ha23 : a2 + 1 ≤ a3 := by clear * - ha12 h23 hne_all; omega
      have hs1_eq : s1 = s0 + 1 := by clear * - hs0 hs1 ha12 hf01 h2f1_eq hf0_b hf1_b; omega
      have hs0_le : s0 + 2 ≤ s2 + f1 := by clear * - hs0 hs2 ha12 ha23 hf01 h2f1_eq hf0_b ha3K; omega
      have hmul : (f1 - 1) * s0 + s0 = f1 * s0 := by
        calc _ = (f1 - 1) * s0 + 1 * s0 := by rw [one_mul]
          _ = ((f1 - 1) + 1) * s0 := by rw [← Nat.add_mul]
          _ = f1 * s0 := by congr 1; clear * - hf1_b hlo_b; omega
      have hmul2 : (f1 - 1) * s2 ≥ s2 := Nat.le_mul_of_pos_left s2 (by clear * - hf1_b hlo_b; omega)
      have hKf1 : K - f1 = f1 := by clear * - h2f1_eq; omega
      rw [hKf1, hs1_eq, Nat.mul_add, mul_one, Nat.mul_add]
      clear * - hmul hmul2 hs0_le h2f1_eq hf1_b hlo_b; omega
  exact ⟨hf0_b.1, hf0_b.2.1, hf0_b.2.2, hf1_b.1, hf1_b.2.1, hf1_b.2.2, hf01, hsc0, hsc1⟩

private lemma branch4c_s2_zero {d at0 at1 at2 f0 f1 K n1b n1c W1 C1 : ℕ}
    {a b c : Multiset ℕ} {wb cb items : List ℕ}
    (ha_eq : a = {at0, at1, at2})
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate n1c 1))
    (hgcd_c : c.gcd = 1) (hd : at0 + at1 + at2 = d)
    (hK : 3 ≤ K) (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hit_pw : items.Pairwise (· ≥ ·)) (hit_ge2 : ∀ x ∈ items, 2 ≤ x)
    (hcb_ge_it : ∀ y ∈ cb, ∀ x ∈ items, x ≤ y)
    (hRW_def : (W1 - 3) + exL wb = items.length + n1c)
    (hn1b_def : n1b = (items.sum - items.length) + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + items.sum + ((C1 - 3) + exL cb) + n1c = d)
    (hR_pos : 1 ≤ ((C1 - 3) + exL cb) + n1c)
    (hf0_b : 1 ≤ f0 ∧ f0 ≤ at0 ∧ f0 ≤ K) (hf1_b : 1 ≤ f1 ∧ f1 ≤ at1 ∧ f1 ≤ K)
    (hat2_b : 1 ≤ at2 ∧ at2 < K) (hf_sum : f0 + f1 + at2 = 2 * K + 1)
    (h2k0 : 2 * (K - f0) ≤ K - 1)
    (hbal : (2 * (K - f1) ≤ K - 1 ∧ at0 - f0 ≤ (at1 - f1) + 1 ∧ at1 - f1 ≤ (at0 - f0) + 1) ∨
      (f1 = K ∧ at0 - f0 ≤ at1 - f1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨k0, hk0⟩ : ∃ v, v = K - f0 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v, v = K - f1 := ⟨_, rfl⟩
  obtain ⟨kz, hkz⟩ : ∃ v, v = K - at2 := ⟨_, rfl⟩
  obtain ⟨RW, hRW⟩ : ∃ v, v = items.length + n1c := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (C1 - 3) + exL cb := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, v = RB + n1c := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ v, v = at0 - f0 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v, v = at1 - f1 := ⟨_, rfl⟩
  have hkz_pos : 1 ≤ kz := by omega
  have hlen_k : kz + k0 + k1 = K - 1 := by omega
  have hwb_b := exL_drop_bounds hwb_pw hwb_le (by omega : wb.length = kz + k0 + k1) (by omega : K = 1 + kz + k0 + k1) (by omega : (W1 - 3) + exL wb = RW)
  have hcb_b := exL_drop_bounds hcb_pw hcb_le (by omega : cb.length = kz + k0 + k1) (by omega : K = 1 + kz + k0 + k1) (by omega : (C1 - 3) + exL cb = RB)
  obtain ⟨w0, hw0⟩ : ∃ v, v = exL ((wb.drop kz).drop k1) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ v, v = exL ((wb.drop kz).drop k0) := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ v, v = exL ((cb.drop kz).drop k1) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ v, v = exL ((cb.drop kz).drop k0) := ⟨_, rfl⟩
  have h2w0 : 2 * w0 ≤ RW := mul2_le_of_mul_le (by omega) (hw0 ▸ hwb_b.1) (by omega)
  have h2b0 : 2 * b0 ≤ RB := mul2_le_of_mul_le (by omega) (hb0 ▸ hcb_b.1) (by omega)
  have hw01 : w0 + w1 ≤ exL (wb.drop kz) := by rw [hw0, hw1]; exact hwb_b.2.2.2.2
  have hb01 : b0 + b1 ≤ exL (cb.drop kz) := by rw [hb0, hb1]; exact hcb_b.2.2.2.2
  have hcb_sp : exL (cb.take kz) + exL (cb.drop kz) = exL cb := by rw [← exL_append, List.take_append_drop]
  have hwb_sp : exL (wb.take kz) + exL (wb.drop kz) = exL wb := by rw [← exL_append, List.take_append_drop]
  have hs01 : s0 + s1 = items.sum + R := by omega
  have h2w1_or : (2 * w1 ≤ RW ∧ 2 * b1 ≤ RB ∧ s0 ≤ s1 + 1 ∧ s1 ≤ s0 + 1) ∨ (w1 = 0 ∧ b1 = 0 ∧ s0 ≤ s1) := by
    rcases hbal with ⟨h2k1, h01, h10⟩ | ⟨hf1K, h01⟩
    · exact Or.inl ⟨mul2_le_of_mul_le (by omega) (hw1 ▸ hwb_b.2.2.1) (by omega),
        mul2_le_of_mul_le (by omega) (hb1 ▸ hcb_b.2.2.1) (by omega), by omega, by omega⟩
    · have hk10 : k1 = 0 := by omega
      have hw10 : w1 = 0 := by
        rw [hw1, List.drop_drop, List.drop_eq_nil_of_le (by rw [hwb_len]; omega)]; simp [exL]
      have hb10 : b1 = 0 := by
        rw [hb1, List.drop_drop, List.drop_eq_nil_of_le (by rw [hcb_len]; omega)]; simp [exL]
      exact Or.inr ⟨hw10, hb10, by omega⟩
  clear hbal hwb_b hcb_b
  cases items with
  | nil =>
    simp only [List.length_nil, List.sum_nil, zero_add] at hRW hs01
    have h1 : w0 + 0 ≤ RW := by clear * - h2w0; omega
    have h2 : w1 + 0 ≤ RW := by clear * - h2w1_or; rcases h2w1_or with h | h <;> omega
    have h3 : b0 ≤ s1 + 0 := by clear * - h2b0 hR hs01 h2w1_or; rcases h2w1_or with h | h <;> omega
    have h4 : b1 ≤ s0 + 0 := by clear * - hR hs01 h2w1_or; rcases h2w1_or with h | h <;> omega
    have h5 : w0 + b0 ≤ s1 + 0 + 0 + 0 := by clear * - h2w0 h2b0 hRW hRB hR hs01 h2w1_or; rcases h2w1_or with h | h <;> omega
    have h6 : w1 + b1 ≤ s0 + 0 + 0 + 0 := by clear * - hRW hRB hR hs01 h2w1_or; rcases h2w1_or with h | h <;> omega
    exact thetaOpp_exec (f2 := at2) (B0 := []) (B1 := []) (B2 := [])
      ha_eq hb_eq hc_eq hd (by omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
      hit_ge2 hRW_def hn1b_def hd_c hf0_b.1 hf1_b.1 hat2_b.1 ⟨hf0_b.2.1, hf0_b.2.2⟩ ⟨hf1_b.2.1, hf1_b.2.2⟩
      ⟨le_rfl, le_of_lt hat2_b.2⟩ hf_sum (Or.inr rfl) (by simp) (by simp) (by simp) (by simp)
      (by rw [← hkz, ← hk1, ← hw0, ← hRW]; simpa using h1)
      (by rw [← hkz, ← hk0, ← hw1, ← hRW]; simpa using h2)
      (by rw [← hkz, ← hk1, ← hb0, ← hs1]; simpa using h3)
      (by rw [← hkz, ← hk0, ← hb1, ← hs0]; simpa using h4)
      (by rw [← hkz, ← hk1, ← hw0, ← hb0, ← hs1]; simpa using h5)
      (by rw [← hkz, ← hk0, ← hw1, ← hb1, ← hs0]; simpa using h6)
  | cons M tail =>
    have hM2 : 2 ≤ M := hit_ge2 M List.mem_cons_self
    have hMT_b : ∀ x ∈ M :: tail, 2 ≤ x ∧ x ≤ M := fun x hx => ⟨hit_ge2 x hx, list_head_ge_all hit_pw x hx⟩
    have hcb_geM : ∀ y ∈ cb, M ≤ y := fun y hy => hcb_ge_it y hy M List.mem_cons_self
    have hC1_geM : M ≤ C1 := by
      rcases List.exists_cons_of_ne_nil (l := cb) (by intro h; rw [h] at hcb_len; simp at hcb_len; omega) with ⟨y0, _, hy0⟩
      exact le_trans (hcb_geM y0 (by rw [hy0]; simp)) (hcb_le y0 (by rw [hy0]; simp))
    have htk_ge : kz * (M - 2) ≤ exL (cb.take kz) := by
      have h1 := exL_ge_mul_of_ge (m := M) (cb.take kz) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
      rwa [List.length_take_of_le (by omega)] at h1
    obtain ⟨RB0, hRB0⟩ : ∃ v, v = RB - b0 := ⟨_, rfl⟩
    obtain ⟨RB1, hRB1⟩ : ∃ v, v = RB - b1 := ⟨_, rfl⟩
    obtain ⟨RB01, hRB01⟩ : ∃ v, v = RB - b0 - b1 := ⟨_, rfl⟩
    obtain ⟨C0, hC0⟩ : ∃ v, v = R - b0 := ⟨_, rfl⟩
    obtain ⟨C1_, hC1_⟩ : ∃ v, v = R - b1 := ⟨_, rfl⟩
    obtain ⟨K0, hK0⟩ : ∃ v, v = RW - w0 := ⟨_, rfl⟩
    obtain ⟨K1, hK1⟩ : ∃ v, v = RW - w1 := ⟨_, rfl⟩
    obtain ⟨S0, hS0⟩ : ∃ v, v = RW + RB - w0 - b0 := ⟨_, rfl⟩
    obtain ⟨S1, hS1⟩ : ∃ v, v = RW + RB - w1 - b1 := ⟨_, rfl⟩
    have hRB01_ge : (C1 - 3) + (M - 2) ≤ RB01 := by
      have h1 : 1 * (M - 2) ≤ kz * (M - 2) := Nat.mul_le_mul_right (M - 2) hkz_pos
      clear * - h1 htk_ge hcb_sp hb01 hRB hRB01; omega
    have hlast_R01 : ∀ hne : (M :: tail) ≠ [], (M :: tail).getLast hne ≤ RB01 + n1c + 1 := by
      clear h2w1_or h2w0 h2b0 hw01 hwb_sp hs01 hwb_len hwb_pw hwb_ge2 hwb_le hRW_def hn1b_def hd_c
        hf0_b hf1_b hat2_b hf_sum h2k0 hw0 hw1 hK0 hK1 hS0 hS1 hC0 hC1_ hRB0 hRB1
      intro hne
      have hxl := hMT_b _ (List.getLast_mem hne)
      by_cases hM4 : 4 ≤ M
      · clear * - hxl hM4 hRB01_ge hC1_geM; omega
      · by_cases hM3 : M = 3
        · by_cases hxl2 : (M :: tail).getLast hne = 2
          · clear * - hxl2 hM3 hRB01_ge; omega
          · -- x_last = 3, M = 3 => every element of M::tail is 3, and every element of C1::cb is >= 3!
            by_cases hn1 : 1 ≤ n1c ∨ 4 ≤ C1
            · clear * - hxl hM3 hn1 hRB01_ge; omega
            · exfalso
              have hC1_3 : C1 = 3 := by clear * - hC1 hn1; omega
              have hn0 : n1c = 0 := by clear * - hn1; omega
              have hc_ne : c ≠ 0 := by rw [hc_eq]; exact Multiset.cons_ne_zero
              rcases exists_ne_of_gcd_one hgcd_c hc_ne (by decide : 2 ≤ 3) with ⟨y, hyc, hyne⟩
              rw [hc_eq, hC1_3, hn0, Multiset.replicate_zero, add_zero] at hyc
              simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe] at hyc
              rcases hyc with rfl | hcbm | hitm
              · exact hyne rfl
              · have := hcb_geM y hcbm; have := hcb_le y hcbm; omega
              · have hsp := (List.dropLast_append_getLast hne).symm
                have hpw' := hsp ▸ hit_pw
                have hge_last : (M :: tail).getLast hne ≤ y := by
                  have hm : y ∈ (M :: tail).dropLast ∨ y = (M :: tail).getLast hne := by rw [hsp] at hitm; simp at hitm; exact hitm
                  rcases hm with hdl | rfl
                  · exact (List.pairwise_append.mp hpw').2.2 y hdl _ List.mem_cons_self
                  · exact le_rfl
                have := (hMT_b y hitm).2; omega
        · -- M = 2, x_last = 2! Need 1 <= RB01 + n1c!
          have hM2' : M = 2 := by clear * - hM2 hM4 hM3; omega
          by_cases hpos : 1 ≤ (C1 - 3) + n1c + exL (cb.take kz)
          · clear * - hxl hM2' hpos hcb_sp hb01 hRB hRB01; omega
          · -- C1 = 3, n1c = 0, exL(cb.take kz) = 0 => cb[0] = 2 => exL cb = 0 => R = 0, contradicting hR_pos!
            have hcb_tk0 : exL (cb.take kz) = 0 := by clear * - hpos; omega
            have hcb_all2 : exL cb = 0 := by
              have hne_tk : cb.take kz ≠ [] := by
                intro h; have := congrArg List.length h; rw [List.length_take_of_le (by clear * - hcb_len hlen_k; omega)] at this; simp at this; omega
              rcases List.exists_cons_of_ne_nil hne_tk with ⟨y0, yt, hyt⟩
              have hy0_2 : y0 = 2 := by
                have := hcb_ge2 y0 (List.mem_of_mem_take (by rw [hyt]; simp))
                rw [hyt] at hcb_tk0; simp [exL] at hcb_tk0; omega
              have hcb_le2 : ∀ z ∈ cb.drop kz, z ≤ 2 := fun z hz =>
                hy0_2 ▸ list_take_drop_ge hcb_pw kz y0 (by rw [hyt]; simp) z hz
              have hdrop0 : exL (cb.drop kz) = 0 := by
                have : ∀ (A : List ℕ), (∀ z ∈ A, z ≤ 2) → exL A = 0 := fun A hA => by
                  induction A with | nil => simp [exL] | cons u s ihs =>
                    have := hA u List.mem_cons_self; have := ihs (fun v hv => hA v (List.mem_cons_of_mem u hv))
                    simp only [exL, List.map_cons, List.sum_cons] at *; omega
                exact this _ hcb_le2
              clear * - hcb_tk0 hdrop0 hcb_sp; omega
            clear * - hpos hcb_all2 hR_pos; omega
    have h2K0 : (M :: tail).length ≤ 2 * K0 := by clear * - hRW hK0 h2w0; omega
    have hT0 := sum_le_two_take hit_pw h2K0
    have hT0s := sum_sub_len_le_two_take hit_pw hit_ge2 h2K0
    have hT0_ge := sum_take_ge_len_mul2 hit_ge2 K0
    have htsl : (M :: tail).length ≤ (M :: tail).sum := by have := exL_sum_add (M :: tail) hit_ge2; omega
    have h0C : s0 ≤ C0 + ((M :: tail).take K0).sum := by
      clear * - hs01 hT0 h2b0 hC0 hR h2w1_or; rcases h2w1_or with h | h <;> omega
    have h0S : s0 + min K0 (M :: tail).length ≤ S0 + ((M :: tail).take K0).sum := by
      clear * - hs01 hT0s hT0_ge htsl h2w0 h2b0 hS0 hRW hR h2w1_or; rcases h2w1_or with h | h <;> omega
    have h1C : s1 ≤ C1_ + ((M :: tail).take K1).sum := by
      rcases h2w1_or with ⟨h2w1, h2b1, h01, h10⟩ | ⟨hw10, hb10, h01⟩
      · have hT1 := sum_le_two_take hit_pw (k := K1) (by clear * - hRW hK1 h2w1; omega)
        clear * - hs01 hT1 h2b1 hC1_ hR h10; omega
      · rw [List.take_of_length_le (by clear * - hRW hK1 hw10; omega)]
        clear * - hs01 hC1_ hb10 hR; omega
    have h1S : s1 + min K1 (M :: tail).length ≤ S1 + ((M :: tail).take K1).sum := by
      rcases h2w1_or with ⟨h2w1, h2b1, h01, h10⟩ | ⟨hw10, hb10, h01⟩
      · have h2K1 : (M :: tail).length ≤ 2 * K1 := by clear * - hRW hK1 h2w1; omega
        have hT1s := sum_sub_len_le_two_take hit_pw hit_ge2 h2K1
        have hT1_ge := sum_take_ge_len_mul2 hit_ge2 K1
        clear * - hs01 hT1s hT1_ge htsl h2w1 h2b1 hS1 hRW hR h10; omega
      · rw [List.take_of_length_le (by clear * - hRW hK1 hw10; omega),
          Nat.min_eq_right (by clear * - hRW hK1 hw10; omega)]
        clear * - hs01 hS1 hw10 hb10 hRW hR; omega
    clear h2w1_or h2w0 h2b0 h2K0 hT0 hT0s hT0_ge htsl
    have hw01_le : w0 + w1 ≤ RW := by clear * - hw01 hwb_sp hRW_def hRW; omega
    have hb01_le : b0 + b1 ≤ RB := by clear * - hb01 hcb_sp hRB; omega
    rcases pack2_inv_ok (R := R) (M := M) (RB0 := RB0) (RB1 := RB1) (RB01 := RB01) (C0 := C0) (C1 := C1_)
        (by clear * - hC0; omega) (by clear * - hC1_; omega) (M :: tail) s0 s1 K0 K1 S0 S1 hit_pw hMT_b hs01
        (by clear * - hRW hK0 hK1 hw01_le; omega)
        (fun hne => by have := hlast_R01 hne; clear * - this hC0 hC1_ hRB01 hR hb01_le; omega)
        (by clear * - hRB01_ge hC0 hC1_ hRB01 hR hb01_le; omega)
        (by clear * - hS0 hS1 hRW hR hRB01 hw01_le hb01_le; omega)
        (by clear * - hS0 hK0 hRB0 hw01_le hb01_le; omega)
        (by clear * - hS1 hK1 hRB1 hw01_le hb01_le; omega)
        (by clear * - hC0 hS1 hK1 hRB01 hR hw01_le hb01_le; omega)
        (by clear * - hC1_ hS0 hK0 hRB01 hR hw01_le hb01_le; omega)
        (Or.inl (by clear * - hRB01_ge; omega))
        (fun hne => by have := hMT_b _ (List.getLast_mem hne); clear * - this hRB01_ge; omega)
        (fun hne => by have := hlast_R01 hne; clear * - this hC0 hRB01 hR hb01_le; omega)
        (by clear * - hRB01_ge hC0 hRB01 hR hb01_le; omega)
        (fun hne => by have := hlast_R01 hne; clear * - this hC1_ hRB01 hR hb01_le; omega)
        (by clear * - hRB01_ge hC1_ hRB01 hR hb01_le; omega)
        (fun hne => by have := hMT_b _ (List.getLast_mem hne); clear * - this hRB01_ge hRB0 hRB01 hb01_le; omega)
        (by clear * - hRB01_ge hRB0 hRB01 hb01_le; omega)
        (fun hne => by have := hMT_b _ (List.getLast_mem hne); clear * - this hRB01_ge hRB1 hRB01 hb01_le; omega)
        (by clear * - hRB01_ge hRB1 hRB01 hb01_le; omega)
        (fun hne => by have := hlast_R01 hne; clear * - this hRB01 hR hb01_le; omega)
        (by clear * - hRB01_ge hRB01 hR hb01_le; omega)
        h0C h1C h0S h1S with
      ⟨B0, B1, hperm, hb0_s, hb1_s, he0, he1, hk0_b, hk1_b, hs0_b, hs1_b⟩
    have hB_len : B0.length + B1.length = (M :: tail).length := by
      have := congrArg Multiset.card hperm; simpa using this
    have hB_sum : B0.sum + B1.sum = (M :: tail).sum := by
      have := congrArg Multiset.sum hperm; simpa using this
    exact thetaOpp_exec (f2 := at2) (B0 := B0) (B1 := B1) (B2 := [])
      ha_eq hb_eq hc_eq hd (by clear * - hK; omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
      hit_ge2 hRW_def hn1b_def hd_c hf0_b.1 hf1_b.1 hat2_b.1 ⟨hf0_b.2.1, hf0_b.2.2⟩ ⟨hf1_b.2.1, hf1_b.2.2⟩
      ⟨le_rfl, le_of_lt hat2_b.2⟩ hf_sum (Or.inr rfl)
      (by simpa using hperm) (hs0 ▸ hb0_s) (hs1 ▸ hb1_s) (by simp)
      (by rw [← hkz, ← hk1, ← hw0, ← hRW]; clear * - hk0_b hK0 hw01_le; omega)
      (by rw [← hkz, ← hk0, ← hw1, ← hRW]; clear * - hk1_b hK1 hw01_le; omega)
      (by rw [← hkz, ← hk1, ← hb0, ← hs1]; simp only [Nat.sub_self, List.sum_nil, add_zero]; clear * - he0 hC0 hs01 hB_sum hb0_s hb1_s hR hb01_le; omega)
      (by rw [← hkz, ← hk0, ← hb1, ← hs0]; simp only [Nat.sub_self, List.sum_nil, add_zero]; clear * - he1 hC1_ hs01 hB_sum hb0_s hb1_s hR hb01_le; omega)
      (by rw [← hkz, ← hk1, ← hw0, ← hb0, ← hs1]; simp only [Nat.sub_self, List.sum_nil, List.length_nil, add_zero]; clear * - hs0_b hS0 hs01 hB_sum hB_len hb0_s hb1_s hRW hR hw01_le hb01_le; omega)
      (by rw [← hkz, ← hk0, ← hw1, ← hb1, ← hs0]; simp only [Nat.sub_self, List.sum_nil, List.length_nil, add_zero]; clear * - hs1_b hS1 hs01 hB_sum hB_len hb0_s hb1_s hRW hR hw01_le hb01_le; omega)

private lemma branch4c_m2_cb_s2_or {d a1 a2 a3 K n1c C1 N RB f0_0 f1_0 : ℕ}
    {cb : List ℕ}
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (hK : 3 ≤ K) (hC1 : 3 ≤ C1) (hN1 : 1 ≤ N)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hRB : RB = (C1 - 3) + exL cb)
    (hd_c : (2 * K + 1) + 2 * N + ((C1 - 3) + exL cb) + n1c = d)
    (hR_pos : 1 ≤ ((C1 - 3) + exL cb) + n1c)
    (hf0_0 : 1 ≤ f0_0 ∧ f0_0 < K) (hf1_0 : 1 ≤ f1_0 ∧ f1_0 ≤ K) (hf_sum : f0_0 + f1_0 = K + 1)
    (hf1_lt : f1_0 = K → 1 ≤ a3 - K) :
    1 ≤ a3 - K ∨ 1 ≤ RB - (exL (cb.drop (K - f1_0)) + exL (cb.drop (K - f0_0))) + n1c := by
  by_cases hs2 : 1 ≤ a3 - K
  · exact Or.inl hs2
  · right
    have hf1_ltK : f1_0 < K := by
      by_contra hge; exact hs2 (hf1_lt (by clear * - hge hf1_0; omega))
    by_contra h0
    have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0_0) (k1 := K - f1_0)
      (by clear * - hcb_len hf0_0 hf1_0 hf_sum hK; omega)
      (by clear * - hf0_0 hf1_0 hf_sum hK; omega : K = 1 + 0 + (K - f0_0) + (K - f1_0))
      (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
    have hb01 := hcb_b.2.2.2.2; simp only [List.drop_zero] at hb01
    clear hcb_b
    have hC1_3 : C1 = 3 := by clear * - h0 hb01 hRB hC1; omega
    have hn1c0 : n1c = 0 := by clear * - h0 hb01 hRB; omega
    have hRB_pos : 1 ≤ RB := by clear * - hR_pos hRB hn1c0; omega
    have hcb_ex : exL (cb.drop (K - f1_0)) + exL (cb.drop (K - f0_0)) = exL cb := by clear * - h0 hb01 hRB hC1_3 hn1c0; omega
    have hcb_le3 : ∀ y ∈ cb, y ≤ 3 := fun y hy => hC1_3 ▸ hcb_le y hy
    obtain ⟨kA, hkA⟩ : ∃ v, v = min (K - f1_0) (K - f0_0) := ⟨_, rfl⟩
    obtain ⟨kB, hkB⟩ : ∃ v, v = max (K - f1_0) (K - f0_0) := ⟨_, rfl⟩
    have hkAB_pos : 1 ≤ kA ∧ kA ≤ kB ∧ kA + kB = K - 1 := by clear * - hkA hkB hf0_0 hf1_0 hf1_ltK hf_sum hK; omega
    have hcb_exAB : exL (cb.drop kA) + exL (cb.drop kB) = exL cb := by
      rcases le_total (K - f1_0) (K - f0_0) with hle | hle
      · rw [hkA, hkB, Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hcb_ex
      · rw [hkA, hkB, Nat.min_eq_right hle, Nat.max_eq_left hle, Nat.add_comm]; exact hcb_ex
    have hcb_tk_eq : exL (cb.take kA) = exL (cb.drop kB) := by
      have hsp : exL (cb.take kA) + exL (cb.drop kA) = exL cb := by rw [← exL_append, List.take_append_drop]
      clear * - hsp hcb_exAB; omega
    have hcb_ge3 : ∀ y ∈ cb, 3 ≤ y := by
      intro y hy
      have hne_cb : cb ≠ [] := List.ne_nil_of_mem hy
      have hlast_ge3 : 3 ≤ cb.getLast hne_cb := by
        by_contra hlt2
        have hlast2 : cb.getLast hne_cb = 2 := by have := hcb_ge2 _ (List.getLast_mem hne_cb); omega
        have hhead3 : cb.head hne_cb = 3 := by
          by_contra hne3
          have hhd2 : cb.head hne_cb ≤ 2 := by have := hcb_le3 _ (List.head_mem hne_cb); omega
          have hall2 : ∀ z ∈ cb, z ≤ 2 := fun z hz => by
            cases cb with | nil => exact absurd rfl hne_cb | cons u s =>
              have := list_head_ge_all hcb_pw z hz; simp at hhd2; omega
          have hex0 : exL cb = 0 := by
            have : ∀ A : List ℕ, (∀ z ∈ A, z ≤ 2) → exL A = 0 := fun A hA => by
              induction A with | nil => simp [exL] | cons u s ih =>
                have := hA u List.mem_cons_self; have := ih (fun v hv => hA v (List.mem_cons_of_mem u hv))
                simp only [exL, List.map_cons, List.sum_cons] at *; omega
            exact this cb hall2
          clear * - hex0 hRB hC1_3 hRB_pos; omega
        have htk_gt : exL (cb.drop kB) < exL (cb.take kA) := by
          have hdl : (cb.drop kB).length = kA := by rw [List.length_drop, hcb_len]; clear * - hkAB_pos; omega
          have htl : (cb.take kA).length = kA := List.length_take_of_le (by clear * - hcb_len hkAB_pos; omega)
          have hne_d : cb.drop kB ≠ [] := by intro h; rw [h] at hdl; simp at hdl; clear * - hdl hkAB_pos; omega
          have hne_t : cb.take kA ≠ [] := by intro h; rw [h] at htl; simp at htl; clear * - htl hkAB_pos; omega
          have hsp_d := (List.dropLast_append_getLast hne_d).symm
          have hgl : (cb.drop kB).getLast hne_d = 2 := by rw [List.getLast_drop hne_d]; exact hlast2
          rw [hgl] at hsp_d
          rcases List.exists_cons_of_ne_nil hne_t with ⟨ht0, htt, hteq⟩
          have hht0 : ht0 = 3 := by
            have : ht0 = cb.head hne_cb := by
              cases cb with | nil => exact absurd rfl hne_cb | cons u s =>
                cases hk : kA with | zero => rw [hk] at hteq; simp at hteq | succ m =>
                  rw [hk] at hteq; simp at hteq; exact hteq.1.symm
            rw [this]; exact hhead3
          have hge_tl : ∀ x ∈ htt, ∀ y ∈ (cb.drop kB).dropLast, y ≤ x := fun x hx y hy => by
            have hx' : x ∈ cb.take kA := by rw [hteq]; exact List.mem_cons_of_mem _ hx
            have hy' : y ∈ cb.drop kA := by
              have hy0 : y ∈ cb.drop kB := by rw [hsp_d]; exact List.mem_append_left _ hy
              have hsub : cb.drop kB = (cb.drop kA).drop (kB - kA) := by
                rw [List.drop_drop, Nat.add_sub_cancel' hkAB_pos.2.1]
              rw [hsub] at hy0; exact List.mem_of_mem_drop hy0
            exact list_take_drop_ge hcb_pw kA x hx' y hy'
          have hge_ex : exL ((cb.drop kB).dropLast) ≤ exL htt := by
            have hlen1 : htt.length = kA - 1 := by have := congrArg List.length hteq; rw [htl] at this; simp at this; omega
            have hlen2 : ((cb.drop kB).dropLast).length = kA - 1 := by rw [List.length_dropLast, hdl]
            exact sum_ge_of_pairwise_ge (fun a ha b hb => by
              rcases List.mem_map.mp ha with ⟨x, hx, rfl⟩
              rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
              have := hge_tl x hx y hy; omega) (by simp only [List.length_map, hlen1, hlen2, le_rfl])
          rw [hteq, hsp_d, exL_append, hht0]
          simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge_ex ⊢; omega
        clear * - htk_gt hcb_tk_eq; omega
      have hsp := (List.dropLast_append_getLast hne_cb).symm
      have hpw' := hsp ▸ hcb_pw
      have hm : y ∈ cb.dropLast ∨ y = cb.getLast hne_cb := by rw [hsp] at hy; simp at hy; exact hy
      rcases hm with hdl | rfl
      · exact le_trans hlast_ge3 ((List.pairwise_append.mp hpw').2.2 y hdl _ List.mem_cons_self)
      · exact hlast_ge3
    have hRB_ge : K - 1 ≤ RB := by
      have h1 := exL_ge_mul_of_ge (m := 3) cb hcb_ge3; rw [hcb_len] at h1; clear * - h1 hRB; omega
    clear * - hRB_ge hRB hd_c hsum h12 h23 hs2 hN1 hK; omega

private lemma branch4c_m2_run {d K n1b n1c W1 C1 N RW RB R : ℕ}
    {a b c : Multiset ℕ} {wb cb : List ℕ}
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hRW : RW = N + n1c) (hRB : RB = (C1 - 3) + exL cb) (hR : R = RB + n1c)
    (hRW_def : (W1 - 3) + exL wb = N + n1c)
    (hn1b_def : n1b = N + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + 2 * N + ((C1 - 3) + exL cb) + n1c = d)
    (at0 at1 at2 f0 f1 : ℕ)
    (ha' : a = {at0, at1, at2}) (hd' : at0 + at1 + at2 = d)
    (hf0 : 1 ≤ f0 ∧ f0 ≤ at0 ∧ f0 ≤ K) (hf1 : 1 ≤ f1 ∧ f1 ≤ at1 ∧ f1 ≤ K) (hat2 : K ≤ at2) (hf01 : f0 + f1 = K + 1)
    (hsp : let w0 := exL (wb.drop (K - f1))
      let w1 := exL (wb.drop (K - f0))
      let b0 := exL (cb.drop (K - f1))
      let b1 := exL (cb.drop (K - f0))
      let lo0 := max (((at0 - f0) - (R - b0) + 1) / 2) ((at0 - f0) - (RW + RB - w0 - b0))
      let lo1 := max (((at1 - f1) - (R - b1) + 1) / 2) ((at1 - f1) - (RW + RB - w1 - b1))
      let hi0 := min (RW - w0) ((at0 - f0) / 2)
      let hi1 := min (RW - w1) ((at1 - f1) / 2)
      lo0 ≤ hi0 ∧ lo1 ≤ hi1 ∧ lo0 + lo1 ≤ N ∧ N ≤ hi0 + hi1 + (at2 - K) / 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  dsimp only at hsp
  have hrep_ge2 : ∀ m, ∀ x ∈ List.replicate m 2, 2 ≤ x := fun m x hx => by rw [(List.mem_replicate.mp hx).2]
  have hrep_sum : ∀ m, (List.replicate m 2).sum = 2 * m := fun m => by simp [Nat.mul_comm]
  have hrep_len : ∀ m, (List.replicate m 2).length = m := fun m => List.length_replicate
  rcases split_three_bounds (n1c := N) (e0 := (at0 - f0) / 2) (e1 := (at1 - f1) / 2) (e2 := (at2 - K) / 2)
      hsp.1 hsp.2.1 (min_le_right _ _) (min_le_right _ _) hsp.2.2.1 hsp.2.2.2 with
    ⟨kk0, kk1, kk2, hks, hlo0, hhi0, hlo1, hhi1, hhi2⟩
  clear hsp
  have hhi0_l : kk0 ≤ RW - exL (wb.drop (K - f1)) := le_trans hhi0 (min_le_left _ _)
  have hhi0_r : kk0 ≤ (at0 - f0) / 2 := le_trans hhi0 (min_le_right _ _)
  have hhi1_l : kk1 ≤ RW - exL (wb.drop (K - f0)) := le_trans hhi1 (min_le_left _ _)
  have hhi1_r : kk1 ≤ (at1 - f1) / 2 := le_trans hhi1 (min_le_right _ _)
  have hlo0_l : ((at0 - f0) - (R - exL (cb.drop (K - f1))) + 1) / 2 ≤ kk0 := le_trans (le_max_left _ _) hlo0
  have hlo0_r : (at0 - f0) - (RW + RB - exL (wb.drop (K - f1)) - exL (cb.drop (K - f1))) ≤ kk0 := le_trans (le_max_right _ _) hlo0
  have hlo1_l : ((at1 - f1) - (R - exL (cb.drop (K - f0))) + 1) / 2 ≤ kk1 := le_trans (le_max_left _ _) hlo1
  have hlo1_r : (at1 - f1) - (RW + RB - exL (wb.drop (K - f0)) - exL (cb.drop (K - f0))) ≤ kk1 := le_trans (le_max_right _ _) hlo1
  clear hlo0 hhi0 hlo1 hhi1
  have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
    (by clear * - hwb_len hf0 hf1 hf01 hK; omega)
    (by clear * - hf0 hf1 hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1))
    (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
  have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
    (by clear * - hcb_len hf0 hf1 hf01 hK; omega)
    (by clear * - hf0 hf1 hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1))
    (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
  have hw01 := hwb_b.2.2.2.2; have hb01 := hcb_b.2.2.2.2; simp only [List.drop_zero] at hw01 hb01
  clear hwb_b hcb_b
  have hw0_le : exL (wb.drop (K - f1)) ≤ RW := by clear * - hw01 hRW_def hRW; omega
  have hw1_le : exL (wb.drop (K - f0)) ≤ RW := by clear * - hw01 hRW_def hRW; omega
  have hb0_le : exL (cb.drop (K - f1)) ≤ RB := by clear * - hb01 hRB; omega
  have hb1_le : exL (cb.drop (K - f0)) ≤ RB := by clear * - hb01 hRB; omega
  have hs_sum : (at0 - f0) + (at1 - f1) + (at2 - K) = 2 * N + R := by
    clear * - hd' hd_c hRB hR hf0 hf1 hat2 hf01; omega
  refine thetaOpp_exec (f0 := f0) (f1 := f1) (f2 := K)
    (items := List.replicate N 2) (B0 := List.replicate kk0 2) (B1 := List.replicate kk1 2) (B2 := List.replicate kk2 2)
    ha' hb_eq hc_eq hd' (by clear * - hK; omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
    (hrep_ge2 N) (by rw [hrep_len]; exact hRW_def) (by rw [hrep_sum, hrep_len]; clear * - hn1b_def; omega) (by rw [hrep_sum]; exact hd_c)
    hf0.1 hf1.1 (by clear * - hK; omega) ⟨hf0.2.1, hf0.2.2⟩ ⟨hf1.2.1, hf1.2.2⟩ ⟨hat2, le_rfl⟩ (by clear * - hf01; omega) (Or.inl rfl)
    (by simp only [Multiset.coe_replicate, ← Multiset.replicate_add, hks])
    (by rw [hrep_sum]; clear * - hhi0_r; omega)
    (by rw [hrep_sum]; clear * - hhi1_r; omega)
    (by rw [hrep_sum]; clear * - hhi2; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_len]; clear * - hhi0_l hw0_le hRW; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_len]; clear * - hhi1_l hw1_le hRW; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum]; clear * - hlo0_l hs_sum hks hhi0_r hhi1_r hhi2 hb0_le hR; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum]; clear * - hlo1_l hs_sum hks hhi0_r hhi1_r hhi2 hb1_le hR; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum, hrep_len]; clear * - hlo0_r hs_sum hks hhi0_r hhi1_r hhi2 hw0_le hb0_le hRW hR; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum, hrep_len]; clear * - hlo1_r hs_sum hks hhi0_r hhi1_r hhi2 hw1_le hb1_le hRW hR; omega)

private lemma branch4c_m2_r1_odd {d a1 a2 a3 K n1b n1c W1 C1 N RW RB R q r f0 f1 : ℕ}
    {a b c : Multiset ℕ} {wb cb : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hKle : K ≤ a1 + a2 - 2) (h2a1 : K + 2 ≤ 2 * a1) (ha3K : K ≤ a3)
    (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1) (hN1 : 1 ≤ N)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hRW : RW = N + n1c) (hRB : RB = (C1 - 3) + exL cb) (hR : R = RB + n1c) (hR1 : R = 1)
    (hRW_def : (W1 - 3) + exL wb = N + n1c)
    (hn1b_def : n1b = N + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + 2 * N + ((C1 - 3) + exL cb) + n1c = d)
    (hqr : (a1 + a2) * q + r = K * a1) (hrl : r < a1 + a2)
    (hf0_def : f0 = max 2 (q + 1)) (hf1_def : f1 = K + 1 - f0)
    (hf0_b : 2 ≤ f0 ∧ f0 ≤ a1 ∧ f0 ≤ K - 1) (hf1_b : 2 ≤ f1 ∧ f1 ≤ a2 ∧ f1 ≤ K - 1)
    (hf01 : f0 + f1 = K + 1)
    (hsc0 : (K - 1) * (a1 - f0) < (f0 - 1) * (2 * N + R) + (K - 1))
    (hsc1 : (K - 1) * (a2 - f1) < (f1 - 1) * (2 * N + R) + (K - 1))
    (hm0 : (a1 - f0) % 2 = 1) (hm1 : (a2 - f1) % 2 = 1) (hm2 : (a3 - K) % 2 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hrep_ge2 : ∀ m, ∀ x ∈ List.replicate m 2, 2 ≤ x := fun m x hx => by rw [(List.mem_replicate.mp hx).2]
  have hrep_sum : ∀ m, (List.replicate m 2).sum = 2 * m := fun m => by simp [Nat.mul_comm]
  have hrep_len : ∀ m, (List.replicate m 2).length = m := fun m => List.length_replicate
  have hrun_ex : ∀ (x0 x1 x2 ff0 ff1 kk0 kk1 kk2 : ℕ),
      a = {x0, x1, x2} → x0 + x1 + x2 = d →
      1 ≤ ff0 ∧ ff0 ≤ x0 ∧ ff0 ≤ K → 1 ≤ ff1 ∧ ff1 ≤ x1 ∧ ff1 ≤ K → K ≤ x2 → ff0 + ff1 = K + 1 →
      kk0 + kk1 + kk2 = N →
      2 * kk0 ≤ x0 - ff0 → 2 * kk1 ≤ x1 - ff1 → 2 * kk2 ≤ x2 - K →
      exL (wb.drop (K - ff1)) + kk0 ≤ RW → exL (wb.drop (K - ff0)) + kk1 ≤ RW →
      exL (cb.drop (K - ff1)) ≤ (x1 - ff1 - 2 * kk1) + (x2 - K - 2 * kk2) →
      exL (cb.drop (K - ff0)) ≤ (x0 - ff0 - 2 * kk0) + (x2 - K - 2 * kk2) →
      exL (wb.drop (K - ff1)) + exL (cb.drop (K - ff1)) ≤ (x1 - ff1 - 2 * kk1) + kk1 + (x2 - K - 2 * kk2) + kk2 →
      exL (wb.drop (K - ff0)) + exL (cb.drop (K - ff0)) ≤ (x0 - ff0 - 2 * kk0) + kk0 + (x2 - K - 2 * kk2) + kk2 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro x0 x1 x2 ff0 ff1 kk0 kk1 kk2 ha' hd' hff0 hff1 hx2 hff01 hks h0m h1m h2m hk0 hk1 hc0 hc1 hs0 hs1
    refine thetaOpp_exec (f0 := ff0) (f1 := ff1) (f2 := K)
      (items := List.replicate N 2) (B0 := List.replicate kk0 2) (B1 := List.replicate kk1 2) (B2 := List.replicate kk2 2)
      ha' hb_eq hc_eq hd' (by clear * - hK; omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
      (hrep_ge2 N) (by rw [hrep_len]; exact hRW_def) (by rw [hrep_sum, hrep_len]; clear * - hn1b_def; omega) (by rw [hrep_sum]; exact hd_c)
      hff0.1 hff1.1 (by clear * - hK; omega) ⟨hff0.2.1, hff0.2.2⟩ ⟨hff1.2.1, hff1.2.2⟩ ⟨hx2, le_rfl⟩ (by clear * - hff01; omega) (Or.inl rfl)
      (by simp only [Multiset.coe_replicate, ← Multiset.replicate_add, hks])
      (by rw [hrep_sum]; exact h0m) (by rw [hrep_sum]; exact h1m) (by rw [hrep_sum]; exact h2m)
      (by simp only [Nat.sub_self, List.drop_zero, hrep_len]; clear * - hk0 hRW; omega)
      (by simp only [Nat.sub_self, List.drop_zero, hrep_len]; clear * - hk1 hRW; omega)
      (by simp only [Nat.sub_self, List.drop_zero, hrep_sum]; exact hc0)
      (by simp only [Nat.sub_self, List.drop_zero, hrep_sum]; exact hc1)
      (by simp only [Nat.sub_self, List.drop_zero, hrep_sum, hrep_len]; exact hs0)
      (by simp only [Nat.sub_self, List.drop_zero, hrep_sum, hrep_len]; exact hs1)
  have hcb_drop_le : ∀ k, exL (cb.drop k) ≤ RB := fun k => by
    have := exL_drop_le cb k; clear * - this hRB; omega
  have hs_sum : (a1 - f0) + (a2 - f1) + (a3 - K) = 2 * N + 1 := by
    clear * - hsum hd_c hRB hR hR1 hf0_b hf1_b ha3K hf01; omega
  by_cases hA : exL (wb.drop (K - (f1 + 1))) + (a1 - (f0 - 1)) / 2 ≤ RW ∧
      exL (wb.drop (K - (f0 - 1))) + (a2 - (f1 + 1)) / 2 ≤ RW
  · have hcA0 := hcb_drop_le (K - (f1 + 1))
    have hcA1 := hcb_drop_le (K - (f0 - 1))
    exact hrun_ex a1 a2 a3 (f0 - 1) (f1 + 1) ((a1 - (f0 - 1)) / 2) ((a2 - (f1 + 1)) / 2) ((a3 - K) / 2)
      ha_eq hsum
      ⟨by clear * - hf0_b; omega, by clear * - hf0_b; omega, by clear * - hf0_b; omega⟩
      ⟨by clear * - hf1_b; omega, by clear * - hf1_b hm1; omega, by clear * - hf1_b; omega⟩
      ha3K (by clear * - hf0_b hf1_b hf01; omega)
      (by clear * - hs_sum hm0 hm1 hm2 hf0_b hf1_b; omega)
      (by omega) (by omega) (by omega) hA.1 hA.2
      (by clear * - hcA0 hm1 hm2 hf1_b hR hR1; omega)
      (by clear * - hcA1 hm0 hm2 hf0_b hR hR1; omega)
      (by clear * - hA hcA0 hs_sum hm0 hm1 hm2 hf0_b hf1_b hRW hR hR1; omega)
      (by clear * - hA hcA1 hs_sum hm0 hm1 hm2 hf0_b hf1_b hRW hR hR1; omega)
  · by_cases hB : exL (wb.drop (K - (f1 - 1))) + (a1 - (f0 + 1)) / 2 ≤ RW ∧
        exL (wb.drop (K - (f0 + 1))) + (a2 - (f1 - 1)) / 2 ≤ RW
    · have hcB0 := hcb_drop_le (K - (f1 - 1))
      have hcB1 := hcb_drop_le (K - (f0 + 1))
      exact hrun_ex a1 a2 a3 (f0 + 1) (f1 - 1) ((a1 - (f0 + 1)) / 2) ((a2 - (f1 - 1)) / 2) ((a3 - K) / 2)
        ha_eq hsum
        ⟨by clear * - hf0_b; omega, by clear * - hf0_b hm0; omega, by clear * - hf0_b; omega⟩
        ⟨by clear * - hf1_b; omega, by clear * - hf1_b; omega, by clear * - hf1_b; omega⟩
        ha3K (by clear * - hf0_b hf1_b hf01; omega)
        (by clear * - hs_sum hm0 hm1 hm2 hf0_b hf1_b; omega)
        (by omega) (by omega) (by omega) hB.1 hB.2
        (by clear * - hcB0 hm1 hm2 hf1_b hR hR1; omega)
        (by clear * - hcB1 hm0 hm2 hf0_b hR hR1; omega)
        (by clear * - hB hcB0 hs_sum hm0 hm1 hm2 hf0_b hf1_b hRW hR hR1; omega)
        (by clear * - hB hcB1 hs_sum hm0 hm1 hm2 hf0_b hf1_b hRW hR hR1; omega)
    · -- Neither Config A nor Config B works => prove Config C: (a1, a3, a2) with (f0, f1)!
      have hwbC := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
        (by clear * - hwb_len hf0_b hf1_b hf01 hK; omega)
        (by clear * - hf0_b hf1_b hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1))
        (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
      have hcbC := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
        (by clear * - hcb_len hf0_b hf1_b hf01 hK; omega)
        (by clear * - hf0_b hf1_b hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1))
        (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
      have hw0C_1 := hwbC.1; have hw1C_1 := hwbC.2.2.1; have hw1C_2 := hwbC.2.2.2.1
      have hb0C_1 := hcbC.1
      simp only [List.drop_zero] at hw0C_1 hw1C_1 hw1C_2 hb0C_1
      clear hwbC hcbC
      have hb0C_0 : exL (cb.drop (K - f1)) = 0 := by
        have hlt : (K - 1) * exL (cb.drop (K - f1)) < K - 1 := by
          have : (K - f0) * RB ≤ (K - 2) * 1 := Nat.mul_le_mul (by clear * - hf0_b; omega) (by clear * - hR hR1; omega)
          clear * - hb0C_1 this hK; omega
        by_contra hne
        have hge : (K - 1) * 1 ≤ (K - 1) * exL (cb.drop (K - f1)) := Nat.mul_le_mul_left _ (by omega)
        clear * - hge hlt; omega
      have hw0C_ok : exL (wb.drop (K - f1)) + (a1 - f0) / 2 ≤ N := by
        have h1 : (K - 1) * (2 * exL (wb.drop (K - f1))) ≤ (K - f0) * (2 * RW) := by
          have := Nat.mul_le_mul_left 2 hw0C_1; ring_nf at this ⊢; omega
        have h2 : (f0 - 1) * (2 * N + 1) ≤ (f0 - 1) * (2 * RW) + (f0 - 1) := by
          have : 2 * N + 1 ≤ 2 * RW + 1 := by clear * - hRW; omega
          have := Nat.mul_le_mul_left (f0 - 1) this; rw [Nat.mul_add, mul_one] at this; exact this
        have h3 : (K - f0) * (2 * RW) + (f0 - 1) * (2 * RW) = (K - 1) * (2 * RW) := by
          rw [← Nat.add_mul]; congr 1; clear * - hf0_b hK; omega
        have h4 : (K - 1) * (2 * exL (wb.drop (K - f1)) + (a1 - f0)) < (K - 1) * (2 * RW + 2) := by
          rw [Nat.mul_add, Nat.mul_add]; rw [hR1] at hsc0
          clear * - hsc0 h1 h2 h3 hf0_b hK; omega
        have h5 : 2 * exL (wb.drop (K - f1)) + (a1 - f0) ≤ 2 * RW + 1 :=
          Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h4)
        -- If n1c = 0: RW = N, a1 - f0 odd => done; if n1c = 1: (f0-1)*(2*N+1) + (K-f0)*2*(N+1) = (K-1)*2*N + 2*(K-f0) + (f0-1) = (K-1)*2*N + (K-1) + (K-f0)!
        by_cases hn0 : n1c = 0
        · clear * - h5 hm0 hRW hn0; omega
        · have hn1 : n1c = 1 := by clear * - hn0 hR hR1; omega
          have h2' : (K - f0) * (2 * RW) + (f0 - 1) * (2 * N + 1) = (K - 1) * (2 * N) + 2 * (K - f0) + (f0 - 1) := by
            have h2a : 2 * RW = 2 * N + 2 := by clear * - hRW hn1; omega
            rw [h2a, Nat.mul_add, Nat.mul_add, mul_one]
            have h2b : (K - f0) * (2 * N) + (f0 - 1) * (2 * N) = (K - 1) * (2 * N) := by
              rw [← Nat.add_mul]; congr 1; clear * - hf0_b hK; omega
            clear * - h2b; omega
          have h4' : (K - 1) * (2 * exL (wb.drop (K - f1)) + (a1 - f0)) < (K - 1) * (2 * N + 3) := by
            have h4a : (K - 1) * (2 * N + 3) = (K - 1) * (2 * N) + 3 * (K - 1) := by ring
            rw [Nat.mul_add, h4a]; rw [hR1] at hsc0
            clear * - hsc0 h1 h2' hf0_b hK; omega
          have h5' : 2 * exL (wb.drop (K - f1)) + (a1 - f0) ≤ 2 * N + 2 :=
            Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h4')
          clear * - h5' hm0; omega
      have hw1C_ok_base : 2 * exL (wb.drop (K - f0)) + (a2 - f1) ≤ 2 * RW + 1 := by
        have h1 : (K - 1) * (2 * exL (wb.drop (K - f0))) ≤ (K - f1) * (2 * RW) := by
          have := Nat.mul_le_mul_left 2 hw1C_1; ring_nf at this ⊢; omega
        have h2 : (f1 - 1) * (2 * N + 1) ≤ (f1 - 1) * (2 * RW) + (f1 - 1) := by
          have : 2 * N + 1 ≤ 2 * RW + 1 := by clear * - hRW; omega
          have := Nat.mul_le_mul_left (f1 - 1) this; rw [Nat.mul_add, mul_one] at this; exact this
        have h3 : (K - f1) * (2 * RW) + (f1 - 1) * (2 * RW) = (K - 1) * (2 * RW) := by
          rw [← Nat.add_mul]; congr 1; clear * - hf1_b hK; omega
        have h4 : (K - 1) * (2 * exL (wb.drop (K - f0)) + (a2 - f1)) < (K - 1) * (2 * RW + 2) := by
          rw [Nat.mul_add, Nat.mul_add]; rw [hR1] at hsc1
          clear * - hsc1 h1 h2 h3 hf1_b hK; omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h4)
      have hA1_ok : exL (wb.drop (K - (f0 - 1))) + (a2 - (f1 + 1)) / 2 ≤ RW := by
        have hle : exL (wb.drop (K - (f0 - 1))) ≤ exL (wb.drop (K - f0)) := by
          have hsub : wb.drop (K - (f0 - 1)) = (wb.drop (K - f0)).drop 1 := by
            rw [List.drop_drop]; congr 1; clear * - hf0_b hK; omega
          rw [hsub]; exact exL_drop_le _ 1
        clear * - hle hw1C_ok_base hm1 hf1_b; omega
      have hB0_ok : exL (wb.drop (K - (f1 - 1))) + (a1 - (f0 + 1)) / 2 ≤ RW := by
        have hle : exL (wb.drop (K - (f1 - 1))) ≤ exL (wb.drop (K - f1)) := by
          have hsub : wb.drop (K - (f1 - 1)) = (wb.drop (K - f1)).drop 1 := by
            rw [List.drop_drop]; congr 1; clear * - hf1_b hK; omega
          rw [hsub]; exact exL_drop_le _ 1
        clear * - hle hw0C_ok hm0 hf0_b hRW; omega
      have hfailA : 2 * RW + 2 ≤ 2 * exL (wb.drop (K - (f1 + 1))) + (a1 - (f0 - 1)) := by
        clear * - hA hA1_ok hm0 hf0_b; omega
      have hfailB : 2 * RW + 2 ≤ 2 * exL (wb.drop (K - (f0 + 1))) + (a2 - (f1 - 1)) := by
        clear * - hB hB0_ok hm1 hf1_b; omega
      have hwbA := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - (f0 - 1)) (k1 := K - (f1 + 1))
        (by clear * - hwb_len hf0_b hf1_b hf01 hK; omega)
        (by clear * - hf0_b hf1_b hf01 hK; omega : K = 1 + 0 + (K - (f0 - 1)) + (K - (f1 + 1)))
        (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
      have hwbB := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - (f0 + 1)) (k1 := K - (f1 - 1))
        (by clear * - hwb_len hf0_b hf1_b hf01 hK; omega)
        (by clear * - hf0_b hf1_b hf01 hK; omega : K = 1 + 0 + (K - (f0 + 1)) + (K - (f1 - 1)))
        (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
      have hw0A_1 := hwbA.1; have hw0A_2 := hwbA.2.1
      have hw1B_1 := hwbB.2.2.1; have hw1B_2 := hwbB.2.2.2.1
      simp only [List.drop_zero] at hw0A_1 hw0A_2 hw1B_1 hw1B_2
      clear hwbA hwbB
      have hq_pos : 1 ≤ q := by
        by_contra hq0'
        have hq0 : q = 0 := by omega
        have hf0_2 : f0 = 2 := by clear * - hf0_def hq0; omega
        have hKa1 : K * a1 < a1 + a2 := by rw [hq0, mul_zero, zero_add] at hqr; clear * - hqr hrl; omega
        have ha12_le : a1 + a2 ≤ K + 2 * RW + 1 := by clear * - hs_sum hf0_b hf1_b hf01 hm2 hRW; omega
        have h1 : K * (a1 - 1) + K = K * a1 := by
          calc K * (a1 - 1) + K = K * (a1 - 1) + K * 1 := by rw [mul_one]
            _ = K * ((a1 - 1) + 1) := by rw [← Nat.mul_add]
            _ = K * a1 := by congr 1; clear * - ha1; omega
        have hf0m : f0 - 1 = 1 := by clear * - hf0_2; omega
        have h2 : K * (2 * exL (wb.drop (K - (f1 + 1)))) ≤ 2 * (K - 1) * (RW + 1) := by
          have := Nat.mul_le_mul_left 2 hw0A_2; rw [hf0m] at this; ring_nf at this ⊢; omega
        have h3 : K * (2 * RW + 2) ≤ K * (2 * exL (wb.drop (K - (f1 + 1))) + (a1 - 1)) := by
          have := Nat.mul_le_mul_left K hfailA; rw [hf0m] at this; exact this
        rw [Nat.mul_add K (2 * exL (wb.drop (K - (f1 + 1))))] at h3
        have h4 : 2 * (K - 1) * (RW + 1) + (2 * RW + 1) < K * (2 * RW + 2) := by
          have : 2 * (K - 1) * (RW + 1) + 2 * (RW + 1) = K * (2 * RW + 2) := by
            calc _ = (2 * (K - 1) + 2) * (RW + 1) := by rw [← Nat.add_mul]
              _ = (2 * K) * (RW + 1) := by congr 1; clear * - hK; omega
              _ = K * (2 * RW + 2) := by ring
          clear * - this; omega
        clear * - h1 h2 h3 h4 hKa1 ha12_le; omega
      have hf0_q : f0 = q + 1 := by clear * - hf0_def hq_pos; omega
      have hf0m : f0 - 1 = q := by clear * - hf0_q; omega
      have hf1_q : f1 = K - q := by clear * - hf1_def hf0_q hf0_b; omega
      have ha12_eq : a1 + a2 = K + (2 * N + 2 - (a3 - K)) := by
        clear * - hs_sum hf0_b hf1_b hf01 ha3K; omega
      have hfailA_r : q * (2 * n1c + (a3 - K)) ≤ r := by
        have h1 : K * (a1 - q) = q * (2 * N + 2 - (a3 - K)) + r := by
          have h1a : (a1 + a2) * q = q * K + q * (2 * N + 2 - (a3 - K)) := by rw [ha12_eq]; ring
          have h1b : K * (a1 - q) + K * q = K * a1 := by rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hf0_b hf0_q; omega)]
          have h1c : q * K = K * q := Nat.mul_comm _ _
          clear * - h1a h1b h1c hqr; omega
        have h2 : K * (2 * exL (wb.drop (K - (f1 + 1)))) ≤ 2 * (K - q) * (RW + 1) := by
          have := Nat.mul_le_mul_left 2 hw0A_2; rw [hf0m] at this; ring_nf at this ⊢; omega
        have h3 : K * (2 * RW + 2) ≤ K * (2 * exL (wb.drop (K - (f1 + 1))) + (a1 - q)) := by
          have := Nat.mul_le_mul_left K hfailA; rw [hf0m] at this; exact this
        rw [Nat.mul_add K (2 * exL (wb.drop (K - (f1 + 1))))] at h3
        have h4 : 2 * (K - q) * (RW + 1) + q * (2 * RW + 2) = K * (2 * RW + 2) := by
          have : 2 * (K - q) * (RW + 1) = (K - q) * (2 * RW + 2) := by ring
          rw [this, ← Nat.add_mul, Nat.sub_add_cancel (by clear * - hf0_b hf0_q; omega)]
        have h5 : q * (2 * N + 2 - (a3 - K)) + q * (2 * n1c + (a3 - K)) = q * (2 * RW + 2) := by
          rw [← Nat.mul_add]; congr 1; clear * - hRW hs_sum hf0_b hf1_b hf01 ha3K hm2; omega
        clear * - h1 h2 h3 h4 h5; omega
      have hfailB_r : (K - q - 1) * (2 * n1c + (a3 - K)) ≤ (a1 + a2) - r := by
        have h1 : K * (a2 - (K - q - 1)) = (K - q - 1) * (2 * N + 2 - (a3 - K)) + ((a1 + a2) - r) := by
          have h1a : (K - q) * (a1 + a2) + q * (a1 + a2) = K * (a1 + a2) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by clear * - hf0_b hf0_q; omega)]
          have h1b : (K - q) * (a1 + a2) = (K - q - 1) * (a1 + a2) + (a1 + a2) := by
            calc _ = ((K - q - 1) + 1) * (a1 + a2) := by congr 1; clear * - hf1_b hf1_q; omega
              _ = (K - q - 1) * (a1 + a2) + (a1 + a2) := by rw [Nat.add_mul, one_mul]
          have h1c : (K - q - 1) * (a1 + a2) = (K - q - 1) * K + (K - q - 1) * (2 * N + 2 - (a3 - K)) := by rw [ha12_eq]; ring
          have h1d : K * (a1 + a2) = K * a1 + K * a2 := Nat.mul_add _ _ _
          have h1e : K * (a2 - (K - q - 1)) + K * (K - q - 1) = K * a2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hf1_b hf1_q; omega)]
          have h1f : q * (a1 + a2) = (a1 + a2) * q := Nat.mul_comm _ _
          have h1g : (K - q - 1) * K = K * (K - q - 1) := Nat.mul_comm _ _
          clear * - h1a h1b h1c h1d h1e h1f h1g hqr hrl; omega
        have h2 : K * (2 * exL (wb.drop (K - (f0 + 1)))) ≤ 2 * (q + 1) * (RW + 1) := by
          have := Nat.mul_le_mul_left 2 hw1B_2
          have hke : K - (f1 - 1) = q + 1 := by clear * - hf1_q hf1_b; omega
          rw [hke] at this; ring_nf at this ⊢; omega
        have h3 : K * (2 * RW + 2) ≤ K * (2 * exL (wb.drop (K - (f0 + 1))) + (a2 - (K - q - 1))) := by
          have := Nat.mul_le_mul_left K hfailB; rw [hf1_q] at this; exact this
        rw [Nat.mul_add K (2 * exL (wb.drop (K - (f0 + 1))))] at h3
        have h4 : 2 * (q + 1) * (RW + 1) + (K - q - 1) * (2 * RW + 2) = K * (2 * RW + 2) := by
          have : 2 * (q + 1) * (RW + 1) = (q + 1) * (2 * RW + 2) := by ring
          rw [this, ← Nat.add_mul]; congr 1; clear * - hf0_b hf0_q; omega
        have h5 : (K - q - 1) * (2 * N + 2 - (a3 - K)) + (K - q - 1) * (2 * n1c + (a3 - K)) = (K - q - 1) * (2 * RW + 2) := by
          rw [← Nat.mul_add]; congr 1; clear * - hRW hs_sum hf0_b hf1_b hf01 ha3K hm2; omega
        clear * - h1 h2 h3 h4 h5; omega
      have hfail_sum : (K - 1) * (2 * n1c + (a3 - K)) ≤ a1 + a2 := by
        have : q * (2 * n1c + (a3 - K)) + (K - q - 1) * (2 * n1c + (a3 - K)) = (K - 1) * (2 * n1c + (a3 - K)) := by
          rw [← Nat.add_mul]; congr 1; clear * - hf0_b hf0_q; omega
        clear * - this hfailA_r hfailB_r hrl; omega
      have hKs2_le : K * (a3 - K) + 2 * (K - 1) * n1c ≤ K + 2 * N + 2 := by
        have h1 : (K - 1) * (2 * n1c + (a3 - K)) = 2 * (K - 1) * n1c + (K - 1) * (a3 - K) := by ring
        have h2 : (K - 1) * (a3 - K) + (a3 - K) = K * (a3 - K) := by
          calc _ = (K - 1) * (a3 - K) + 1 * (a3 - K) := by rw [one_mul]
            _ = ((K - 1) + 1) * (a3 - K) := by rw [← Nat.add_mul]
            _ = K * (a3 - K) := by congr 1; clear * - hK; omega
        clear * - hfail_sum h1 h2 ha12_eq hs_sum; omega
      have hwAB_sum : 2 * (exL (wb.drop (K - (f1 + 1))) + exL (wb.drop (K - (f0 + 1)))) ≥ 2 * RW + 2 * n1c + (a3 - K) + 1 := by
        clear * - hfailA hfailB hs_sum hf0_b hf1_b hRW; omega
      have hwAB_ub : (K - 1) * (exL (wb.drop (K - (f1 + 1))) + exL (wb.drop (K - (f0 + 1)))) ≤ (K + 1) * RW := by
        rw [Nat.mul_add]
        have : (K - (f0 - 1)) * RW + (K - (f1 - 1)) * RW = (K + 1) * RW := by
          rw [← Nat.add_mul]; congr 1; clear * - hf0_b hf1_b hf01; omega
        clear * - hw0A_1 hw1B_1 this; omega
      have ha2_geK : K ≤ a2 := by
        by_contra hlt
        have h1 : (K - 1) * (2 * n1c + (a3 - K)) ≤ (K - 1) * 2 := by clear * - hfail_sum hlt h12 hK; omega
        have h2 : 2 * n1c + (a3 - K) ≤ 2 := Nat.le_of_mul_le_mul_left h1 (by clear * - hK; omega)
        have hn0 : n1c = 0 := by clear * - h2 hm2; omega
        have hs2_1 : a3 - K = 1 := by clear * - h2 hm2; omega
        have h2N_lt : 2 * N < K - 1 := by clear * - ha12_eq hlt h12 hs2_1; omega
        have h3 : (K - 1) * (exL (wb.drop (K - (f1 + 1))) + exL (wb.drop (K - (f0 + 1)))) < (K - 1) * (RW + 1) := by
          have : (K + 1) * RW = (K - 1) * RW + 2 * RW := by
            calc _ = ((K - 1) + 2) * RW := by congr 1; clear * - hK; omega
              _ = (K - 1) * RW + 2 * RW := by rw [Nat.add_mul]
          rw [Nat.mul_add (K - 1) RW 1, mul_one]; clear * - hwAB_ub this h2N_lt hRW hn0; omega
        have h4 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)
        clear * - h4 hwAB_sum; omega
      have h2q_ltK : 2 * q < K := by
        by_contra hge
        have hq_le : 2 * q ≤ K := by
          have : (a1 + a2) * (2 * q) ≤ (a1 + a2) * K := by
            have h1 : 2 * (K * a1) ≤ K * (a1 + a2) := by
              have := Nat.mul_le_mul_left K (by clear * - h12; omega : 2 * a1 ≤ a1 + a2); ring_nf at this ⊢; omega
            have h2 : (a1 + a2) * (2 * q) = 2 * ((a1 + a2) * q) := by ring
            rw [h2, Nat.mul_comm (a1 + a2) K]; clear * - h1 hqr; omega
          exact Nat.le_of_mul_le_mul_left this (by clear * - ha1; omega)
        have h2q : 2 * q = K := by clear * - hge hq_le; omega
        have ha12 : a1 = a2 := by
          have h1 : (a1 + a2) * (2 * q) ≤ 2 * (K * a1) := by
            have : (a1 + a2) * q ≤ K * a1 := by clear * - hqr; omega
            have := Nat.mul_le_mul_left 2 this; ring_nf at this ⊢; omega
          rw [h2q] at h1
          have h2 : (a1 + a2) * K ≤ (2 * a1) * K := by ring_nf at h1 ⊢; omega
          have := Nat.le_of_mul_le_mul_right h2 (by clear * - hK; omega)
          clear * - this h12; omega
        clear * - ha12 hf0_q hf1_q h2q hm0 hm1; omega
      have hf1_par : f1 % 2 ≠ K % 2 := by
        intro hpar_eq
        by_cases hKodd : K % 2 = 1
        · have h2d : 2 ∣ Nat.gcd a1 (Nat.gcd a2 a3) := by
            have h1 : 2 ∣ a1 := Nat.dvd_of_mod_eq_zero (by clear * - hpar_eq hKodd hf01 hm0; omega)
            have h2 : 2 ∣ a2 := Nat.dvd_of_mod_eq_zero (by clear * - hpar_eq hKodd hm1; omega)
            have h3 : 2 ∣ a3 := Nat.dvd_of_mod_eq_zero (by clear * - hKodd hm2; omega)
            exact Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3)
          rw [hgcd_a] at h2d; exact absurd h2d (by decide)
        · -- K even, f1 even, f0 odd!
          have hKev : K % 2 = 0 := by clear * - hKodd; omega
          have hK4 : 4 ≤ K := by clear * - hK hKev; omega
          have hle2a3 : (K - 1) * (2 * n1c + (a3 - K)) ≤ 2 * K + 2 * (a3 - K) := by
            clear * - hfail_sum h12 h23 ha3K; omega
          have hK3s2 : (K - 3) * (a3 - K) + 2 * (K - 1) * n1c ≤ 2 * K := by
            have h1 : (K - 1) * (2 * n1c + (a3 - K)) = 2 * (K - 1) * n1c + (K - 3) * (a3 - K) + 2 * (a3 - K) := by
              have : K - 1 = (K - 3) + 2 := by clear * - hK4; omega
              rw [this]; ring
            clear * - hle2a3 h1; omega
          by_cases hs2_1 : a3 - K = 1
          · by_cases hn0 : n1c = 0
            · have h2N_le : 2 * N ≤ K := by clear * - ha12_eq hs2_1 h12 h23 ha3K hKev; omega
              by_cases h2N_lt : 2 * N < K - 1
              · have h3 : (K - 1) * (exL (wb.drop (K - (f1 + 1))) + exL (wb.drop (K - (f0 + 1)))) < (K - 1) * (RW + 1) := by
                  have : (K + 1) * RW = (K - 1) * RW + 2 * RW := by
                    calc _ = ((K - 1) + 2) * RW := by congr 1; clear * - hK; omega
                      _ = (K - 1) * RW + 2 * RW := by rw [Nat.add_mul]
                  rw [Nat.mul_add (K - 1) RW 1, mul_one]; clear * - hwAB_ub this h2N_lt hRW hn0; omega
                have h4 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)
                clear * - h4 hwAB_sum; omega
              · have h2N_eq : 2 * N = K := by clear * - h2N_le h2N_lt hKev; omega
                have ha_eqs : a1 = K ∧ a2 = K + 1 ∧ a3 = K + 1 := by
                  clear * - ha12_eq hs2_1 h2N_eq h12 h23 ha3K; omega
                have hq_eq : q = K / 2 - 1 := by
                  have h1 : (2 * K + 1) * (K / 2 - 1) < K * K := by
                    have h1a : 2 * (K / 2) = K := by clear * - hKev; omega
                    have h1b : (2 * K + 1) * (K / 2 - 1) + (2 * K + 1) = (2 * K + 1) * (K / 2) := by
                      rw [← Nat.mul_add_one]; congr 1; clear * - hK4; omega
                    have h1c : 2 * ((2 * K + 1) * (K / 2)) = (2 * K + 1) * K := by
                      calc _ = (2 * K + 1) * (2 * (K / 2)) := by ring
                        _ = (2 * K + 1) * K := by rw [h1a]
                    have h1d : (2 * K + 1) * K = 2 * (K * K) + K := by ring
                    clear * - h1b h1c h1d hK4; omega
                  have h2 : K * K < (2 * K + 1) * (K / 2) := by
                    have h2a : 2 * (K / 2) = K := by clear * - hKev; omega
                    have h2b : 2 * ((2 * K + 1) * (K / 2)) = 2 * (K * K) + K := by
                      calc _ = (2 * K + 1) * (2 * (K / 2)) := by ring
                        _ = (2 * K + 1) * K := by rw [h2a]
                        _ = 2 * (K * K) + K := by ring
                    clear * - h2b hK4; omega
                  rw [ha_eqs.1, ha_eqs.2.1] at hqr hrl
                  have hq_lo : K / 2 - 1 ≤ q := by
                    by_contra hlt
                    have : (K + (K + 1)) * (q + 1) ≤ (2 * K + 1) * (K / 2 - 1) :=
                      Nat.mul_le_mul (by omega) (by omega)
                    rw [Nat.mul_add, mul_one] at this; clear * - this h1 hqr hrl; omega
                  have hq_hi : q < K / 2 := by
                    by_contra hge
                    have : (2 * K + 1) * (K / 2) ≤ (K + (K + 1)) * q :=
                      Nat.mul_le_mul (by omega) (by omega)
                    clear * - this h2 hqr; omega
                  clear * - hq_lo hq_hi; omega
                -- Then f1 = K/2 + 1, K - (f1 - 1) = K/2 = N, so (K - 1) * w1B <= N * N!
                -- And hfailB says 2 * N + 2 <= 2 * w1B + (K/2 + 1) => 2 * w1B >= N + 1 => (K - 1) * (N + 1) <= 2 * N * N!
                -- Since K - 1 = 2 * N - 1, (2*N - 1)*(N + 1) = 2*N^2 + N - 1 <= 2*N^2 => N <= 1 => K <= 2, contradiction!
                have hfb : N + 1 ≤ 2 * exL (wb.drop (K - (f0 + 1))) := by
                  clear * - hfailB ha_eqs hf1_q hq_eq h2N_eq hRW hn0; omega
                have h1 : (K - 1) * (N + 1) ≤ 2 * ((K - (f1 - 1)) * RW) := by
                  have h1a := Nat.mul_le_mul_left (K - 1) hfb
                  have h1b := Nat.mul_le_mul_left 2 hw1B_1
                  have h1c : (K - 1) * (2 * exL (wb.drop (K - (f0 + 1)))) = 2 * ((K - 1) * exL (wb.drop (K - (f0 + 1)))) := by ring
                  clear * - h1a h1b h1c; omega
                have h2 : K - (f1 - 1) = N := by clear * - hf1_q hq_eq h2N_eq hK4; omega
                have h3 : (K - 1) * (N + 1) = 2 * (N * N) + N - 1 := by
                  have hK2N : K - 1 = 2 * N - 1 := by clear * - h2N_eq; omega
                  rw [hK2N]
                  have h3a : (2 * N - 1) * (N + 1) + (N + 1) = 2 * N * (N + 1) := by
                    calc _ = (2 * N - 1) * (N + 1) + 1 * (N + 1) := by rw [one_mul]
                      _ = ((2 * N - 1) + 1) * (N + 1) := by rw [← Nat.add_mul]
                      _ = 2 * N * (N + 1) := by congr 1; clear * - h2N_eq hK4; omega
                  have h3b : 2 * N * (N + 1) = 2 * (N * N) + 2 * N := by ring
                  clear * - h3a h3b hN1; omega
                rw [h2, hRW, hn0, add_zero] at h1
                clear * - h1 h3 h2N_eq hK4; omega
            · have hn1 : n1c = 1 := by clear * - hn0 hR hR1; omega
              have hK4' : K = 4 := by
                rw [hs2_1, hn1, mul_one, mul_one] at hK3s2; clear * - hK3s2 hK4 hKev; omega
              clear * - hK4' hf1_q hq_pos h2q_ltK hpar_eq; omega
          · have hs2_3 : 3 ≤ a3 - K := by clear * - hs2_1 hm2; omega
            have hK8 : K ≤ 8 := by
              have : 3 * (K - 3) ≤ (K - 3) * (a3 - K) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hs2_3
              clear * - this hK3s2 hK4 hKev; omega
            have hK468 : K = 4 ∨ K = 6 ∨ K = 8 := by clear * - hK4 hK8 hKev; omega
            rcases hK468 with hK4' | hK6' | hK8'
            · clear * - hK4' hf1_q hq_pos h2q_ltK hpar_eq; omega
            · have hs2_eq3 : a3 - K = 3 := by rw [hK6'] at hK3s2; clear * - hK6' hK3s2 hs2_3 hm2; omega
              have hn0 : n1c = 0 := by rw [hs2_eq3, hK6'] at hK3s2; clear * - hK3s2; omega
              have hq_2 : q = 2 := by clear * - hK6' hf1_q hq_pos h2q_ltK hpar_eq; omega
              have ha_eqs : a1 = 6 ∧ a2 = 9 ∧ a3 = 9 := by
                rw [hs2_eq3, hK6', hq_2, hn0] at hfailB_r
                rw [hs2_eq3, hK6', hn0] at hfail_sum
                rw [hK6', hq_2] at hqr
                clear * - hK6' hq_2 hs2_eq3 hfail_sum hfailB_r hqr hrl h12 h23 ha3K hm0 hm1 hpar_eq hf01 hf0_b hf1_b hf1_q; omega
              rw [ha_eqs.1, ha_eqs.2.1, ha_eqs.2.2] at hgcd_a; exact absurd hgcd_a (by decide)
            · have hs2_eq3 : a3 - K = 3 := by rw [hK8'] at hK3s2; clear * - hK8' hK3s2 hs2_3 hm2; omega
              have hn0 : n1c = 0 := by rw [hs2_eq3, hK8'] at hK3s2; clear * - hK3s2; omega
              have ha_eqs : a1 = 10 ∧ a2 = 11 ∧ a3 = 11 := by
                rw [hs2_eq3, hK8', hn0] at hfail_sum
                clear * - hK8' hs2_eq3 hfail_sum h12 h23 ha3K hm0 hm1 hpar_eq hf01 hf0_b hf1_b; omega
              have hq_3 : q = 3 := by
                rw [hK8'] at hqr; rw [ha_eqs.1, ha_eqs.2.1] at hqr hrl; clear * - hqr hrl; omega
              clear * - hK8' hf1_q hq_3 hpar_eq; omega
      have hw1C_ok : exL (wb.drop (K - f0)) + (a3 - f1) / 2 ≤ RW := by
        have ha3_f1_ev : 2 * ((a3 - f1) / 2) = a3 - f1 := by clear * - hm2 hf1_par ha3K hf1_b; omega
        suffices h2 : 2 * exL (wb.drop (K - f0)) + (a3 - f1) ≤ 2 * RW by clear * - h2 ha3_f1_ev; omega
        have hKK : (K - q) * (K + (2 * N + 2 - (a3 - K))) ≥ K * K := by
          have h1 : q * a2 ≤ (K - q) * a1 := by
            have h1a : q * a1 + q * a2 = (a1 + a2) * q := by ring
            have h1b : q * a1 + (K - q) * a1 = K * a1 := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hf0_b hf0_q; omega)]
            clear * - h1a h1b hqr; omega
          have h2 : K * a2 ≤ (K - q) * (a1 + a2) := by
            have h2a : (K - q) * (a1 + a2) = (K - q) * a1 + (K - q) * a2 := Nat.mul_add _ _ _
            have h2b : q * a2 + (K - q) * a2 = K * a2 := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hf0_b hf0_q; omega)]
            clear * - h1 h2a h2b; omega
          have h3 : K * K ≤ K * a2 := Nat.mul_le_mul_left K ha2_geK
          rw [← ha12_eq]; exact le_trans h3 h2
        have hKq_N : K * q ≤ (K - q) * (2 * N + 2 - (a3 - K)) := by
          have h1 : (K - q) * (K + (2 * N + 2 - (a3 - K))) = (K - q) * K + (K - q) * (2 * N + 2 - (a3 - K)) := Nat.mul_add _ _ _
          have h2 : (K - q) * K + K * q = K * K := by
            rw [Nat.mul_comm K q, ← Nat.add_mul, Nat.sub_add_cancel (by clear * - hf0_b hf0_q; omega)]
          clear * - hKK h1 h2; omega
        by_cases hK3 : K = 3
        · have hq1 : q = 1 := by clear * - hK3 hq_pos h2q_ltK; omega
          have hf1_2 : f1 = 2 := by clear * - hK3 hq1 hf1_q; omega
          have hw1_2 : 2 * exL (wb.drop (K - f0)) ≤ RW := by rw [hK3, hf1_2] at hw1C_1; rw [hK3]; clear * - hw1C_1; omega
          have hw1_3 : 3 * exL (wb.drop (K - f0)) ≤ RW + 1 := by rw [hK3, hf1_2] at hw1C_2; rw [hK3]; clear * - hw1C_2; omega
          by_cases hs2_1 : a3 - 3 = 1
          · clear * - hw1_2 hw1_3 hs2_1 hK3 hf1_2 ha3K hRW hN1; omega
          · have hs2_3 : 3 ≤ a3 - 3 := by clear * - hs2_1 hK3 hm2; omega
            have hN2 : 2 ≤ N := by rw [hK3] at hKs2_le; clear * - hKs2_le hs2_3; omega
            by_cases hN_eq2 : N = 2
            · exfalso
              have hs2_eq3 : a3 = 6 := by rw [hK3] at hKs2_le; clear * - hKs2_le hN_eq2 hs2_3 ha3K hK3; omega
              have ha12_3 : a1 = 3 ∧ a2 = 3 := by clear * - ha12_eq hK3 hN_eq2 hs2_eq3 h12 h2a1; omega
              rw [ha12_3.1, ha12_3.2, hs2_eq3] at hgcd_a; exact absurd hgcd_a (by decide)
            · rw [hK3] at hKs2_le; clear * - hw1_3 hKs2_le hN2 hN_eq2 hK3 hf1_2 hRW ha3K; omega
        · have hK4 : 4 ≤ K := by clear * - hK hK3; omega
          by_cases hs2_1 : a3 - K = 1
          · have hlt : (K - 1) * (2 * exL (wb.drop (K - f0)) + (a3 - f1)) < (K - 1) * (2 * RW + 2) := by
              have h1 : (K - 1) * (2 * exL (wb.drop (K - f0))) ≤ 2 * q * RW := by
                have := Nat.mul_le_mul_left 2 hw1C_1
                have hkf : K - f1 = q := by clear * - hf1_q hf0_b hf0_q; omega
                rw [hkf] at this; ring_nf at this ⊢; omega
              have h2 : a3 - f1 = q + 1 := by clear * - hs2_1 hf1_q hf0_b hf0_q ha3K; omega
              have h3 : (K - q) * (2 * RW + 1) ≥ K * q := by
                have : 2 * N + 2 - (a3 - K) ≤ 2 * RW + 1 := by clear * - hs2_1 hRW; omega
                exact le_trans hKq_N (Nat.mul_le_mul_left _ this)
              have h4 : (K - 1 - q) * ((K - q) * (2 * RW)) + (K - 1 - q) * (K - q) ≥ (K - 1 - q) * (K * q) := by
                have := Nat.mul_le_mul_left (K - 1 - q) h3; rw [Nat.mul_add, mul_one, Nat.mul_add] at this; exact this
              have h5 : (K - q) * ((K - 1) * (q - 1)) < (K - 1 - q) * ((K - q) * (2 * RW)) := by
                have h5a : (K - 1 - q) * (K * q) + (K - q) * (K - 1) = (K - q) * ((K - 1) * q) + (K - 1 - q) * (K - q) + q * (K - 2 * q) := by
                  have hsub1 : K - 1 = (K - 1 - q) + q := by clear * - hf0_b hf0_q; omega
                  have hsub2 : K = (K - q) + q := by clear * - hf0_b hf0_q; omega
                  have hsub3 : K - 2 * q + 2 * q = K := Nat.sub_add_cancel (le_of_lt h2q_ltK)
                  zify [show q ≤ K - 1 by clear * - hf0_b hf0_q; omega,
                    show q ≤ K by clear * - hf0_b hf0_q; omega,
                    show 2 * q ≤ K by clear * - h2q_ltK; omega,
                    show 1 ≤ K by clear * - hK; omega]; ring
                have h5b : (K - q) * ((K - 1) * (q - 1)) + (K - q) * (K - 1) = (K - q) * ((K - 1) * q) := by
                  rw [← Nat.mul_add, ← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
                have h5c : 1 ≤ q * (K - 2 * q) := Nat.mul_pos hq_pos (by clear * - h2q_ltK; omega)
                clear * - h4 h5a h5b h5c; omega
              have h6 : (K - 1) * (q - 1) < (K - 1 - q) * (2 * RW) := by
                have : (K - q) * ((K - 1) * (q - 1)) < (K - q) * ((K - 1 - q) * (2 * RW)) := by
                  calc _ < (K - 1 - q) * ((K - q) * (2 * RW)) := h5
                    _ = (K - q) * ((K - 1 - q) * (2 * RW)) := by ring
                exact Nat.lt_of_mul_lt_mul_left this
              have h7 : 2 * q * RW + (K - 1 - q) * (2 * RW) = (K - 1) * (2 * RW) := by
                have : 2 * q * RW = q * (2 * RW) := by ring
                rw [this, ← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hf0_b hf0_q; omega)]
              have h8 : (K - 1) * (q + 1) = (K - 1) * (q - 1) + (K - 1) * 2 := by
                have : q + 1 = (q - 1) + 2 := by clear * - hq_pos; omega
                rw [this, Nat.mul_add]
              rw [h2, Nat.mul_add (K - 1) (2 * exL (wb.drop (K - f0))) (q + 1), Nat.mul_add (K - 1) (2 * RW) 2]
              clear * - h1 h6 h7 h8; omega
            have hle := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
            clear * - hle ha3_f1_ev; omega
          · have hs2_3 : 3 ≤ a3 - K := by clear * - hs2_1 hm2; omega
            have h2RW_ge : 2 * K - 2 ≤ 2 * RW := by
              have : 3 * K ≤ K * (a3 - K) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left K hs2_3
              clear * - this hKs2_le hRW; omega
            have hlt : K * (2 * exL (wb.drop (K - f0)) + (a3 - f1)) < K * (2 * RW + 2) := by
              have h1 : K * (2 * exL (wb.drop (K - f0))) ≤ 2 * q * (RW + 1) := by
                have := Nat.mul_le_mul_left 2 hw1C_2
                have hkf : K - f1 = q := by clear * - hf1_q hf0_b hf0_q; omega
                rw [hkf] at this; ring_nf at this ⊢; omega
              have h2 : K * (a3 - f1) = K * (a3 - K) + K * q := by
                have : a3 - f1 = (a3 - K) + q := by clear * - hf1_q ha3K hf0_b hf0_q; omega
                rw [this, Nat.mul_add]
              have h3 : 2 * (K - q - 1) * (2 * K - 2) ≤ 2 * (K - q - 1) * (2 * RW) :=
                Nat.mul_le_mul_left _ h2RW_ge
              have h4 : (K - 1) * (2 * K - 2) ≤ 2 * (K - q - 1) * (2 * K - 2) :=
                Nat.mul_le_mul_right _ (by clear * - h2q_ltK; omega)
              have h5 : (K + 2) * (2 * q) ≤ (K + 2) * (K - 1) := Nat.mul_le_mul_left _ (by clear * - h2q_ltK; omega)
              have h6 : (K + 2) * (K - 1) + 4 < (K - 1) * (2 * K - 2) + 2 * K := by
                have h6a : (K - 1) * (2 * K - 2) = (K - 1) * (K + 2) + (K - 1) * (K - 4) := by
                  rw [← Nat.mul_add]; congr 1; clear * - hK4; omega
                have h6b : (K - 1) * (K + 2) = (K + 2) * (K - 1) := Nat.mul_comm _ _
                clear * - h6a h6b hK4; omega
              have h7 : 2 * (K * (2 * RW + 2)) + 4 * q = 2 * (2 * q * (RW + 1)) + 2 * (K - q - 1) * (2 * RW) + 2 * (2 * RW) + 4 * K := by
                zify [show q ≤ K by clear * - hf0_b hf0_q; omega, show 1 ≤ K - q by clear * - hf0_b hf0_q; omega]; ring
              have h8 : 2 * (K * (2 * exL (wb.drop (K - f0)) + (a3 - f1))) + 4 * q ≤
                  2 * (2 * q * (RW + 1)) + 2 * (K + 2 * RW + 2) + (K + 2) * (2 * q) := by
                rw [Nat.mul_add, h2]
                have h8a : K * (a3 - K) ≤ K + 2 * RW + 2 := by clear * - hKs2_le hRW; omega
                have h8b : 2 * (K * q) + 4 * q = (K + 2) * (2 * q) := by ring
                clear * - h1 h8a h8b; omega
              clear * - h3 h4 h5 h6 h7 h8 hK4; omega
            have hle := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
            clear * - hle ha3_f1_ev; omega
      have hb1C_le := hcb_drop_le (K - f0)
      exact hrun_ex a1 a3 a2 f0 f1 ((a1 - f0) / 2) ((a3 - f1) / 2) ((a2 - K) / 2)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) (by clear * - hsum; omega)
        ⟨by clear * - hf0_b; omega, hf0_b.2.1, by clear * - hf0_b; omega⟩
        ⟨by clear * - hf1_b; omega, le_trans hf1_b.2.1 h23, by clear * - hf1_b; omega⟩
        ha2_geK hf01
        (by clear * - hs_sum hm0 hm1 hm2 hf1_par ha2_geK ha3K hf0_b hf1_b; omega)
        (by omega) (by omega) (by omega)
        (by clear * - hw0C_ok hRW; omega) hw1C_ok
        (by rw [hb0C_0]; exact Nat.zero_le _)
        (by clear * - hb1C_le hm0 hR hR1; omega)
        (by rw [hb0C_0, add_zero]; clear * - hw0C_ok hs_sum hm0 hm1 hm2 hf1_par ha2_geK ha3K hf0_b hf1_b; omega)
        (by clear * - hw1C_ok hb1C_le hs_sum hm0 hm1 hm2 hf1_par ha2_geK ha3K hf0_b hf1_b hRW hR hR1; omega)

private lemma branch4c_m2_hi_sum {a1 a2 a3 K n1c N RW RB R q r f0_0 f1_0 w0 w1 b0 b1 : ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hK : 3 ≤ K) (ha3K : K ≤ a3) (hN1 : 1 ≤ N)
    (hRW : RW = N + n1c) (hR : R = RB + n1c) (hR_pos : 1 ≤ R)
    (hqr : (a1 + a2) * q + r = K * a1)
    (hf0_0 : f0_0 = max 2 (q + 1)) (hf1_0 : f1_0 = K + 1 - f0_0)
    (hf0_2 : 2 ≤ f0_0) (hf0_a1 : f0_0 ≤ a1) (hf0_K : f0_0 ≤ K - 1)
    (hf1_2 : 2 ≤ f1_0) (hf1_a2 : f1_0 ≤ a2) (hf1_K : f1_0 ≤ K - 1) (hf01 : f0_0 + f1_0 = K + 1)
    (hsc0 : (K - 1) * (a1 - f0_0) < (f0_0 - 1) * (2 * N + R) + (K - 1))
    (hsc1 : (K - 1) * (a2 - f1_0) < (f1_0 - 1) * (2 * N + R) + (K - 1))
    (hR1_3odd : ¬ (R = 1 ∧ (a1 - f0_0) % 2 = 1 ∧ (a2 - f1_0) % 2 = 1 ∧ (a3 - K) % 2 = 1))
    (hs_sum : (a1 - f0_0) + (a2 - f1_0) + (a3 - K) = 2 * N + R)
    (hpar : (a1 - f0_0) % 2 + (a2 - f1_0) % 2 + (a3 - K) % 2 ≤ R)
    (hw0_b : (K - 1) * w0 ≤ (K - f0_0) * RW) (hw1_b : (K - 1) * w1 ≤ (K - f1_0) * RW)
    (hw01_le : w0 + w1 ≤ RW) (hb01_le : b0 + b1 ≤ RB)
    (hs0_cap : a1 - f0_0 ≤ 2 * (RW - w0) + (RB - b0))
    (hs1_cap : a2 - f1_0 ≤ 2 * (RW - w1) + (RB - b1)) :
    N ≤ min (RW - w0) ((a1 - f0_0) / 2) + min (RW - w1) ((a2 - f1_0) / 2) + (a3 - K) / 2 := by
  rcases min_choice (RW - w0) ((a1 - f0_0) / 2) with h0 | h0 <;>
    rcases min_choice (RW - w1) ((a2 - f1_0) / 2) with h1 | h1 <;>
    rw [h0, h1]
  · clear * - hw01_le hRW; omega
  · by_cases hsp : (a2 - f1_0) % 2 = 1 ∧ (a3 - K) % 2 = 1 ∧ b0 = 0 ∧ n1c = 0
    · by_contra hnot
      have heq : (a1 - f0_0) + 2 * w0 = 2 * N + R := by
        clear * - hnot hs0_cap hs_sum hsp hRW hR hw01_le; omega
      have hR2 : 2 ≤ R := by clear * - hR1_3odd hR_pos hs_sum hsp heq; omega
      have hKf0_R : (K - f0_0) * R < K - 1 := by
        have h1 : (K - 1) * (2 * w0) ≤ (K - f0_0) * (2 * N) := by
          have := Nat.mul_le_mul_left 2 hw0_b; rw [hRW, hsp.2.2.2, add_zero] at this; ring_nf at this ⊢; omega
        have h2 : (K - f0_0) * (2 * N) + (f0_0 - 1) * (2 * N) = (K - 1) * (2 * N) := by
          rw [← Nat.add_mul]; congr 1; clear * - hf0_2 hf0_K; omega
        have h3 : (K - f0_0) * R + (f0_0 - 1) * R = (K - 1) * R := by
          rw [← Nat.add_mul]; congr 1; clear * - hf0_2 hf0_K; omega
        have h4 : (K - 1) * (2 * N + R) = (K - 1) * (a1 - f0_0) + (K - 1) * (2 * w0) := by
          rw [← Nat.mul_add, heq]
        rw [Nat.mul_add] at hsc0 h4; clear * - h1 h2 h3 h4 hsc0; omega
      have h2Kf0 : 2 * (K - f0_0) < K - 1 := by
        have : (K - f0_0) * 2 ≤ (K - f0_0) * R := Nat.mul_le_mul_left _ hR2
        clear * - this hKf0_R; omega
      have hq_le : 2 * q ≤ K := by
        have : (a1 + a2) * (2 * q) ≤ (a1 + a2) * K := by
          have h1 : 2 * (K * a1) ≤ K * (a1 + a2) := by
            have := Nat.mul_le_mul_left K (by clear * - h12; omega : 2 * a1 ≤ a1 + a2); ring_nf at this ⊢; omega
          have h2 : (a1 + a2) * (2 * q) = 2 * ((a1 + a2) * q) := by ring
          rw [h2, Nat.mul_comm (a1 + a2) K]; clear * - h1 hqr; omega
        exact Nat.le_of_mul_le_mul_left this (by clear * - ha1; omega)
      have h2q : 2 * q = K := by clear * - h2Kf0 hf0_0 hq_le hK; omega
      have ha12 : a1 = a2 := by
        have h1 : (a1 + a2) * (2 * q) ≤ 2 * (K * a1) := by
          have : (a1 + a2) * q ≤ K * a1 := by clear * - hqr; omega
          have := Nat.mul_le_mul_left 2 this; ring_nf at this ⊢; omega
        rw [h2q] at h1
        have h2 : (a1 + a2) * K ≤ (2 * a1) * K := by ring_nf at h1 ⊢; omega
        have := Nat.le_of_mul_le_mul_right h2 (by clear * - hK; omega)
        clear * - this h12; omega
      have h4w : 4 * w0 < 2 * N := by
        have h1 : (K - 1) * (4 * w0) ≤ (4 * (K - f0_0)) * N := by
          have := Nat.mul_le_mul_left 4 hw0_b; rw [hRW, hsp.2.2.2, add_zero] at this; ring_nf at this ⊢; omega
        have h2 : 4 * (K - f0_0) < 2 * (K - 1) := by clear * - h2Kf0; omega
        have h3 : (4 * (K - f0_0)) * N < (2 * (K - 1)) * N := Nat.mul_lt_mul_of_pos_right h2 hN1
        have h4 : (K - 1) * (4 * w0) < (K - 1) * (2 * N) := by
          calc _ ≤ (4 * (K - f0_0)) * N := h1
            _ < (2 * (K - 1)) * N := h3
            _ = (K - 1) * (2 * N) := by ring
        exact Nat.lt_of_mul_lt_mul_left h4
      clear * - heq hs_sum ha12 hf0_0 hf1_0 h2q h4w; omega
    · clear * - hsp hs0_cap hs_sum hR hRW hw01_le hb01_le; omega
  · by_cases hsp : (a1 - f0_0) % 2 = 1 ∧ (a3 - K) % 2 = 1 ∧ b1 = 0 ∧ n1c = 0
    · by_contra hnot
      have heq : (a2 - f1_0) + 2 * w1 = 2 * N + R := by
        clear * - hnot hs1_cap hs_sum hsp hRW hR hw01_le; omega
      have hR2 : 2 ≤ R := by clear * - hR1_3odd hR_pos hs_sum hsp heq; omega
      have hKf1_R : (K - f1_0) * R < K - 1 := by
        have h1 : (K - 1) * (2 * w1) ≤ (K - f1_0) * (2 * N) := by
          have := Nat.mul_le_mul_left 2 hw1_b; rw [hRW, hsp.2.2.2, add_zero] at this; ring_nf at this ⊢; omega
        have h2 : (K - f1_0) * (2 * N) + (f1_0 - 1) * (2 * N) = (K - 1) * (2 * N) := by
          rw [← Nat.add_mul]; congr 1; clear * - hf1_2 hf1_K; omega
        have h3 : (K - f1_0) * R + (f1_0 - 1) * R = (K - 1) * R := by
          rw [← Nat.add_mul]; congr 1; clear * - hf1_2 hf1_K; omega
        have h4 : (K - 1) * (2 * N + R) = (K - 1) * (a2 - f1_0) + (K - 1) * (2 * w1) := by
          rw [← Nat.mul_add, heq]
        rw [Nat.mul_add] at hsc1 h4; clear * - h1 h2 h3 h4 hsc1; omega
      have h2Kf1 : 2 * (K - f1_0) < K - 1 := by
        have : (K - f1_0) * 2 ≤ (K - f1_0) * R := Nat.mul_le_mul_left _ hR2
        clear * - this hKf1_R; omega
      have h1 : (K - 1) * (4 * w1) ≤ (4 * (K - f1_0)) * N := by
        have := Nat.mul_le_mul_left 4 hw1_b; rw [hRW, hsp.2.2.2, add_zero] at this; ring_nf at this ⊢; omega
      have hs0_ge : K - f1_0 ≤ a1 - f0_0 := by
        by_contra hlt
        have hq_ge2 : f0_0 = q + 1 := by
          by_cases hf2 : f0_0 = 2
          · clear * - hlt hf2 hf01 hsp; omega
          · clear * - hf0_0 hf2; omega
        have hqa2 : q * a2 ≤ (K - q) * a1 := by
          have h1a : q * a1 + q * a2 = (a1 + a2) * q := by ring
          have h1b : q * a1 + (K - q) * a1 = K * a1 := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by clear * - hf0_K hq_ge2; omega)]
          clear * - h1a h1b hqr; omega
        have ha1_le : a1 ≤ 2 * q := by clear * - hlt hf01 hq_ge2; omega
        have ha2_le : a2 ≤ 2 * f1_0 := by
          have : q * a2 ≤ q * (2 * f1_0) := by
            have h1a : (K - q) * a1 ≤ (K - q) * (2 * q) := Nat.mul_le_mul_left _ ha1_le
            have h1b : (K - q) * (2 * q) = q * (2 * f1_0) := by
              have : K - q = f1_0 := by clear * - hf01 hq_ge2; omega
              rw [this]; ring
            exact le_trans hqa2 (h1b ▸ h1a)
          exact Nat.le_of_mul_le_mul_left this (by clear * - hq_ge2 hf0_2 hf0_0 hlt hf01 hsp; omega)
        have ha1_w1 : a1 ≤ q + 2 * w1 := by clear * - heq hs_sum hsp hq_ge2 hf0_a1; omega
        have hq_2w1 : q * (2 * N + R) ≤ K * (2 * w1) := by
          have h1a : q * (f1_0 + (a2 - f1_0)) ≤ f1_0 * (q + 2 * w1) := by
            have h1b : f1_0 + (a2 - f1_0) = a2 := Nat.add_sub_of_le hf1_a2
            have h1c : K - q = f1_0 := by clear * - hf01 hq_ge2; omega
            rw [h1b, ← h1c]; exact le_trans hqa2 (Nat.mul_le_mul_left _ ha1_w1)
          have h1d : q * (f1_0 + (a2 - f1_0)) + q * (2 * w1) = q * f1_0 + q * (2 * N + R) := by
            rw [← Nat.mul_add]; rw [show f1_0 + (a2 - f1_0) + 2 * w1 = f1_0 + (2 * N + R) by clear * - heq; omega, Nat.mul_add]
          have h1e : f1_0 * (q + 2 * w1) + q * (2 * w1) = q * f1_0 + K * (2 * w1) := by
            have : f1_0 + q = K := by clear * - hf01 hq_ge2; omega
            calc _ = f1_0 * q + (f1_0 + q) * (2 * w1) := by ring
              _ = q * f1_0 + K * (2 * w1) := by rw [this, Nat.mul_comm f1_0 q]
          clear * - h1a h1d h1e; omega
        have hKR_2N : (K - 1) * R ≤ 2 * N := by
          have h1a : q * ((K - 1) * (2 * N + R)) ≤ q * (2 * K * N) := by
            have h1b : (K - 1) * (2 * w1) ≤ 2 * q * N := by
              have := Nat.mul_le_mul_left 2 hw1_b
              rw [hRW, hsp.2.2.2, add_zero] at this
              have hkq : K - f1_0 = q := by clear * - hf01 hq_ge2; omega
              rw [hkq] at this; ring_nf at this ⊢; omega
            calc q * ((K - 1) * (2 * N + R)) = (K - 1) * (q * (2 * N + R)) := by ring
              _ ≤ (K - 1) * (K * (2 * w1)) := Nat.mul_le_mul_left _ hq_2w1
              _ = K * ((K - 1) * (2 * w1)) := by ring
              _ ≤ K * (2 * q * N) := Nat.mul_le_mul_left K h1b
              _ = q * (2 * K * N) := by ring
          have h1c : (K - 1) * (2 * N + R) ≤ 2 * K * N :=
            Nat.le_of_mul_le_mul_left h1a (by clear * - hq_ge2 hf0_2 hlt hf01 hsp; omega)
          have h1d : (K - 1) * (2 * N + R) = (K - 1) * (2 * N) + (K - 1) * R := Nat.mul_add _ _ _
          have h1e : (K - 1) * (2 * N) + 2 * N = 2 * K * N := by
            calc (K - 1) * (2 * N) + 2 * N = (K - 1) * (2 * N) + 1 * (2 * N) := by rw [one_mul]
              _ = ((K - 1) + 1) * (2 * N) := by rw [← Nat.add_mul]
              _ = K * (2 * N) := by congr 1; clear * - hK; omega
              _ = 2 * K * N := by ring
          clear * - h1c h1d h1e; omega
        have hbound : 2 * (f1_0 - 1) * N + (K - 1) * R ≤ (K - 1) * f1_0 := by
          have h1a : (K - 1) * (2 * w1) ≤ 2 * q * N := by
            have := Nat.mul_le_mul_left 2 hw1_b
            rw [hRW, hsp.2.2.2, add_zero] at this
            have hkq : K - f1_0 = q := by clear * - hf01 hq_ge2; omega
            rw [hkq] at this; ring_nf at this ⊢; omega
          have h1b : (K - 1) * (a2 - f1_0) ≤ (K - 1) * f1_0 := Nat.mul_le_mul_left _ (by clear * - ha2_le hf1_a2; omega)
          have h1c : (K - 1) * (2 * N + R) = (K - 1) * (a2 - f1_0) + (K - 1) * (2 * w1) := by
            rw [← Nat.mul_add, heq]
          have h1d : 2 * (f1_0 - 1) * N + 2 * q * N = (K - 1) * (2 * N) := by
            have : (f1_0 - 1) + q = K - 1 := by clear * - hf01 hq_ge2 hf1_2; omega
            calc _ = ((f1_0 - 1) + q) * (2 * N) := by ring
              _ = (K - 1) * (2 * N) := by rw [this]
          rw [Nat.mul_add] at h1c; clear * - h1a h1b h1c h1d; omega
        have hfin : (K - 1) * f1_0 * R ≤ (K - 1) * f1_0 := by
          have h1a : (f1_0 - 1) * ((K - 1) * R) ≤ (f1_0 - 1) * (2 * N) := Nat.mul_le_mul_left _ hKR_2N
          have h1b : (f1_0 - 1) * (2 * N) = 2 * (f1_0 - 1) * N := by ring
          have h1c : (f1_0 - 1) * ((K - 1) * R) + (K - 1) * R = (K - 1) * f1_0 * R := by
            calc (f1_0 - 1) * ((K - 1) * R) + (K - 1) * R = (f1_0 - 1) * ((K - 1) * R) + 1 * ((K - 1) * R) := by rw [one_mul]
              _ = ((f1_0 - 1) + 1) * ((K - 1) * R) := by rw [← Nat.add_mul]
              _ = f1_0 * ((K - 1) * R) := by congr 1; clear * - hf1_2; omega
              _ = (K - 1) * f1_0 * R := by ring
          clear * - h1a h1b h1c hbound; omega
        have hR1' : R ≤ 1 := by
          have : (K - 1) * f1_0 * R ≤ (K - 1) * f1_0 * 1 := by simpa using hfin
          exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos (by clear * - hK; omega) (by clear * - hf1_2; omega))
        clear * - hR1' hR2; omega
      have h4w : 4 * w1 < 2 * N := by
        have h2 : 4 * (K - f1_0) < 2 * (K - 1) := by clear * - h2Kf1; omega
        have h3 : (4 * (K - f1_0)) * N < (2 * (K - 1)) * N := Nat.mul_lt_mul_of_pos_right h2 hN1
        have h4 : (K - 1) * (4 * w1) < (K - 1) * (2 * N) := by
          calc _ ≤ (4 * (K - f1_0)) * N := h1
            _ < (2 * (K - 1)) * N := h3
            _ = (K - 1) * (2 * N) := by ring
        exact Nat.lt_of_mul_lt_mul_left h4
      clear * - heq hs_sum hs0_ge h23 ha3K hf1_a2 h4w; omega
    · clear * - hsp hs1_cap hs_sum hR hRW hw01_le hb01_le; omega
  · clear * - hpar hs_sum; omega

private lemma branch4c_m2_scale_bin {K N n1c RW RB R s f w b_ : ℕ}
    (hRW : RW = N + n1c) (hR : R = RB + n1c)
    (hf2 : 2 ≤ f) (hfK : f ≤ K - 1)
    (hsc_ : (K - 1) * s < (f - 1) * (2 * N + R) + (K - 1))
    (hw_ : (K - 1) * w ≤ (K - f) * RW) (hb_ : (K - 1) * b_ ≤ (K - f) * RB)
    (hwle : w ≤ RW) (hble : b_ ≤ RB) :
    s ≤ 2 * (RW - w) + (RB - b_) ∧ s - (R - b_) ≤ 2 * N ∧ s - (RW + RB - w - b_) ≤ N := by
  have hsubW : (K - f) * RW + (f - 1) * RW = (K - 1) * RW := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
  have hsubB : (K - f) * RB + (f - 1) * RB = (K - 1) * RB := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
  have hsubR : (K - f) * R + (f - 1) * R = (K - 1) * R := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
  have hcap : s ≤ 2 * (RW - w) + (RB - b_) := by
    have h1 : (f - 1) * (2 * N + R) ≤ 2 * ((f - 1) * RW) + (f - 1) * RB := by
      have : 2 * N + R ≤ 2 * RW + RB := by clear * - hRW hR; omega
      have := Nat.mul_le_mul_left (f - 1) this; ring_nf at this ⊢; omega
    have h2 : (K - 1) * (s + 2 * w + b_) < (K - 1) * (2 * RW + RB + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]
      have h2a : (K - 1) * (2 * w) ≤ 2 * ((K - f) * RW) := by have := Nat.mul_le_mul_left 2 hw_; ring_nf at this ⊢; omega
      have h2b : (K - 1) * (2 * RW + RB) = 2 * ((K - 1) * RW) + (K - 1) * RB := by ring
      clear * - hsc_ h1 h2a h2b hb_ hsubW hsubB; omega
    have := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h2); clear * - this hwle hble; omega
  have h2N : s - (R - b_) ≤ 2 * N := by
    by_cases hle : s ≤ R - b_; clear * - hle; omega
    have h1 : (K - 1) * (s - (R - b_)) + (K - 1) * R = (K - 1) * s + (K - 1) * b_ := by
      have h1a : (K - 1) * (s - (R - b_)) + (K - 1) * (R - b_) = (K - 1) * s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hle; omega)]
      have h1b : (K - 1) * (R - b_) + (K - 1) * b_ = (K - 1) * R := by rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hble hR; omega)]
      clear * - h1a h1b; omega
    have h2 : (K - f) * RB ≤ (K - f) * R := Nat.mul_le_mul_left _ (by clear * - hR; omega)
    have h3 : (f - 1) * (2 * N) ≤ (K - 1) * (2 * N) := Nat.mul_le_mul_right _ (by clear * - hfK; omega)
    have h4 : (K - 1) * (s - (R - b_)) < (K - 1) * (2 * N + 1) := by
      rw [Nat.mul_add, mul_one]; rw [Nat.mul_add] at hsc_; clear * - h1 h2 h3 hsc_ hb_ hsubR; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h4)
  have h2NS : s - (RW + RB - w - b_) ≤ N := by
    by_cases hle : s ≤ RW + RB - w - b_; clear * - hle; omega
    have h1 : (K - 1) * (s - (RW + RB - w - b_)) + (K - 1) * (RW + RB) = (K - 1) * s + (K - 1) * w + (K - 1) * b_ := by
      have h1a : (K - 1) * (s - (RW + RB - w - b_)) + (K - 1) * (RW + RB - w - b_) = (K - 1) * s := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hle; omega)]
      have h1b : (K - 1) * (RW + RB - w - b_) + (K - 1) * w + (K - 1) * b_ = (K - 1) * (RW + RB) := by
        rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; clear * - hwle hble; omega
      clear * - h1a h1b; omega
    have h2 : (f - 1) * (2 * N + R) = (f - 1) * N + (f - 1) * RW + (f - 1) * RB := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; clear * - hRW hR; omega
    have h3 : (f - 1) * N ≤ (K - 1) * N := Nat.mul_le_mul_right _ (by clear * - hfK; omega)
    have h4 : (K - 1) * (s - (RW + RB - w - b_)) < (K - 1) * (N + 1) := by
      rw [Nat.mul_add, mul_one]; rw [Nat.mul_add] at h1
      clear * - h1 h2 h3 hsc_ hw_ hb_ hsubW hsubB; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h4)
  exact ⟨hcap, h2N, h2NS⟩

private lemma branch4c_m2_lo_ok {s0 s1 s2 N n1c RW RB R w0 w1 b0 b1 : ℕ}
    (hRW : RW = N + n1c) (hR : R = RB + n1c)
    (hw01_le : w0 + w1 ≤ RW) (hb01_le : b0 + b1 ≤ RB)
    (hs_sum : s0 + s1 + s2 = 2 * N + R)
    (hC0_pos : 1 ≤ R - b0) (hC1_pos : 1 ≤ R - b1)
    (hs0_cap : s0 ≤ 2 * (RW - w0) + (RB - b0))
    (hs1_cap : s1 ≤ 2 * (RW - w1) + (RB - b1))
    (hs0_2N : s0 - (R - b0) ≤ 2 * N)
    (hs1_2N : s1 - (R - b1) ≤ 2 * N)
    (hs0_2N_S : s0 - (RW + RB - w0 - b0) ≤ N)
    (hs1_2N_S : s1 - (RW + RB - w1 - b1) ≤ N)
    (hcb_s2_or : 1 ≤ s2 ∨ 1 ≤ RB - (b0 + b1) + n1c) :
    max ((s0 - (R - b0) + 1) / 2) (s0 - (RW + RB - w0 - b0)) ≤ min (RW - w0) (s0 / 2) ∧
    max ((s1 - (R - b1) + 1) / 2) (s1 - (RW + RB - w1 - b1)) ≤ min (RW - w1) (s1 / 2) ∧
    max ((s0 - (R - b0) + 1) / 2) (s0 - (RW + RB - w0 - b0)) +
    max ((s1 - (R - b1) + 1) / 2) (s1 - (RW + RB - w1 - b1)) ≤ N := by
  obtain ⟨q0, hq0⟩ : ∃ v, v = (s0 - (R - b0) + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ v, v = (s1 - (R - b1) + 1) / 2 := ⟨_, rfl⟩
  rw [← hq0, ← hq1]
  have hq0_le : q0 ≤ RW - w0 ∧ q0 ≤ s0 / 2 ∧ q0 ≤ N := by
    clear * - hq0 hs0_cap hC0_pos hs0_2N hR; omega
  have hq1_le : q1 ≤ RW - w1 ∧ q1 ≤ s1 / 2 ∧ q1 ≤ N := by
    clear * - hq1 hs1_cap hC1_pos hs1_2N hR; omega
  have hq0_or : q0 = 0 ∨ (R - b0 < s0 ∧ 2 * q0 ≤ s0 - (R - b0) + 1) := by
    clear * - hq0; omega
  have hq1_or : q1 = 0 ∨ (R - b1 < s1 ∧ 2 * q1 ≤ s1 - (R - b1) + 1) := by
    clear * - hq1; omega
  clear hq0 hq1
  have hS0_le : s0 - (RW + RB - w0 - b0) ≤ RW - w0 ∧ s0 - (RW + RB - w0 - b0) ≤ s0 / 2 := by
    clear * - hs0_cap hw01_le hb01_le; omega
  have hS1_le : s1 - (RW + RB - w1 - b1) ≤ RW - w1 ∧ s1 - (RW + RB - w1 - b1) ≤ s1 / 2 := by
    clear * - hs1_cap hw01_le hb01_le; omega
  refine ⟨max_le (le_min hq0_le.1 hq0_le.2.1) (le_min hS0_le.1 hS0_le.2),
    max_le (le_min hq1_le.1 hq1_le.2.1) (le_min hS1_le.1 hS1_le.2), ?_⟩
  rcases max_choice q0 (s0 - (RW + RB - w0 - b0)) with h0 | h0 <;>
    rcases max_choice q1 (s1 - (RW + RB - w1 - b1)) with h1 | h1 <;>
    rw [h0, h1]
  · rcases hq0_or with h | h
    · clear * - h hq1_le; omega
    · rcases hq1_or with h' | h'
      · clear * - h' hq0_le; omega
      · rcases hcb_s2_or with hc | hc <;> (clear * - h h' hc hs_sum hR hb01_le; omega)
  · rcases hq0_or with h | h
    · clear * - h hs1_2N_S; omega
    · clear * - h hq0_le hs1_cap hs1_2N_S hs_sum hRW hR hw01_le hb01_le; omega
  · rcases hq1_or with h | h
    · clear * - h hs0_2N_S; omega
    · clear * - h hq1_le hs0_cap hs0_2N_S hs_sum hRW hR hw01_le hb01_le; omega
  · clear * - hs0_2N_S hs1_2N_S hs_sum hRW hR hw01_le hb01_le; omega

private lemma branch4c_m2 {d a1 a2 a3 K n1b n1c W1 C1 N : ℕ}
    {a b c : Multiset ℕ} {wb cb : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hKle : K ≤ a1 + a2 - 2) (h2a1 : K + 2 ≤ 2 * a1) (ha3K : K ≤ a3)
    (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1) (hN1 : 1 ≤ N)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hRW_def : (W1 - 3) + exL wb = N + n1c)
    (hn1b_def : n1b = N + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + 2 * N + ((C1 - 3) + exL cb) + n1c = d)
    (hR_pos : 1 ≤ ((C1 - 3) + exL cb) + n1c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨RW, hRW⟩ : ∃ v, v = N + n1c := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (C1 - 3) + exL cb := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, v = RB + n1c := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ v, v = (K * a1) / (a1 + a2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ v, v = (K * a1) % (a1 + a2) := ⟨_, rfl⟩
  have hqr : (a1 + a2) * q + r = K * a1 := by rw [hq, hr]; exact Nat.div_add_mod (K * a1) (a1 + a2)
  have hrl : r < a1 + a2 := by rw [hr]; exact Nat.mod_lt _ (by clear * - ha1; omega)
  have hsc := prop_f_scale_bounds (lo_f := 2) (SR := 2 * N + R) hK ha1 h12 h23 h2a1 ha3K hKle
    (by clear * - hsum hd_c hRB hR; omega) (Or.inl rfl) hgcd_a
  dsimp only at hsc
  obtain ⟨f0_0, hf0_0⟩ : ∃ v, v = max 2 (q + 1) := ⟨_, rfl⟩
  obtain ⟨f1_0, hf1_0⟩ : ∃ v, v = K + 1 - f0_0 := ⟨_, rfl⟩
  rw [← hq, ← hf0_0, ← hf1_0] at hsc
  rcases hsc with ⟨hf0_2, hf0_a1, hf0_K, hf1_2, hf1_a2, hf1_K, hf01, hsc0, hsc1⟩
  by_cases hR1_3odd : R = 1 ∧ (a1 - f0_0) % 2 = 1 ∧ (a2 - f1_0) % 2 = 1 ∧ (a3 - K) % 2 = 1
  · exact branch4c_m2_r1_odd ha1 h12 h23 hsum ha_eq hgcd_a hb_eq hc_eq hK hKle h2a1 ha3K hW1 hC1 hN1
      hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hR1_3odd.1 hRW_def hn1b_def hd_c
      hqr hrl hf0_0 hf1_0 ⟨hf0_2, hf0_a1, hf0_K⟩ ⟨hf1_2, hf1_a2, hf1_K⟩ hf01 hsc0 hsc1
      hR1_3odd.2.1 hR1_3odd.2.2.1 hR1_3odd.2.2.2
  · have hs_sum : (a1 - f0_0) + (a2 - f1_0) + (a3 - K) = 2 * N + R := by
      clear * - hsum hd_c hRB hR hf0_a1 hf1_a2 ha3K hf01; omega
    have hpar : (a1 - f0_0) % 2 + (a2 - f1_0) % 2 + (a3 - K) % 2 ≤ R := by
      clear * - hR1_3odd hR_pos hRB hR hs_sum
      by_cases hR3 : 3 ≤ R; omega
      by_cases hR2 : R = 2; omega
      omega
    have hcb_s2_or := branch4c_m2_cb_s2_or h12 h23 hsum hK hC1 hN1 hcb_len hcb_pw hcb_ge2 hcb_le hRB hd_c hR_pos
      ⟨by clear * - hf0_2; omega, by clear * - hf0_K hK; omega⟩
      ⟨by clear * - hf1_2; omega, by clear * - hf1_K hK; omega⟩ hf01
      (fun h => by clear * - h hf1_K hK; omega)
    have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0_0) (k1 := K - f1_0)
      (by clear * - hwb_len hf0_K hf1_K hf01 hK; omega)
      (by clear * - hf0_K hf1_K hf01 hK; omega : K = 1 + 0 + (K - f0_0) + (K - f1_0))
      (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
    have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0_0) (k1 := K - f1_0)
      (by clear * - hcb_len hf0_K hf1_K hf01 hK; omega)
      (by clear * - hf0_K hf1_K hf01 hK; omega : K = 1 + 0 + (K - f0_0) + (K - f1_0))
      (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
    have hw0_b := hwb_b.1; have hw1_b := hwb_b.2.2.1; have hw01 := hwb_b.2.2.2.2
    have hb0_b := hcb_b.1; have hb1_b := hcb_b.2.2.1; have hb01 := hcb_b.2.2.2.2
    simp only [List.drop_zero] at hw0_b hw1_b hw01 hb0_b hb1_b hb01
    clear hwb_b hcb_b
    have hw01_le : exL (wb.drop (K - f1_0)) + exL (wb.drop (K - f0_0)) ≤ RW := by clear * - hw01 hRW_def hRW; omega
    have hb01_le : exL (cb.drop (K - f1_0)) + exL (cb.drop (K - f0_0)) ≤ RB := by clear * - hb01 hRB; omega
    have hC0_pos : 1 ≤ R - exL (cb.drop (K - f1_0)) := by
      have : (K - 1) * exL (cb.drop (K - f1_0)) < (K - 1) * R := by
        have h1 : (K - f0_0) * RB ≤ (K - 2) * R := Nat.mul_le_mul (by clear * - hf0_2; omega) (by clear * - hR; omega)
        have h2 : (K - 2) * R + R = (K - 1) * R := by
          calc _ = (K - 2) * R + 1 * R := by rw [one_mul]
            _ = ((K - 2) + 1) * R := by rw [← Nat.add_mul]
            _ = (K - 1) * R := by congr 1; clear * - hK; omega
        clear * - hb0_b h1 h2 hR_pos hRB hR; omega
      have := Nat.lt_of_mul_lt_mul_left this; omega
    have hC1_pos : 1 ≤ R - exL (cb.drop (K - f0_0)) := by
      have : (K - 1) * exL (cb.drop (K - f0_0)) < (K - 1) * R := by
        have h1 : (K - f1_0) * RB ≤ (K - 2) * R := Nat.mul_le_mul (by clear * - hf1_2; omega) (by clear * - hR; omega)
        have h2 : (K - 2) * R + R = (K - 1) * R := by
          calc _ = (K - 2) * R + 1 * R := by rw [one_mul]
            _ = ((K - 2) + 1) * R := by rw [← Nat.add_mul]
            _ = (K - 1) * R := by congr 1; clear * - hK; omega
        clear * - hb1_b h1 h2 hR_pos hRB hR; omega
      have := Nat.lt_of_mul_lt_mul_left this; omega
    rcases branch4c_m2_scale_bin hRW hR hf0_2 hf0_K hsc0 hw0_b hb0_b
        (by clear * - hw01_le; omega) (by clear * - hb01_le; omega) with ⟨hs0_cap, hs0_2N, hs0_2N_S⟩
    rcases branch4c_m2_scale_bin hRW hR hf1_2 hf1_K hsc1 hw1_b hb1_b
        (by clear * - hw01_le; omega) (by clear * - hb01_le; omega) with ⟨hs1_cap, hs1_2N, hs1_2N_S⟩
    refine branch4c_m2_run hb_eq hc_eq hK hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
      hRW hRB hR hRW_def hn1b_def hd_c a1 a2 a3 f0_0 f1_0 ha_eq hsum
      ⟨by clear * - hf0_2; omega, hf0_a1, by clear * - hf0_K; omega⟩
      ⟨by clear * - hf1_2; omega, hf1_a2, by clear * - hf1_K; omega⟩
      ha3K hf01 ?_
    dsimp only
    have hhi_sum := branch4c_m2_hi_sum ha1 h12 h23 hK ha3K hN1 hRW hR (by clear * - hR_pos hRB hR; omega)
      hqr hf0_0 hf1_0 hf0_2 hf0_a1 hf0_K hf1_2 hf1_a2 hf1_K hf01 hsc0 hsc1 hR1_3odd hs_sum hpar
      hw0_b hw1_b hw01_le hb01_le hs0_cap hs1_cap
    have hlo_ok := branch4c_m2_lo_ok hRW hR hw01_le hb01_le hs_sum hC0_pos hC1_pos
      hs0_cap hs1_cap hs0_2N hs1_2N hs0_2N_S hs1_2N_S hcb_s2_or
    exact ⟨hlo_ok.1, hlo_ok.2.1, hlo_ok.2.2, hhi_sum⟩

private lemma sum_take_mul_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·)) {p q k : ℕ}
    (hpq : p ≤ q) (hpk : p * L.length ≤ q * k) :
    p * L.sum ≤ q * (L.take k).sum := by
  by_cases hlk : L.length ≤ k
  · rw [List.take_of_length_le hlk]; exact Nat.mul_le_mul_right _ hpq
  · by_cases hk0 : k = 0
    · subst hk0; simp at hpk; rcases hpk with rfl | h0; simp; rw [h0]; simp
    · have hk_pos : 1 ≤ k := by omega
      have hneA : L.take k ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_take_of_le (by omega)] at this; simp at this; omega
      obtain ⟨m, hm⟩ : ∃ v, v = (L.take k).getLast hneA := ⟨_, rfl⟩
      have hA_len : (L.take k).length = k := List.length_take_of_le (by omega)
      have hB_len : (L.drop k).length = L.length - k := List.length_drop
      have hA_ge : ∀ x ∈ L.take k, m ≤ x := fun x hx => by
        have hsp := (List.dropLast_append_getLast hneA).symm
        have hpwA : (L.take k).Pairwise (· ≥ ·) := hpw.sublist (List.take_sublist _ _)
        have hpw' := hsp ▸ hpwA
        have hx' : x ∈ (L.take k).dropLast ∨ x = (L.take k).getLast hneA := by rw [hsp] at hx; simp at hx; exact hx
        rcases hx' with hdl | rfl
        · rw [hm]; exact (List.pairwise_append.mp hpw').2.2 x hdl _ List.mem_cons_self
        · rw [hm]
      have hB_le : ∀ y ∈ L.drop k, y ≤ m := fun y hy => by
        rw [hm]; exact list_take_drop_ge hpw k _ (List.getLast_mem hneA) y hy
      have hkm_le : k * m ≤ (L.take k).sum := by
        have hsum_ge : ∀ A : List ℕ, (∀ x ∈ A, m ≤ x) → A.length * m ≤ A.sum := fun A hA => by
          induction A with | nil => simp | cons u s ih =>
            have := hA u List.mem_cons_self; have := ih (fun v hv => hA v (List.mem_cons_of_mem u hv))
            simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul] at *; omega
        have := hsum_ge (L.take k) hA_ge; rwa [hA_len] at this
      have hB_sum_le : (L.drop k).sum ≤ (L.length - k) * m := by
        have hsum_le : ∀ B : List ℕ, (∀ y ∈ B, y ≤ m) → B.sum ≤ B.length * m := fun B hB => by
          induction B with | nil => simp | cons u s ih =>
            have := hB u List.mem_cons_self; have := ih (fun v hv => hB v (List.mem_cons_of_mem u hv))
            simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul] at *; omega
        have := hsum_le (L.drop k) hB_le; rwa [hB_len] at this
      have hsp : L.sum = (L.take k).sum + (L.drop k).sum := by rw [← List.sum_append, List.take_append_drop]
      have hkB : k * (L.drop k).sum ≤ (L.length - k) * (L.take k).sum := by
        calc k * (L.drop k).sum ≤ k * ((L.length - k) * m) := Nat.mul_le_mul_left k hB_sum_le
          _ = (L.length - k) * (k * m) := by ring
          _ ≤ (L.length - k) * (L.take k).sum := Nat.mul_le_mul_left _ hkm_le
      have hkL : k * L.sum ≤ L.length * (L.take k).sum := by
        have h1 : k * (L.take k).sum + (L.length - k) * (L.take k).sum = L.length * (L.take k).sum := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        rw [hsp, Nat.mul_add]; omega
      have hkp : k * (p * L.sum) ≤ k * (q * (L.take k).sum) := by
        calc k * (p * L.sum) = p * (k * L.sum) := by ring
          _ ≤ p * (L.length * (L.take k).sum) := Nat.mul_le_mul_left p hkL
          _ = (p * L.length) * (L.take k).sum := by ring
          _ ≤ (q * k) * (L.take k).sum := Nat.mul_le_mul_right _ hpk
          _ = k * (q * (L.take k).sum) := by ring
      exact Nat.le_of_mul_le_mul_left hkp (by omega)

private lemma sum_sub_len_take_mul_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    (hge : ∀ x ∈ L, 2 ≤ x) {p q k : ℕ} (hpq : p ≤ q) (hpk : p * L.length ≤ q * k) :
    p * (L.sum - L.length) ≤ q * ((L.take k).sum - min k L.length) := by
  let L1 := L.map (fun x => x - 1)
  have hpw1 : L1.Pairwise (· ≥ ·) := by rw [List.pairwise_map]; exact hpw.imp (fun {x y} hxy => by omega)
  have hsum_sub : ∀ (A : List ℕ), (∀ x ∈ A, 2 ≤ x) → (A.map (fun x => x - 1)).sum = A.sum - A.length := by
    intro A hA; induction A with | nil => simp | cons y t ih =>
      have hy := hA y List.mem_cons_self; have ht := ih (fun x hx => hA x (List.mem_cons_of_mem y hx))
      have hts : t.length ≤ t.sum := by have := exL_sum_add t (fun x hx => hA x (List.mem_cons_of_mem y hx)); omega
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ht ⊢; omega
  have h1 := sum_take_mul_ge hpw1 hpq (by simp [L1]; exact hpk)
  have h2 : L1.sum = L.sum - L.length := hsum_sub L hge
  have h3 : (L1.take k).sum = (L.take k).sum - min k L.length := by
    rw [← List.map_take, hsum_sub (L.take k) (fun x hx => hge x (List.mem_of_mem_take hx)), List.length_take]
  rw [h2, h3] at h1; exact h1

private lemma branch4c_k3m3r2 {d a1 a2 a3 n1b W1 : ℕ}
    {a b c : Multiset ℕ} {wb items : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1) (hgcd_c : c.gcd = 1)
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = (3 : ℕ) ::ₘ ((([3, 3] : List ℕ) : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate 0 1))
    (h2a1 : 5 ≤ 2 * a1) (ha3K : 3 ≤ a3) (hW1 : 3 ≤ W1)
    (hwb_len : wb.length = 2) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hit_pw : items.Pairwise (· ≥ ·)) (hit_b : ∀ x ∈ items, 2 ≤ x ∧ x ≤ 3) (h3_in : 3 ∈ items)
    (hRW_def : (W1 - 3) + exL wb = items.length + 0)
    (hn1b_def : n1b = (items.sum - items.length) + 2)
    (hd_c : 7 + items.sum + 2 + 0 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨p, hp⟩ : ∃ v, v = items.count 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ v, v = items.count 2 := ⟨_, rfl⟩
  have hit_mset : (items : Multiset ℕ) = Multiset.replicate p 3 + Multiset.replicate q 2 := by
    have hsplit : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x ∧ x ≤ 3) →
        (L : Multiset ℕ) = Multiset.replicate (L.count 3) 3 + Multiset.replicate (L.count 2) 2 := fun L hL => by
      induction L with
      | nil => simp
      | cons x t ih =>
        have hx := hL x List.mem_cons_self
        have ht := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        by_cases hx3 : x = 3
        · subst hx3; simp only [mcoe_cons, List.count_cons_self, List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
            Multiset.replicate_succ, mcons_eq_add]; rw [ht]; abel
        · have hx2 : x = 2 := by omega
          subst hx2; simp only [mcoe_cons, List.count_cons_self, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
            Multiset.replicate_succ, mcons_eq_add]; rw [ht]; abel
    rw [hp, hq]; exact hsplit items hit_b
  have hit_len : items.length = p + q := by
    have := congrArg Multiset.card hit_mset; simpa using this
  have hit_sum : items.sum = 3 * p + 2 * q := by
    have := congrArg Multiset.sum hit_mset; simp [Nat.mul_comm] at this; omega
  have hp1 : 1 ≤ p := by rw [hp]; exact List.count_pos_iff.mpr h3_in
  have hq1 : 1 ≤ q := by
    by_contra hlt; have hq0 : q = 0 := by omega
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact Multiset.cons_ne_zero
    rcases exists_ne_of_gcd_one hgcd_c hc_ne (by decide : 2 ≤ 3) with ⟨y, hyc, hyne⟩
    rw [hc_eq, hit_mset, hq0] at hyc
    simp only [Multiset.replicate_zero, add_zero, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hyc
    rcases hyc with rfl | (rfl | rfl) | hrep
    · exact hyne rfl
    · exact hyne rfl
    · exact hyne rfl
    · exact hyne (Multiset.mem_replicate.mp hrep).2
  have hcb_pw : ([3, 3] : List ℕ).Pairwise (· ≥ ·) := by decide
  have hcb_ge2 : ∀ x ∈ ([3, 3] : List ℕ), 2 ≤ x := by decide
  have hcb_le : ∀ x ∈ ([3, 3] : List ℕ), x ≤ 3 := by decide
  have hcb_d0 : exL ([3, 3] : List ℕ) = 2 := rfl
  have hcb_d1 : exL (([3, 3] : List ℕ).drop 1) = 1 := rfl
  have hcb_d2 : exL (([3, 3] : List ℕ).drop 2) = 0 := rfl
  have hit_ge2 : ∀ x ∈ items, 2 ≤ x := fun x hx => (hit_b x hx).1
  have hrun_223 : ∀ (x0 x1 x2 p0 q0 p1 q1 : ℕ),
      a = {x0, x1, x2} → x0 + x1 + x2 = d → 2 ≤ x0 → 2 ≤ x1 → 3 ≤ x2 →
      p0 + p1 ≤ p → q0 + q1 ≤ q →
      3 * p0 + 2 * q0 ≤ x0 - 2 → (x0 - 2) - (3 * p0 + 2 * q0) ≤ 1 →
      3 * p1 + 2 * q1 ≤ x1 - 2 → (x1 - 2) - (3 * p1 + 2 * q1) ≤ 1 →
      3 * (p - p0 - p1) + 2 * (q - q0 - q1) ≤ x2 - 3 →
      exL (wb.drop 1) + (p0 + q0) ≤ p + q → exL (wb.drop 1) + (p1 + q1) ≤ p + q →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro x0 x1 x2 p0 q0 p1 q1 ha' hd' hx0 hx1 hx2 hps hqs hs0 he0 hs1 he1 hs2 hk0 hk1
    let B0 := List.replicate p0 3 ++ List.replicate q0 2
    let B1 := List.replicate p1 3 ++ List.replicate q1 2
    let B2 := List.replicate (p - p0 - p1) 3 ++ List.replicate (q - q0 - q1) 2
    have hperm : (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) := by
      rw [hit_mset]; simp only [B0, B1, B2, ← Multiset.coe_add, Multiset.coe_replicate]
      have hp' : Multiset.replicate p0 3 + Multiset.replicate p1 3 + Multiset.replicate (p - p0 - p1) 3 = Multiset.replicate p 3 := by
        simp only [← Multiset.replicate_add]; congr 1; omega
      have hq' : Multiset.replicate q0 2 + Multiset.replicate q1 2 + Multiset.replicate (q - q0 - q1) 2 = Multiset.replicate q 2 := by
        simp only [← Multiset.replicate_add]; congr 1; omega
      rw [← hp', ← hq']; abel
    have hlenB : ∀ a b, (List.replicate a 3 ++ List.replicate b 2).length = a + b := fun a b => by simp
    have hsumB : ∀ a b, (List.replicate a 3 ++ List.replicate b 2).sum = 3 * a + 2 * b := fun a b => by
      simp; omega
    refine thetaOpp_exec (K := 3) (f0 := 2) (f1 := 2) (f2 := 3) (wb := wb) (cb := [3, 3])
      (items := items) (B0 := B0) (B1 := B1) (B2 := B2)
      ha' hb_eq hc_eq hd' (by decide) hW1 le_rfl hwb_len hwb_pw hwb_ge2 hwb_le rfl hcb_pw hcb_ge2 hcb_le
      hit_ge2 hRW_def (by simpa [exL] using hn1b_def) (by simpa [exL] using hd_c)
      (by decide) (by decide) (by decide) ⟨hx0, by decide⟩ ⟨hx1, by decide⟩ ⟨hx2, le_rfl⟩ rfl (Or.inl rfl)
      hperm (by simpa [B0, hsumB] using hs0) (by simpa [B1, hsumB] using hs1) (by simpa [B2, hsumB] using hs2)
      (by simp only [B0, hlenB, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, List.drop_zero]; clear * - hk0 hRW_def hit_len; omega)
      (by simp only [B1, hlenB, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, List.drop_zero]; clear * - hk1 hRW_def hit_len; omega)
      (by simp only [B1, B2, hsumB, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, List.drop_zero, hcb_d1, hcb_d0]; clear * - hd' hd_c hit_sum hx0 hx1 hx2 hps hqs hs0 he0 hs1 he1 hs2; omega)
      (by simp only [B0, B2, hsumB, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, List.drop_zero, hcb_d1, hcb_d0]; clear * - hd' hd_c hit_sum hx0 hx1 hx2 hps hqs hs0 he0 hs1 he1 hs2; omega)
      (by simp only [B1, B2, hsumB, hlenB, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, List.drop_zero, hcb_d1, hcb_d0]; clear * - hk0 hd' hd_c hit_sum hx0 hx1 hx2 hps hqs hs0 he0 hs1 he1 hs2; omega)
      (by simp only [B0, B2, hsumB, hlenB, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self, List.drop_zero, hcb_d1, hcb_d0]; clear * - hk1 hd' hd_c hit_sum hx0 hx1 hx2 hps hqs hs0 he0 hs1 he1 hs2; omega)
  have hrun_313 : ∀ (x0 x1 x2 p0 p1 : ℕ),
      a = {x0, x1, x2} → x0 + x1 + x2 = d → 3 ≤ x0 → 1 ≤ x1 → 3 ≤ x2 →
      p0 + p1 ≤ p → 3 * p0 ≤ x0 - 3 → (x0 - 3) - 3 * p0 ≤ 2 →
      3 * p1 = x1 - 1 → 3 * (p - p0 - p1) + 2 * q ≤ x2 - 3 →
      p1 ≤ W1 - 3 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro x0 x1 x2 p0 p1 ha' hd' hx0 hx1 hx2 hps hs0 he0 hs1 hs2 hp1w
    let B0 := List.replicate p0 3
    let B1 := List.replicate p1 3
    let B2 := List.replicate (p - p0 - p1) 3 ++ List.replicate q 2
    have hperm : (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) := by
      rw [hit_mset]; simp only [B0, B1, B2, ← Multiset.coe_add, Multiset.coe_replicate]
      have hp' : Multiset.replicate p0 3 + Multiset.replicate p1 3 + Multiset.replicate (p - p0 - p1) 3 = Multiset.replicate p 3 := by
        simp only [← Multiset.replicate_add]; congr 1; omega
      rw [← hp']; abel
    have hwb_d2 : exL (wb.drop 2) = 0 := by rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
    refine thetaOpp_exec (K := 3) (f0 := 3) (f1 := 1) (f2 := 3) (wb := wb) (cb := [3, 3])
      (items := items) (B0 := B0) (B1 := B1) (B2 := B2)
      ha' hb_eq hc_eq hd' (by decide) hW1 le_rfl hwb_len hwb_pw hwb_ge2 hwb_le rfl hcb_pw hcb_ge2 hcb_le
      hit_ge2 hRW_def (by simpa [exL] using hn1b_def) (by simpa [exL] using hd_c)
      (by decide) (by decide) (by decide) ⟨hx0, le_rfl⟩ ⟨hx1, by decide⟩ ⟨hx2, le_rfl⟩ rfl (Or.inl rfl)
      hperm
      (by simp only [B0, List.sum_replicate, smul_eq_mul]; clear * - hs0; omega)
      (by simp only [B1, List.sum_replicate, smul_eq_mul]; clear * - hs1; omega)
      (by simp only [B2, List.sum_append, List.sum_replicate, smul_eq_mul]; clear * - hs2; omega)
      (by simp only [B0, show (3 : ℕ) - 1 = 2 from rfl, Nat.sub_self, List.drop_zero, hwb_d2, List.length_replicate]; clear * - hRW_def hit_len hps; omega)
      (by simp only [B1, Nat.sub_self, List.drop_zero, List.length_replicate]; clear * - hp1w hRW_def; omega)
      (by simp only [B1, B2, show (3 : ℕ) - 1 = 2 from rfl, Nat.sub_self, List.drop_zero, hcb_d2, hcb_d0]; omega)
      (by simp only [B0, B2, Nat.sub_self, List.drop_zero, hcb_d0, List.sum_append, List.sum_replicate, smul_eq_mul]; clear * - hd' hd_c hit_sum hx0 hx1 hx2 hps hs0 he0 hs1 hs2; omega)
      (by simp only [B1, B2, hwb_d2, show (3 : ℕ) - 1 = 2 from rfl, Nat.sub_self, List.drop_zero, hcb_d2, hcb_d0]; omega)
      (by simp only [B0, B2, Nat.sub_self, List.drop_zero, hcb_d0, List.sum_append, List.sum_replicate, List.length_append, List.length_replicate, smul_eq_mul]; clear * - hRW_def hit_len hit_sum hd' hd_c hx0 hx1 hx2 hps hs0 he0 hs1 hs2 hp1w; omega)
  have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := 1) (k1 := 1) (by omega) (by decide : 3 = 1 + 0 + 1 + 1) (by omega : (W1 - 3) + exL wb = p + q)
  have hw1_2 : 2 * exL (wb.drop 1) ≤ p + q := by have := hwb_b.1; simp only [List.drop_zero] at this; omega
  have hw1_3 : 3 * exL (wb.drop 1) ≤ p + q + 1 := by have := hwb_b.2.1; simp only [List.drop_zero] at this; omega
  clear hwb_b
  have hW1_ub : p + q ≤ 3 * (W1 - 3) + 2 := by
    rcases List.length_eq_two.mp hwb_len with ⟨u, v, huv⟩
    have hu := hwb_le u (by rw [huv]; simp); have hv := hwb_le v (by rw [huv]; simp)
    rw [huv] at hRW_def; simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hRW_def; omega
  by_cases h441 : a1 = 4 ∧ a2 = 4 ∧ q = 1
  · rcases h441 with ⟨ha1_4, ha2_4, hq_1⟩
    have hp2 : 2 ≤ p := by
      by_contra hlt; have hp_1 : p = 1 := by omega
      have ha3_6 : a3 = 6 := by omega
      rw [ha1_4, ha2_4, ha3_6] at hgcd_a; exact absurd hgcd_a (by decide)
    exact hrun_313 a1 a2 a3 0 1 ha_eq hsum (by omega) (by omega) ha3K (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · by_cases hspec : q = 1 ∧ a1 % 3 = 1 ∧ a2 % 3 = 1
    · rcases hspec with ⟨hq_1, hm1, hm2⟩
      have ha3_m0 : a3 % 3 = 0 := by clear * - hsum hd_c hit_sum hq_1 hm1 hm2; omega
      have ha2_ge7 : 7 ≤ a2 := by clear * - h441 hq_1 hm1 hm2 h2a1 h12; omega
      by_cases h313_ok : (a1 - 1) / 3 ≤ W1 - 3 ∧ (a1 - 1) / 3 ≤ p
      · exact hrun_313 a2 a1 a3 ((a2 - 4) / 3) ((a1 - 1) / 3)
          (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) (by clear * - hsum; omega)
          (by clear * - h2a1 h12 hm2; omega) (by clear * - ha1; omega) ha3K
          (by clear * - hsum hd_c hit_sum hq_1 hm1 hm2 h12 h23 h2a1 ha2_ge7 h313_ok; omega)
          (by clear * - hm2 h2a1 h12; omega) (by clear * - hm2 h2a1 h12; omega)
          (by clear * - hm1 h2a1; omega)
          (by clear * - hsum hd_c hit_sum hq_1 hm1 hm2 h12 h23 h2a1 ha3K; omega) h313_ok.1
      · -- Use f=(2,2,3) on (a1, a3, a2):
        obtain ⟨p0, hp0⟩ : ∃ v, v = min p ((a1 - 2) / 3) := ⟨_, rfl⟩
        obtain ⟨p1, hp1⟩ : ∃ v, v = min (p - p0) ((a3 - 2) / 3) := ⟨_, rfl⟩
        have hwb_ge_w1 : exL (wb.drop 1) ≤ W1 - 2 := by
          rcases List.length_eq_two.mp hwb_len with ⟨u, v, huv⟩
          have hv := hwb_le v (by rw [huv]; simp)
          rw [huv]; simp only [List.drop_succ_cons, List.drop_zero, exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
        clear h441
        exact hrun_223 a1 a3 a2 p0 1 p1 0
          (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) (by clear * - hsum; omega)
          (by clear * - ha1; omega) (by clear * - ha3K; omega) (by clear * - h2a1 h12; omega)
          (by clear * - hp0 hp1; omega) (by clear * - hq_1; omega)
          (by clear * - hp0 hm1 h2a1; omega) (by clear * - hp0 hm1 h2a1 h12 h23 hsum hd_c hit_sum hq_1; omega)
          (by clear * - hp1 ha3K; omega) (by clear * - hp0 hp1 ha3_m0 hm1 hm2 h2a1 h12 h23 hsum hd_c hit_sum hq_1; omega)
          (by clear * - hp0 hp1 ha3_m0 hm1 hm2 h2a1 h12 h23 hsum hd_c hit_sum hq_1; omega)
          (by clear * - hp0 hw1_2 hw1_3 hwb_ge_w1 hW1_ub h313_ok hm1 h2a1 hq_1 hp1 hsum hd_c hit_sum h12 h23 ha3_m0 ha2_ge7; omega)
          (by clear * - hp0 hp1 hw1_2 hw1_3 hwb_ge_w1 hW1_ub h313_ok hm1 hm2 ha3_m0 h2a1 h12 h23 hsum hd_c hit_sum hq_1 ha2_ge7; omega)
    · -- General case: f=(2,2,3) on (a1, a2, a3) or (a2, a1, a3) (put any ≡ 1 mod 3 first if q = 1):
      have hpick : ∃ x0 x1 : ℕ, a = {x0, x1, a3} ∧ x0 + x1 + a3 = d ∧ 3 ≤ x0 ∧ 3 ≤ x1 ∧
          x0 ≤ a3 ∧ x1 ≤ a3 ∧ (q = 1 → ¬ (x1 % 3 = 1)) ∧ (x0 ≤ x1 ∨ (q = 1 ∧ x0 % 3 = 1 ∧ ¬ (x1 % 3 = 1))) := by
        by_cases hswap : q = 1 ∧ a2 % 3 = 1
        · exact ⟨a2, a1, by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
            by clear * - hsum; omega, by clear * - h2a1 h12; omega, by clear * - h2a1; omega,
            h23, le_trans h12 h23,
            fun _ => by clear * - hswap hspec; omega, Or.inr ⟨hswap.1, hswap.2, by clear * - hswap hspec; omega⟩⟩
        · exact ⟨a1, a2, ha_eq, hsum, by clear * - h2a1; omega, by clear * - h2a1 h12; omega,
            le_trans h12 h23, h23,
            fun hq1' => by clear * - hswap hq1'; omega, Or.inl h12⟩
      clear h441 hspec
      rcases hpick with ⟨x0, x1, ha', hd', hx0, hx1, hx0_le, hx1_le, hq1_x1, hord⟩
      obtain ⟨p0, hp0⟩ : ∃ v, v = min p ((x0 - 2) / 3) := ⟨_, rfl⟩
      obtain ⟨q0, hq0⟩ : ∃ v, v = ((x0 - 2) - 3 * p0) / 2 := ⟨_, rfl⟩
      obtain ⟨p1, hp1'⟩ : ∃ v, v = min (p - p0) ((x1 - 2) / 3) := ⟨_, rfl⟩
      obtain ⟨q1, hq1'⟩ : ∃ v, v = ((x1 - 2) - 3 * p1) / 2 := ⟨_, rfl⟩
      exact hrun_223 x0 x1 a3 p0 q0 p1 q1 ha' hd' (by clear * - hx0; omega) (by clear * - hx1; omega) ha3K
        (by clear * - hp0 hp1'; omega)
        (by clear * - hp0 hq0 hp1' hq1' hd' hd_c hit_sum hx0 hx1 hx0_le hx1_le hq1_x1 hp1 hq1; omega)
        (by clear * - hp0 hq0; omega) (by clear * - hp0 hq0; omega)
        (by clear * - hp1' hq1'; omega) (by clear * - hp1' hq1'; omega)
        (by
          clear * - hp0 hq0 hp1' hq1' hd' hd_c hit_sum hx0 hx1 hx0_le hx1_le hq1_x1 hp1 hq1 ha3K
          by_cases hq_eq1 : q = 1
          · have := hq1_x1 hq_eq1; omega
          · omega)
        (by clear * - hp0 hq0 hw1_2 hw1_3 hd' hd_c hit_sum hx0 hx1 hx0_le hx1_le hord hp1 hq1; rcases hord with h | h <;> omega)
        (by
          clear * - hp0 hq0 hp1' hq1' hw1_2 hw1_3 hd' hd_c hit_sum hx0 hx1 hx0_le hx1_le hord hq1_x1 hp1 hq1
          by_cases hq_eq1 : q = 1
          · have := hq1_x1 hq_eq1; rcases hord with h | h <;> omega
          · rcases hord with h | h <;> omega)

private lemma branch4c_k4m3r3_bounds {d a1 a2 a3 p q w0 w1 p0 q0 p1 q1 : ℕ}
    (hsum : a1 + a2 + a3 = d) (hd : 9 + (3 * p + 2 * q) + 3 + 0 = d)
    (h2a1 : 6 ≤ 2 * a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (ha3K : 4 ≤ a3)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hw0_3 : 3 * w0 ≤ 2 * (p + q)) (hw0_2 : 2 * w0 ≤ p + q + 1)
    (hw1_3 : 3 * w1 ≤ p + q) (hw1_4 : 4 * w1 ≤ p + q + 1)
    (hp0 : p0 = min p ((a1 - 2) / 3)) (hq0 : q0 = ((a1 - 2) - 3 * p0) / 2)
    (hp1' : p1 = min (p - p0) ((a2 - 3) / 3))
    (hq1_sp : ((a2 - 3) - 3 * p1 ≤ 2 ∧ q1 = 0) ∨ (3 ≤ (a2 - 3) - 3 * p1 ∧ q1 = ((a2 - 3) - 3 * p1 - 1) / 2)) :
    p0 + p1 + (p - p0 - p1) = p ∧
    q0 + q1 + (q - q0 - q1) = q ∧
    3 * p0 + 2 * q0 ≤ a1 - 2 ∧
    3 * p1 + 2 * q1 ≤ a2 - 3 ∧
    3 * (p - p0 - p1) + 2 * (q - q0 - q1) ≤ a3 - 4 ∧
    w0 + (p0 + q0) ≤ p + q ∧
    w1 + (p1 + q1) ≤ p + q ∧
    2 ≤ ((a2 - 3) - (3 * p1 + 2 * q1)) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) ∧
    1 ≤ ((a1 - 2) - (3 * p0 + 2 * q0)) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) ∧
    w0 + 2 ≤ ((a2 - 3) - (3 * p1 + 2 * q1)) + (p1 + q1) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) + ((p - p0 - p1) + (q - q0 - q1)) ∧
    w1 + 1 ≤ ((a1 - 2) - (3 * p0 + 2 * q0)) + (p0 + q0) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) + ((p - p0 - p1) + (q - q0 - q1)) := by
  have hp0_or : (p0 = p ∧ 3 * p0 ≤ a1 - 2) ∨ (p0 < p ∧ 3 * p0 ≤ a1 - 2 ∧ a1 - 2 ≤ 3 * p0 + 2) := by
    clear * - hp0; omega
  have hq0_le : 2 * q0 ≤ (a1 - 2) - 3 * p0 ∧ (a1 - 2) - 3 * p0 ≤ 2 * q0 + 1 := by
    clear * - hq0; omega
  have hp1_or : (p1 = p - p0 ∧ 3 * p1 ≤ a2 - 3) ∨ (p1 < p - p0 ∧ 3 * p1 ≤ a2 - 3 ∧ a2 - 3 ≤ 3 * p1 + 2) := by
    clear * - hp1'; omega
  have hq1_le : ((a2 - 3) - 3 * p1 ≤ 2 ∧ q1 = 0) ∨
      (3 ≤ (a2 - 3) - 3 * p1 ∧ 2 * q1 + 1 ≤ (a2 - 3) - 3 * p1 ∧ (a2 - 3) - 3 * p1 ≤ 2 * q1 + 2) := by
    clear * - hq1_sp
    rcases hq1_sp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, by omega, by omega⟩
  clear hp0 hq0 hp1' hq1_sp
  have hp_sum : p0 + p1 + (p - p0 - p1) = p := by
    clear * - hp0_or hp1_or; rcases hp0_or with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hp1_or with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
  have hB0_s : 3 * p0 + 2 * q0 ≤ a1 - 2 := by
    clear * - hp0_or hq0_le; rcases hp0_or with ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  have hB1_s : 3 * p1 + 2 * q1 ≤ a2 - 3 := by
    clear * - hp1_or hq1_le; rcases hp1_or with ⟨_, h⟩ | ⟨_, h, _⟩ <;> rcases hq1_le with ⟨_, h'⟩ | ⟨_, h', _⟩ <;> omega
  have hq_B2 : q0 + q1 + (q - q0 - q1) = q ∧ 3 * (p - p0 - p1) + 2 * (q - q0 - q1) ≤ a3 - 4 := by
    clear * - hp0_or hq0_le hp1_or hq1_le hsum hd h2a1 h12 h23 ha3K hp1 hq1
    rcases hp0_or with ⟨hp0a, hp0b⟩ | ⟨hp0a, hp0b, hp0c⟩
    · rcases hp1_or with ⟨hp1a, hp1b⟩ | ⟨hp1a, _, _⟩
      · rcases hq1_le with ⟨hq1a, hq1b⟩ | ⟨hq1a, hq1b, hq1c⟩ <;> exact ⟨by omega, by omega⟩
      · omega
    · rcases hp1_or with ⟨hp1a, hp1b⟩ | ⟨hp1a, hp1b, hp1c⟩
      · rcases hq1_le with ⟨hq1a, hq1b⟩ | ⟨hq1a, hq1b, hq1c⟩ <;> exact ⟨by omega, by omega⟩
      · rcases hq1_le with ⟨hq1a, hq1b⟩ | ⟨hq1a, _, _⟩
        · exact ⟨by omega, by omega⟩
        · omega
  have hW0_ok : w0 + (p0 + q0) ≤ p + q := by
    clear * - hp0_or hq0_le hw0_3 hw0_2 hsum hd h2a1 h12 h23 hp1 hq1
    rcases hp0_or with ⟨hp0a, hp0b⟩ | ⟨hp0a, hp0b, hp0c⟩ <;> omega
  have hW1_ok : w1 + (p1 + q1) ≤ p + q := by
    clear * - hp0_or hq0_le hp1_or hq1_le hw1_3 hw1_4 hsum hd h2a1 h12 h23 ha3K hp1 hq1
    rcases hp0_or with ⟨hp0a, hp0b⟩ | ⟨hp0a, hp0b, hp0c⟩
    · rcases hp1_or with ⟨hp1a, hp1b⟩ | ⟨hp1a, _, _⟩
      · rcases hq1_le with ⟨hq1a, hq1b⟩ | ⟨hq1a, hq1b, hq1c⟩ <;> omega
      · omega
    · rcases hp1_or with ⟨hp1a, hp1b⟩ | ⟨hp1a, hp1b, hp1c⟩
      · rcases hq1_le with ⟨hq1a, hq1b⟩ | ⟨hq1a, hq1b, hq1c⟩ <;> omega
      · rcases hq1_le with ⟨hq1a, hq1b⟩ | ⟨hq1a, _, _⟩
        · omega
        · omega
  have he0_le1 : (a1 - 2) - (3 * p0 + 2 * q0) ≤ 1 := by clear * - hq0_le hB0_s; omega
  have he1_le2 : (a2 - 3) - (3 * p1 + 2 * q1) ≤ 2 := by
    clear * - hq1_le hB1_s; rcases hq1_le with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega
  have hC0_ok : 2 ≤ ((a2 - 3) - (3 * p1 + 2 * q1)) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) := by
    clear * - he0_le1 hp_sum hq_B2 hB0_s hB1_s hsum hd h2a1 h12 h23 ha3K; omega
  have hC1_ok : 1 ≤ ((a1 - 2) - (3 * p0 + 2 * q0)) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) := by
    clear * - he1_le2 hp_sum hq_B2 hB0_s hB1_s hsum hd h2a1 h12 h23 ha3K; omega
  have hS0_ok : w0 + 2 ≤ ((a2 - 3) - (3 * p1 + 2 * q1)) + (p1 + q1) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) + ((p - p0 - p1) + (q - q0 - q1)) := by
    clear * - hW0_ok he0_le1 hp_sum hq_B2 hB0_s hB1_s hsum hd h2a1 h12 h23 ha3K; omega
  have hS1_ok : w1 + 1 ≤ ((a1 - 2) - (3 * p0 + 2 * q0)) + (p0 + q0) + ((a3 - 4) - (3 * (p - p0 - p1) + 2 * (q - q0 - q1))) + ((p - p0 - p1) + (q - q0 - q1)) := by
    clear * - hW1_ok he1_le2 hp_sum hq_B2 hB0_s hB1_s hsum hd h2a1 h12 h23 ha3K; omega
  exact ⟨hp_sum, hq_B2.1, hB0_s, hB1_s, hq_B2.2, hW0_ok, hW1_ok, hC0_ok, hC1_ok, hS0_ok, hS1_ok⟩

private lemma branch4c_k4m3r3 {d a1 a2 a3 n1b W1 : ℕ}
    {a b c : Multiset ℕ} {wb items : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_c : c.gcd = 1)
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = (3 : ℕ) ::ₘ ((([3, 3, 3] : List ℕ) : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate 0 1))
    (h2a1 : 6 ≤ 2 * a1) (ha3K : 4 ≤ a3) (hW1 : 3 ≤ W1)
    (hwb_len : wb.length = 3) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hit_b : ∀ x ∈ items, 2 ≤ x ∧ x ≤ 3) (h3_in : 3 ∈ items)
    (hRW_def : (W1 - 3) + exL wb = items.length + 0)
    (hn1b_def : n1b = (items.sum - items.length) + 3)
    (hd_c : 9 + items.sum + 3 + 0 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨p, hp⟩ : ∃ v, v = items.count 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ v, v = items.count 2 := ⟨_, rfl⟩
  have hit_mset : (items : Multiset ℕ) = Multiset.replicate p 3 + Multiset.replicate q 2 := by
    have hsplit : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x ∧ x ≤ 3) →
        (L : Multiset ℕ) = Multiset.replicate (L.count 3) 3 + Multiset.replicate (L.count 2) 2 := fun L hL => by
      induction L with
      | nil => simp
      | cons x t ih =>
        have hx := hL x List.mem_cons_self
        have ht := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        by_cases hx3 : x = 3
        · subst hx3; simp only [mcoe_cons, List.count_cons_self, List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
            Multiset.replicate_succ, mcons_eq_add]; rw [ht]; abel
        · have hx2 : x = 2 := by omega
          subst hx2; simp only [mcoe_cons, List.count_cons_self, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
            Multiset.replicate_succ, mcons_eq_add]; rw [ht]; abel
    rw [hp, hq]; exact hsplit items hit_b
  have hit_len : items.length = p + q := by have := congrArg Multiset.card hit_mset; simpa using this
  have hit_sum : items.sum = 3 * p + 2 * q := by have := congrArg Multiset.sum hit_mset; simp [Nat.mul_comm] at this; omega
  have hp1 : 1 ≤ p := by rw [hp]; exact List.count_pos_iff.mpr h3_in
  have hq1 : 1 ≤ q := by
    by_contra hlt; have hq0 : q = 0 := by omega
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact Multiset.cons_ne_zero
    rcases exists_ne_of_gcd_one hgcd_c hc_ne (by decide : 2 ≤ 3) with ⟨y, hyc, hyne⟩
    rw [hc_eq, hit_mset, hq0] at hyc
    simp only [Multiset.replicate_zero, add_zero, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hyc
    rcases hyc with rfl | (rfl | rfl | rfl) | hrep
    · exact hyne rfl
    · exact hyne rfl
    · exact hyne rfl
    · exact hyne rfl
    · exact hyne (Multiset.mem_replicate.mp hrep).2
  have hcb_d0 : exL ([3, 3, 3] : List ℕ) = 3 := rfl
  have hcb_d1 : exL (([3, 3, 3] : List ℕ).drop 1) = 2 := rfl
  have hcb_d2 : exL (([3, 3, 3] : List ℕ).drop 2) = 1 := rfl
  have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := 2) (k1 := 1) (by omega) (by decide : 4 = 1 + 0 + 2 + 1) (by omega : (W1 - 3) + exL wb = p + q)
  have hw0_3 : 3 * exL (wb.drop 1) ≤ 2 * (p + q) := by have := hwb_b.1; simp only [List.drop_zero] at this; omega
  have hw0_2 : 2 * exL (wb.drop 1) ≤ p + q + 1 := by have := hwb_b.2.1; simp only [List.drop_zero] at this; omega
  have hw1_3 : 3 * exL (wb.drop 2) ≤ p + q := by have := hwb_b.2.2.1; simp only [List.drop_zero] at this; omega
  have hw1_4 : 4 * exL (wb.drop 2) ≤ p + q + 1 := by have := hwb_b.2.2.2.1; simp only [List.drop_zero] at this; omega
  clear hwb_b
  obtain ⟨p0, hp0⟩ : ∃ v, v = min p ((a1 - 2) / 3) := ⟨_, rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ v, v = ((a1 - 2) - 3 * p0) / 2 := ⟨_, rfl⟩
  obtain ⟨p1, hp1'⟩ : ∃ v, v = min (p - p0) ((a2 - 3) / 3) := ⟨_, rfl⟩
  obtain ⟨q1, hq1'⟩ : ∃ v, v = if (a2 - 3) - 3 * p1 ≤ 2 then 0 else ((a2 - 3) - 3 * p1 - 1) / 2 := ⟨_, rfl⟩
  have hq1_sp : ((a2 - 3) - 3 * p1 ≤ 2 ∧ q1 = 0) ∨ (3 ≤ (a2 - 3) - 3 * p1 ∧ q1 = ((a2 - 3) - 3 * p1 - 1) / 2) := by
    by_cases h : (a2 - 3) - 3 * p1 ≤ 2
    · exact Or.inl ⟨h, by simp [hq1', h]⟩
    · exact Or.inr ⟨by omega, by simp [hq1', h]⟩
  have hbd := branch4c_k4m3r3_bounds hsum (hit_sum ▸ hd_c) h2a1 h12 h23 ha3K hp1 hq1
    hw0_3 hw0_2 hw1_3 hw1_4 hp0 hq0 hp1' hq1_sp
  rcases hbd with ⟨hp_sum, hq_sum, hB0_s, hB1_s, hB2_s, hW0_ok, hW1_ok, hC0_ok, hC1_ok, hS0_ok, hS1_ok⟩
  let B0 := List.replicate p0 3 ++ List.replicate q0 2
  let B1 := List.replicate p1 3 ++ List.replicate q1 2
  let B2 := List.replicate (p - p0 - p1) 3 ++ List.replicate (q - q0 - q1) 2
  have hperm : (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) := by
    rw [hit_mset]; simp only [B0, B1, B2, ← Multiset.coe_add, Multiset.coe_replicate]
    have hp' : Multiset.replicate p0 3 + Multiset.replicate p1 3 + Multiset.replicate (p - p0 - p1) 3 = Multiset.replicate p 3 := by
      simp only [← Multiset.replicate_add]; congr 1
    have hq' : Multiset.replicate q0 2 + Multiset.replicate q1 2 + Multiset.replicate (q - q0 - q1) 2 = Multiset.replicate q 2 := by
      simp only [← Multiset.replicate_add]; congr 1
    rw [← hp', ← hq']; abel
  have hlenB : ∀ a b, (List.replicate a 3 ++ List.replicate b 2).length = a + b := fun a b => by simp
  have hsumB : ∀ a b, (List.replicate a 3 ++ List.replicate b 2).sum = 3 * a + 2 * b := fun a b => by simp; omega
  refine thetaOpp_exec (K := 4) (f0 := 2) (f1 := 3) (f2 := 4) (wb := wb) (cb := [3, 3, 3])
    (items := items) (B0 := B0) (B1 := B1) (B2 := B2)
    ha_eq hb_eq hc_eq hsum (by decide) hW1 le_rfl hwb_len hwb_pw hwb_ge2 hwb_le rfl (by decide) (by decide) (by decide)
    (fun x hx => (hit_b x hx).1) hRW_def (by simpa [exL] using hn1b_def) (by simpa [exL] using hd_c)
    (by decide) (by decide) (by decide) ⟨by omega, by decide⟩ ⟨by omega, by decide⟩ ⟨ha3K, le_rfl⟩ rfl (Or.inl rfl)
    hperm
    (by simp only [B0, hsumB]; exact hB0_s)
    (by simp only [B1, hsumB]; exact hB1_s)
    (by simp only [B2, hsumB]; exact hB2_s)
    (by simp only [B0, hlenB, show (4 : ℕ) - 3 = 1 from rfl, Nat.sub_self, List.drop_zero, hit_len, add_zero]; exact hW0_ok)
    (by simp only [B1, hlenB, show (4 : ℕ) - 2 = 2 from rfl, Nat.sub_self, List.drop_zero, hit_len, add_zero]; exact hW1_ok)
    (by simp only [B1, B2, hsumB, show (4 : ℕ) - 3 = 1 from rfl, Nat.sub_self, List.drop_zero, hcb_d1]; exact hC0_ok)
    (by simp only [B0, B2, hsumB, show (4 : ℕ) - 2 = 2 from rfl, Nat.sub_self, List.drop_zero, hcb_d2]; exact hC1_ok)
    (by simp only [B1, B2, hsumB, hlenB, show (4 : ℕ) - 3 = 1 from rfl, Nat.sub_self, List.drop_zero, hcb_d1]; exact hS0_ok)
    (by simp only [B0, B2, hsumB, hlenB, show (4 : ℕ) - 2 = 2 from rfl, Nat.sub_self, List.drop_zero, hcb_d2]; exact hS1_ok)

private lemma branch4c_f2K_mge3_allM_run {d K n1b n1c W1 C1 M N RW RB R : ℕ}
    {a b c : Multiset ℕ} {wb cb : List ℕ}
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N M : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1) (hM3 : 3 ≤ M)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hRW : RW = N + n1c) (hRB : RB = (C1 - 3) + exL cb) (hR : R = RB + n1c)
    (hRW_def : (W1 - 3) + exL wb = N + n1c)
    (hn1b_def : n1b = (N * M - N) + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + N * M + ((C1 - 3) + exL cb) + n1c = d)
    (x0 x1 x2 f0 f1 kk0 kk1 kk2 : ℕ)
    (ha' : a = {x0, x1, x2}) (hd' : x0 + x1 + x2 = d)
    (hf0 : 1 ≤ f0 ∧ f0 ≤ x0 ∧ f0 ≤ K) (hf1 : 1 ≤ f1 ∧ f1 ≤ x1 ∧ f1 ≤ K) (hx2 : K ≤ x2) (hf01 : f0 + f1 = K + 1)
    (hks : kk0 + kk1 + kk2 = N)
    (h0m : kk0 * M ≤ x0 - f0) (h1m : kk1 * M ≤ x1 - f1) (h2m : kk2 * M ≤ x2 - K)
    (hk0 : exL (wb.drop (K - f1)) + kk0 ≤ RW) (hk1 : exL (wb.drop (K - f0)) + kk1 ≤ RW)
    (hc0 : (x0 - f0) - kk0 * M ≤ R - exL (cb.drop (K - f1)))
    (hc1 : (x1 - f1) - kk1 * M ≤ R - exL (cb.drop (K - f0)))
    (hs0 : ((x0 - f0) - kk0 * M) + kk0 ≤ RW + RB - exL (wb.drop (K - f1)) - exL (cb.drop (K - f1)))
    (hs1 : ((x1 - f1) - kk1 * M) + kk1 ≤ RW + RB - exL (wb.drop (K - f0)) - exL (cb.drop (K - f0))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hrep_ge2 : ∀ m, ∀ x ∈ List.replicate m M, 2 ≤ x := fun m x hx => by rw [(List.mem_replicate.mp hx).2]; omega
  have hrep_sum : ∀ m, (List.replicate m M).sum = m * M := fun m => by simp
  have hrep_len : ∀ m, (List.replicate m M).length = m := fun m => List.length_replicate
  have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
    (by clear * - hwb_len hf0 hf1 hf01 hK; omega) (by clear * - hf0 hf1 hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1)) (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
  have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
    (by clear * - hcb_len hf0 hf1 hf01 hK; omega) (by clear * - hf0 hf1 hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1)) (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
  have hw01 := hwb_b.2.2.2.2; have hb01 := hcb_b.2.2.2.2; simp only [List.drop_zero] at hw01 hb01
  clear hwb_b hcb_b
  have hksM : kk0 * M + kk1 * M + kk2 * M = N * M := by rw [← Nat.add_mul, ← Nat.add_mul, hks]
  refine thetaOpp_exec (f0 := f0) (f1 := f1) (f2 := K)
    (items := List.replicate N M) (B0 := List.replicate kk0 M) (B1 := List.replicate kk1 M) (B2 := List.replicate kk2 M)
    ha' hb_eq hc_eq hd' (by omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
    (hrep_ge2 N) (by rw [hrep_len]; exact hRW_def) (by rw [hrep_sum, hrep_len]; exact hn1b_def) (by rw [hrep_sum]; exact hd_c)
    hf0.1 hf1.1 (by omega) ⟨hf0.2.1, hf0.2.2⟩ ⟨hf1.2.1, hf1.2.2⟩ ⟨hx2, le_rfl⟩ (by omega) (Or.inl rfl)
    (by simp only [Multiset.coe_replicate, ← Multiset.replicate_add, hks])
    (by rw [hrep_sum]; exact h0m) (by rw [hrep_sum]; exact h1m) (by rw [hrep_sum]; exact h2m)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_len]; clear * - hk0 hRW_def hRW; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_len]; clear * - hk1 hRW_def hRW; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum]; clear * - hc0 hksM h0m h1m h2m hd' hd_c hf0 hf1 hf01 hx2 hRB hR hb01; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum]; clear * - hc1 hksM h0m h1m h2m hd' hd_c hf0 hf1 hf01 hx2 hRB hR hb01; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum, hrep_len]; clear * - hs0 hks hksM h0m h1m h2m hd' hd_c hf0 hf1 hf01 hx2 hRW hRB hR hRW_def hw01 hb01; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hrep_sum, hrep_len]; clear * - hs1 hks hksM h0m h1m h2m hd' hd_c hf0 hf1 hf01 hx2 hRW hRB hR hRW_def hw01 hb01; omega)

private lemma branch4c_f2K_mge3_allM_split {d K n1b n1c W1 C1 M N RW RB R : ℕ}
    {a b c : Multiset ℕ} {wb cb : List ℕ}
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N M : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1) (hM3 : 3 ≤ M)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hRW : RW = N + n1c) (hRB : RB = (C1 - 3) + exL cb) (hR : R = RB + n1c)
    (hRW_def : (W1 - 3) + exL wb = N + n1c)
    (hn1b_def : n1b = (N * M - N) + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + N * M + ((C1 - 3) + exL cb) + n1c = d)
    (x0 x1 x2 f0 f1 : ℕ)
    (ha' : a = {x0, x1, x2}) (hd' : x0 + x1 + x2 = d)
    (hf0 : 1 ≤ f0 ∧ f0 ≤ x0 ∧ f0 ≤ K) (hf1 : 1 ≤ f1 ∧ f1 ≤ x1 ∧ f1 ≤ K) (hx2 : K ≤ x2) (hf01 : f0 + f1 = K + 1)
    (hsp : let w0 := exL (wb.drop (K - f1)); let w1 := exL (wb.drop (K - f0))
      let b0 := exL (cb.drop (K - f1)); let b1 := exL (cb.drop (K - f0))
      let C0 := R - b0; let C1_ := R - b1
      let K0 := RW - w0; let K1 := RW - w1
      let S0 := K0 + (RB - b0); let S1 := K1 + (RB - b1)
      let s0 := x0 - f0; let s1 := x1 - f1; let s2 := x2 - K
      let lo0 := max ((s0 - C0 + M - 1) / M) ((s0 - S0 + M - 2) / (M - 1))
      let lo1 := max ((s1 - C1_ + M - 1) / M) ((s1 - S1 + M - 2) / (M - 1))
      let hi0 := min K0 (s0 / M); let hi1 := min K1 (s1 / M)
      lo0 ≤ hi0 ∧ lo1 ≤ hi1 ∧ lo0 + lo1 ≤ N ∧ N ≤ hi0 + hi1 + s2 / M) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  dsimp only at hsp
  rcases split_three_bounds (n1c := N) (e0 := (x0 - f0) / M) (e1 := (x1 - f1) / M) (e2 := (x2 - K) / M)
      hsp.1 hsp.2.1 (min_le_right _ _) (min_le_right _ _) hsp.2.2.1 hsp.2.2.2 with
    ⟨kk0, kk1, kk2, hks, hlo0, hhi0, hlo1, hhi1, hhi2⟩
  clear hsp
  have hhi0_l : kk0 ≤ RW - exL (wb.drop (K - f1)) := le_trans hhi0 (min_le_left _ _)
  have hhi0_r : kk0 ≤ (x0 - f0) / M := le_trans hhi0 (min_le_right _ _)
  have hhi1_l : kk1 ≤ RW - exL (wb.drop (K - f0)) := le_trans hhi1 (min_le_left _ _)
  have hhi1_r : kk1 ≤ (x1 - f1) / M := le_trans hhi1 (min_le_right _ _)
  have hlo0_l : ((x0 - f0) - (R - exL (cb.drop (K - f1))) + M - 1) / M ≤ kk0 := le_trans (le_max_left _ _) hlo0
  have hlo0_r : ((x0 - f0) - (RW - exL (wb.drop (K - f1)) + (RB - exL (cb.drop (K - f1)))) + M - 2) / (M - 1) ≤ kk0 := le_trans (le_max_right _ _) hlo0
  have hlo1_l : ((x1 - f1) - (R - exL (cb.drop (K - f0))) + M - 1) / M ≤ kk1 := le_trans (le_max_left _ _) hlo1
  have hlo1_r : ((x1 - f1) - (RW - exL (wb.drop (K - f0)) + (RB - exL (cb.drop (K - f0)))) + M - 2) / (M - 1) ≤ kk1 := le_trans (le_max_right _ _) hlo1
  clear hlo0 hhi0 hlo1 hhi1
  have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
    (by clear * - hwb_len hf0 hf1 hf01 hK; omega)
    (by clear * - hf0 hf1 hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1))
    (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
  have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
    (by clear * - hcb_len hf0 hf1 hf01 hK; omega)
    (by clear * - hf0 hf1 hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1))
    (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
  have hw01 := hwb_b.2.2.2.2; have hb01 := hcb_b.2.2.2.2; simp only [List.drop_zero] at hw01 hb01
  clear hwb_b hcb_b
  have hw0_le : exL (wb.drop (K - f1)) ≤ RW := by clear * - hw01 hRW_def hRW; omega
  have hw1_le : exL (wb.drop (K - f0)) ≤ RW := by clear * - hw01 hRW_def hRW; omega
  have hb0_le : exL (cb.drop (K - f1)) ≤ RB := by clear * - hb01 hRB; omega
  have hb1_le : exL (cb.drop (K - f0)) ≤ RB := by clear * - hb01 hRB; omega
  have h0m : kk0 * M ≤ x0 - f0 := le_trans (Nat.mul_le_mul_right M hhi0_r) (Nat.div_mul_le_self _ _)
  have h1m : kk1 * M ≤ x1 - f1 := le_trans (Nat.mul_le_mul_right M hhi1_r) (Nat.div_mul_le_self _ _)
  have h2m : kk2 * M ≤ x2 - K := le_trans (Nat.mul_le_mul_right M hhi2) (Nat.div_mul_le_self _ _)
  have hC0' : (x0 - f0) - kk0 * M ≤ R - exL (cb.drop (K - f1)) := by
    have h2 := Nat.lt_div_mul_add (a := (x0 - f0) - (R - exL (cb.drop (K - f1))) + M - 1) (b := M) (by clear * - hM3; omega)
    have h3 := Nat.mul_le_mul_right M hlo0_l; clear * - h2 h3 hM3; omega
  have hC1' : (x1 - f1) - kk1 * M ≤ R - exL (cb.drop (K - f0)) := by
    have h2 := Nat.lt_div_mul_add (a := (x1 - f1) - (R - exL (cb.drop (K - f0))) + M - 1) (b := M) (by clear * - hM3; omega)
    have h3 := Nat.mul_le_mul_right M hlo1_l; clear * - h2 h3 hM3; omega
  have hS0' : ((x0 - f0) - kk0 * M) + kk0 ≤ RW + RB - exL (wb.drop (K - f1)) - exL (cb.drop (K - f1)) := by
    have h2 := Nat.lt_div_mul_add (a := (x0 - f0) - (RW - exL (wb.drop (K - f1)) + (RB - exL (cb.drop (K - f1)))) + M - 2) (b := M - 1) (by clear * - hM3; omega)
    have h3 := Nat.mul_le_mul_right (M - 1) hlo0_r
    have hm : kk0 * (M - 1) + kk0 = kk0 * M := by
      calc kk0 * (M - 1) + kk0 = kk0 * (M - 1) + kk0 * 1 := by rw [mul_one]
        _ = kk0 * ((M - 1) + 1) := by rw [← Nat.mul_add]
        _ = kk0 * M := by congr 1; clear * - hM3; omega
    clear * - h2 h3 hm h0m hw0_le hb0_le hM3; omega
  have hS1' : ((x1 - f1) - kk1 * M) + kk1 ≤ RW + RB - exL (wb.drop (K - f0)) - exL (cb.drop (K - f0)) := by
    have h2 := Nat.lt_div_mul_add (a := (x1 - f1) - (RW - exL (wb.drop (K - f0)) + (RB - exL (cb.drop (K - f0)))) + M - 2) (b := M - 1) (by clear * - hM3; omega)
    have h3 := Nat.mul_le_mul_right (M - 1) hlo1_r
    have hm : kk1 * (M - 1) + kk1 = kk1 * M := by
      calc kk1 * (M - 1) + kk1 = kk1 * (M - 1) + kk1 * 1 := by rw [mul_one]
        _ = kk1 * ((M - 1) + 1) := by rw [← Nat.mul_add]
        _ = kk1 * M := by congr 1; clear * - hM3; omega
    clear * - h2 h3 hm h1m hw1_le hb1_le hM3; omega
  exact branch4c_f2K_mge3_allM_run hb_eq hc_eq hK hW1 hC1 hM3 hwb_len hwb_pw hwb_ge2 hwb_le
    hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hRW_def hn1b_def hd_c x0 x1 x2 f0 f1 kk0 kk1 kk2
    ha' hd' hf0 hf1 hx2 hf01 hks h0m h1m h2m
    (by clear * - hhi0_l hw0_le; omega) (by clear * - hhi1_l hw1_le; omega) hC0' hC1' hS0' hS1'

private lemma branch4c_f2K_mge3_allM {d a1 a2 a3 K n1b n1c W1 C1 M N : ℕ}
    {a b c : Multiset ℕ} {wb cb : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1) (hgcd_c : c.gcd = 1)
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N M : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hKle : K ≤ a1 + a2 - 2) (h2a1 : K + 2 ≤ 2 * a1) (ha3K : K ≤ a3)
    (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1) (hM3 : 3 ≤ M) (hN1 : 1 ≤ N)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1) (hcb_geM : ∀ y ∈ cb, M ≤ y)
    (hRW_def : (W1 - 3) + exL wb = N + n1c)
    (hn1b_def : n1b = (N * M - N) + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + N * M + ((C1 - 3) + exL cb) + n1c = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨RW, hRW⟩ : ∃ v, v = N + n1c := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (C1 - 3) + exL cb := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, v = RB + n1c := ⟨_, rfl⟩
  have hC1_geM : M ≤ C1 := by
    rcases List.exists_cons_of_ne_nil (l := cb) (by intro h; rw [h] at hcb_len; simp at hcb_len; omega) with ⟨y0, _, hy0⟩
    exact le_trans (hcb_geM y0 (by rw [hy0]; simp)) (hcb_le y0 (by rw [hy0]; simp))
  have hcb_ex_ge : (K - 1) * (M - 2) ≤ exL cb := by
    have := exL_ge_mul_of_ge (m := M) cb hcb_geM; rwa [hcb_len] at this
  have hC1_or_n1c : M + 1 ≤ C1 ∨ 1 ≤ n1c := by
    by_contra h0; push Not at h0
    have hC1M : C1 = M := by omega
    have hn0 : n1c = 0 := by omega
    have hc_ne : c ≠ 0 := by rw [hc_eq]; exact Multiset.cons_ne_zero
    rcases exists_ne_of_gcd_one hgcd_c hc_ne (by omega : 2 ≤ M) with ⟨y, hyc, hyne⟩
    rw [hc_eq, hC1M, hn0, Multiset.replicate_zero, add_zero] at hyc
    simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_replicate] at hyc
    rcases hyc with rfl | hcbm | ⟨_, rfl⟩
    · exact hyne rfl
    · have := hcb_geM y hcbm; have := hcb_le y hcbm; omega
    · exact hyne rfl
  have hR_ge : (K - 1) * (M - 2) + (M - 3) + 1 ≤ R := by rcases hC1_or_n1c with h | h <;> omega
  by_cases hspec44 : K = 3 ∧ M = 3 ∧ R = 3 ∧ a1 = 4 ∧ a2 = 4
  · rcases hspec44 with ⟨hK3, hM3', hR3, ha1_4, ha2_4⟩
    subst hK3 hM3'
    by_cases hN1_eq : N = 1
    · have ha3_5 : a3 = 5 := by clear * - hsum hd_c hRB hR hR3 ha1_4 ha2_4 hN1_eq; omega
      have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := 1) (k1 := 1) (by omega) (by decide : 3 = 1 + 0 + 1 + 1) (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
      have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := 1) (k1 := 1) (by omega) (by decide : 3 = 1 + 0 + 1 + 1) (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
      have hw1_2 := hwb_b.1; have hw1_3 := hwb_b.2.1; have hb1_2 := hcb_b.1
      simp only [List.drop_zero] at hw1_2 hw1_3 hb1_2
      clear hwb_b hcb_b
      exact branch4c_f2K_mge3_allM_run hb_eq hc_eq hK hW1 hC1 hM3 hwb_len hwb_pw hwb_ge2 hwb_le
        hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hRW_def hn1b_def hd_c a1 a3 a2 2 2 0 1 0
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) (by clear * - hsum; omega)
        ⟨by decide, by clear * - ha1_4; omega, by decide⟩ ⟨by decide, by clear * - ha3_5; omega, by decide⟩
        (by clear * - ha2_4; omega) rfl (by clear * - hN1_eq; omega)
        (by clear * - ha1_4; omega) (by clear * - ha3_5; omega) (by clear * - ha2_4; omega)
        (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hw1_2 hRW hN1_eq; omega)
        (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hw1_2 hw1_3 hRW hN1_eq; omega)
        (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hb1_2 ha1_4 hR hR3; omega)
        (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - ha3_5; omega)
        (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hw1_2 hw1_3 hb1_2 ha1_4 hRW hRB hR hR3 hN1_eq hcb_ex_ge; omega)
        (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hw1_2 hw1_3 hb1_2 ha3_5 hRW hRB hR hR3 hN1_eq hcb_ex_ge; omega)
    · by_cases hN2_eq : N = 2
      · exfalso
        have ha3_8 : a3 = 8 := by clear * - hsum hd_c hRB hR hR3 ha1_4 ha2_4 hN2_eq; omega
        rw [ha1_4, ha2_4, ha3_8] at hgcd_a; exact absurd hgcd_a (by decide)
      · have hW1_4 : 4 ≤ W1 := by
          rcases List.length_eq_two.mp hwb_len with ⟨u, v, huv⟩
          have hu := hwb_le u (by rw [huv]; simp); have hv := hwb_le v (by rw [huv]; simp)
          rw [huv] at hRW_def; simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hRW_def
          clear * - hRW_def hu hv hN1 hN1_eq hN2_eq; omega
        have hwb_d2 : exL (wb.drop 2) = 0 := by rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
        have hcb_d2 : exL (cb.drop 2) = 0 := by rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
        exact branch4c_f2K_mge3_allM_run hb_eq hc_eq hK hW1 hC1 hM3 hwb_len hwb_pw hwb_ge2 hwb_le
          hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hRW_def hn1b_def hd_c a1 a2 a3 3 1 0 1 (N - 1) ha_eq hsum
          ⟨by decide, by clear * - ha1_4; omega, le_rfl⟩ ⟨le_rfl, by clear * - ha2_4; omega, by decide⟩
          ha3K rfl (by clear * - hN1; omega)
          (by clear * - ha1_4; omega) (by clear * - ha2_4; omega) (by clear * - hsum hd_c hRB hR hR3 ha1_4 ha2_4 hN1; omega)
          (by simp only [show (3 : ℕ) - 1 = 2 from rfl, hwb_d2]; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; clear * - hW1_4 hRW_def hRW; omega)
          (by simp only [show (3 : ℕ) - 1 = 2 from rfl, hcb_d2]; clear * - ha1_4 hR3; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; clear * - ha2_4; omega)
          (by simp only [show (3 : ℕ) - 1 = 2 from rfl, hwb_d2, hcb_d2]; clear * - ha1_4 hRW hRB hR hR3 hN1; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; clear * - ha2_4 hW1_4 hRW_def hRW hRB; omega)
  · by_cases hrot : K = 3 ∧ M = 3 ∧ R = 3 ∧ (a1 - 2) % 3 = 2 ∧ (a2 - 2) % 3 = 2 ∧ (a3 - 3) % 3 = 2
    · rcases hrot with ⟨hK3, hM3', hR3, hm0, hm1, hm2⟩
      subst hK3 hM3'
      have ha2_ge7 : 7 ≤ a2 := by clear * - hspec44 hR3 hm0 hm1 h2a1 h12; omega
      clear hspec44
      have hwb_d2 : exL (wb.drop 2) = 0 := by rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
      have hcb_d2 : exL (cb.drop 2) = 0 := by rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
      have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := 1) (k1 := 1) (by omega) (by decide : 3 = 1 + 0 + 1 + 1) (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
      have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := 1) (k1 := 1) (by omega) (by decide : 3 = 1 + 0 + 1 + 1) (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
      have hw1_2 := hwb_b.1; have hb1_2 := hcb_b.1
      simp only [List.drop_zero] at hw1_2 hb1_2
      clear hwb_b hcb_b
      have hb1_le1 : exL (cb.drop 1) ≤ 1 := by clear * - hb1_2 hR hR3; omega
      by_cases h313 : (a1 - 1) / 3 ≤ W1 - 3
      · exact branch4c_f2K_mge3_allM_run hb_eq hc_eq hK hW1 hC1 hM3 hwb_len hwb_pw hwb_ge2 hwb_le
          hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hRW_def hn1b_def hd_c a2 a1 a3 3 1 ((a2 - 4) / 3) ((a1 - 1) / 3) ((a3 - 5) / 3)
          (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) (by clear * - hsum; omega)
          ⟨by decide, by clear * - ha2_ge7; omega, le_rfl⟩ ⟨le_rfl, by clear * - h2a1; omega, by decide⟩
          ha3K rfl
          (by clear * - hsum hd_c hRB hR hR3 hm0 hm1 hm2 h2a1 ha2_ge7 ha3K; omega)
          (by clear * - hm1 ha2_ge7; omega) (by clear * - hm0 h2a1; omega) (by clear * - hm2 ha3K; omega)
          (by simp only [show (3 : ℕ) - 1 = 2 from rfl, hwb_d2]; clear * - hsum hd_c hRB hR hR3 hm0 hm1 hm2 h2a1 ha2_ge7 ha3K hRW; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; clear * - h313 hRW_def hRW; omega)
          (by simp only [show (3 : ℕ) - 1 = 2 from rfl, hcb_d2]; clear * - hm1 ha2_ge7 hR3; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; clear * - hm0 h2a1; omega)
          (by simp only [show (3 : ℕ) - 1 = 2 from rfl, hwb_d2, hcb_d2]; clear * - hsum hd_c hRB hR hR3 hm0 hm1 hm2 h2a1 ha2_ge7 ha3K hRW; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; clear * - hm0 h2a1 h313 hRW_def hRW hRB; omega)
      · have hwb_ge_w1 : exL (wb.drop 1) ≤ W1 - 2 := by
          rcases List.length_eq_two.mp hwb_len with ⟨u, v, huv⟩
          have hv := hwb_le v (by rw [huv]; simp)
          rw [huv]; simp only [List.drop_succ_cons, List.drop_zero, exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
        exact branch4c_f2K_mge3_allM_run hb_eq hc_eq hK hW1 hC1 hM3 hwb_len hwb_pw hwb_ge2 hwb_le
          hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hRW_def hn1b_def hd_c a1 a3 a2 2 2 ((a1 - 2) / 3) ((a3 - 2) / 3) ((a2 - 3) / 3)
          (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) (by clear * - hsum; omega)
          ⟨by decide, by clear * - h2a1; omega, by decide⟩ ⟨by decide, by clear * - ha3K; omega, by decide⟩
          (by clear * - ha2_ge7; omega) rfl
          (by clear * - hsum hd_c hRB hR hR3 hm0 hm1 hm2 h2a1 ha2_ge7 ha3K; omega)
          (by clear * - hm0 h2a1; omega) (by clear * - hm2 ha3K; omega) (by clear * - hm1 ha2_ge7; omega)
          (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - h313 hwb_ge_w1 hsum hd_c hRB hR hR3 hm0 hm1 hm2 h12 h23 h2a1 ha2_ge7 ha3K hRW; omega)
          (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - h313 hwb_ge_w1 hsum hd_c hRB hR hR3 hm0 hm1 hm2 h12 h23 h2a1 ha2_ge7 ha3K hRW; omega)
          (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hm0 h2a1 hb1_le1 hR3; omega)
          (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - hm2 ha3K; omega)
          (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - h313 hwb_ge_w1 hb1_le1 hsum hd_c hRB hR hR3 hm0 hm1 hm2 h12 h23 h2a1 ha2_ge7 ha3K hRW; omega)
          (by simp only [show (3 : ℕ) - 2 = 1 from rfl]; clear * - h313 hwb_ge_w1 hb1_le1 hsum hd_c hRB hR hR3 hm0 hm1 hm2 h12 h23 h2a1 ha2_ge7 ha3K hRW; omega)
    · -- General all-M case: proportional f0 = max lo_f ((K * a1) / (a1 + a2) + 1) via prop_f_scale_bounds!
      clear hspec44
      obtain ⟨lo_f, hlo_f⟩ : ∃ v, v = if 5 ≤ K then 3 else 2 := ⟨_, rfl⟩
      have hlo : lo_f = 2 ∨ (5 ≤ K ∧ lo_f = 3) := by by_cases hK5 : 5 ≤ K <;> [right; left] <;> simp [hlo_f, hK5]
      have hlo2 : 2 ≤ lo_f := by rcases hlo with rfl | ⟨_, rfl⟩ <;> omega
      have hsc := prop_f_scale_bounds (lo_f := lo_f) (SR := N * M + R) hK ha1 h12 h23 h2a1 ha3K hKle
        (by clear * - hsum hd_c hRB hR; omega) hlo hgcd_a
      dsimp only at hsc
      obtain ⟨q, hq⟩ : ∃ v, v = (K * a1) / (a1 + a2) := ⟨_, rfl⟩
      obtain ⟨f0, hf0⟩ : ∃ v, v = max lo_f (q + 1) := ⟨_, rfl⟩
      obtain ⟨f1, hf1⟩ : ∃ v, v = K + 1 - f0 := ⟨_, rfl⟩
      rw [← hq, ← hf0, ← hf1] at hsc
      rcases hsc with ⟨hf0_lo, hf0_a1, hf0_K, hf1_lo, hf1_a2, hf1_K, hf01, hsc0, hsc1⟩
      have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
        (by clear * - hwb_len hf0_K hf1_K hf01 hK; omega) (by clear * - hf0_K hf1_K hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1)) (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
      have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
        (by clear * - hcb_len hf0_K hf1_K hf01 hK; omega) (by clear * - hf0_K hf1_K hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1)) (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
      have hw0_b := hwb_b.1; have hw1_b := hwb_b.2.2.1; have hw01 := hwb_b.2.2.2.2
      have hb0_b := hcb_b.1; have hb1_b := hcb_b.2.2.1; have hb01 := hcb_b.2.2.2.2
      simp only [List.drop_zero] at hw0_b hw1_b hw01 hb0_b hb1_b hb01
      clear hwb_b hcb_b
      obtain ⟨w0, hw0⟩ : ∃ v, v = exL (wb.drop (K - f1)) := ⟨_, rfl⟩
      obtain ⟨w1, hw1⟩ : ∃ v, v = exL (wb.drop (K - f0)) := ⟨_, rfl⟩
      obtain ⟨b0, hb0⟩ : ∃ v, v = exL (cb.drop (K - f1)) := ⟨_, rfl⟩
      obtain ⟨b1, hb1⟩ : ∃ v, v = exL (cb.drop (K - f0)) := ⟨_, rfl⟩
      obtain ⟨C0, hC0⟩ : ∃ v, v = R - b0 := ⟨_, rfl⟩
      obtain ⟨C1_, hC1_⟩ : ∃ v, v = R - b1 := ⟨_, rfl⟩
      obtain ⟨K0, hK0⟩ : ∃ v, v = RW - w0 := ⟨_, rfl⟩
      obtain ⟨K1, hK1⟩ : ∃ v, v = RW - w1 := ⟨_, rfl⟩
      obtain ⟨S0, hS0⟩ : ∃ v, v = K0 + (RB - b0) := ⟨_, rfl⟩
      obtain ⟨S1, hS1⟩ : ∃ v, v = K1 + (RB - b1) := ⟨_, rfl⟩
      obtain ⟨s0, hs0⟩ : ∃ v, v = a1 - f0 := ⟨_, rfl⟩
      obtain ⟨s1, hs1⟩ : ∃ v, v = a2 - f1 := ⟨_, rfl⟩
      obtain ⟨s2, hs2⟩ : ∃ v, v = a3 - K := ⟨_, rfl⟩
      rw [← hw0, ← hw1] at hw01; rw [← hb0, ← hb1] at hb01
      have hs_sum : s0 + s1 + s2 = N * M + R := by
        clear * - hs0 hs1 hs2 hf0_a1 hf1_a2 hf01 ha3K hsum hd_c hRB hR; omega
      have hN_fit_all : N ≤ s0 / M + s1 / M + s2 / M := by
        have h0 := Nat.div_add_mod s0 M; have hm0 := Nat.mod_lt s0 (by clear * - hM3; omega : 0 < M)
        have h1 := Nat.div_add_mod s1 M; have hm1 := Nat.mod_lt s1 (by clear * - hM3; omega : 0 < M)
        have h2 := Nat.div_add_mod s2 M; have hm2 := Nat.mod_lt s2 (by clear * - hM3; omega : 0 < M)
        by_cases h2M2 : 2 * M ≤ R + 2
        · have : M * N < M * (s0 / M + s1 / M + s2 / M + 1) := by
            rw [Nat.mul_comm M N, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]; clear * - h0 h1 h2 hm0 hm1 hm2 hs_sum h2M2 hM3; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
        · have hK3M3 : K = 3 ∧ M = 3 ∧ R = 3 := by
            have h1' : (K - 1) * (M - 2) ≥ 2 * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hK; omega)
            have h2' : 4 ≤ K → (K - 1) * (M - 2) ≥ 3 * (M - 2) := fun h => Nat.mul_le_mul_right _ (by omega)
            by_cases hK4 : 4 ≤ K
            · have := h2' hK4; clear * - this hR_ge h2M2 hM3; omega
            · clear * - h1' hR_ge h2M2 hM3 hK hK4; omega
          have hf0_2 : f0 = 2 ∧ f1 = 2 := by clear * - hK3M3 hlo2 hf0_lo hf1_lo hf0_K hf1_K hf01; omega
          have : s0 % 3 + s1 % 3 + s2 % 3 ≤ 5 := by clear * - hrot hK3M3 hf0_2 hs0 hs1 hs2; omega
          have : M * N < M * (s0 / M + s1 / M + s2 / M + 1) := by
            rw [hK3M3.2.1] at h0 h1 h2 hm0 hm1 hm2 hs_sum ⊢
            rw [Nat.mul_comm 3 N, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]
            clear * - h0 h1 h2 hm0 hm1 hm2 hs_sum hK3M3 this; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
      clear hrot
      have hw01_le : w0 + w1 ≤ RW := by clear * - hw01 hRW_def hRW; omega
      have hb01_le : b0 + b1 ≤ RB := by clear * - hb01 hRB; omega
      have hs2_ge1 : 1 ≤ s2 := by
        have hNM : 3 ≤ N * M := Nat.mul_le_mul hN1 hM3
        have : 3 * K + 3 ≤ d := by
          have h1 : (K - 1) * 1 ≤ (K - 1) * (M - 2) := Nat.mul_le_mul_left _ (by clear * - hM3; omega)
          clear * - h1 hNM hR_ge hd_c hRB hR hM3 hK; omega
        clear * - this hsum h12 h23 hs2 ha3K; omega
      have hC0M : M ≤ C0 + 1 := by
        have htk : (K - f1) * (M - 2) ≤ exL (cb.take (K - f1)) := by
          have h1 := exL_ge_mul_of_ge (m := M) (cb.take (K - f1)) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
          rwa [List.length_take_of_le (by clear * - hcb_len hf1_lo hlo2 hK; omega)] at h1
        have hsp : exL (cb.take (K - f1)) + b0 = exL cb := by rw [hb0, ← exL_append, List.take_append_drop]
        have h1 : 1 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf1_K hK; omega)
        clear * - h1 htk hsp hC0 hRB hR hC1_or_n1c hC1_geM hM3; rcases hC1_or_n1c with h | h <;> omega
      have hC1M : M ≤ C1_ + 1 := by
        have htk : (K - f0) * (M - 2) ≤ exL (cb.take (K - f0)) := by
          have h1 := exL_ge_mul_of_ge (m := M) (cb.take (K - f0)) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
          rwa [List.length_take_of_le (by clear * - hcb_len hf0_lo hlo2 hK; omega)] at h1
        have hsp : exL (cb.take (K - f0)) + b1 = exL cb := by rw [hb1, ← exL_append, List.take_append_drop]
        have h1 : 1 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf0_K hK; omega)
        clear * - h1 htk hsp hC1_ hRB hR hC1_or_n1c hC1_geM hM3; rcases hC1_or_n1c with h | h <;> omega
      have hRB0_ge : M - 2 ≤ RB - b0 := by
        have htk : (K - f1) * (M - 2) ≤ exL (cb.take (K - f1)) := by
          have h1 := exL_ge_mul_of_ge (m := M) (cb.take (K - f1)) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
          rwa [List.length_take_of_le (by clear * - hcb_len hf1_lo hlo2 hK; omega)] at h1
        have hsp : exL (cb.take (K - f1)) + b0 = exL cb := by rw [hb0, ← exL_append, List.take_append_drop]
        have h1 : 1 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf1_K hK; omega)
        clear * - h1 htk hsp hRB; omega
      have hRB1_ge : M - 2 ≤ RB - b1 := by
        have htk : (K - f0) * (M - 2) ≤ exL (cb.take (K - f0)) := by
          have h1 := exL_ge_mul_of_ge (m := M) (cb.take (K - f0)) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
          rwa [List.length_take_of_le (by clear * - hcb_len hf0_lo hlo2 hK; omega)] at h1
        have hsp : exL (cb.take (K - f0)) + b1 = exL cb := by rw [hb1, ← exL_append, List.take_append_drop]
        have h1 : 1 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf0_K hK; omega)
        clear * - h1 htk hsp hRB; omega
      -- Key scaling bounds: s0 <= C0 + K0 * M, s0 <= S0 + K0 * (M - 1), and same for bin 1 via (K - 1) scaling!
      have hscale_bin : ∀ (s f w b_ C_ K_ S_ : ℕ), 2 ≤ f → f ≤ K - 1 →
          (K - 1) * s < (f - 1) * (N * M + R) + (K - 1) →
          (K - 1) * w ≤ (K - f) * RW → (K - 1) * b_ ≤ (K - f) * RB →
          w ≤ RW → b_ ≤ RB → C_ = R - b_ → K_ = RW - w → S_ = K_ + (RB - b_) →
          s ≤ C_ + K_ * M ∧ s ≤ S_ + K_ * (M - 1) ∧ s - C_ ≤ N * M ∧ s - S_ ≤ N * (M - 1) := by
        intro s f w b_ C_ K_ S_ hf2 hfK hsc_ hw_ hb_ hwle hble hC_ hK_ hS_
        have hK_sc : (f - 1) * RW ≤ (K - 1) * K_ := by
          have h1 : (K - 1) * K_ + (K - 1) * w = (K - 1) * RW := by rw [hK_, ← Nat.mul_add, Nat.sub_add_cancel hwle]
          have h2 : (K - f) * RW + (f - 1) * RW = (K - 1) * RW := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
          clear * - h1 h2 hw_; omega
        have hRB_sc : (f - 1) * RB ≤ (K - 1) * (RB - b_) := by
          have h1 : (K - 1) * (RB - b_) + (K - 1) * b_ = (K - 1) * RB := by rw [← Nat.mul_add, Nat.sub_add_cancel hble]
          have h2 : (K - f) * RB + (f - 1) * RB = (K - 1) * RB := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
          clear * - h1 h2 hb_; omega
        have hC_sc : (f - 1) * R ≤ (K - 1) * C_ := by
          have h1 : (K - 1) * C_ + (K - 1) * b_ = (K - 1) * R := by rw [hC_, ← Nat.mul_add, Nat.sub_add_cancel (by clear * - hble hR; omega)]
          have h2 : (K - f) * RB + (f - 1) * RB = (K - 1) * RB := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
          have h3 : (f - 1) * n1c ≤ (K - 1) * n1c := Nat.mul_le_mul_right n1c (by clear * - hfK; omega)
          rw [hR, Nat.mul_add] at h1 ⊢; clear * - h1 h2 h3 hb_; omega
        have h1m : K_ * (M - 1) + K_ = K_ * M := by
          calc K_ * (M - 1) + K_ = K_ * (M - 1) + K_ * 1 := by rw [mul_one]
            _ = K_ * ((M - 1) + 1) := by rw [← Nat.mul_add]
            _ = K_ * M := by congr 1; clear * - hM3; omega
        have hNm : N * (M - 1) + N = N * M := by
          calc N * (M - 1) + N = N * (M - 1) + N * 1 := by rw [mul_one]
            _ = N * ((M - 1) + 1) := by rw [← Nat.mul_add]
            _ = N * M := by congr 1; clear * - hM3; omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hNM : (f - 1) * (N * M) ≤ (K - 1) * (K_ * M) := by
            have : (f - 1) * N ≤ (f - 1) * RW := Nat.mul_le_mul_left _ (by clear * - hRW; omega)
            calc (f - 1) * (N * M) = ((f - 1) * N) * M := by ring
              _ ≤ ((K - 1) * K_) * M := Nat.mul_le_mul_right M (le_trans this hK_sc)
              _ = (K - 1) * (K_ * M) := by ring
          have h2 : (K - 1) * s < (K - 1) * (C_ + K_ * M + 1) := by
            rw [Nat.mul_add, Nat.mul_add, mul_one]; rw [Nat.mul_add] at hsc_
            clear * - hsc_ hNM hC_sc; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h2)
        · have h2 : (f - 1) * (N * M) + (f - 1) * R ≤ (f - 1) * (RW * M) + (f - 1) * RB := by
            have hNM : N * M + n1c ≤ RW * M := by
              have : n1c ≤ n1c * M := Nat.le_mul_of_pos_right n1c (by clear * - hM3; omega)
              rw [hRW, Nat.add_mul]; clear * - this; omega
            have := Nat.mul_le_mul_left (f - 1) hNM; rw [Nat.mul_add] at this
            rw [hR, Nat.mul_add]; clear * - this; omega
          have h3 : (f - 1) * (RW * M) ≤ (K - 1) * (K_ * M) := by
            calc (f - 1) * (RW * M) = ((f - 1) * RW) * M := by ring
              _ ≤ ((K - 1) * K_) * M := Nat.mul_le_mul_right M hK_sc
              _ = (K - 1) * (K_ * M) := by ring
          have h4 : (K - 1) * s < (K - 1) * (S_ + K_ * (M - 1) + 1) := by
            have : S_ + K_ * (M - 1) = (RB - b_) + K_ * M := by clear * - hS_ h1m; omega
            rw [this, Nat.mul_add, Nat.mul_add, mul_one]; rw [Nat.mul_add] at hsc_
            clear * - hsc_ h2 h3 hRB_sc; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h4)
        · by_cases hle : s ≤ C_; clear * - hle; omega
          have h1 : (K - 1) * (s - C_) + (K - 1) * C_ = (K - 1) * s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h2 : (f - 1) * (N * M) ≤ (K - 1) * (N * M) := Nat.mul_le_mul_right _ (by clear * - hfK; omega)
          have h3 : (K - 1) * (s - C_) < (K - 1) * (N * M + 1) := by
            rw [Nat.mul_add, mul_one]; rw [Nat.mul_add] at hsc_; clear * - h1 h2 hsc_ hC_sc; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)
        · by_cases hle : s ≤ S_; clear * - hle; omega
          have h1 : (K - 1) * (s - S_) + (K - 1) * S_ = (K - 1) * s := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h2 : (f - 1) * (N * M + R) = (f - 1) * (N * (M - 1)) + (f - 1) * RW + (f - 1) * RB := by
            rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; clear * - hNm hRW hR; omega
          have h3 : (f - 1) * (N * (M - 1)) ≤ (K - 1) * (N * (M - 1)) := Nat.mul_le_mul_right _ (by clear * - hfK; omega)
          have h4 : (K - 1) * S_ = (K - 1) * K_ + (K - 1) * (RB - b_) := by rw [hS_, Nat.mul_add]
          have h5 : (K - 1) * (s - S_) < (K - 1) * (N * (M - 1) + 1) := by
            rw [Nat.mul_add, mul_one]; clear * - h1 h2 h3 h4 hsc_ hK_sc hRB_sc; omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h5)
      rcases hscale_bin s0 f0 w0 b0 C0 K0 S0 (by clear * - hf0_lo hlo2; omega) hf0_K (hs0 ▸ hsc0) (hw0 ▸ hw0_b) (hb0 ▸ hb0_b)
        (by clear * - hw01_le; omega) (by clear * - hb01_le; omega) hC0 hK0 hS0 with ⟨h0_CK, h0_SK, h0_NM, h0_NM1⟩
      rcases hscale_bin s1 f1 w1 b1 C1_ K1 S1 (by clear * - hf1_lo hlo2; omega) hf1_K (hs1 ▸ hsc1) (hw1 ▸ hw1_b) (hb1 ▸ hb1_b)
        (by clear * - hw01_le; omega) (by clear * - hb01_le; omega) hC1_ hK1 hS1 with ⟨h1_CK, h1_SK, h1_NM, h1_NM1⟩
      have hdiv_le' : ∀ s C S K_ : ℕ, M ≤ C + 1 → M - 2 ≤ S - K_ → s ≤ C + K_ * M → s ≤ S + K_ * (M - 1) →
          max ((s - C + M - 1) / M) ((s - S + M - 2) / (M - 1)) ≤ min K_ (s / M) := by
        intro s C S K_ hCM hRB_ hCK hSK
        have h1 : (s - C + M - 1) / M ≤ K_ := by
          rw [Nat.div_le_iff_le_mul_add_pred (by clear * - hM3; omega), Nat.mul_comm M K_]; clear * - hCK hM3; omega
        have h2 : (s - C + M - 1) / M ≤ s / M := by
          by_cases hle : s ≤ C
          · have hsub : s - C + M - 1 = M - 1 := by clear * - hle hM3; omega
            rw [hsub, Nat.div_eq_of_lt (by clear * - hM3; omega)]; exact Nat.zero_le _
          · exact Nat.div_le_div_right (by clear * - hle hCM hM3; omega)
        have h3 : (s - S + M - 2) / (M - 1) ≤ K_ := by
          rw [Nat.div_le_iff_le_mul_add_pred (by clear * - hM3; omega), Nat.mul_comm (M - 1) K_]; clear * - hSK hM3; omega
        have h4 : (s - S + M - 2) / (M - 1) ≤ s / M := by
          by_cases hle : s ≤ S
          · have hsub : s - S + M - 2 = M - 2 := by clear * - hle hM3; omega
            rw [hsub, Nat.div_eq_of_lt (by clear * - hM3; omega)]; exact Nat.zero_le _
          · by_cases hqK : K_ ≤ s / M
            · exact le_trans h3 hqK
            · rw [Nat.div_le_iff_le_mul_add_pred (by clear * - hM3; omega), Nat.mul_comm (M - 1) (s / M)]
              have hdm := Nat.div_add_mod s M; have hml := Nat.mod_lt s (by clear * - hM3; omega : 0 < M)
              have hm : (s / M) * (M - 1) + s / M = M * (s / M) := by
                calc (s / M) * (M - 1) + s / M = (s / M) * (M - 1) + (s / M) * 1 := by rw [mul_one]
                  _ = (s / M) * ((M - 1) + 1) := by rw [← Nat.mul_add]
                  _ = (s / M) * M := by congr 1; clear * - hM3; omega
                  _ = M * (s / M) := Nat.mul_comm _ _
              clear * - hdm hml hm hqK hRB_ hM3; omega
        exact max_le (le_min h1 h2) (le_min h3 h4)
      refine branch4c_f2K_mge3_allM_split hb_eq hc_eq hK hW1 hC1 hM3 hwb_len hwb_pw hwb_ge2 hwb_le
        hcb_len hcb_pw hcb_ge2 hcb_le hRW hRB hR hRW_def hn1b_def hd_c a1 a2 a3 f0 f1 ha_eq hsum
        ⟨by clear * - hf0_lo hlo2; omega, hf0_a1, by clear * - hf0_K; omega⟩
        ⟨by clear * - hf1_lo hlo2; omega, hf1_a2, by clear * - hf1_K; omega⟩
        ha3K hf01 ?_
      dsimp only
      rw [← hw0, ← hw1, ← hb0, ← hb1, ← hC0, ← hC1_, ← hK0, ← hK1, ← hS0, ← hS1, ← hs0, ← hs1, ← hs2]
      have hlo0_hi0 := hdiv_le' s0 C0 S0 K0 hC0M (by clear * - hS0 hRB0_ge; omega) h0_CK h0_SK
      have hlo1_hi1 := hdiv_le' s1 C1_ S1 K1 hC1M (by clear * - hS1 hRB1_ge; omega) h1_CK h1_SK
      have hlo01_N : max ((s0 - C0 + M - 1) / M) ((s0 - S0 + M - 2) / (M - 1)) +
          max ((s1 - C1_ + M - 1) / M) ((s1 - S1 + M - 2) / (M - 1)) ≤ N := by
        have hdivM_leN : ∀ x, x ≤ N * M → (x + M - 1) / M ≤ N := fun x hx => by
          rw [Nat.div_le_iff_le_mul_add_pred (by clear * - hM3; omega), Nat.mul_comm M N]; clear * - hx hM3; omega
        have hdivM1_leN : ∀ x, x ≤ N * (M - 1) → (x + M - 2) / (M - 1) ≤ N := fun x hx => by
          rw [Nat.div_le_iff_le_mul_add_pred (by clear * - hM3; omega), Nat.mul_comm (M - 1) N]; clear * - hx hM3; omega
        have hdivM_zero : ∀ x, x = 0 → (x + M - 1) / M = 0 := fun x hx => by
          rw [hx, zero_add]; exact Nat.div_eq_of_lt (by clear * - hM3; omega)
        have hdivM1_zero : ∀ x, x = 0 → (x + M - 2) / (M - 1) = 0 := fun x hx => by
          rw [hx, zero_add]; exact Nat.div_eq_of_lt (by clear * - hM3; omega)
        have hCC : (s0 - C0 + M - 1) / M + (s1 - C1_ + M - 1) / M ≤ N := by
          by_cases h0 : s0 ≤ C0
          · rw [hdivM_zero (s0 - C0) (by clear * - h0; omega), zero_add]; exact hdivM_leN _ h1_NM
          · by_cases h1 : s1 ≤ C1_
            · rw [hdivM_zero (s1 - C1_) (by clear * - h1; omega), add_zero]; exact hdivM_leN _ h0_NM
            · have hq0 := Nat.div_mul_le_self (s0 - C0 + M - 1) M
              have hq1 := Nat.div_mul_le_self (s1 - C1_ + M - 1) M
              have hC01 : R + (M - 3) + 1 ≤ C0 + C1_ := by
                clear * - hC0 hC1_ hR hRB hb01 hC1_or_n1c hC1_geM hM3; rcases hC1_or_n1c with h | h <;> omega
              have : ((s0 - C0 + M - 1) / M + (s1 - C1_ + M - 1) / M) * M < (N + 1) * M := by
                rw [Nat.add_mul, Nat.add_mul, one_mul]; clear * - hq0 hq1 h0 h1 hC01 hs_sum hs2_ge1 hM3; omega
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
        have hSS : (s0 - S0 + M - 2) / (M - 1) + (s1 - S1 + M - 2) / (M - 1) ≤ N := by
          have hNm : N * (M - 1) + N = N * M := by
            calc N * (M - 1) + N = N * (M - 1) + N * 1 := by rw [mul_one]
              _ = N * ((M - 1) + 1) := by rw [← Nat.mul_add]
              _ = N * M := by congr 1; clear * - hM3; omega
          by_cases h0 : s0 ≤ S0
          · rw [hdivM1_zero (s0 - S0) (by clear * - h0; omega), zero_add]; exact hdivM1_leN _ h1_NM1
          · by_cases h1 : s1 ≤ S1
            · rw [hdivM1_zero (s1 - S1) (by clear * - h1; omega), add_zero]; exact hdivM1_leN _ h0_NM1
            · have hq0 := Nat.div_mul_le_self (s0 - S0 + M - 2) (M - 1)
              have hq1 := Nat.div_mul_le_self (s1 - S1 + M - 2) (M - 1)
              have hS01 : N + R + (M - 3) ≤ S0 + S1 := by
                clear * - hS0 hS1 hK0 hK1 hRW hR hRB hw01_le hb01 hC1_geM hM3; omega
              have : ((s0 - S0 + M - 2) / (M - 1) + (s1 - S1 + M - 2) / (M - 1)) * (M - 1) < (N + 1) * (M - 1) := by
                rw [Nat.add_mul, Nat.add_mul, one_mul]; clear * - hq0 hq1 h0 h1 hS01 hs_sum hs2_ge1 hNm hM3; omega
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
        have hCS : (s0 - C0 + M - 1) / M + (s1 - S1 + M - 2) / (M - 1) ≤ N := by
          have h2 : (s1 - S1 + M - 2) / (M - 1) ≤ K1 := le_trans (le_max_right _ _) (le_trans hlo1_hi1 (min_le_left _ _))
          by_cases h0 : s0 ≤ C0
          · rw [hdivM_zero (s0 - C0) (by clear * - h0; omega), zero_add]; exact hdivM1_leN _ h1_NM1
          · by_cases h1' : s1 ≤ S1
            · rw [hdivM1_zero (s1 - S1) (by clear * - h1'; omega), add_zero]; exact hdivM_leN _ h0_NM
            · have hq0 := Nat.div_mul_le_self (s0 - C0 + M - 1) M
              have hq1 := Nat.div_mul_le_self (s1 - S1 + M - 2) (M - 1)
              have hq1M : (s1 - S1 + M - 2) / (M - 1) * (M - 1) + (s1 - S1 + M - 2) / (M - 1) =
                  (s1 - S1 + M - 2) / (M - 1) * M := by
                calc _ = (s1 - S1 + M - 2) / (M - 1) * (M - 1) + (s1 - S1 + M - 2) / (M - 1) * 1 := by rw [mul_one]
                  _ = (s1 - S1 + M - 2) / (M - 1) * ((M - 1) + 1) := by rw [← Nat.mul_add]
                  _ = _ := by congr 1; clear * - hM3; omega
              have hCS1 : R + K1 + (M - 3) ≤ C0 + S1 := by clear * - hC0 hS1 hR hRB hb01 hC1_geM hM3; omega
              have : ((s0 - C0 + M - 1) / M + (s1 - S1 + M - 2) / (M - 1)) * M < (N + 1) * M := by
                rw [Nat.add_mul, Nat.add_mul, one_mul]; clear * - hq0 hq1 hq1M h0 h1' h2 hCS1 hs_sum hs2_ge1 hM3; omega
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
        have hSC : (s0 - S0 + M - 2) / (M - 1) + (s1 - C1_ + M - 1) / M ≤ N := by
          have h1 : (s0 - S0 + M - 2) / (M - 1) ≤ K0 := le_trans (le_max_right _ _) (le_trans hlo0_hi0 (min_le_left _ _))
          by_cases h0 : s0 ≤ S0
          · rw [hdivM1_zero (s0 - S0) (by clear * - h0; omega), zero_add]; exact hdivM_leN _ h1_NM
          · by_cases h1' : s1 ≤ C1_
            · rw [hdivM_zero (s1 - C1_) (by clear * - h1'; omega), add_zero]; exact hdivM1_leN _ h0_NM1
            · have hq0 := Nat.div_mul_le_self (s0 - S0 + M - 2) (M - 1)
              have hq1 := Nat.div_mul_le_self (s1 - C1_ + M - 1) M
              have hq0M : (s0 - S0 + M - 2) / (M - 1) * (M - 1) + (s0 - S0 + M - 2) / (M - 1) =
                  (s0 - S0 + M - 2) / (M - 1) * M := by
                calc _ = (s0 - S0 + M - 2) / (M - 1) * (M - 1) + (s0 - S0 + M - 2) / (M - 1) * 1 := by rw [mul_one]
                  _ = (s0 - S0 + M - 2) / (M - 1) * ((M - 1) + 1) := by rw [← Nat.mul_add]
                  _ = _ := by congr 1; clear * - hM3; omega
              have hSC0 : R + K0 + (M - 3) ≤ C1_ + S0 := by clear * - hC1_ hS0 hR hRB hb01 hC1_geM hM3; omega
              have : ((s0 - S0 + M - 2) / (M - 1) + (s1 - C1_ + M - 1) / M) * M < (N + 1) * M := by
                rw [Nat.add_mul, Nat.add_mul, one_mul]; clear * - hq0 hq1 hq0M h0 h1' h1 hSC0 hs_sum hs2_ge1 hM3; omega
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
        rcases max_choice ((s0 - C0 + M - 1) / M) ((s0 - S0 + M - 2) / (M - 1)) with h0 | h0 <;>
          rcases max_choice ((s1 - C1_ + M - 1) / M) ((s1 - S1 + M - 2) / (M - 1)) with h1 | h1 <;>
          rw [h0, h1]
        · exact hCC
        · exact hCS
        · exact hSC
        · exact hSS
      have hN_hi : N ≤ min K0 (s0 / M) + min K1 (s1 / M) + s2 / M := by
        rcases min_choice K0 (s0 / M) with h0 | h0 <;> rcases min_choice K1 (s1 / M) with h1 | h1 <;> rw [h0, h1]
        · have : N ≤ K0 + K1 := by clear * - hK0 hK1 hw01_le hRW; omega
          exact le_trans this (Nat.le_add_right _ _)
        · have h1m := Nat.div_add_mod s1 M; have hm1 := Nat.mod_lt s1 (by clear * - hM3; omega : 0 < M)
          have h2m := Nat.div_add_mod s2 M; have hm2 := Nat.mod_lt s2 (by clear * - hM3; omega : 0 < M)
          have h1' : (K - f0) * (M - 2) ≤ b0 := by
            have := exL_ge_mul_of_ge (m := M) (cb.drop (K - f1)) (fun y hy => hcb_geM y (List.mem_of_mem_drop hy))
            rw [List.length_drop, hcb_len] at this; rw [hb0]; convert this using 2; clear * - hf0_K hf1_K hf01; omega
          by_cases hKf0_2 : 2 ≤ K - f0
          · have h2' : 2 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ hKf0_2
            have hC0_le : C0 + (M - 1) ≤ R := by clear * - h1' h2' hC0 hb01_le hR hM3; omega
            have : M * N < M * (K0 + s1 / M + s2 / M + 1) := by
              rw [Nat.mul_comm M N, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_comm M K0]
              clear * - h1m hm1 h2m hm2 hC0_le h0_CK hs_sum hM3; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
          · have hKf0_1 : K - f0 = 1 := by clear * - hKf0_2 hf0_K hK; omega
            by_cases hlt0 : s0 + 1 ≤ C0 + K0 * M
            · have hC0_le : C0 + (M - 2) ≤ R := by
                rw [hKf0_1, one_mul] at h1'; clear * - h1' hC0 hb01_le hR; omega
              have : M * N < M * (K0 + s1 / M + s2 / M + 1) := by
                rw [Nat.mul_comm M N, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_comm M K0]
                clear * - h1m hm1 h2m hm2 hC0_le hlt0 hs_sum hM3; omega
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
            · have hs0_eq : s0 = C0 + K0 * M := by clear * - h0_CK hlt0; omega
              have hs2_ge : K0 * M ≤ s2 := by clear * - hs0_eq hs0 hs2 h12 h23 hKf0_1 hf0_a1 ha3K hC0M hM3; omega
              have hK0_s2 : K0 ≤ s2 / M := (Nat.le_div_iff_mul_le (by clear * - hM3; omega)).mpr hs2_ge
              have hw0_2 : 2 * w0 ≤ RW := by
                have h2w : 2 * w0 ≤ (K - 1) * w0 := Nat.mul_le_mul_right w0 (by clear * - hK; omega)
                have hw0' : (K - 1) * w0 ≤ 1 * RW := by rw [hw0]; rw [hKf0_1] at hw0_b; exact hw0_b
                clear * - h2w hw0'; omega
              have hN2 : N ≤ K0 + s2 / M := by clear * - hK0_s2 hw0_2 hK0 hRW; omega
              exact le_trans hN2 (Nat.add_le_add_right (Nat.le_add_right K0 (s1 / M)) (s2 / M))
        · have h0m := Nat.div_add_mod s0 M; have hm0 := Nat.mod_lt s0 (by clear * - hM3; omega : 0 < M)
          have h2m := Nat.div_add_mod s2 M; have hm2 := Nat.mod_lt s2 (by clear * - hM3; omega : 0 < M)
          have h1' : (K - f1) * (M - 2) ≤ b1 := by
            have := exL_ge_mul_of_ge (m := M) (cb.drop (K - f0)) (fun y hy => hcb_geM y (List.mem_of_mem_drop hy))
            rw [List.length_drop, hcb_len] at this; rw [hb1]; convert this using 2; clear * - hf0_K hf1_K hf01; omega
          by_cases hKf1_2 : 2 ≤ K - f1
          · have h2' : 2 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ hKf1_2
            have hC1_le : C1_ + (M - 1) ≤ R := by clear * - h1' h2' hC1_ hb01_le hR hM3; omega
            have : M * N < M * (s0 / M + K1 + s2 / M + 1) := by
              rw [Nat.mul_comm M N, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_comm M K1]
              clear * - h0m hm0 h2m hm2 hC1_le h1_CK hs_sum hM3; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
          · have hKf1_1 : K - f1 = 1 := by clear * - hKf1_2 hf1_K hK; omega
            by_cases hlt1 : s1 + 1 ≤ C1_ + K1 * M
            · have hC1_le : C1_ + (M - 2) ≤ R := by
                rw [hKf1_1, one_mul] at h1'; clear * - h1' hC1_ hb01_le hR; omega
              have : M * N < M * (s0 / M + K1 + s2 / M + 1) := by
                rw [Nat.mul_comm M N, Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_comm M K1]
                clear * - h0m hm0 h2m hm2 hC1_le hlt1 hs_sum hM3; omega
              exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
            · have hs1_eq : s1 = C1_ + K1 * M := by clear * - h1_CK hlt1; omega
              have hs2_ge : K1 * M ≤ s2 := by clear * - hs1_eq hs1 hs2 h23 hKf1_1 hf1_a2 ha3K hC1M hM3; omega
              have hK1_s2 : K1 ≤ s2 / M := (Nat.le_div_iff_mul_le (by clear * - hM3; omega)).mpr hs2_ge
              have hw1_2 : 2 * w1 ≤ RW := by
                have h2w : 2 * w1 ≤ (K - 1) * w1 := Nat.mul_le_mul_right w1 (by clear * - hK; omega)
                have hw1' : (K - 1) * w1 ≤ 1 * RW := by rw [hw1]; rw [hKf1_1] at hw1_b; exact hw1_b
                clear * - h2w hw1'; omega
              have hN2 : N ≤ K1 + s2 / M := by clear * - hK1_s2 hw1_2 hK1 hRW; omega
              exact le_trans hN2 (Nat.add_le_add_right (Nat.le_add_left K1 (s0 / M)) (s2 / M))
        · exact hN_fit_all
      exact ⟨hlo0_hi0, hlo1_hi1, hlo01_N, hN_hi⟩

private lemma branch4c_f2K_mge3 {d a1 a2 a3 K n1b n1c W1 C1 M : ℕ}
    {a b c : Multiset ℕ} {wb cb tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1) (hgcd_c : c.gcd = 1)
    (hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + ((M :: tail : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1))
    (hK : 3 ≤ K) (hKle : K ≤ a1 + a2 - 2) (h2a1 : K + 2 ≤ 2 * a1) (ha3K : K ≤ a3)
    (hW1 : 3 ≤ W1) (hC1 : 3 ≤ C1) (hM3 : 3 ≤ M)
    (hwb_len : wb.length = K - 1) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W1)
    (hcb_len : cb.length = K - 1) (hcb_pw : cb.Pairwise (· ≥ ·))
    (hcb_ge2 : ∀ x ∈ cb, 2 ≤ x) (hcb_le : ∀ x ∈ cb, x ≤ C1)
    (hit_pw : (M :: tail).Pairwise (· ≥ ·)) (hit_ge2 : ∀ x ∈ M :: tail, 2 ≤ x)
    (hcb_ge_it : ∀ y ∈ cb, ∀ x ∈ M :: tail, x ≤ y)
    (hRW_def : (W1 - 3) + exL wb = (M :: tail).length + n1c)
    (hn1b_def : n1b = ((M :: tail).sum - (M :: tail).length) + ((C1 - 3) + exL cb))
    (hd_c : (2 * K + 1) + (M :: tail).sum + ((C1 - 3) + exL cb) + n1c = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hMT_b : ∀ x ∈ M :: tail, 2 ≤ x ∧ x ≤ M := fun x hx => ⟨hit_ge2 x hx, list_head_ge_all hit_pw x hx⟩
  have hcb_geM : ∀ y ∈ cb, M ≤ y := fun y hy => hcb_ge_it y hy M List.mem_cons_self
  have hC1_geM : M ≤ C1 := by
    rcases List.exists_cons_of_ne_nil (l := cb) (by intro h; rw [h] at hcb_len; simp at hcb_len; omega) with ⟨y0, _, hy0⟩
    exact le_trans (hcb_geM y0 (by rw [hy0]; simp)) (hcb_le y0 (by rw [hy0]; simp))
  obtain ⟨RW, hRW⟩ : ∃ v, v = (M :: tail).length + n1c := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (C1 - 3) + exL cb := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ v, v = RB + n1c := ⟨_, rfl⟩
  have hcb_ex_ge : (K - 1) * (M - 2) ≤ exL cb := by
    have := exL_ge_mul_of_ge (m := M) cb hcb_geM; rwa [hcb_len] at this
  by_cases hlast : (M :: tail).getLast (List.cons_ne_nil M tail) + 1 ≤ M
  · by_cases hk3 : K = 3 ∧ M = 3 ∧ R = 2
    · rcases hk3 with ⟨hK3, hM3', hR2⟩
      subst hK3 hM3'
      have hC1_3 : C1 = 3 := by omega
      have hn1c0 : n1c = 0 := by omega
      have hcb_eq : cb = [3, 3] := by
        rcases List.length_eq_two.mp hcb_len with ⟨u, v, huv⟩
        have hu1 := hcb_geM u (by rw [huv]; simp); have hu2 := hcb_le u (by rw [huv]; simp)
        have hv1 := hcb_geM v (by rw [huv]; simp); have hv2 := hcb_le v (by rw [huv]; simp)
        have hu : u = 3 := by omega
        have hv : v = 3 := by omega
        rw [huv, hu, hv]
      subst hC1_3 hn1c0 hcb_eq
      exact branch4c_k3m3r2 ha1 h12 h23 hsum ha_eq hgcd_a hgcd_c hb_eq hc_eq h2a1 ha3K hW1
        hwb_len hwb_pw hwb_ge2 hwb_le hit_pw hMT_b List.mem_cons_self hRW_def
        (by simpa [exL] using hn1b_def) (by simpa [exL] using hd_c)
    · by_cases hk4 : K = 4 ∧ M = 3 ∧ R = 3 ∧ C1 = 3 ∧ n1c = 0
      · rcases hk4 with ⟨hK4, hM3', hR3, hC1_3, hn1c0⟩
        subst hK4 hM3' hC1_3 hn1c0
        have hcb_eq : cb = [3, 3, 3] := by
          rcases List.length_eq_three.mp hcb_len with ⟨u, v, w, huvw⟩
          have hu1 := hcb_geM u (by rw [huvw]; simp); have hu2 := hcb_le u (by rw [huvw]; simp)
          have hv1 := hcb_geM v (by rw [huvw]; simp); have hv2 := hcb_le v (by rw [huvw]; simp)
          have hw1 := hcb_geM w (by rw [huvw]; simp); have hw2 := hcb_le w (by rw [huvw]; simp)
          have hu : u = 3 := by omega
          have hv : v = 3 := by omega
          have hw : w = 3 := by omega
          rw [huvw, hu, hv, hw]
        subst hcb_eq
        exact branch4c_k4m3r3 ha1 h12 h23 hsum ha_eq hgcd_c hb_eq hc_eq h2a1 ha3K hW1
          hwb_len hwb_pw hwb_ge2 hwb_le hMT_b List.mem_cons_self hRW_def
          (by simpa [exL] using hn1b_def) (by simpa [exL] using hd_c)
      · -- General pack3_inv_ok with clamped proportional f0 via prop_f_scale_bounds!
        obtain ⟨lo_f, hlo_f⟩ : ∃ v, v = if 5 ≤ K then 3 else 2 := ⟨_, rfl⟩
        have hlo : lo_f = 2 ∨ (5 ≤ K ∧ lo_f = 3) := by by_cases hK5 : 5 ≤ K <;> [right; left] <;> simp [hlo_f, hK5]
        have hlo2 : 2 ≤ lo_f := by rcases hlo with rfl | ⟨_, rfl⟩ <;> omega
        have hlo5 : 5 ≤ K → lo_f = 3 := fun h => by simp [hlo_f, h]
        have hsc := prop_f_scale_bounds (lo_f := lo_f) (SR := (M :: tail).sum + R) hK ha1 h12 h23 h2a1 ha3K hKle
          (by clear * - hsum hd_c hRB hR; omega) hlo hgcd_a
        dsimp only at hsc
        obtain ⟨q, hq⟩ : ∃ v, v = (K * a1) / (a1 + a2) := ⟨_, rfl⟩
        obtain ⟨f0, hf0⟩ : ∃ v, v = max lo_f (q + 1) := ⟨_, rfl⟩
        obtain ⟨f1, hf1⟩ : ∃ v, v = K + 1 - f0 := ⟨_, rfl⟩
        rw [← hq, ← hf0, ← hf1] at hsc
        rcases hsc with ⟨hf0_lo, hf0_a1, hf0_K, hf1_lo, hf1_a2, hf1_K, hf01, hsc0, hsc1⟩
        have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
          (by clear * - hwb_len hf0_K hf1_K hf01 hK; omega) (by clear * - hf0_K hf1_K hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1)) (by clear * - hRW_def hRW; omega : (W1 - 3) + exL wb = RW)
        have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
          (by clear * - hcb_len hf0_K hf1_K hf01 hK; omega) (by clear * - hf0_K hf1_K hf01 hK; omega : K = 1 + 0 + (K - f0) + (K - f1)) (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
        have hw0_b := hwb_b.1; have hw1_b := hwb_b.2.2.1; have hw01 := hwb_b.2.2.2.2
        have hb0_b := hcb_b.1; have hb1_b := hcb_b.2.2.1; have hb01 := hcb_b.2.2.2.2
        simp only [List.drop_zero] at hw0_b hw1_b hw01 hb0_b hb1_b hb01
        clear hwb_b hcb_b
        obtain ⟨w0, hw0⟩ : ∃ v, v = exL (wb.drop (K - f1)) := ⟨_, rfl⟩
        obtain ⟨w1, hw1⟩ : ∃ v, v = exL (wb.drop (K - f0)) := ⟨_, rfl⟩
        obtain ⟨b0, hb0⟩ : ∃ v, v = exL (cb.drop (K - f1)) := ⟨_, rfl⟩
        obtain ⟨b1, hb1⟩ : ∃ v, v = exL (cb.drop (K - f0)) := ⟨_, rfl⟩
        obtain ⟨RB0, hRB0⟩ : ∃ v, v = RB - b0 := ⟨_, rfl⟩
        obtain ⟨RB1, hRB1⟩ : ∃ v, v = RB - b1 := ⟨_, rfl⟩
        obtain ⟨RB01, hRB01⟩ : ∃ v, v = RB - b0 - b1 := ⟨_, rfl⟩
        obtain ⟨C0, hC0⟩ : ∃ v, v = R - b0 := ⟨_, rfl⟩
        obtain ⟨C1_, hC1_⟩ : ∃ v, v = R - b1 := ⟨_, rfl⟩
        obtain ⟨K0, hK0⟩ : ∃ v, v = RW - w0 := ⟨_, rfl⟩
        obtain ⟨K1, hK1⟩ : ∃ v, v = RW - w1 := ⟨_, rfl⟩
        obtain ⟨S0, hS0⟩ : ∃ v, v = K0 + RB0 := ⟨_, rfl⟩
        obtain ⟨S1, hS1⟩ : ∃ v, v = K1 + RB1 := ⟨_, rfl⟩
        obtain ⟨s0, hs0⟩ : ∃ v, v = a1 - f0 := ⟨_, rfl⟩
        obtain ⟨s1, hs1⟩ : ∃ v, v = a2 - f1 := ⟨_, rfl⟩
        obtain ⟨s2, hs2⟩ : ∃ v, v = a3 - K := ⟨_, rfl⟩
        rw [← hw0, ← hw1] at hw01; rw [← hb0, ← hb1] at hb01
        have hb0_ge : (K - f0) * (M - 2) ≤ b0 := by
          have := exL_ge_mul_of_ge (m := M) (cb.drop (K - f1)) (fun y hy => hcb_geM y (List.mem_of_mem_drop hy))
          rw [List.length_drop, hcb_len] at this; rw [hb0]; convert this using 2; clear * - hf0_K hf1_K hf01; omega
        have hb1_ge : (K - f1) * (M - 2) ≤ b1 := by
          have := exL_ge_mul_of_ge (m := M) (cb.drop (K - f0)) (fun y hy => hcb_geM y (List.mem_of_mem_drop hy))
          rw [List.length_drop, hcb_len] at this; rw [hb1]; convert this using 2; clear * - hf0_K hf1_K hf01; omega
        have htk0_ge : (K - f1) * (M - 2) ≤ exL (cb.take (K - f1)) := by
          have := exL_ge_mul_of_ge (m := M) (cb.take (K - f1)) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
          rwa [List.length_take_of_le (by clear * - hcb_len hf1_lo hlo2 hK; omega)] at this
        have htk1_ge : (K - f0) * (M - 2) ≤ exL (cb.take (K - f0)) := by
          have := exL_ge_mul_of_ge (m := M) (cb.take (K - f0)) (fun y hy => hcb_geM y (List.mem_of_mem_take hy))
          rwa [List.length_take_of_le (by clear * - hcb_len hf0_lo hlo2 hK; omega)] at this
        have hsp0 : exL (cb.take (K - f1)) + b0 = exL cb := by rw [hb0, ← exL_append, List.take_append_drop]
        have hsp1 : exL (cb.take (K - f0)) + b1 = exL cb := by rw [hb1, ← exL_append, List.take_append_drop]
        have hw01_le : w0 + w1 ≤ RW := by clear * - hw01 hRW_def hRW; omega
        have hb01_le : b0 + b1 ≤ RB := by clear * - hb01 hRB; omega
        have h2M3 : 2 * M ≤ R + 3 := by
          by_cases hK4 : 4 ≤ K
          · have : 3 * (M - 2) ≤ (K - 1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hK4; omega)
            clear * - this hcb_ex_ge hRB hR hC1_geM hM3; omega
          · have h2m : 2 * (M - 2) ≤ (K - 1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hK; omega)
            by_cases hM4 : 4 ≤ M
            · clear * - h2m hcb_ex_ge hRB hR hC1_geM hM4; omega
            · have hM3e : M = 3 := by clear * - hM3 hM4; omega
              have hK3e : K = 3 := by clear * - hK hK4; omega
              have hRne2 : R ≠ 2 := fun hR2 => hk3 ⟨hK3e, hM3e, hR2⟩
              clear * - h2m hcb_ex_ge hRB hR hC1_geM hM3e hRne2; omega
        have hR0 : RB0 + M ≤ R + 2 := by
          have : 1 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf0_K hK; omega)
          clear * - this hb0_ge hRB0 hb01_le hR hM3; omega
        have hR1 : RB1 + M ≤ R + 2 := by
          have : 1 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf1_K hK; omega)
          clear * - this hb1_ge hRB1 hb01_le hR hM3; omega
        have hC0M : M ≤ C0 + 1 := by
          by_cases hK5 : 5 ≤ K
          · have h3 := hlo5 hK5
            have : 2 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - h3 hf0_lo hf01; omega)
            clear * - this htk0_ge hsp0 hC0 hRB hR hC1_geM hM3; omega
          · have h1m : 1 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf1_K hK; omega)
            by_cases hM4 : 4 ≤ M
            · clear * - h1m htk0_ge hsp0 hC0 hRB hR hC1_geM hM4; omega
            · have hM3e : M = 3 := by clear * - hM3 hM4; omega
              by_cases hK4 : K = 4
              · by_cases hC1_3 : C1 = 3 ∧ n1c = 0
                · exfalso
                  have hcb3 : exL cb = 3 := by
                    rcases List.length_eq_three.mp (by clear * - hcb_len hK4; omega : cb.length = 3) with ⟨u, v, w, huvw⟩
                    have hu1 := hcb_geM u (by rw [huvw]; simp); have hu2 := hcb_le u (by rw [huvw]; simp)
                    have hv1 := hcb_geM v (by rw [huvw]; simp); have hv2 := hcb_le v (by rw [huvw]; simp)
                    have hw1 := hcb_geM w (by rw [huvw]; simp); have hw2 := hcb_le w (by rw [huvw]; simp)
                    rw [huvw]; simp [exL]; clear * - hM3e hC1_3 hu1 hu2 hv1 hv2 hw1 hw2; omega
                  exact hk4 ⟨hK4, hM3e, by clear * - hRB hR hC1_3 hcb3; omega, hC1_3.1, hC1_3.2⟩
                · clear * - h1m htk0_ge hsp0 hC0 hRB hR hC1 hC1_3 hM3e; omega
              · by_cases h3 : 1 ≤ (C1 - 3) + n1c
                · clear * - h1m htk0_ge hsp0 hC0 hRB hR h3 hM3e; omega
                · exfalso
                  have hcb2 : exL cb = 2 := by
                    rcases List.length_eq_two.mp (by clear * - hcb_len hK hK4 hK5; omega : cb.length = 2) with ⟨u, v, huv⟩
                    have hu1 := hcb_geM u (by rw [huv]; simp); have hu2 := hcb_le u (by rw [huv]; simp)
                    have hv1 := hcb_geM v (by rw [huv]; simp); have hv2 := hcb_le v (by rw [huv]; simp)
                    rw [huv]; simp [exL]; clear * - hM3e h3 hC1 hu1 hu2 hv1 hv2; omega
                  exact hk3 ⟨by clear * - hK hK4 hK5; omega, hM3e, by clear * - hRB hR h3 hcb2; omega⟩
        have hC1M : M ≤ C1_ + 1 := by
          by_cases hK5 : 5 ≤ K
          · have h3 := hlo5 hK5
            have : 2 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - h3 hf1_lo hf01; omega)
            clear * - this htk1_ge hsp1 hC1_ hRB hR hC1_geM hM3; omega
          · have h1m : 1 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf0_K hK; omega)
            by_cases hM4 : 4 ≤ M
            · clear * - h1m htk1_ge hsp1 hC1_ hRB hR hC1_geM hM4; omega
            · have hM3e : M = 3 := by clear * - hM3 hM4; omega
              by_cases hK4 : K = 4
              · by_cases hC1_3 : C1 = 3 ∧ n1c = 0
                · exfalso
                  have hcb3 : exL cb = 3 := by
                    rcases List.length_eq_three.mp (by clear * - hcb_len hK4; omega : cb.length = 3) with ⟨u, v, w, huvw⟩
                    have hu1 := hcb_geM u (by rw [huvw]; simp); have hu2 := hcb_le u (by rw [huvw]; simp)
                    have hv1 := hcb_geM v (by rw [huvw]; simp); have hv2 := hcb_le v (by rw [huvw]; simp)
                    have hw1 := hcb_geM w (by rw [huvw]; simp); have hw2 := hcb_le w (by rw [huvw]; simp)
                    rw [huvw]; simp [exL]; clear * - hM3e hC1_3 hu1 hu2 hv1 hv2 hw1 hw2; omega
                  exact hk4 ⟨hK4, hM3e, by clear * - hRB hR hC1_3 hcb3; omega, hC1_3.1, hC1_3.2⟩
                · clear * - h1m htk1_ge hsp1 hC1_ hRB hR hC1 hC1_3 hM3e; omega
              · by_cases h3 : 1 ≤ (C1 - 3) + n1c
                · clear * - h1m htk1_ge hsp1 hC1_ hRB hR h3 hM3e; omega
                · exfalso
                  have hcb2 : exL cb = 2 := by
                    rcases List.length_eq_two.mp (by clear * - hcb_len hK hK4 hK5; omega : cb.length = 2) with ⟨u, v, huv⟩
                    have hu1 := hcb_geM u (by rw [huv]; simp); have hu2 := hcb_le u (by rw [huv]; simp)
                    have hv1 := hcb_geM v (by rw [huv]; simp); have hv2 := hcb_le v (by rw [huv]; simp)
                    rw [huv]; simp [exL]; clear * - hM3e h3 hC1 hu1 hu2 hv1 hv2; omega
                  exact hk3 ⟨by clear * - hK hK4 hK5; omega, hM3e, by clear * - hRB hR h3 hcb2; omega⟩
        clear hk3 hk4
        have hRB0M : M ≤ RB0 + 2 := by
          have : 1 * (M - 2) ≤ (K - f1) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf1_K hK; omega)
          clear * - this htk0_ge hsp0 hRB0 hRB; omega
        have hRB1M : M ≤ RB1 + 2 := by
          have : 1 * (M - 2) ≤ (K - f0) * (M - 2) := Nat.mul_le_mul_right _ (by clear * - hf0_K hK; omega)
          clear * - this htk1_ge hsp1 hRB1 hRB; omega
        have hs2_pos : 1 ≤ s2 := by
          have : 3 * K + 3 ≤ d := by
            have h1 : (K - 1) * 1 ≤ (K - 1) * (M - 2) := Nat.mul_le_mul_left _ (by clear * - hM3; omega)
            have h2 : M ≤ (M :: tail).sum := by simp
            clear * - h1 h2 hcb_ex_ge hd_c hM3 hK; omega
          clear * - this hsum h12 h23 hs2 ha3K; omega
        have htsl : (M :: tail).length ≤ (M :: tail).sum := by have := exL_sum_add (M :: tail) hit_ge2; omega
        have hscale_pack : ∀ (s f w b_ RB_ C_ K_ S_ : ℕ), 2 ≤ f → f ≤ K - 1 →
            (K - 1) * s < (f - 1) * ((M :: tail).sum + R) + (K - 1) →
            (K - 1) * w ≤ (K - f) * RW → (K - 1) * b_ ≤ (K - f) * RB →
            w ≤ RW → b_ ≤ RB → RB_ = RB - b_ → C_ = R - b_ → K_ = RW - w → S_ = K_ + RB_ →
            s ≤ C_ + ((M :: tail).take K_).sum ∧
            s + min K_ (M :: tail).length ≤ S_ + ((M :: tail).take K_).sum := by
          intro s f w b_ RB_ C_ K_ S_ hf2 hfK hsc_ hw_ hb_ hwle hble hRB_ hC_ hK_ hS_
          have hK_sc : (f - 1) * (M :: tail).length ≤ (K - 1) * K_ := by
            have h1 : (K - 1) * K_ + (K - 1) * w = (K - 1) * RW := by rw [hK_, ← Nat.mul_add, Nat.sub_add_cancel hwle]
            have h2 : (K - f) * RW + (f - 1) * RW = (K - 1) * RW := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
            have h3 : (f - 1) * (M :: tail).length ≤ (f - 1) * RW := Nat.mul_le_mul_left _ (by clear * - hRW; omega)
            clear * - h1 h2 h3 hw_; omega
          have hC_sc : (f - 1) * R ≤ (K - 1) * C_ := by
            have h1 : (K - 1) * C_ + (K - 1) * b_ = (K - 1) * R := by rw [hC_, ← Nat.mul_add, Nat.sub_add_cancel (by clear * - hble hR; omega)]
            have h2 : (K - f) * RB + (f - 1) * RB = (K - 1) * RB := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
            have h3 : (f - 1) * n1c ≤ (K - 1) * n1c := Nat.mul_le_mul_right n1c (by clear * - hfK; omega)
            rw [hR, Nat.mul_add] at h1 ⊢; clear * - h1 h2 h3 hb_; omega
          have hS_sc : (f - 1) * ((M :: tail).length + R) ≤ (K - 1) * S_ := by
            have h1 : (K - 1) * K_ + (K - 1) * w = (K - 1) * RW := by rw [hK_, ← Nat.mul_add, Nat.sub_add_cancel hwle]
            have h2 : (K - f) * RW + (f - 1) * RW = (K - 1) * RW := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
            have h3 : (K - 1) * RB_ + (K - 1) * b_ = (K - 1) * RB := by rw [hRB_, ← Nat.mul_add, Nat.sub_add_cancel hble]
            have h4 : (K - f) * RB + (f - 1) * RB = (K - 1) * RB := by rw [← Nat.add_mul]; congr 1; clear * - hf2 hfK; omega
            have h5 : (M :: tail).length + R = RW + RB := by clear * - hRW hR; omega
            rw [hS_, h5, Nat.mul_add, Nat.mul_add]; clear * - h1 h2 h3 h4 hw_ hb_; omega
          have hT := sum_take_mul_ge hit_pw (by clear * - hfK; omega : f - 1 ≤ K - 1) hK_sc
          have hTs := sum_sub_len_take_mul_ge hit_pw hit_ge2 (by clear * - hfK; omega : f - 1 ≤ K - 1) hK_sc
          have hT_ge := sum_take_ge_len_mul2 hit_ge2 K_
          constructor
          · have : (K - 1) * s < (K - 1) * (C_ + ((M :: tail).take K_).sum + 1) := by
              rw [Nat.mul_add, Nat.mul_add, mul_one]; rw [Nat.mul_add] at hsc_; clear * - hsc_ hT hC_sc; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
          · have h1 : (f - 1) * ((M :: tail).sum - (M :: tail).length) + (f - 1) * ((M :: tail).length + R) =
                (f - 1) * ((M :: tail).sum + R) := by rw [← Nat.mul_add]; congr 1; clear * - htsl; omega
            have h2 : (K - 1) * (((M :: tail).take K_).sum - min K_ (M :: tail).length) + (K - 1) * min K_ (M :: tail).length =
                (K - 1) * ((M :: tail).take K_).sum := by rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hT_ge; omega)]
            have : (K - 1) * (s + min K_ (M :: tail).length) < (K - 1) * (S_ + ((M :: tail).take K_).sum + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]; clear * - hsc_ h1 h2 hTs hS_sc; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
        have h0CS := hscale_pack s0 f0 w0 b0 RB0 C0 K0 S0 (by clear * - hf0_lo hlo2; omega) hf0_K (hs0 ▸ hsc0) (hw0 ▸ hw0_b) (hb0 ▸ hb0_b)
          (by clear * - hw01_le; omega) (by clear * - hb01_le; omega) hRB0 hC0 hK0 hS0
        have h0C := h0CS.1; have h0S := h0CS.2
        have h1CS := hscale_pack s1 f1 w1 b1 RB1 C1_ K1 S1 (by clear * - hf1_lo hlo2; omega) hf1_K (hs1 ▸ hsc1) (hw1 ▸ hw1_b) (hb1 ▸ hb1_b)
          (by clear * - hw01_le; omega) (by clear * - hb01_le; omega) hRB1 hC1_ hK1 hS1
        have hRB01_ge : M - 2 ≤ RB01 + 1 := by clear * - hRB01 hRB hC1_geM hb01 hM3; omega
        have hs_sum : s0 + s1 + s2 = (M :: tail).sum + R := by
          clear * - hs0 hs1 hs2 hf0_a1 hf1_a2 hf01 ha3K hsum hd_c hRB hR; omega
        rcases pack3_inv_ok (R := R) (M := M) (RB0 := RB0) (RB1 := RB1) (RB01 := RB01) (C0 := C0) (C1 := C1_)
            h2M3 hR0 hR1 hC0M hC1M hRB0M hRB1M
            (by clear * - hC0 hC1_ hRB01 hR hb01_le hRB01_ge; omega)
            (Or.inl (by clear * - hRB01_ge; omega))
            (M :: tail) s0 s1 s2 K0 K1 S0 S1 hit_pw hMT_b (fun _ => hlast) hs2_pos
            hs_sum
            (by clear * - hK0 hK1 hw01_le hRW; omega)
            (by clear * - hS0 hS1 hK0 hK1 hRB0 hRB1 hRB01 hRW hR hw01_le hb01_le; omega)
            hS0 hS1
            (by clear * - hC0 hS1 hK1 hRB1 hRB01 hR hb01_le; omega)
            (by clear * - hC1_ hS0 hK0 hRB0 hRB01 hR hb01_le; omega)
            h0C h1CS.1 h0S h1CS.2 with
          ⟨B0, B1, B2, hperm, hb0_s, hb1_s, hb2_s, he0, he1, hk0_b, hk1_b, hs0_b, hs1_b⟩
        have hB_len : B0.length + B1.length + B2.length = (M :: tail).length := by
          have := congrArg Multiset.card hperm; simpa [Nat.add_assoc] using this
        have hB_sum : B0.sum + B1.sum + B2.sum = (M :: tail).sum := by
          have := congrArg Multiset.sum hperm; simpa [Nat.add_assoc] using this
        exact thetaOpp_exec (f0 := f0) (f1 := f1) (f2 := K)
          (wb := wb) (cb := cb) (items := M :: tail) (B0 := B0) (B1 := B1) (B2 := B2)
          ha_eq hb_eq hc_eq hsum (by clear * - hK; omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
          hit_ge2 hRW_def hn1b_def hd_c
          (by clear * - hf0_lo hlo2; omega) (by clear * - hf1_lo hlo2; omega) (by clear * - hK; omega)
          ⟨hf0_a1, by clear * - hf0_K; omega⟩ ⟨hf1_a2, by clear * - hf1_K; omega⟩ ⟨ha3K, le_rfl⟩
          (by clear * - hf01; omega) (Or.inl rfl)
          hperm (hs0 ▸ hb0_s) (hs1 ▸ hb1_s) (hs2 ▸ hb2_s)
          (by simp only [Nat.sub_self, List.drop_zero]; rw [← hw0]; clear * - hk0_b hK0 hw01_le hRW hRW_def; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; rw [← hw1]; clear * - hk1_b hK1 hw01_le hRW hRW_def; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; rw [← hb0]; clear * - he0 hC0 hs_sum hB_sum hb0_s hb1_s hb2_s hs1 hs2 hR hb01_le; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; rw [← hb1]; clear * - he1 hC1_ hs_sum hB_sum hb0_s hb1_s hb2_s hs0 hs2 hR hb01_le; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; rw [← hw0, ← hb0]; clear * - hs0_b hS0 hK0 hRB0 hs_sum hB_sum hB_len hb0_s hb1_s hb2_s hs1 hs2 hRW hR hw01_le hb01_le; omega)
          (by simp only [Nat.sub_self, List.drop_zero]; rw [← hw1, ← hb1]; clear * - hs1_b hS1 hK1 hRB1 hs_sum hB_sum hB_len hb0_s hb1_s hb2_s hs0 hs2 hRW hR hw01_le hb01_le; omega)
  · -- All items equal to M!
    have hallM : M :: tail = List.replicate (M :: tail).length M := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun x hx => ?_⟩
      have hle := (hMT_b x hx).2
      have hge : (M :: tail).getLast (List.cons_ne_nil M tail) ≤ x := by
        have hsp := (List.dropLast_append_getLast (List.cons_ne_nil M tail)).symm
        have hpw' := hsp ▸ hit_pw
        have hm : x ∈ (M :: tail).dropLast ∨ x = (M :: tail).getLast (List.cons_ne_nil M tail) := by
          rw [hsp] at hx; simp at hx; exact hx
        rcases hm with hdl | rfl
        · exact (List.pairwise_append.mp hpw').2.2 x hdl _ List.mem_cons_self
        · exact le_rfl
      omega
    obtain ⟨N, hN⟩ : ∃ v, v = (M :: tail).length := ⟨_, rfl⟩
    have hsumM : (M :: tail).sum = N * M := by rw [hallM, ← hN, List.sum_replicate, smul_eq_mul]
    have hc_allM : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N M : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1) := by
      rw [hc_eq, hallM, ← hN]
    exact branch4c_f2K_mge3_allM ha1 h12 h23 hsum ha_eq hgcd_a hgcd_c hb_eq hc_allM hK hKle h2a1 ha3K
      hW1 hC1 hM3 (by rw [hN]; simp) hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le hcb_geM
      (by rw [hN]; exact hRW_def) (by rw [← hsumM, hN]; exact hn1b_def) (by rw [← hsumM]; exact hd_c)

private lemma branch4c_h2 {d a1 a2 a3 K : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (hK_def : K = (b.filter (2 ≤ ·)).card) (hK3 : 3 ≤ K) (hKle : K ≤ a1 + a2 - 2)
    (hC1_ex : ∃ y ∈ c, 3 ≤ y)
    (hnot_4b : ¬ (c.count 1 = 0 ∧ c.count 3 = 1 ∧ ∀ y ∈ c, y ≤ 3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf := branch_ge2_facts hb hc hcard h1bc hk
  clear h1bc
  set k2c := (c.filter (2 ≤ ·)).card
  set n1b := b.count 1
  set n1c := c.count 1
  rcases hf with ⟨hbcard, hccard, _, _, _, hMb_ex⟩
  have hb_drop := toDesc_drop_eq_ones hb.1
  have hc_drop := toDesc_drop_eq_ones hc.1
  let bg := (toDesc b).take K
  let cg := (toDesc c).take k2c
  have hbg_len : bg.length = K := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hcg_len : cg.length = k2c := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hbg_pw : bg.Pairwise (· ≥ ·) := (toDesc_pairwise b).sublist (List.take_sublist _ _)
  have hcg_pw : cg.Pairwise (· ≥ ·) := (toDesc_pairwise c).sublist (List.take_sublist _ _)
  have hbg_ge2 : ∀ x ∈ bg, 2 ≤ x := toDesc_take_ge2 (by omega)
  have hcg_ge2 : ∀ y ∈ cg, 2 ≤ y := toDesc_take_ge2 le_rfl
  have hb_sp : b = (bg : Multiset ℕ) + Multiset.replicate n1b 1 := by
    have h1 : b = (bg : Multiset ℕ) + ((toDesc b).drop K : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have h2 := hb_drop.2; rw [← hK_def] at h2; rw [h2] at h1; exact h1
  have hc_sp : c = (cg : Multiset ℕ) + Multiset.replicate n1c 1 := by
    have h1 : c = (cg : Multiset ℕ) + ((toDesc c).drop k2c : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    rw [hc_drop.2] at h1; exact h1
  rcases List.exists_cons_of_ne_nil (l := bg) (by intro h; rw [h] at hbg_len; simp at hbg_len; omega) with ⟨W1, wb, hbg_eq⟩
  rcases List.exists_cons_of_ne_nil (l := cg) (by intro h; rw [h] at hcg_len; simp at hcg_len; omega) with ⟨C1, cg1, hcg_c1⟩
  let cb := cg1.take (K - 1)
  obtain ⟨items, hitems⟩ : ∃ v, v = cg1.drop (K - 1) := ⟨_, rfl⟩
  have hcg1_len : cg1.length = k2c - 1 := by have := congrArg List.length hcg_c1; rw [hcg_len] at this; simp at this; omega
  have hcb_len : cb.length = K - 1 := List.length_take_of_le (by omega)
  have hwb_len : wb.length = K - 1 := by have := congrArg List.length hbg_eq; rw [hbg_len] at this; simp at this; omega
  have hwb_pw : wb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (hbg_eq ▸ hbg_pw)).2
  have hwb_le : ∀ x ∈ wb, x ≤ W1 := (List.pairwise_cons.mp (hbg_eq ▸ hbg_pw)).1
  have hwb_ge2 : ∀ x ∈ wb, 2 ≤ x := fun x hx => hbg_ge2 x (by rw [hbg_eq]; simp [hx])
  have hcg1_pw : cg1.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (hcg_c1 ▸ hcg_pw)).2
  have hcg1_le : ∀ y ∈ cg1, y ≤ C1 := (List.pairwise_cons.mp (hcg_c1 ▸ hcg_pw)).1
  have hcb_pw : cb.Pairwise (· ≥ ·) := hcg1_pw.sublist (List.take_sublist _ _)
  have hit_pw : items.Pairwise (· ≥ ·) := by rw [hitems]; exact hcg1_pw.sublist (List.drop_sublist _ _)
  have hcb_ge2 : ∀ y ∈ cb, 2 ≤ y := fun y hy => hcg_ge2 y (by rw [hcg_c1]; exact List.mem_cons_of_mem _ (List.mem_of_mem_take hy))
  have hit_ge2 : ∀ x ∈ items, 2 ≤ x := fun x hx => hcg_ge2 x (by rw [hcg_c1]; exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (hitems ▸ hx)))
  have hcb_le : ∀ y ∈ cb, y ≤ C1 := fun y hy => hcg1_le y (List.mem_of_mem_take hy)
  have hcb_ge_it : ∀ y ∈ cb, ∀ x ∈ items, x ≤ y := fun y hy x hx => list_take_drop_ge hcg1_pw (K - 1) y hy x (hitems ▸ hx)
  have hW1 : 3 ≤ W1 := by
    rcases hMb_ex with ⟨x, hxb, hx3⟩
    have hx_in : x ∈ bg := by
      rw [hb_sp, Multiset.mem_add] at hxb
      rcases hxb with h | h; exact Multiset.mem_coe.mp h; exfalso; have := (Multiset.mem_replicate.mp h).2; omega
    have := list_head_ge_all (hbg_eq ▸ hbg_pw) x (hbg_eq ▸ hx_in); omega
  have hC1 : 3 ≤ C1 := by
    rcases hC1_ex with ⟨y, hyc, hy3⟩
    have hy_in : y ∈ cg := by
      rw [hc_sp, Multiset.mem_add] at hyc
      rcases hyc with h | h; exact Multiset.mem_coe.mp h; exfalso; have := (Multiset.mem_replicate.mp h).2; omega
    have := list_head_ge_all (hcg_c1 ▸ hcg_pw) y (hcg_c1 ▸ hy_in); omega
  have hb_eq : b = W1 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1) := by
    rw [hb_sp, hbg_eq]; simp only [mcoe_cons, mcons_eq_add]; abel
  have hc_eq : c = C1 ::ₘ ((cb : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate n1c 1) := by
    rw [hc_sp, hcg_c1, show cg1 = cb ++ items from by rw [hitems]; exact (List.take_append_drop _ _).symm]
    simp only [mcoe_cons, ← Multiset.coe_add, mcons_eq_add]; abel
  have hwb_sum := exL_sum_add wb hwb_ge2
  have hcb_sum := exL_sum_add cb hcb_ge2
  have hit_sl : items.length ≤ items.sum := by have := exL_sum_add items hit_ge2; omega
  have hb_sum : W1 + wb.sum + n1b = d := by have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hc_sum : C1 + cb.sum + items.sum + n1c = d := by have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have hk2c_eq : k2c = K + items.length := by
    have : cg1.length = cb.length + items.length := by
      conv_lhs => rw [show cg1 = cb ++ items from by rw [hitems]; exact (List.take_append_drop _ _).symm]
      simp
    omega
  have hRW_def : (W1 - 3) + exL wb = items.length + n1c := by omega
  have hn1b_def : n1b = (items.sum - items.length) + ((C1 - 3) + exL cb) := by omega
  have hd_c : (2 * K + 1) + items.sum + ((C1 - 3) + exL cb) + n1c = d := by omega
  have hR_pos : 1 ≤ ((C1 - 3) + exL cb) + n1c := by
    by_contra h0
    have hC1_3 : C1 = 3 := by omega
    have hcb0 : exL cb = 0 := by omega
    have hn1c0 : n1c = 0 := by omega
    have hcb_all2 : ∀ y ∈ cb, y = 2 := fun y hy => by
      have hge := hcb_ge2 y hy
      have hle2 : ∀ A : List ℕ, exL A = 0 → ∀ z ∈ A, z ≤ 2 := fun A hA => by
        induction A with | nil => simp | cons u s ih =>
          simp only [exL, List.map_cons, List.sum_cons] at hA
          intro z hz; rcases List.mem_cons.mp hz with rfl | hs; omega; exact ih (by simp only [exL]; omega) z hs
      have := hle2 cb hcb0 y hy; omega
    have hit_all2 : ∀ x ∈ items, x = 2 := fun x hx => by
      rcases List.exists_cons_of_ne_nil (l := cb) (by intro h; rw [h] at hcb_len; simp at hcb_len; omega) with ⟨y0, _, hy0⟩
      have := hcb_ge_it y0 (by rw [hy0]; simp) x hx
      have := hcb_all2 y0 (by rw [hy0]; simp)
      have := hit_ge2 x hx; omega
    apply hnot_4b
    refine ⟨hn1c0, ?_, ?_⟩
    · rw [hc_eq, hC1_3, hn1c0, Multiset.replicate_zero, add_zero]
      simp only [Multiset.count_cons_self, Multiset.count_add]
      have hcb_c3 : (cb : Multiset ℕ).count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hcb_all2 3 (Multiset.mem_coe.mp h); omega)
      have hit_c3 : (items : Multiset ℕ).count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hit_all2 3 (Multiset.mem_coe.mp h); omega)
      rw [hcb_c3, hit_c3]
    · intro y hy; rw [hc_eq, hC1_3, hn1c0, Multiset.replicate_zero, add_zero] at hy
      simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe] at hy
      rcases hy with rfl | h1 | h2; exact le_rfl; have := hcb_all2 y h1; omega; have := hit_all2 y h2; omega
  clear hnot_4b
  by_cases hs2z : a3 < K ∨ 2 * a1 < K + 2
  · -- Subcase 4C-I: a1 < K always; put at0 = a2, at1 = a3, at2 = a1 and call branch4c_s2_zero!
    have ha1lt : a1 < K := by clear * - hs2z h12 h23 hK3; omega
    have h2K2 : 2 * K + 2 ≤ a1 + a2 + a3 := by clear * - hsum hd_c hR_pos; omega
    by_cases hdiff : a3 - a2 ≤ a1 - 1
    · obtain ⟨rem, hrem⟩ : ∃ v, v = 2 * K + 1 - a1 := ⟨_, rfl⟩
      obtain ⟨f1, hf1⟩ : ∃ v, v = (rem + a3 - a2) / 2 := ⟨_, rfl⟩
      obtain ⟨f0, hf0⟩ : ∃ v, v = rem - f1 := ⟨_, rfl⟩
      exact branch4c_s2_zero (at0 := a2) (at1 := a3) (at2 := a1) (f0 := f0) (f1 := f1)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) hb_eq hc_eq hc.2.2.2 (by clear * - hsum; omega)
        hK3 hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le hit_pw hit_ge2 hcb_ge_it
        hRW_def hn1b_def hd_c hR_pos
        ⟨by clear * - hrem hf1 hf0 ha1lt hdiff hs2z h12 h23 hK3; omega,
         by clear * - hrem hf1 hf0 h2K2 h12 h23 ha1lt; omega,
         by clear * - hrem hf1 hf0 h12 h23 ha1 ha1lt hK3; omega⟩
        ⟨by clear * - hrem hf1 ha1lt h12 h23 hK3; omega,
         by clear * - hrem hf1 h2K2 h12 h23 ha1lt; omega,
         by clear * - hrem hf1 hdiff ha1lt h12 h23; omega⟩
        ⟨by clear * - ha1; omega, ha1lt⟩
        (by clear * - hrem hf1 hf0 ha1lt hdiff h12 h23 hK3; omega)
        (by clear * - hrem hf1 hf0 ha1lt hdiff hs2z h12 h23 hK3; omega)
        (Or.inl ⟨by clear * - hrem hf1 ha1lt h12 h23 hK3; omega,
          by clear * - hrem hf1 hf0 ha1lt hdiff h2K2 h12 h23 hK3; omega,
          by clear * - hrem hf1 hf0 ha1lt hdiff h2K2 h12 h23 hK3; omega⟩)
    · exact branch4c_s2_zero (at0 := a2) (at1 := a3) (at2 := a1) (f0 := K + 1 - a1) (f1 := K)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) hb_eq hc_eq hc.2.2.2 (by clear * - hsum; omega)
        hK3 hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le hit_pw hit_ge2 hcb_ge_it
        hRW_def hn1b_def hd_c hR_pos
        ⟨by clear * - ha1lt; omega, by clear * - hKle ha1lt; omega, by clear * - ha1; omega⟩
        ⟨by clear * - hK3; omega, by clear * - hdiff hKle h12 h23; omega, le_rfl⟩
        ⟨by clear * - ha1; omega, ha1lt⟩
        (by clear * - ha1lt; omega)
        (by clear * - hs2z hdiff hKle ha1lt h12 h23; omega)
        (Or.inr ⟨rfl, by clear * - hdiff hKle ha1lt h12 h23; omega⟩)
  · -- Subcase 4C-II: K <= a3 and K + 2 <= 2*a1!
    have h2a1 : K + 2 ≤ 2 * a1 := by omega
    have ha3K : K ≤ a3 := by omega
    clear hs2z hitems
    cases items with
    | nil =>
      simp only [List.length_nil, List.sum_nil, zero_add, add_zero, Nat.sub_zero] at hRW_def hn1b_def hd_c
      obtain ⟨RB, hRB⟩ : ∃ v, v = (C1 - 3) + exL cb := ⟨_, rfl⟩
      obtain ⟨R, hR⟩ : ∃ v, v = RB + n1c := ⟨_, rfl⟩
      have hsc := prop_f_scale_bounds (lo_f := 2) (SR := R) hK3 ha1 h12 h23 h2a1 ha3K hKle
        (by clear * - hsum hd_c hRB hR; omega) (Or.inl rfl) hgcd_a
      dsimp only at hsc
      obtain ⟨q, hq⟩ : ∃ v, v = (K * a1) / (a1 + a2) := ⟨_, rfl⟩
      obtain ⟨f0, hf0⟩ : ∃ v, v = max 2 (q + 1) := ⟨_, rfl⟩
      obtain ⟨f1, hf1⟩ : ∃ v, v = K + 1 - f0 := ⟨_, rfl⟩
      rw [← hq, ← hf0, ← hf1] at hsc
      rcases hsc with ⟨hf0_2, hf0_a1, hf0_K, hf1_2, hf1_a2, hf1_K, hf01, hsc0, hsc1⟩
      have hwb_b := exL_drop_bounds hwb_pw hwb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
        (by clear * - hwb_len hf0_K hf1_K hf01 hK3; omega)
        (by clear * - hf0_K hf1_K hf01 hK3; omega : K = 1 + 0 + (K - f0) + (K - f1))
        (by clear * - hRW_def; omega : (W1 - 3) + exL wb = n1c)
      have hcb_b := exL_drop_bounds hcb_pw hcb_le (kz := 0) (k0 := K - f0) (k1 := K - f1)
        (by clear * - hcb_len hf0_K hf1_K hf01 hK3; omega)
        (by clear * - hf0_K hf1_K hf01 hK3; omega : K = 1 + 0 + (K - f0) + (K - f1))
        (by clear * - hRB; omega : (C1 - 3) + exL cb = RB)
      have hw0_b := hwb_b.1; have hw1_b := hwb_b.2.2.1; have hw01 := hwb_b.2.2.2.2
      have hb0_b := hcb_b.1; have hb1_b := hcb_b.2.2.1; have hb01 := hcb_b.2.2.2.2
      simp only [List.drop_zero] at hw0_b hw1_b hw01 hb0_b hb1_b hb01
      clear hwb_b hcb_b
      have h0_ok : exL (wb.drop (K - f1)) + exL (cb.drop (K - f1)) ≤ (a2 - f1) + (a3 - K) := by
        have h1 : (K - f0) * n1c + (K - f0) * RB = (K - f0) * R := by rw [← Nat.mul_add, Nat.add_comm n1c RB, ← hR]
        have h2 : (K - f0) * R + (f0 - 1) * R = (K - 1) * R := by rw [← Nat.add_mul]; congr 1; clear * - hf0_2 hf0_K; omega
        have hlt : (K - 1) * (exL (wb.drop (K - f1)) + exL (cb.drop (K - f1)) + (a1 - f0)) < (K - 1) * (R + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]; clear * - hw0_b hb0_b hsc0 h1 h2; omega
        have := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
        clear * - this hsum hd_c hRB hR hf0_a1 hf1_a2 ha3K hf01; omega
      have h1_ok : exL (wb.drop (K - f0)) + exL (cb.drop (K - f0)) ≤ (a1 - f0) + (a3 - K) := by
        have h1 : (K - f1) * n1c + (K - f1) * RB = (K - f1) * R := by rw [← Nat.mul_add, Nat.add_comm n1c RB, ← hR]
        have h2 : (K - f1) * R + (f1 - 1) * R = (K - 1) * R := by rw [← Nat.add_mul]; congr 1; clear * - hf1_2 hf1_K; omega
        have hlt : (K - 1) * (exL (wb.drop (K - f0)) + exL (cb.drop (K - f0)) + (a2 - f1)) < (K - 1) * (R + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]; clear * - hw1_b hb1_b hsc1 h1 h2; omega
        have := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
        clear * - this hsum hd_c hRB hR hf0_a1 hf1_a2 ha3K hf01; omega
      exact thetaOpp_exec (f0 := f0) (f1 := f1) (f2 := K)
        (wb := wb) (cb := cb) (items := []) (B0 := []) (B1 := []) (B2 := [])
        ha_eq hb_eq hc_eq hsum (by clear * - hK3; omega) hW1 hC1 hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
        hit_ge2 (by simpa using hRW_def) (by simpa using hn1b_def) (by simpa using hd_c)
        (by clear * - hf0_2; omega) (by clear * - hf1_2; omega) (by clear * - hK3; omega)
        ⟨hf0_a1, by clear * - hf0_K; omega⟩ ⟨hf1_a2, by clear * - hf1_K; omega⟩ ⟨ha3K, le_rfl⟩ (by clear * - hf01; omega) (Or.inl rfl)
        (by simp) (by simp) (by simp) (by simp)
        (by simp only [Nat.sub_self, List.drop_zero, List.length_nil, add_zero]; clear * - hw01 hRW_def; omega)
        (by simp only [Nat.sub_self, List.drop_zero, List.length_nil, add_zero]; clear * - hw01 hRW_def; omega)
        (by simp only [Nat.sub_self, List.drop_zero, List.sum_nil, Nat.sub_zero]; clear * - h0_ok; omega)
        (by simp only [Nat.sub_self, List.drop_zero, List.sum_nil, Nat.sub_zero]; clear * - h1_ok; omega)
        (by simp only [Nat.sub_self, List.drop_zero, List.sum_nil, List.length_nil, add_zero, Nat.sub_zero]; exact h0_ok)
        (by simp only [Nat.sub_self, List.drop_zero, List.sum_nil, List.length_nil, add_zero, Nat.sub_zero]; exact h1_ok)
    | cons M tail =>
      have hM2 : 2 ≤ M := hit_ge2 M List.mem_cons_self
      by_cases hM2' : M = 2
      · have hall2 : M :: tail = List.replicate (M :: tail).length 2 := by
          rw [List.eq_replicate_iff]
          exact ⟨rfl, fun x hx => by have := hit_ge2 x hx; have := list_head_ge_all hit_pw x hx; omega⟩
        obtain ⟨N, hN⟩ : ∃ v, v = (M :: tail).length := ⟨_, rfl⟩
        have hsum2 : (M :: tail).sum = 2 * N := by rw [hall2, ← hN, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
        have hc_m2 : c = C1 ::ₘ ((cb : Multiset ℕ) + ((List.replicate N 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1) := by
          rw [hc_eq, hall2, ← hN]
        exact branch4c_m2 ha1 h12 h23 hsum ha_eq hgcd_a hb_eq hc_m2 hK3 hKle h2a1 ha3K hW1 hC1 (by rw [hN]; simp)
          hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
          (by rw [hN]; exact hRW_def) (by rw [hsum2, ← hN] at hn1b_def; omega)
          (by rw [hsum2] at hd_c; exact hd_c) hR_pos
      · exact branch4c_f2K_mge3 ha1 h12 h23 hsum ha_eq hgcd_a hc.2.2.2 hb_eq hc_eq hK3 hKle h2a1 ha3K
          hW1 hC1 (by omega) hwb_len hwb_pw hwb_ge2 hwb_le hcb_len hcb_pw hcb_ge2 hcb_le
          hit_pw hit_ge2 hcb_ge_it hRW_def hn1b_def hd_c


private theorem h2_r1_h2_r1_h3_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro d a1 a2 a3 hd8 ha1 h12 h23 hsum a b c ha hb hc ha_eq h1bc _ _ hcard hk hK3 hKle hC1 hnot4b
  have hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ha.2.2.2, Multiset.dvd_gcd]
    intro x hx
    rw [ha_eq] at hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  exact branch4c_h2 hd8 ha1 h12 h23 hsum ha_eq hgcd_a hb hc hcard h1bc hk rfl hK3 hKle hC1 hnot4b

end OMA.H2_aist_zieve_three_branch_points

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.H2_aist_zieve_three_branch_points.h2_r1_h2_r1_h3_main
