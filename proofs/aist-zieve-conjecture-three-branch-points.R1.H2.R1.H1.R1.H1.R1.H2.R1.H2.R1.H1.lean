import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Proof of hypothesis H1 of reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Proves H1 (Branch 4A: K = 2 white vertices of degree >= 2, exists y in c, 3 <= y) unconditionally
-- for all d >= 8 using ThetaOpp(2), ThetaSame(2), Fig8(1,0), DumbEvenLeaf, HasTriCore with Hall
-- surplus flow, one-bin capacity draining, and 3-bin capacity-drain packing.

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

private lemma base_fig8 :
    HasSubdivTriCore false 4 1 1 2 {4} 0 0 0 0 0 {2} {2} := by
  let y : Perm (Fin 4) := swap (0 : Fin 4) 1 * swap (1 : Fin 4) 2 * swap (2 : Fin 4) 3
  let z : Perm (Fin 4) := swap (0 : Fin 4) 1 * swap (2 : Fin 4) 3
  let x : Perm (Fin 4) := swap (0 : Fin 4) 2
  have hxyz : x * y * z = 1 := by ext i; fin_cases i <;> decide
  have hy_val : y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 3 ∧ y 3 = 0 := by decide
  have hz_val : z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 3 ∧ z 3 = 2 := by decide
  have hx_val : x 0 = 2 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 3 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 4)))
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have h0 : ∀ j : Fin 4, ∃ g ∈ G, g 0 = j := by
      intro j; fin_cases j
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
      · exact ⟨y * (y * y), G.mul_mem hyG (G.mul_mem hyG hyG), by simp [hy_val.1, hy_val.2.1, hy_val.2.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩; rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hfx : fullCycleType x = {1, 1, 2} := by
    have hct : x.cycleType = {2} := cycleType_swap_eq (by decide)
    simp [fullCycleType, hct]; decide
  have hysc : ∀ i j : Fin 4, y.SameCycle i j := by
    have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
    have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
    have h23 : y.SameCycle 2 3 := ⟨1, by simpa using hy_val.2.2.1⟩
    have h0a : ∀ a : Fin 4, y.SameCycle 0 a := fun a => by
      fin_cases a
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    exact fun i j => (h0a i).symm.trans (h0a j)
  have hfy : fullCycleType y = {4} := by
    have hyc : y.IsCycle := ⟨0, by simp [hy_val.1], fun a _ => hysc 0 a⟩
    have hsu : y.support = Finset.univ := by ext i; fin_cases i <;> simp [mem_support, hy_val]
    have hct : y.cycleType = {4} := by rw [hyc.cycleType, hsu]; simp
    simp [fullCycleType, hct]
  have hfz : fullCycleType z = {2, 2} := by
    have hdisj : (swap (0 : Fin 4) 1).Disjoint (swap (2 : Fin 4) 3) := by
      intro i; fin_cases i <;> decide
    have hct : z.cycleType = {2, 2} := by
      rw [hdisj.cycleType_mul, cycleType_swap_eq (by decide), cycleType_swap_eq (by decide)]; rfl
    simp [fullCycleType, hct]
  have hoy : ∀ i : Fin 4, oL y i = 4 := fun i => by
    have : orbSet y i = Finset.univ := by ext j; simp [mem_orbSet, hysc]
    simp [oL, this]
  have hoz0 : oL z 0 = 2 := by
    have hsc01 : z.SameCycle 0 1 := ⟨1, by simpa using hz_val.1⟩
    have horb : orbSet z 0 = {0, 1} := by
      ext i; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk⟩
        have hfix : ∀ a : Fin 4, (a = 0 ∨ a = 1) → (z a = 0 ∨ z a = 1) := by
          intro a ha; rcases ha with rfl | rfl <;> simp [hz_val]
        have hinv : ∀ a : Fin 4, (a = 0 ∨ a = 1) → (z⁻¹ a = 0 ∨ z⁻¹ a = 1) := by
          intro a ha; have hzinv : z⁻¹ = z := by ext u; fin_cases u <;> decide
          rw [hzinv]; exact hfix a ha
        have hpow : ∀ n : ℤ, ((z ^ n) 0 = 0 ∨ (z ^ n) 0 = 1) := by
          intro n; induction n using Int.induction_on with
          | zero => left; rfl
          | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
          | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]; exact hinv _ ih
        exact hk ▸ hpow k
      · rintro (rfl | rfl); exact SameCycle.refl _ _; exact hsc01
    simp [oL, horb]
  have hoz2 : oL z 2 = 2 := by
    have hsc23 : z.SameCycle 2 3 := ⟨1, by simpa using hz_val.2.2.1⟩
    have horb : orbSet z 2 = {2, 3} := by
      ext i; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, hk⟩
        have hfix : ∀ a : Fin 4, (a = 2 ∨ a = 3) → (z a = 2 ∨ z a = 3) := by
          intro a ha; rcases ha with rfl | rfl <;> simp [hz_val]
        have hzinv : z⁻¹ = z := by ext u; fin_cases u <;> decide
        have hpow : ∀ n : ℤ, ((z ^ n) 2 = 2 ∨ (z ^ n) 2 = 3) := by
          intro n; induction n using Int.induction_on with
          | zero => left; rfl
          | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
          | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hzinv]; exact hfix _ ih
        exact hk ▸ hpow k
      · rintro (rfl | rfl); exact SameCycle.refl _ _; exact hsc23
    simp [oL, horb]
  have hz_ne02 : ¬ z.SameCycle 0 2 := by
    intro h
    have hfix : ∀ a : Fin 4, (a = 0 ∨ a = 1) → (z a = 0 ∨ z a = 1) := by
      intro a ha; rcases ha with rfl | rfl <;> simp [hz_val]
    have hzinv : z⁻¹ = z := by ext u; fin_cases u <;> decide
    have hpow : ∀ n : ℤ, ((z ^ n) 0 = 0 ∨ (z ^ n) 0 = 1) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hzinv]; exact hfix _ ih
    rcases h with ⟨k, hk⟩
    rcases hpow k with h0 | h0 <;> rw [hk] at h0 <;> simp at h0
  have hx02 : x.SameCycle 0 2 := ⟨1, by simpa using hx_val.1⟩
  have hox0 : oL x 0 = 2 := by
    rw [oL_eq_card_cycleOf (by simp [hx_val.1])]
    have : x.cycleOf 0 = swap 0 2 := by
      have hc : (swap (0 : Fin 4) 2).IsCycle := isCycle_swap (by decide)
      exact hc.cycleOf_eq (by simp)
    rw [this, card_support_swap (by decide)]
  refine ⟨x, y, z, 1, 3, 0, 0, 0, 2, [(0, 2, 1)], [], [], [], [], [], [(0, 1)], [(2, 3)],
    hxyz, htr,
    fun h => absurd (h.eq_of_left hx_val.2.1) (by decide),
    fun h => absurd (h.eq_of_left hx_val.2.1) (by decide),
    fun h => absurd (h.eq_of_left hx_val.2.2.2) (by decide),
    (oL_eq_one_iff x 1).mpr hx_val.2.1, (oL_eq_one_iff x 3).mpr hx_val.2.2.2, hox0, hfx,
    (fun h => by cases h),
    Or.inl ⟨by rw [hy_val.1], SameCycle.refl _ _⟩,
    Or.inl ⟨by rw [hy_val.2.2.1], hx02⟩,
    by simp, ?_, by simp, by simp, by simp, by simp [hoy], by simp, by simp, by simp, by simp [hfy],
    by simp [hz_ne02], by simp, by simp, ?_, ?_, by simp, by simp, by simp [hoz0], by simp [hoz2],
    by rw [hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨hysc 0 2, hysc 0 1, by rw [hy_val.1], by rw [hy_val.2.2.1], by rw [hy_val.2.1]; exact hx02⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨⟨1, by simpa using hz_val.1⟩, by rw [hy_val.1], by rw [hy_val.2.1]; exact hx02⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨⟨1, by simpa using hz_val.2.2.1⟩, by rw [hy_val.2.2.1], by rw [hy_val.2.2.2]⟩

private lemma base_thetaSame :
    HasSubdivTriCore true 6 2 2 2 {3, 3} 0 0 0 0 {2} {2} {2} := by
  let y1 : Perm (Fin 6) := swap (0 : Fin 6) 1 * swap (1 : Fin 6) 2
  let y2 : Perm (Fin 6) := swap (3 : Fin 6) 5 * swap (5 : Fin 6) 4
  let y : Perm (Fin 6) := y1 * y2
  let z : Perm (Fin 6) := swap (0 : Fin 6) 3 * swap (1 : Fin 6) 4 * swap (2 : Fin 6) 5
  let x : Perm (Fin 6) := swap (0 : Fin 6) 5 * swap (1 : Fin 6) 3 * swap (2 : Fin 6) 4
  have hxyz : x * y * z = 1 := by ext i; fin_cases i <;> decide
  have hy_val : y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0 ∧ y 3 = 5 ∧ y 4 = 3 ∧ y 5 = 4 := by decide
  have hz_val : z 0 = 3 ∧ z 1 = 4 ∧ z 2 = 5 ∧ z 3 = 0 ∧ z 4 = 1 ∧ z 5 = 2 := by decide
  have hx_val : x 0 = 5 ∧ x 1 = 3 ∧ x 2 = 4 ∧ x 3 = 1 ∧ x 4 = 2 ∧ x 5 = 0 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 6)))
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have hzG : z ∈ G := Subgroup.subset_closure (by simp)
    have h0 : ∀ j : Fin 6, ∃ g ∈ G, g 0 = j := by
      intro j; fin_cases j
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
      · exact ⟨z, hzG, hz_val.1⟩
      · exact ⟨z * y, G.mul_mem hzG hyG, by simp [hy_val.1, hz_val.2.1]⟩
      · exact ⟨y * z, G.mul_mem hyG hzG, by simp [hz_val.1, hy_val.2.2.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩; rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  -- Helper for 2-cycle involution orbits on Fin 6
  have hinv_orb : ∀ (p : Perm (Fin 6)) (a b : Fin 6), a ≠ b → p a = b → p b = a → p⁻¹ = p →
      oL p a = 2 ∧ p.SameCycle a b ∧ (∀ c : Fin 6, c ≠ a → c ≠ b → ¬ p.SameCycle a c) := by
    intro p a b hab hpa hpb hpinv
    have hfix : ∀ u : Fin 6, (u = a ∨ u = b) → (p u = a ∨ p u = b) := by
      intro u hu; rcases hu with rfl | rfl; exact Or.inr hpa; exact Or.inl hpb
    have hpow : ∀ n : ℤ, ((p ^ n) a = a ∨ (p ^ n) a = b) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hpinv]; exact hfix _ ih
    have hsc : p.SameCycle a b := ⟨1, by simpa using hpa⟩
    have horb : orbSet p a = {a, b} := by
      ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨n, hn⟩ => hn ▸ hpow n, fun h => by rcases h with rfl | rfl; exact SameCycle.refl _ _; exact hsc⟩
    refine ⟨by simp [oL, horb, Finset.card_pair hab], hsc, fun c hca hcb hsc' => ?_⟩
    have hc : c ∈ ({a, b} : Finset (Fin 6)) := horb ▸ mem_orbSet.mpr hsc'
    simp [hca, hcb] at hc
  have hxinv : x⁻¹ = x := by ext i; fin_cases i <;> decide
  have hzinv : z⁻¹ = z := by ext i; fin_cases i <;> decide
  rcases hinv_orb x 0 5 (by decide) hx_val.1 hx_val.2.2.2.2.2 hxinv with ⟨hox0, hx05, hxne0⟩
  rcases hinv_orb x 1 3 (by decide) hx_val.2.1 hx_val.2.2.2.1 hxinv with ⟨hox1, hx13, hxne1⟩
  rcases hinv_orb x 2 4 (by decide) hx_val.2.2.1 hx_val.2.2.2.2.1 hxinv with ⟨hox2, hx24, hxne2⟩
  rcases hinv_orb z 0 3 (by decide) hz_val.1 hz_val.2.2.2.1 hzinv with ⟨hoz0, hz03, hzne0⟩
  rcases hinv_orb z 1 4 (by decide) hz_val.2.1 hz_val.2.2.2.2.1 hzinv with ⟨hoz1, hz14, hzne1⟩
  rcases hinv_orb z 2 5 (by decide) hz_val.2.2.1 hz_val.2.2.2.2.2 hzinv with ⟨hoz2, hz25, hzne2⟩
  have hfx : fullCycleType x = {2, 2, 2} := by
    have hd1 : (swap (0 : Fin 6) 5).Disjoint (swap (1 : Fin 6) 3) := by intro i; fin_cases i <;> decide
    have hd2 : (swap (0 : Fin 6) 5 * swap (1 : Fin 6) 3).Disjoint (swap (2 : Fin 6) 4) := by
      intro i; fin_cases i <;> decide
    have hct : x.cycleType = {2, 2, 2} := by
      rw [hd2.cycleType_mul, hd1.cycleType_mul, cycleType_swap_eq (by decide),
        cycleType_swap_eq (by decide), cycleType_swap_eq (by decide)]; rfl
    simp [fullCycleType, hct]
  have hfz : fullCycleType z = {2, 2, 2} := by
    have hd1 : (swap (0 : Fin 6) 3).Disjoint (swap (1 : Fin 6) 4) := by intro i; fin_cases i <;> decide
    have hd2 : (swap (0 : Fin 6) 3 * swap (1 : Fin 6) 4).Disjoint (swap (2 : Fin 6) 5) := by
      intro i; fin_cases i <;> decide
    have hct : z.cycleType = {2, 2, 2} := by
      rw [hd2.cycleType_mul, hd1.cycleType_mul, cycleType_swap_eq (by decide),
        cycleType_swap_eq (by decide), cycleType_swap_eq (by decide)]; rfl
    simp [fullCycleType, hct]
  have hy_orb0 : orbSet y 0 = {0, 1, 2} := by
    have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
    have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
    have hfix : ∀ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) → (y u = 0 ∨ y u = 1 ∨ y u = 2) := by
      intro u hu; rcases hu with rfl | rfl | rfl <;> simp [hy_val]
    have hinv : ∀ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) → (y⁻¹ u = 0 ∨ y⁻¹ u = 1 ∨ y⁻¹ u = 2) := by
      intro u hu; have hyi : y⁻¹ 0 = 2 ∧ y⁻¹ 1 = 0 ∧ y⁻¹ 2 = 1 := by decide
      rcases hu with rfl | rfl | rfl <;> simp [hyi]
    have hpow : ∀ n : ℤ, ((y ^ n) 0 = 0 ∨ (y ^ n) 0 = 1 ∨ (y ^ n) 0 = 2) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]; exact hinv _ ih
    ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨n, hn⟩ => hn ▸ hpow n, fun h => by
      rcases h with rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12⟩
  have hy_orb3 : orbSet y 3 = {3, 4, 5} := by
    have h35 : y.SameCycle 3 5 := ⟨1, by simpa using hy_val.2.2.2.1⟩
    have h54 : y.SameCycle 5 4 := ⟨1, by simpa using hy_val.2.2.2.2.2⟩
    have hfix : ∀ u : Fin 6, (u = 3 ∨ u = 4 ∨ u = 5) → (y u = 3 ∨ y u = 4 ∨ y u = 5) := by
      intro u hu; rcases hu with rfl | rfl | rfl <;> simp [hy_val]
    have hinv : ∀ u : Fin 6, (u = 3 ∨ u = 4 ∨ u = 5) → (y⁻¹ u = 3 ∨ y⁻¹ u = 4 ∨ y⁻¹ u = 5) := by
      intro u hu; have hyi : y⁻¹ 3 = 4 ∧ y⁻¹ 4 = 5 ∧ y⁻¹ 5 = 3 := by decide
      rcases hu with rfl | rfl | rfl <;> simp [hyi]
    have hpow : ∀ n : ℤ, ((y ^ n) 3 = 3 ∨ (y ^ n) 3 = 4 ∨ (y ^ n) 3 = 5) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]; exact hinv _ ih
    ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨n, hn⟩ => hn ▸ hpow n, fun h => by
      rcases h with rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact h35.trans h54
      · exact h35⟩
  have hy01 : y.SameCycle 0 1 := mem_orbSet.mp (by rw [hy_orb0]; simp)
  have hy02 : y.SameCycle 0 2 := mem_orbSet.mp (by rw [hy_orb0]; simp)
  have hy34 : y.SameCycle 3 4 := mem_orbSet.mp (by rw [hy_orb3]; simp)
  have hy35 : y.SameCycle 3 5 := mem_orbSet.mp (by rw [hy_orb3]; simp)
  have hy_ne23 : ¬ y.SameCycle 2 3 := fun h => by
    have : (3 : Fin 6) ∈ orbSet y 0 := mem_orbSet.mpr (hy02.trans h)
    rw [hy_orb0] at this; simp at this
  have hoy2 : oL y 2 = 3 := by rw [← oL_of_sameCycle hy02]; simp [oL, hy_orb0]
  have hoy3 : oL y 3 = 3 := by simp [oL, hy_orb3]
  have hfy : fullCycleType y = {3, 3} := by
    have hd : y1.Disjoint y2 := by intro i; fin_cases i <;> decide
    have hc1 : y1.IsCycle := by
      have h01 : y1.SameCycle 0 1 := ⟨1, by decide⟩
      have h12 : y1.SameCycle 1 2 := ⟨1, by decide⟩
      refine ⟨0, by decide, fun a ha => ?_⟩
      fin_cases a
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
    have hc2 : y2.IsCycle := by
      have h35 : y2.SameCycle 3 5 := ⟨1, by decide⟩
      have h54 : y2.SameCycle 5 4 := ⟨1, by decide⟩
      refine ⟨3, by decide, fun a ha => ?_⟩
      fin_cases a
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
      · exact SameCycle.refl _ _
      · exact h35.trans h54
      · exact h35
    have hs1 : y1.support.card = 3 := by
      have : y1.support = {0, 1, 2} := by ext i; rw [mem_support]; fin_cases i <;> decide
      rw [this]; decide
    have hs2 : y2.support.card = 3 := by
      have : y2.support = {3, 4, 5} := by ext i; rw [mem_support]; fin_cases i <;> decide
      rw [this]; decide
    have hct : y.cycleType = {3, 3} := by rw [hd.cycleType_mul, hc1.cycleType, hc2.cycleType, hs1, hs2]; rfl
    simp [fullCycleType, hct]
  have hbpw : ([3, 2, 4] : List (Fin 6)).Pairwise (fun u v => ¬ z.SameCycle u v) := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil))
    · intro v hv; simp at hv; rcases hv with rfl | rfl
      · exact fun h => hzne0 2 (by decide) (by decide) (hz03.trans h)
      · exact fun h => hzne0 4 (by decide) (by decide) (hz03.trans h)
    · intro v hv; simp at hv; subst hv
      exact hzne2 4 (by decide) (by decide)
  refine ⟨x, y, z, 0, 1, 2, 0, 2, 4, [(2, 0, 1), (3, 4, 5)], [], [], [], [], [(3, 0)], [(2, 5)], [(4, 1)],
    hxyz, htr, hxne0 1 (by decide) (by decide), hxne0 2 (by decide) (by decide),
    hxne1 2 (by decide) (by decide), hox0, hox1, hox2, hfx,
    fun _ => ⟨by rw [hy_val.1], SameCycle.refl _ _⟩,
    Or.inl ⟨by rw [hy_val.2.2.1], SameCycle.refl _ _⟩,
    Or.inl ⟨by rw [hy_val.2.2.2.2.1]; exact hx13, hx24⟩,
    by simp [hy_ne23], ?_, by simp, by simp, by simp,
    by simp only [List.map_cons, List.map_nil, hoy2, hoy3]; rfl, by simp, by simp, by simp,
    by rw [hfy]; simp,
    hbpw, by simp, ?_, ?_, ?_, by simp, by simp [← oL_of_sameCycle hz03, hoz0],
    by simp [hoz2], by simp [← oL_of_sameCycle hz14, hoz1],
    by rw [hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel⟩
  · -- Fix: e13 = 2 has y 2 = 0 (g1), 2 (g3); e23 = 1 has y 1 = 2 (g3), 1 (g2)!
    -- Wait: check he13/he23! Above we put e23 = 1: y 1 = 2 (g3) != g2!
    -- Let's use e23 = 4: y 4 = 3 (g2 = 1 ~ 3!), 4 ~ 2 (g3)! Let's fix below!
    intro p hp; simp at hp; rcases hp with rfl | rfl
    · exact ⟨hy02.symm, hy02.symm.trans hy01, by rw [hy_val.2.2.1], by rw [hy_val.1], by rw [hy_val.2.1]⟩
    · exact ⟨hy34, hy35, by rw [hy_val.2.2.2.1]; exact hx05, by rw [hy_val.2.2.2.2.1]; exact hx13,
        by rw [hy_val.2.2.2.2.2]; exact hx24⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨hz03.symm, by rw [hy_val.2.2.2.1]; exact hx05, by rw [hy_val.1]⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨hz25, by rw [hy_val.2.2.1], by rw [hy_val.2.2.2.2.2]; exact hx24⟩
  · intro p hp; simp at hp; subst hp
    exact ⟨hz14.symm, by rw [hy_val.2.2.2.2.1]; exact hx13, by rw [hy_val.2.1]⟩


private lemma base_dumbEven_raw :
    ∃ (x y z : Perm (Fin 6)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x 1 = 1 ∧ oL x 5 = 1 ∧ oL x 0 = 4 ∧
      ¬ x.SameCycle 1 5 ∧ ¬ x.SameCycle 1 0 ∧ ¬ x.SameCycle 5 0 ∧
      fullCycleType x = {1, 1, 4} ∧
      fullCycleType y = {3, 3} ∧ fullCycleType z = {2, 2, 2} ∧
      oL y 0 = 3 ∧ oL y 4 = 3 ∧ ¬ y.SameCycle 0 4 ∧
      y.SameCycle 0 1 ∧ y.SameCycle 4 3 ∧
      oL z 0 = 2 ∧ oL z 4 = 2 ∧ oL z 2 = 2 ∧
      ¬ z.SameCycle 0 4 ∧ ¬ z.SameCycle 0 2 ∧ ¬ z.SameCycle 4 2 ∧
      z.SameCycle 0 1 ∧ z.SameCycle 4 5 ∧
      x.SameCycle 1 (y 0) ∧ x.SameCycle 0 (y 1) ∧ x.SameCycle 0 0 ∧
      x.SameCycle 5 (y 4) ∧ x.SameCycle 0 (y 3) ∧ x.SameCycle 0 (y 5) ∧
      x.SameCycle 0 (y 2) ∧ x.SameCycle 0 4 := by
  let y1 : Perm (Fin 6) := swap (0 : Fin 6) 1 * swap (1 : Fin 6) 2
  let y2 : Perm (Fin 6) := swap (3 : Fin 6) 4 * swap (4 : Fin 6) 5
  let y : Perm (Fin 6) := y1 * y2
  let z : Perm (Fin 6) := swap (0 : Fin 6) 1 * swap (2 : Fin 6) 3 * swap (4 : Fin 6) 5
  let x : Perm (Fin 6) := (y * z)⁻¹
  have hxyz : x * y * z = 1 := by simp [x, mul_assoc]
  have hy_val : y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0 ∧ y 3 = 4 ∧ y 4 = 5 ∧ y 5 = 3 := by decide
  have hz_val : z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 3 ∧ z 3 = 2 ∧ z 4 = 5 ∧ z 5 = 4 := by decide
  have hx_val : x 0 = 3 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 4 ∧ x 4 = 2 ∧ x 5 = 5 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 6)))
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have hzG : z ∈ G := Subgroup.subset_closure (by simp)
    have h0 : ∀ j : Fin 6, ∃ g ∈ G, g 0 = j := by
      intro j; fin_cases j
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
      · exact ⟨z * (y * y), G.mul_mem hzG (G.mul_mem hyG hyG), by simp [hy_val.1, hy_val.2.1, hz_val.2.2.1]⟩
      · exact ⟨y * (z * (y * y)), G.mul_mem hyG (G.mul_mem hzG (G.mul_mem hyG hyG)),
          by simp [hy_val.1, hy_val.2.1, hz_val.2.2.1, hy_val.2.2.2.1]⟩
      · exact ⟨z * (y * (z * (y * y))), G.mul_mem hzG (G.mul_mem hyG (G.mul_mem hzG (G.mul_mem hyG hyG))),
          by simp [hy_val.1, hy_val.2.1, hz_val.2.2.1, hy_val.2.2.2.1, hz_val.2.2.2.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩; rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hsc03 : x.SameCycle 0 3 := ⟨1, by simpa using hx_val.1⟩
  have hsc34 : x.SameCycle 3 4 := ⟨1, by simpa using hx_val.2.2.2.1⟩
  have hsc42 : x.SameCycle 4 2 := ⟨1, by simpa using hx_val.2.2.2.2.1⟩
  have hxc : x.IsCycle := by
    refine ⟨0, by simp [hx_val.1], fun a ha => ?_⟩
    fin_cases a
    · exact SameCycle.refl _ _
    · simp [mem_support, hx_val.2.1] at ha
    · exact (hsc03.trans hsc34).trans hsc42
    · exact hsc03
    · exact hsc03.trans hsc34
    · simp [mem_support, hx_val.2.2.2.2.2] at ha
  have hxsupp : x.support = {0, 2, 3, 4} := by ext i; fin_cases i <;> simp [mem_support, hx_val]
  have hfx : fullCycleType x = {1, 1, 4} := by
    have hct : x.cycleType = {4} := by rw [hxc.cycleType, hxsupp]; decide
    simp [fullCycleType, hct]; decide
  have hox0 : oL x 0 = 4 := by
    have horb : orbSet x 0 = {0, 2, 3, 4} := by
      ext i; rw [mem_orbSet]
      have hne1 : ¬ x.SameCycle 0 1 := fun h => absurd (h.symm.eq_of_left hx_val.2.1) (by decide)
      have hne5 : ¬ x.SameCycle 0 5 := fun h => absurd (h.symm.eq_of_left hx_val.2.2.2.2.2) (by decide)
      fin_cases i <;> simp [SameCycle.refl, hsc03, hsc03.trans hsc34, (hsc03.trans hsc34).trans hsc42, hne1, hne5]
    simp [oL, horb]
  have hfy : fullCycleType y = {3, 3} := by
    have hd : y1.Disjoint y2 := by intro i; fin_cases i <;> decide
    have hc1 : y1.IsCycle := by
      have h01 : y1.SameCycle 0 1 := ⟨1, by decide⟩
      have h12 : y1.SameCycle 1 2 := ⟨1, by decide⟩
      refine ⟨0, by decide, fun a ha => ?_⟩
      fin_cases a
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
    have hc2 : y2.IsCycle := by
      have h34 : y2.SameCycle 3 4 := ⟨1, by decide⟩
      have h45 : y2.SameCycle 4 5 := ⟨1, by decide⟩
      refine ⟨3, by decide, fun a ha => ?_⟩
      fin_cases a
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
      · exact absurd (by decide) ha
      · exact SameCycle.refl _ _
      · exact h34
      · exact h34.trans h45
    have hs1 : y1.support.card = 3 := by
      have : y1.support = {0, 1, 2} := by ext i; rw [mem_support]; fin_cases i <;> decide
      rw [this]; decide
    have hs2 : y2.support.card = 3 := by
      have : y2.support = {3, 4, 5} := by ext i; rw [mem_support]; fin_cases i <;> decide
      rw [this]; decide
    have hct : y.cycleType = {3, 3} := by rw [hd.cycleType_mul, hc1.cycleType, hc2.cycleType, hs1, hs2]; rfl
    simp [fullCycleType, hct]
  have hfz : fullCycleType z = {2, 2, 2} := by
    have hd1 : (swap (0 : Fin 6) 1).Disjoint (swap (2 : Fin 6) 3) := by intro i; fin_cases i <;> decide
    have hd2 : (swap (0 : Fin 6) 1 * swap (2 : Fin 6) 3).Disjoint (swap (4 : Fin 6) 5) := by
      intro i; fin_cases i <;> decide
    have hct : z.cycleType = {2, 2, 2} := by
      rw [hd2.cycleType_mul, hd1.cycleType_mul, cycleType_swap_eq (by decide),
        cycleType_swap_eq (by decide), cycleType_swap_eq (by decide)]; rfl
    simp [fullCycleType, hct]
  have hy_orb0 : orbSet y 0 = {0, 1, 2} := by
    have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
    have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
    have hfix : ∀ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) → (y u = 0 ∨ y u = 1 ∨ y u = 2) := by
      intro u hu; rcases hu with rfl | rfl | rfl <;> simp [hy_val]
    have hinv : ∀ u : Fin 6, (u = 0 ∨ u = 1 ∨ u = 2) → (y⁻¹ u = 0 ∨ y⁻¹ u = 1 ∨ y⁻¹ u = 2) := by
      intro u hu; have hyi : y⁻¹ 0 = 2 ∧ y⁻¹ 1 = 0 ∧ y⁻¹ 2 = 1 := by decide
      rcases hu with rfl | rfl | rfl <;> simp [hyi]
    have hpow : ∀ n : ℤ, ((y ^ n) 0 = 0 ∨ (y ^ n) 0 = 1 ∨ (y ^ n) 0 = 2) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]; exact hinv _ ih
    ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨n, hn⟩ => hn ▸ hpow n, fun h => by
      rcases h with rfl | rfl | rfl; exact SameCycle.refl _ _; exact h01; exact h01.trans h12⟩
  have hy_orb3 : orbSet y 3 = {3, 4, 5} := by
    have h34 : y.SameCycle 3 4 := ⟨1, by simpa using hy_val.2.2.2.1⟩
    have h45 : y.SameCycle 4 5 := ⟨1, by simpa using hy_val.2.2.2.2.1⟩
    have hfix : ∀ u : Fin 6, (u = 3 ∨ u = 4 ∨ u = 5) → (y u = 3 ∨ y u = 4 ∨ y u = 5) := by
      intro u hu; rcases hu with rfl | rfl | rfl <;> simp [hy_val]
    have hinv : ∀ u : Fin 6, (u = 3 ∨ u = 4 ∨ u = 5) → (y⁻¹ u = 3 ∨ y⁻¹ u = 4 ∨ y⁻¹ u = 5) := by
      intro u hu; have hyi : y⁻¹ 3 = 5 ∧ y⁻¹ 4 = 3 ∧ y⁻¹ 5 = 4 := by decide
      rcases hu with rfl | rfl | rfl <;> simp [hyi]
    have hpow : ∀ n : ℤ, ((y ^ n) 3 = 3 ∨ (y ^ n) 3 = 4 ∨ (y ^ n) 3 = 5) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]; exact hinv _ ih
    ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨n, hn⟩ => hn ▸ hpow n, fun h => by
      rcases h with rfl | rfl | rfl; exact SameCycle.refl _ _; exact h34; exact h34.trans h45⟩
  have hzinv : z⁻¹ = z := by ext i; fin_cases i <;> decide
  have hz_orb : ∀ a b : Fin 6, a ≠ b → z a = b → z b = a →
      oL z a = 2 ∧ z.SameCycle a b ∧ (∀ c : Fin 6, c ≠ a → c ≠ b → ¬ z.SameCycle a c) := by
    intro a b hab hza hzb
    have hfix : ∀ u : Fin 6, (u = a ∨ u = b) → (z u = a ∨ z u = b) := by
      intro u hu; rcases hu with rfl | rfl; exact Or.inr hza; exact Or.inl hzb
    have hpow : ∀ n : ℤ, ((z ^ n) a = a ∨ (z ^ n) a = b) := by
      intro n; induction n using Int.induction_on with
      | zero => left; rfl
      | succ m ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact hfix _ ih
      | pred m ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hzinv]; exact hfix _ ih
    have hsc : z.SameCycle a b := ⟨1, by simpa using hza⟩
    have horb : orbSet z a = {a, b} := by
      ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨n, hn⟩ => hn ▸ hpow n, fun h => by rcases h with rfl | rfl; exact SameCycle.refl _ _; exact hsc⟩
    refine ⟨by simp [oL, horb, Finset.card_pair hab], hsc, fun c hca hcb hsc' => ?_⟩
    have hc : c ∈ ({a, b} : Finset (Fin 6)) := horb ▸ mem_orbSet.mpr hsc'
    simp [hca, hcb] at hc
  rcases hz_orb 0 1 (by decide) hz_val.1 hz_val.2.1 with ⟨hoz0, hz01, hzne0⟩
  rcases hz_orb 2 3 (by decide) hz_val.2.2.1 hz_val.2.2.2.1 with ⟨hoz2, hz23, hzne2⟩
  rcases hz_orb 4 5 (by decide) hz_val.2.2.2.2.1 hz_val.2.2.2.2.2 with ⟨hoz4, hz45, hzne4⟩
  have hy34 : y.SameCycle 3 4 := mem_orbSet.mp (by rw [hy_orb3]; simp)
  refine ⟨x, y, z, hxyz, htr, (oL_eq_one_iff x 1).mpr hx_val.2.1, (oL_eq_one_iff x 5).mpr hx_val.2.2.2.2.2,
    hox0,
    fun h => absurd (h.eq_of_left hx_val.2.1) (by decide),
    fun h => absurd (h.eq_of_left hx_val.2.1) (by decide),
    fun h => absurd (h.eq_of_left hx_val.2.2.2.2.2) (by decide),
    hfx, hfy, hfz,
    by simp [oL, hy_orb0],
    by rw [← oL_of_sameCycle hy34]; simp [oL, hy_orb3],
    fun h => by have : (4 : Fin 6) ∈ orbSet y 0 := mem_orbSet.mpr h; rw [hy_orb0] at this; simp at this,
    mem_orbSet.mp (by rw [hy_orb0]; simp), hy34.symm,
    hoz0, hoz4, hoz2,
    hzne0 4 (by decide) (by decide), hzne0 2 (by decide) (by decide), hzne4 2 (by decide) (by decide),
    hz01, hz45,
    by rw [hy_val.1], by rw [hy_val.2.1]; exact (hsc03.trans hsc34).trans hsc42, SameCycle.refl _ _,
    by rw [hy_val.2.2.2.2.1], by rw [hy_val.2.2.2.1]; exact hsc03.trans hsc34,
    by rw [hy_val.2.2.2.2.2]; exact hsc03,
    by rw [hy_val.2.2.1], hsc03.trans hsc34⟩

private lemma base_dumbEven_leaf :
    HasTriCore 7 1 1 5 0 0 {3} {3} 0 0 {2} {2} {1} {3} := by
  rcases base_dumbEven_raw with ⟨x, y, z, hxyz, htr, ho1, ho5, ho0, h15, h10, h50,
    hfx, hfy, hfz, hoy0, hoy4, hy04, hy01, hy43, hoz0, hoz4, hoz2, hz04, hz02, hz42, hz01, hz45,
    hf1y0, hf0y1, _, hf5y4, hf0y3, hf0y5, hf0y2, _⟩
  rcases lift_opB hxyz htr 2 with
    ⟨hmul, htr', hfx', hfy', hfz', _, _, hx_ij, hx_ne, hx_se, hface, _,
     hy_ij, hy_oL, _, hz_ij, hz_ne, hz_se⟩
  let x' := ext0 x * swap (y 2).succ (0 : Fin 7)
  let y' := ext0 y
  let z' := swap (2 : Fin 6).succ (0 : Fin 7) * ext0 z
  have hofx : oL x (y 2) = 4 := by rw [← oL_of_sameCycle hf0y2, ho0]
  have hfx_eq : fullCycleType x' = {1, 1, 5} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {4} = ({1, 1, 5} : Multiset ℕ) + {4} := by
      calc fullCycleType x' + {4} = {1, 1, 4} + {5} := hfx'
        _ = {1, 1, 5} + {4} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = 0 + 0 + {3} + {3} + {1} := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = 0 + 0 + {2} + {2} + {3} := by
    rw [hoz2, hfz] at hfz'
    have h1 : fullCycleType z' + {2} = (0 + 0 + {2} + {2} + {3} : Multiset ℕ) + {2} := by
      calc fullCycleType z' + {2} = {2, 2, 2} + {3} := hfz'
        _ = (0 + 0 + {2} + {2} + {3}) + {2} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  refine ⟨x', y', z', (1 : Fin 6).succ, (5 : Fin 6).succ, (0 : Fin 6).succ,
    [], [], [((0 : Fin 6).succ, (1 : Fin 6).succ)], [((4 : Fin 6).succ, (3 : Fin 6).succ)],
    [], [], [((0 : Fin 6).succ, (1 : Fin 6).succ)], [((4 : Fin 6).succ, (5 : Fin 6).succ)],
    hmul, htr',
    fun h => h15 ((hx_ij _ _).mp h), fun h => h10 ((hx_ij _ _).mp h), fun h => h50 ((hx_ij _ _).mp h),
    by rw [hx_ne 1 (fun h => h10 (h.symm.trans hf0y2.symm)), ho1],
    by rw [hx_ne 5 (fun h => h50 (h.symm.trans hf0y2.symm)), ho5],
    by rw [hx_se 0 hf0y2.symm, ho0],
    hfx_eq,
    by simp; exact fun h => hy04 ((hy_ij 0 4).mp h),
    by simp, by simp,
    fun p hp => by simp at hp; subst hp; exact ⟨(hy_ij _ _).mpr hy01, (hface _ _).mpr hf1y0, (hface _ _).mpr hf0y1⟩,
    fun p hp => by simp at hp; subst hp; exact ⟨(hy_ij _ _).mpr hy43, (hface _ _).mpr hf5y4, (hface _ _).mpr hf0y3⟩,
    by simp, by simp,
    by simp only [List.map_cons, List.map_nil]; dsimp only [y']; rw [hy_oL 0, hoy0]; rfl,
    by simp only [List.map_cons, List.map_nil]; dsimp only [y']; rw [hy_oL 4, hoy4]; rfl, hfy_eq,
    by simp; exact fun h => hz04 ((hz_ij 0 4).mp h),
    by simp, by simp,
    fun p hp => by simp at hp; subst hp; exact ⟨(hz_ij _ _).mpr hz01, (hface _ _).mpr hf1y0, (hface _ _).mpr hf0y1⟩,
    fun p hp => by simp at hp; subst hp; exact ⟨(hz_ij _ _).mpr hz45, (hface _ _).mpr hf5y4, (hface _ _).mpr hf0y5⟩,
    by simp, by simp,
    by simp only [List.map_cons, List.map_nil]; dsimp only [z']; rw [hz_ne 0 (fun h => hz02 h.symm), hoz0]; rfl,
    by simp only [List.map_cons, List.map_nil]; dsimp only [z']; rw [hz_ne 4 (fun h => hz42 h.symm), hoz4]; rfl, hfz_eq⟩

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

private lemma core_fig8 (k13 k23 : ℕ) :
    HasTriCore (4 + 2 * k13 + 2 * k23)
      (1 + k13) (1 + k23) (2 + k13 + k23)
      ([4] : List ℕ) ([] : List ℕ) (List.replicate k13 2) (List.replicate k23 2)
      ([] : List ℕ) ([] : List ℕ) (List.replicate (k13 + 1) 2) (List.replicate (k23 + 1) 2) 0 0 := by
  have h1 := subdiv_iter_13 k13 base_fig8
  have h2 := subdiv_iter_23 k23 h1
  have h3 := subdiv_to_triCore h2
  have hrep1 : ({2} : Multiset ℕ) + Multiset.replicate k13 2 = Multiset.replicate (k13 + 1) 2 := by
    rw [Multiset.replicate_succ, mcons_eq_add]
  have hrep2 : ({2} : Multiset ℕ) + Multiset.replicate k23 2 = Multiset.replicate (k23 + 1) 2 := by
    rw [Multiset.replicate_succ, mcons_eq_add]
  rw [hrep1, hrep2] at h3
  simpa only [zero_add, Multiset.coe_nil, Multiset.coe_replicate, Multiset.coe_singleton,
    Nat.add_assoc] using h3

private lemma core_thetaSame (k12 k13 k23 : ℕ) :
    HasTriCore (6 + 2 * k12 + 2 * k13 + 2 * k23)
      (2 + k12 + k13) (2 + k12 + k23) (2 + k13 + k23)
      ([3, 3] : List ℕ) (List.replicate k12 2) (List.replicate k13 2) (List.replicate k23 2)
      ([] : List ℕ) (List.replicate (k12 + 1) 2) (List.replicate (k13 + 1) 2) (List.replicate (k23 + 1) 2)
      0 0 := by
  have h1 := subdiv_iter_12 k12 base_thetaSame
  have h2 := subdiv_iter_13 k13 h1
  have h3 := subdiv_iter_23 k23 h2
  have h4 := subdiv_to_triCore h3
  have hrep : ∀ k : ℕ, ({2} : Multiset ℕ) + Multiset.replicate k 2 = Multiset.replicate (k + 1) 2 := fun k => by
    rw [Multiset.replicate_succ, mcons_eq_add]
  rw [hrep k12, hrep k13, hrep k23] at h4
  have h33 : (([3, 3] : List ℕ) : Multiset ℕ) = ({3, 3} : Multiset ℕ) := rfl
  rw [← h33] at h4
  simpa only [zero_add, Multiset.coe_nil, Multiset.coe_replicate, Nat.add_assoc] using h4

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



/-! ### Section 6A: Branch 4A (`K = 2, 3 ≤ C1`) -/

private lemma pack3_one_bin_ok {R M RB0 C0 : ℕ}
    (h2M : 2 * M ≤ R + 3) (hR0 : RB0 + M ≤ R + 2)
    (hC0M : M ≤ C0 + 1) (hRB0M : M ≤ RB0 + 3) :
    ∀ (items : List ℕ) (s0 s1 s2 K0 S0 : ℕ),
      (∀ x ∈ items, 2 ≤ x ∧ x ≤ M) →
      (∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      s0 + s1 + s2 = items.sum + R →
      S0 = K0 + RB0 →
      s0 ≤ C0 + (items.take K0).sum →
      s0 + min K0 items.length ≤ S0 + (items.take K0).sum →
      ∃ B0 B1 B2 : List ℕ,
        (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) ∧
        B0.sum ≤ s0 ∧ B1.sum ≤ s1 ∧ B2.sum ≤ s2 ∧
        s0 - B0.sum ≤ C0 ∧ B0.length ≤ K0 ∧ (s0 - B0.sum) + B0.length ≤ S0 := by
  intro items
  induction items with
  | nil =>
    intro s0 s1 s2 K0 S0 _ _ _ _ h0C h0S
    simp at h0C h0S
    exact ⟨[], [], [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h0C, Nat.zero_le _, by simpa using h0S⟩
  | cons x t ih =>
    intro s0 s1 s2 K0 S0 hbounds hlast hsum hS0 h0C h0S
    have hx := hbounds x List.mem_cons_self
    have ht_b : ∀ y ∈ t, 2 ≤ y ∧ y ≤ M := fun y hy => hbounds y (List.mem_cons_of_mem x hy)
    have ht_last : ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M := fun hne => by
      have h1 := hlast (List.cons_ne_nil x t); rw [List.getLast_cons hne] at h1; exact h1
    have hsum' : s0 + s1 + s2 = x + t.sum + R := by simpa using hsum
    by_cases hdone : s0 ≤ C0 ∧ s0 ≤ S0
    · by_cases h2 : x ≤ s2
      · have hT0 := sum_take_ge_len_mul2 (fun y hy => (ht_b y hy).1) K0
        rcases ih s0 s1 (s2 - x) K0 S0 ht_b ht_last (by omega) hS0 (by omega) (by omega) with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, hk0, hs0⟩
        refine ⟨B0, B1, x :: B2, ?_, hb0, hb1, by simp; omega, he0, hk0, hs0⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
      · by_cases h1 : x ≤ s1
        · have hT0 := sum_take_ge_len_mul2 (fun y hy => (ht_b y hy).1) K0
          rcases ih s0 (s1 - x) s2 K0 S0 ht_b ht_last (by omega) hS0 (by omega) (by omega) with
            ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, hk0, hs0⟩
          refine ⟨B0, x :: B1, B2, ?_, hb0, by simp; omega, hb2, he0, hk0, hs0⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · have h0 : x ≤ s0 ∧ 1 ≤ K0 := by
            have ht_cases : t = [] ∨ 2 ≤ t.sum := by
              cases t with
              | nil => exact Or.inl rfl
              | cons y s => have := ht_b y List.mem_cons_self; exact Or.inr (by simp; omega)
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
          have hT0 := sum_take_ge_len_mul2 (fun y hy => (ht_b y hy).1) (K0 - 1)
          rcases ih (s0 - x) s1 s2 (K0 - 1) (S0 - 1) ht_b ht_last (by omega) (by omega) (by omega) (by omega) with
            ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, hk0, hs0⟩
          refine ⟨x :: B0, B1, B2, ?_, by simp; omega, hb1, hb2, by simp; omega, by simp; omega, by simp; omega⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
    · have hK0p : 1 ≤ K0 := by
        by_contra h0; have hK0z : K0 = 0 := by omega
        subst hK0z; simp at h0C h0S; exact hdone ⟨h0C, h0S⟩
      by_cases hx0 : x ≤ s0
      · have htake0 : ((x :: t).take K0).sum = x + (t.take (K0 - 1)).sum := by
          cases K0 with | zero => omega | succ k => simp
        have hmin0 : min K0 (x :: t).length = 1 + min (K0 - 1) t.length := by
          simp only [List.length_cons]; omega
        rw [htake0] at h0C h0S; rw [hmin0] at h0S
        rcases ih (s0 - x) s1 s2 (K0 - 1) (S0 - 1) ht_b ht_last (by omega) (by omega) (by omega) (by omega) with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, hk0, hs0⟩
        refine ⟨x :: B0, B1, B2, ?_, by simp; omega, hb1, hb2, by simp; omega, by simp; omega, by simp; omega⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
      · -- s0 < x => s0 = M - 1, S0 = M - 2, x = M, t ≠ []! Put x in B1 or B2!
        have hne_t : t ≠ [] := by
          intro hnil; subst hnil
          have hxl := hlast (List.cons_ne_nil x [])
          simp only [List.getLast_singleton] at hxl
          have : C0 < s0 ∨ S0 < s0 := by by_contra h; push Not at h; exact hdone h
          omega
        have htsum2 : 2 ≤ t.sum := by
          cases t with | nil => exact absurd rfl hne_t | cons y s => have := ht_b y List.mem_cons_self; simp; omega
        have htlen1 : 1 ≤ t.length := Nat.pos_of_ne_zero (by intro h; exact hne_t (List.eq_nil_of_length_eq_zero h))
        have hT0 := sum_take_ge_len_mul2 (fun y hy => (ht_b y hy).1) K0
        have hs0_need : C0 < s0 ∨ S0 < s0 := by by_contra h; push Not at h; exact hdone h
        have h0Ct : s0 ≤ C0 + (t.take K0).sum := by omega
        have h0St : s0 + min K0 t.length ≤ S0 + (t.take K0).sum := by omega
        by_cases h2 : x ≤ s2
        · rcases ih s0 s1 (s2 - x) K0 S0 ht_b ht_last (by omega) hS0 h0Ct h0St with
            ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, hk0, hs0⟩
          refine ⟨B0, B1, x :: B2, ?_, hb0, hb1, by simp; omega, he0, hk0, hs0⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · have h1 : x ≤ s1 := by omega
          rcases ih s0 (s1 - x) s2 K0 S0 ht_b ht_last (by omega) hS0 h0Ct h0St with
            ⟨B0, B1, B2, hperm, hb0, hb1, hb2, he0, hk0, hs0⟩
          refine ⟨B0, x :: B1, B2, ?_, hb0, by simp; omega, hb2, he0, hk0, hs0⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel

private lemma pack3_all_M_one_bin {M R C0 : ℕ} (hM : 2 ≤ M) :
    ∀ (N s0 s1 s2 K0 S0 : ℕ),
      s0 + s1 + s2 = N * M + R →
      s0 ≤ C0 + min K0 N * M →
      s0 + min K0 N ≤ S0 + min K0 N * M →
      N ≤ s0 / M + s1 / M + s2 / M →
      (∀ lo0, lo0 = max ((s0 - C0 + M - 1) / M) ((s0 - S0 + M - 2) / (M - 1)) →
        lo0 ≤ min K0 (s0 / M) ∧ lo0 ≤ N ∧ N ≤ min K0 (s0 / M) + s1 / M + s2 / M) →
      ∃ kk0 kk1 kk2 : ℕ, kk0 + kk1 + kk2 = N ∧
        kk0 * M ≤ s0 ∧ kk1 * M ≤ s1 ∧ kk2 * M ≤ s2 ∧
        s0 - kk0 * M ≤ C0 ∧ kk0 ≤ K0 ∧ (s0 - kk0 * M) + kk0 ≤ S0 := by
  intro N s0 s1 s2 K0 S0 _ _ _ _ hcond
  set lo0 := max ((s0 - C0 + M - 1) / M) ((s0 - S0 + M - 2) / (M - 1))
  have ⟨hlo_hi, hlo_N, hhi_N⟩ := hcond lo0 rfl
  rcases split_three_bounds (n1c := N) (e0 := s0 / M) (e1 := s1 / M) (e2 := s2 / M)
      (lo0 := lo0) (lo1 := 0) (hi0 := min K0 (s0 / M)) (hi1 := s1 / M)
      hlo_hi (Nat.zero_le _) (min_le_right _ _) le_rfl (by omega) hhi_N with
    ⟨kk0, kk1, kk2, hsum, hkk0_lo, hkk0_hi, _, hkk1_hi, hkk2_hi⟩
  have h1 : kk0 * M ≤ s0 := (Nat.mul_le_mul_right M (le_trans hkk0_hi (min_le_right _ _))).trans (Nat.div_mul_le_self s0 M)
  have h2 : kk1 * M ≤ s1 := (Nat.mul_le_mul_right M hkk1_hi).trans (Nat.div_mul_le_self s1 M)
  have h3 : kk2 * M ≤ s2 := (Nat.mul_le_mul_right M hkk2_hi).trans (Nat.div_mul_le_self s2 M)
  have hC0 : s0 - kk0 * M ≤ C0 := by
    have ha : (s0 - C0 + M - 1) / M ≤ kk0 := le_trans (le_max_left _ _) hkk0_lo
    have hmul : (s0 - C0 + M - 1) / M * M ≤ kk0 * M := Nat.mul_le_mul_right M ha
    have hdiv := Nat.lt_div_mul_add (a := s0 - C0 + M - 1) (b := M) (by omega)
    omega
  have hS0 : (s0 - kk0 * M) + kk0 ≤ S0 := by
    have ha : (s0 - S0 + M - 2) / (M - 1) ≤ kk0 := le_trans (le_max_right _ _) hkk0_lo
    have hmul : (s0 - S0 + M - 2) / (M - 1) * (M - 1) ≤ kk0 * (M - 1) := Nat.mul_le_mul_right (M - 1) ha
    have hdiv := Nat.lt_div_mul_add (a := s0 - S0 + M - 2) (b := M - 1) (by omega)
    have hkm : kk0 * (M - 1) + kk0 = kk0 * M := by
      calc kk0 * (M - 1) + kk0 = kk0 * (M - 1) + kk0 * 1 := by rw [mul_one]
        _ = kk0 * ((M - 1) + 1) := by rw [← Nat.mul_add]
        _ = kk0 * M := by congr 1; omega
    omega
  exact ⟨kk0, kk1, kk2, hsum, h1, h2, h3, hC0, le_trans hkk0_hi (min_le_left _ _), hS0⟩

private lemma branch4a_ts2_realize {d at0 at1 at2 W1 W2 b12v b13v b23v n1b n1c : ℕ}
    {a b c : Multiset ℕ} {B0 B1 B2 : List ℕ}
    (ha_eq : a = {at0, at1, at2})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = b12v ::ₘ b13v ::ₘ b23v ::ₘ ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate n1c 1))
    (hd : at0 + at1 + at2 = d)
    (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hb12 : 2 ≤ b12v) (hb13 : 2 ≤ b13v) (hb23 : 2 ≤ b23v)
    (ha0 : 2 ≤ at0) (ha1 : 2 ≤ at1) (ha2 : 2 ≤ at2)
    (hB0_ge2 : ∀ x ∈ B0, 2 ≤ x) (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hB2_ge2 : ∀ x ∈ B2, 2 ≤ x)
    (hB0_le : B0.sum ≤ at0 - 2) (hB1_le : B1.sum ≤ at1 - 2) (hB2_le : B2.sum ≤ at2 - 2)
    (hRW : (W1 - 3) + (W2 - 3) = B0.length + B1.length + B2.length + n1c)
    (hn1b : n1b = (B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) +
      ((b12v - 2) + (b13v - 2) + (b23v - 2)))
    (he_sum : ((at0 - 2) - B0.sum) + ((at1 - 2) - B1.sum) + ((at2 - 2) - B2.sum) =
      ((b12v - 2) + (b13v - 2) + (b23v - 2)) + n1c)
    (hcap_sum : (((at0 - 2) - B0.sum) - ((b12v - 2) + (b13v - 2))) +
      (((at1 - 2) - B1.sum) - ((b12v - 2) + (b23v - 2))) +
      (((at2 - 2) - B2.sum) - ((b13v - 2) + (b23v - 2))) ≤ n1c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨e0, he0⟩ : ∃ v, v = (at0 - 2) - B0.sum := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ v, v = (at1 - 2) - B1.sum := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ v, v = (at2 - 2) - B2.sum := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v, v = (b12v - 2) + (b13v - 2) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = (b12v - 2) + (b23v - 2) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, v = (b13v - 2) + (b23v - 2) := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (b12v - 2) + (b13v - 2) + (b23v - 2) := ⟨_, rfl⟩
  have he_sum' : e0 + e1 + e2 = RB + n1c := by rw [he0, he1, he2, hRB]; exact he_sum
  have hlo_sum : (e0 - c0) + (e1 - c1) + (e2 - c2) ≤ n1c := by
    rw [he0, he1, he2, hc0, hc1, hc2]; exact hcap_sum
  have h1 : (e0 - c0) + (e1 - c1) ≤ n1c - (e2 - c2) :=
    (by intros; omega : ∀ a b c n, a + b + c ≤ n → a + b ≤ n - c) _ _ _ _ hlo_sum
  have h2 : n1c - (e2 - c2) ≤ e0 + e1 + (e2 - (e2 - c2)) :=
    (by intros; omega : ∀ e0 e1 e2 c2 rb nc, e0 + e1 + e2 = rb + nc → nc - (e2 - c2) ≤ e0 + e1 + (e2 - (e2 - c2)))
      e0 e1 e2 c2 RB n1c he_sum'
  rcases split_three_bounds (n1c := n1c - (e2 - c2)) (e0 := e0) (e1 := e1) (e2 := e2 - (e2 - c2))
      (lo0 := e0 - c0) (lo1 := e1 - c1) (hi0 := e0) (hi1 := e1)
      (Nat.sub_le _ _) (Nat.sub_le _ _) le_rfl le_rfl h1 h2 with
    ⟨lW0, lW1, lW2', hWsum', hlo0, hhi0, hlo1, hhi1, hhi2'⟩
  obtain ⟨lW2, hlW2⟩ : ∃ v, v = lW2' + (e2 - c2) := ⟨_, rfl⟩
  obtain ⟨lB0, hlB0⟩ : ∃ v, v = e0 - lW0 := ⟨_, rfl⟩
  obtain ⟨lB1, hlB1⟩ : ∃ v, v = e1 - lW1 := ⟨_, rfl⟩
  obtain ⟨lB2, hlB2⟩ : ∃ v, v = e2 - lW2 := ⟨_, rfl⟩
  have hWs : lW0 + lW1 + lW2 = n1c :=
    (by intros; omega : ∀ a b c d e f n g, a + b + c ≤ n → d + e + f = n - c → g = f + c → d + e + g = n)
      (e0 - c0) (e1 - c1) (e2 - c2) lW0 lW1 lW2' n1c lW2 hlo_sum hWsum' hlW2
  have hhi2 : lW2 ≤ e2 :=
    (by intros; omega : ∀ f e2 c2 g, f ≤ e2 - (e2 - c2) → g = f + (e2 - c2) → g ≤ e2) lW2' e2 c2 lW2 hhi2' hlW2
  have hBs : lB0 + lB1 + lB2 = RB :=
    (by intros; omega : ∀ e0 e1 e2 w0 w1 w2 b0 b1 b2 rb nc, e0 + e1 + e2 = rb + nc → w0 + w1 + w2 = nc →
      w0 ≤ e0 → w1 ≤ e1 → w2 ≤ e2 → b0 = e0 - w0 → b1 = e1 - w1 → b2 = e2 - w2 → b0 + b1 + b2 = rb)
      e0 e1 e2 lW0 lW1 lW2 lB0 lB1 lB2 RB n1c he_sum' hWs hhi0 hhi1 hhi2 hlB0 hlB1 hlB2
  have hcore := core_thetaSame 0 0 0
  have hb_eq' : b = (([W1, W2] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (0 + Multiset.replicate ((B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) +
        (lB0 + lB1 + lB2)) 1) := by
    rw [hb_eq, hn1b, hBs, hRB]; simp only [mcoe_cons, Multiset.coe_nil, zero_add, add_zero, mcons_eq_add]; abel
  have hc_eq' : c = (([] : List ℕ) : Multiset ℕ) + (([b12v] : List ℕ) : Multiset ℕ) +
      (([b13v] : List ℕ) : Multiset ℕ) + (([b23v] : List ℕ) : Multiset ℕ) +
      ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate (lW0 + lW1 + lW2) 1 + 0) := by
    rw [hc_eq, hWs]; simp only [Multiset.coe_nil, Multiset.coe_singleton, zero_add, add_zero, mcons_eq_add]; abel
  have hW_p : (B0.length + lW0) + (B1.length + lW1) + (B2.length + lW2) = W1 + W2 - 6 :=
    (by intros; omega : ∀ W1 W2 l0 l1 l2 w0 w1 w2 nc, 3 ≤ W1 → 3 ≤ W2 →
      (W1 - 3) + (W2 - 3) = l0 + l1 + l2 + nc → w0 + w1 + w2 = nc →
      (l0 + w0) + (l1 + w1) + (l2 + w2) = W1 + W2 - 6) W1 W2 B0.length B1.length B2.length lW0 lW1 lW2 n1c hW1 hW2 hRW hWs
  have ha0_eq : 2 + (B0.sum + lW0) + lB0 = at0 :=
    (by intros; omega : ∀ a b e w lb, 2 ≤ a → b ≤ a - 2 → e = a - 2 - b → w ≤ e → lb = e - w → 2 + (b + w) + lb = a)
      at0 B0.sum e0 lW0 lB0 ha0 hB0_le he0 hhi0 hlB0
  have ha1_eq : 2 + (B1.sum + lW1) + lB1 = at1 :=
    (by intros; omega : ∀ a b e w lb, 2 ≤ a → b ≤ a - 2 → e = a - 2 - b → w ≤ e → lb = e - w → 2 + (b + w) + lb = a)
      at1 B1.sum e1 lW1 lB1 ha1 hB1_le he1 hhi1 hlB1
  have ha2_eq : 2 + (B2.sum + lW2) + lB2 = at2 :=
    (by intros; omega : ∀ a b e w lb, 2 ≤ a → b ≤ a - 2 → e = a - 2 - b → w ≤ e → lb = e - w → 2 + (b + w) + lb = a)
      at2 B2.sum e2 lW2 lB2 ha2 hB2_le he2 hhi2 hlB2
  have hdt : 6 + 2 * 0 + 2 * 0 + 2 * 0 + (B0.sum + lW0 + lB0) + (B1.sum + lW1 + lB1) + (B2.sum + lW2 + lB2) = d :=
    (by intros; omega : ∀ s0 s1 s2 a0 a1 a2 d, 2 + s0 = a0 → 2 + s1 = a1 → 2 + s2 = a2 → a0 + a1 + a2 = d →
      6 + 2 * 0 + 2 * 0 + 2 * 0 + s0 + s1 + s2 = d)
      (B0.sum + lW0 + lB0) (B1.sum + lW1 + lB1) (B2.sum + lW2 + lB2) at0 at1 at2 d
      (by omega) (by omega) (by omega) hd
  exact realize_star_pack_bundle hcore
    [W1, W2] [] [] [] [] [b12v] [b13v] [b23v]
    (List.Forall₂.cons hW1 (List.Forall₂.cons hW2 List.Forall₂.nil))
    List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    List.Forall₂.nil (List.Forall₂.cons hb12 List.Forall₂.nil)
    (List.Forall₂.cons hb13 List.Forall₂.nil) (List.Forall₂.cons hb23 List.Forall₂.nil)
    B0 B1 B2
    (fun x hx => le_trans (by decide) (hB0_ge2 x hx))
    (fun x hx => le_trans (by decide) (hB1_ge2 x hx))
    (fun x hx => le_trans (by decide) (hB2_ge2 x hx))
    lW0 lW1 lW2 lB0 lB1 lB2
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; exact hW_p)
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; exact (by intros; omega : ∀ a b c t, a + b + c = t → a ≤ t) _ _ _ _ hW_p)
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; exact (by intros; omega : ∀ a b c t, a + b + c = t → b ≤ t) _ _ _ _ hW_p)
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; exact (by intros; omega : ∀ a b c t, a + b + c = t → c ≤ t) _ _ _ _ hW_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero]
        rw [hBs, hRB])
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero]
        have h1' : lB0 ≤ c0 := (by intros; omega : ∀ e0 c0 w0 b0, e0 - c0 ≤ w0 → b0 = e0 - w0 → b0 ≤ c0) e0 c0 lW0 lB0 hlo0 hlB0
        rw [hc0] at h1'; exact h1')
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero]
        have h1' : lB1 ≤ c1 := (by intros; omega : ∀ e1 c1 w1 b1, e1 - c1 ≤ w1 → b1 = e1 - w1 → b1 ≤ c1) e1 c1 lW1 lB1 hlo1 hlB1
        rw [hc1] at h1'; exact h1')
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero]
        have h1' : lB2 ≤ c2 := (by intros; omega : ∀ e2 c2 w2 f b2, w2 = f + (e2 - c2) → b2 = e2 - w2 → b2 ≤ c2) e2 c2 lW2 lW2' lB2 hlW2 hlB2
        rw [hc2] at h1'; exact h1')
    hdt
    (by simp only [add_zero]; rw [ha0_eq, ha1_eq, ha2_eq, ha_eq])
    hb_eq' hc_eq'

private lemma branch4a_fig8_realize {d at0 at1 at2 W1 W2 b13a b13b b23v n1b n1c : ℕ}
    {a b c : Multiset ℕ} {B0 B1 B2 : List ℕ}
    (ha_eq : a = {at0, at1, at2})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = b13a ::ₘ b13b ::ₘ b23v ::ₘ ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate n1c 1))
    (hd : at0 + at1 + at2 = d)
    (hW1 : 4 ≤ W1) (hW2 : 2 ≤ W2) (hb13a : 2 ≤ b13a) (hb13b : 2 ≤ b13b) (hb23 : 2 ≤ b23v)
    (ha0 : 2 ≤ at0) (ha1 : 1 ≤ at1) (ha2 : 3 ≤ at2)
    (hB0_ge2 : ∀ x ∈ B0, 2 ≤ x) (hB1_ge2 : ∀ x ∈ B1, 2 ≤ x) (hB2_ge2 : ∀ x ∈ B2, 2 ≤ x)
    (hB0_le : B0.sum ≤ at0 - 2) (hB1_le : B1.sum ≤ at1 - 1) (hB2_le : B2.sum ≤ at2 - 3)
    (hRW : (W1 - 4) + (W2 - 2) = B0.length + B1.length + B2.length + n1c)
    (hn1b : n1b = (B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) +
      ((b13a - 2) + (b13b - 2) + (b23v - 2)))
    (he_sum : ((at0 - 2) - B0.sum) + ((at1 - 1) - B1.sum) + ((at2 - 3) - B2.sum) =
      ((b13a - 2) + (b13b - 2) + (b23v - 2)) + n1c)
    (hcap_sum : (((at0 - 2) - B0.sum) - ((b13a - 2) + (b13b - 2))) +
      (((at1 - 1) - B1.sum) - (b23v - 2)) ≤ n1c)
    (hB1_w : B1.length + (((at1 - 1) - B1.sum) - (b23v - 2)) ≤ W1 - 4)
    (hW1_c : B1.length + n1c ≤ W1 - 4 ∨ W2 = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨e0, he0⟩ : ∃ v, v = (at0 - 2) - B0.sum := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ v, v = (at1 - 1) - B1.sum := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ v, v = (at2 - 3) - B2.sum := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v, v = (b13a - 2) + (b13b - 2) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = b23v - 2 := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ v, v = (b13a - 2) + (b13b - 2) + (b23v - 2) := ⟨_, rfl⟩
  have he_sum' : e0 + e1 + e2 = RB + n1c := by rw [he0, he1, he2, hRB]; exact he_sum
  have hlo : (e0 - c0) + (e1 - c1) ≤ n1c := by rw [he0, he1, hc0, hc1]; exact hcap_sum
  have hB1_w' : B1.length + (e1 - c1) ≤ W1 - 4 := by rw [he1, hc1]; exact hB1_w
  have hhi1_def : e1 - c1 ≤ min e1 ((W1 - 4) - B1.length) :=
    (by intros; omega : ∀ e1 c1 b1 w, b1 + (e1 - c1) ≤ w → e1 - c1 ≤ min e1 (w - b1)) e1 c1 B1.length (W1 - 4) hB1_w'
  have hhi_sum : n1c ≤ e0 + min e1 ((W1 - 4) - B1.length) + e2 := by
    rcases hW1_c with h | hW22
    · exact (by intros; omega : ∀ e0 e1 e2 rb nc b1 w, e0 + e1 + e2 = rb + nc → b1 + nc ≤ w → nc ≤ e0 + min e1 (w - b1) + e2)
        e0 e1 e2 RB n1c B1.length (W1 - 4) he_sum' h
    · have hW1_eq : W1 - 4 = B0.length + B1.length + B2.length + n1c := by rw [hW22] at hRW; simpa using hRW
      exact (by intros; omega : ∀ e0 e1 e2 rb nc b0 b1 b2 w, e0 + e1 + e2 = rb + nc → w = b0 + b1 + b2 + nc → nc ≤ e0 + min e1 (w - b1) + e2)
        e0 e1 e2 RB n1c B0.length B1.length B2.length (W1 - 4) he_sum' hW1_eq
  rcases split_three_bounds (n1c := n1c) (e0 := e0) (e1 := e1) (e2 := e2)
      (lo0 := e0 - c0) (lo1 := e1 - c1) (hi0 := e0) (hi1 := min e1 ((W1 - 4) - B1.length))
      (Nat.sub_le _ _) hhi1_def le_rfl (min_le_left _ _) hlo hhi_sum with
    ⟨lW0, lW1, lW2, hWsum, hlo0, hhi0, hlo1, hhi1, hhi2⟩
  obtain ⟨lB0, hlB0⟩ : ∃ v, v = e0 - lW0 := ⟨_, rfl⟩
  obtain ⟨lB1, hlB1⟩ : ∃ v, v = e1 - lW1 := ⟨_, rfl⟩
  obtain ⟨lB2, hlB2⟩ : ∃ v, v = e2 - lW2 := ⟨_, rfl⟩
  have hBs : lB0 + lB1 + lB2 = RB :=
    (by intros; omega : ∀ e0 e1 e2 w0 w1 w2 b0 b1 b2 rb nc, e0 + e1 + e2 = rb + nc → w0 + w1 + w2 = nc →
      w0 ≤ e0 → w1 ≤ e1 → w2 ≤ e2 → b0 = e0 - w0 → b1 = e1 - w1 → b2 = e2 - w2 → b0 + b1 + b2 = rb)
      e0 e1 e2 lW0 lW1 lW2 lB0 lB1 lB2 RB n1c he_sum' hWsum hhi0 (le_trans hhi1 (min_le_left _ _)) hhi2 hlB0 hlB1 hlB2
  have hcore := core_fig8 1 0
  have hb_eq' : b = (([W1] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([W2] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (0 + Multiset.replicate ((B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) +
        (lB0 + lB1 + lB2)) 1) := by
    rw [hb_eq, hn1b, hBs, hRB]; simp only [Multiset.coe_singleton, Multiset.coe_nil, zero_add, add_zero, mcons_eq_add]; abel
  have hc_eq' : c = (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([b13a, b13b] : List ℕ) : Multiset ℕ) + (([b23v] : List ℕ) : Multiset ℕ) +
      ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate (lW0 + lW1 + lW2) 1 + 0) := by
    rw [hc_eq, hWsum]
    simp only [mcoe_cons, Multiset.coe_nil, Multiset.coe_singleton, zero_add, add_zero, mcons_eq_add]; abel
  have hW_tot : (B0.length + lW0) + (B1.length + lW1) + (B2.length + lW2) = (W1 - 4) + (W2 - 2) :=
    (by intros; omega : ∀ W1 W2 l0 l1 l2 w0 w1 w2 nc, (W1 - 4) + (W2 - 2) = l0 + l1 + l2 + nc → w0 + w1 + w2 = nc →
      (l0 + w0) + (l1 + w1) + (l2 + w2) = (W1 - 4) + (W2 - 2)) W1 W2 B0.length B1.length B2.length lW0 lW1 lW2 n1c hRW hWsum
  have hW1_le : B1.length + lW1 ≤ W1 - 4 :=
    (by intros; omega : ∀ b1 l1 e1 w, l1 ≤ min e1 (w - b1) → b1 + (e1 - c1) ≤ w → b1 + l1 ≤ w)
      B1.length lW1 e1 (W1 - 4) hhi1 hB1_w'
  have ha0_eq : 1 + 1 + (B0.sum + lW0) + lB0 = at0 :=
    (by intros; omega : ∀ a b e w lb, 2 ≤ a → b ≤ a - 2 → e = a - 2 - b → w ≤ e → lb = e - w → 1 + 1 + (b + w) + lb = a)
      at0 B0.sum e0 lW0 lB0 ha0 hB0_le he0 hhi0 hlB0
  have ha1_eq : 1 + 0 + (B1.sum + lW1) + lB1 = at1 :=
    (by intros; omega : ∀ a b e w lb, 1 ≤ a → b ≤ a - 1 → e = a - 1 - b → w ≤ e → lb = e - w → 1 + 0 + (b + w) + lb = a)
      at1 B1.sum e1 lW1 lB1 ha1 hB1_le he1 (le_trans hhi1 (min_le_left _ _)) hlB1
  have ha2_eq : 2 + 1 + 0 + (B2.sum + lW2) + lB2 = at2 :=
    (by intros; omega : ∀ a b e w lb, 3 ≤ a → b ≤ a - 3 → e = a - 3 - b → w ≤ e → lb = e - w → 2 + 1 + 0 + (b + w) + lb = a)
      at2 B2.sum e2 lW2 lB2 ha2 hB2_le he2 hhi2 hlB2
  have hdt : 4 + 2 * 1 + 2 * 0 + (B0.sum + lW0 + lB0) + (B1.sum + lW1 + lB1) + (B2.sum + lW2 + lB2) = d :=
    (by intros; omega : ∀ s0 s1 s2 a0 a1 a2 d, 2 + s0 = a0 → 1 + s1 = a1 → 3 + s2 = a2 → a0 + a1 + a2 = d →
      4 + 2 * 1 + 2 * 0 + s0 + s1 + s2 = d)
      (B0.sum + lW0 + lB0) (B1.sum + lW1 + lB1) (B2.sum + lW2 + lB2) at0 at1 at2 d
      (by omega) (by omega) (by omega) hd
  exact realize_star_pack_bundle hcore
    [W1] [] [W2] [] [] [] [b13a, b13b] [b23v]
    (List.Forall₂.cons hW1 List.Forall₂.nil) List.Forall₂.nil
    (List.Forall₂.cons hW2 List.Forall₂.nil) List.Forall₂.nil
    List.Forall₂.nil List.Forall₂.nil
    (List.Forall₂.cons hb13a (List.Forall₂.cons hb13b List.Forall₂.nil))
    (List.Forall₂.cons hb23 List.Forall₂.nil)
    B0 B1 B2
    (fun x hx => le_trans (by decide) (hB0_ge2 x hx))
    (fun x hx => le_trans (by decide) (hB1_ge2 x hx))
    (fun x hx => le_trans (by decide) (hB2_ge2 x hx))
    lW0 lW1 lW2 lB0 lB1 lB2
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; exact hW_tot)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        exact (by intros; omega : ∀ a b c t, a + b + c = t → a ≤ t) _ _ _ _ hW_tot)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; exact hW1_le)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]
        exact (by intros; omega : ∀ a b c t, a + b + c = t → c ≤ t) _ _ _ _ hW_tot)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceMul]
        rw [hBs, hRB]
        exact (by intros; omega : ∀ a b c, 2 ≤ a → 2 ≤ b → 2 ≤ c → (a - 2) + (b - 2) + (c - 2) = (a + b - 4) + (c - 2)) b13a b13b b23v hb13a hb13b hb23)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceMul]
        have h1' : lB0 ≤ c0 := (by intros; omega : ∀ e0 c0 w0 b0, e0 - c0 ≤ w0 → b0 = e0 - w0 → b0 ≤ c0) e0 c0 lW0 lB0 hlo0 hlB0
        rw [hc0] at h1'
        exact (by intros; omega : ∀ a b l, 2 ≤ a → 2 ≤ b → l ≤ (a - 2) + (b - 2) → l ≤ a + b - 4) b13a b13b lB0 hb13a hb13b h1')
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceMul]
        have h1' : lB1 ≤ c1 := (by intros; omega : ∀ e1 c1 w1 b1, e1 - c1 ≤ w1 → b1 = e1 - w1 → b1 ≤ c1) e1 c1 lW1 lB1 hlo1 hlB1
        rw [hc1] at h1'; exact h1')
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, one_mul, add_zero, zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceMul]
        have h1' : lB2 ≤ RB := (by intros; omega : ∀ a b c r, a + b + c = r → c ≤ r) lB0 lB1 lB2 RB hBs
        rw [hRB] at h1'
        exact (by intros; omega : ∀ a b c l, 2 ≤ a → 2 ≤ b → 2 ≤ c → l ≤ (a - 2) + (b - 2) + (c - 2) → l ≤ (a + b - 4) + (c - 2)) b13a b13b b23v lB2 hb13a hb13b hb23 h1')
    hdt
    (by rw [ha0_eq, ha1_eq, ha2_eq, ha_eq])
    hb_eq' hc_eq'


private lemma branch4a_dumb_leaf {d a1 a2 a3 W1 W2 n1b : ℕ} {a b c : Multiset ℕ}
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = (3 : ℕ) ::ₘ Multiset.replicate (n1b + 1) 2)
    (hd : a1 + a2 + a3 = d) (hd_c : 2 * n1b + 5 = d)
    (ha1 : a1 = 3) (ha2 : a2 = 3) (ha3 : a3 = 5)
    (hW1 : W1 = 4) (hW2 : W2 = 4) (hn1b : n1b = 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst ha1 ha2 ha3 hW1 hW2 hn1b
  have hd11 : d = 11 := by omega
  subst hd11
  have hcore := base_dumbEven_leaf
  have hb_eq' : b = (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([4] : List ℕ) : Multiset ℕ) + (([4] : List ℕ) : Multiset ℕ) +
      (({1} : Multiset ℕ) + Multiset.replicate ((((2 : ℕ) :: []).sum - ([2] : List ℕ).length) +
        (([2] : List ℕ).sum - ([2] : List ℕ).length) + (([] : List ℕ).sum - ([] : List ℕ).length) + (0 + 0 + 0)) 1) := by
    rw [hb_eq]; simp only [Multiset.coe_nil, Multiset.coe_singleton, zero_add, add_zero, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]
    have hrep : ({1} : Multiset ℕ) + Multiset.replicate (2 - 1 + (2 - 1) + (0 - 0)) 1 = Multiset.replicate 3 1 := by
      decide
    rw [hrep]; simp only [mcons_eq_add]; abel
  have hc_eq' : c = (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([2] : List ℕ) : Multiset ℕ) + (([2] : List ℕ) : Multiset ℕ) +
      ((([2] : List ℕ) : Multiset ℕ) + (([2] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
        Multiset.replicate (0 + 0 + 0) 1 + {3}) := by
    rw [hc_eq]; simp only [Multiset.coe_nil, Multiset.coe_singleton, zero_add, add_zero, Multiset.replicate_zero]
    decide
  exact realize_star_pack_bundle hcore
    [] [] [4] [4] [] [] [2] [2]
    List.Forall₂.nil List.Forall₂.nil (List.Forall₂.cons (by decide) List.Forall₂.nil)
    (List.Forall₂.cons (by decide) List.Forall₂.nil)
    List.Forall₂.nil List.Forall₂.nil (List.Forall₂.cons le_rfl List.Forall₂.nil)
    (List.Forall₂.cons le_rfl List.Forall₂.nil)
    [2] [2] []
    (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega) (fun _ hx => by simp at hx)
    0 0 0 0 0 0
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rw [ha_eq]; decide) hb_eq' hc_eq'

private lemma pack3_rem_ok {Rtot M : ℕ}
    (hR : 2 * M ≤ Rtot + 2 ∨ 2 * M ≤ Rtot + 3) :
    ∀ (L : List ℕ) (u0 u1 u2 : ℕ), (∀ y ∈ L, 2 ≤ y ∧ y ≤ M) →
      (2 * M ≤ Rtot + 2 ∨ ∀ hne : L ≠ [], L.getLast hne + 1 ≤ M) →
      u0 + u1 + u2 = L.sum + Rtot →
      ∃ A0 A1 A2 : List ℕ, (A0 : Multiset ℕ) + (A1 : Multiset ℕ) + (A2 : Multiset ℕ) = (L : Multiset ℕ) ∧
        A0.sum ≤ u0 ∧ A1.sum ≤ u1 ∧ A2.sum ≤ u2 := by
  intro L
  induction L with
  | nil => intro u0 u1 u2 _ _ _; exact ⟨[], [], [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | cons y s ihs =>
    intro u0 u1 u2 hyb hyl hus
    have hy := hyb y List.mem_cons_self
    have hs_b : ∀ z ∈ s, 2 ≤ z ∧ z ≤ M := fun z hz => hyb z (List.mem_cons_of_mem y hz)
    have hs_l : 2 * M ≤ Rtot + 2 ∨ ∀ hne : s ≠ [], s.getLast hne + 1 ≤ M := by
      rcases hyl with h | hl
      · exact Or.inl h
      · exact Or.inr (fun hne => by have h1 := hl (List.cons_ne_nil y s); rw [List.getLast_cons hne] at h1; exact h1)
    have hus' : u0 + u1 + u2 = y + s.sum + Rtot := by simpa using hus
    have hfy : y ≤ u0 ∨ y ≤ u1 ∨ y ≤ u2 := by
      rcases hyl with h | hl
      · omega
      · cases s with
        | nil =>
          simp only [List.sum_nil, add_zero] at hus'
          have hyl := hl (List.cons_ne_nil y [])
          simp only [List.getLast_singleton] at hyl
          rcases hR with h | h <;> omega
        | cons z w =>
          have := hs_b z List.mem_cons_self
          simp only [List.sum_cons] at hus'
          rcases hR with h | h <;> omega
    rcases hfy with h0 | h1 | h2
    · rcases ihs (u0 - y) u1 u2 hs_b hs_l (by omega) with ⟨A0, A1, A2, hp, ha0, ha1, ha2⟩
      refine ⟨y :: A0, A1, A2, ?_, by simp; omega, ha1, ha2⟩
      simp only [mcoe_cons, mcons_eq_add]; rw [← hp]; abel
    · rcases ihs u0 (u1 - y) u2 hs_b hs_l (by omega) with ⟨A0, A1, A2, hp, ha0, ha1, ha2⟩
      refine ⟨A0, y :: A1, A2, ?_, ha0, by simp; omega, ha2⟩
      simp only [mcoe_cons, mcons_eq_add]; rw [← hp]; abel
    · rcases ihs u0 u1 (u2 - y) hs_b hs_l (by omega) with ⟨A0, A1, A2, hp, ha0, ha1, ha2⟩
      refine ⟨A0, A1, y :: A2, ?_, ha0, ha1, by simp; omega⟩
      simp only [mcoe_cons, mcons_eq_add]; rw [← hp]; abel

private lemma pack3_cap_pair {Rtot M x tsum bud sA sB sC cA cB : ℕ}
    (hM3 : 3 ≤ M) (hx : x ≤ M) (hA : cA < sA) (hB : cB < sB)
    (hBA : sB - cB ≤ sA - cA) (hsum : sA + sB + sC = x + tsum + Rtot) (ht : tsum = 0 ∨ 2 ≤ tsum)
    (hAB : (Rtot + (M - 2) ≤ cA + cB + bud ∧ (tsum = 0 → Rtot + (M - 1) ≤ cA + cB + bud ∨ 1 ≤ bud ∨ 1 ≤ sC ∨ x + 1 ≤ M)) ∨
      (Rtot ≤ cA + cB + bud ∧ M - 2 ≤ sC ∧ (tsum = 0 → M - 1 ≤ sC + bud ∨ x + 1 ≤ M)) ∨ sB ≤ cB) :
    sB - cB ≤ tsum + bud := by
  rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1
  · rcases ht with rfl | ht2
    · rcases h2 rfl with h | h | h | h <;> omega
    · omega
  · rcases ht with rfl | ht2
    · rcases h3 rfl with h | h <;> omega
    · omega
  · omega

private lemma pack3_cap_step {Rtot M x tsum bud sA sB sC cA cB cC : ℕ}
    (hM3 : 3 ≤ M) (hx : x ≤ M) (hxA : x ≤ sA) (hA : cA < sA)
    (hBA : sB - cB ≤ sA - cA) (hCA : sC - cC ≤ sA - cA)
    (hsum : sA + sB + sC = x + tsum + Rtot) (ht : tsum = 0 ∨ 2 ≤ tsum)
    (hBC : cB < sB → cC < sC → Rtot ≤ cB + cC + bud)
    (hAB : (Rtot + (M - 2) ≤ cA + cB + bud ∧ (tsum = 0 → Rtot + (M - 1) ≤ cA + cB + bud ∨ 1 ≤ bud ∨ 1 ≤ sC ∨ x + 1 ≤ M)) ∨
      (Rtot ≤ cA + cB + bud ∧ M - 2 ≤ sC ∧ (tsum = 0 → M - 1 ≤ sC + bud ∨ x + 1 ≤ M)) ∨ sB ≤ cB)
    (hAC : (Rtot + (M - 2) ≤ cA + cC + bud ∧ (tsum = 0 → Rtot + (M - 1) ≤ cA + cC + bud ∨ 1 ≤ bud ∨ 1 ≤ sB ∨ x + 1 ≤ M)) ∨
      (Rtot ≤ cA + cC + bud ∧ M - 2 ≤ sB ∧ (tsum = 0 → M - 1 ≤ sB + bud ∨ x + 1 ≤ M)) ∨ sC ≤ cC) :
    (sB - cB) + (sC - cC) ≤ tsum + bud := by
  by_cases hB : cB < sB
  · by_cases hC : cC < sC
    · have := hBC hB hC; clear hAB hAC hBC ht hBA hCA; omega
    · have h1 := pack3_cap_pair hM3 hx hA hB hBA hsum ht hAB
      clear hAB hAC hBC ht hBA hCA hsum; omega
  · by_cases hC : cC < sC
    · have h1 := pack3_cap_pair hM3 hx hA hC hCA (by clear hAB hAC hBC ht; omega) ht hAC
      clear hAB hAC hBC ht hBA hCA hsum; omega
    · clear hAB hAC hBC ht hBA hCA hsum; omega

private lemma pack3_cap_drain {Rtot M c0 c1 c2 bud : ℕ}
    (hM3 : 3 ≤ M)
    (hc0 : M - 1 ≤ c0) (hc1 : M - 2 ≤ c1) (hc2 : M - 1 ≤ c2)
    (h02 : Rtot + (M - 2) ≤ c0 + c2 + bud)
    (h12 : Rtot + (M - 2) ≤ c1 + c2 + bud)
    (hR : 2 * M ≤ Rtot + 2 ∨ 2 * M ≤ Rtot + 3) :
    ∀ (items : List ℕ) (s0 s1 s2 : ℕ),
      (∀ x ∈ items, 2 ≤ x ∧ x ≤ M) →
      (2 * M ≤ Rtot + 2 ∨ ∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      (M - 1 ≤ c1 ∨ 1 ≤ bud ∨ s1 ≤ c1 ∨ ∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      ((Rtot + (M - 2) ≤ c0 + c1 + bud ∧
          (Rtot + (M - 1) ≤ c0 + c1 + bud ∨ 1 ≤ bud ∨ (1 ≤ s2 ∧ M ≤ c2) ∨ ∀ hne : items ≠ [], items.getLast hne + 1 ≤ M)) ∨
        (Rtot ≤ c0 + c1 + bud ∧ 2 * M - 3 ≤ c2 ∧ (2 * M ≤ Rtot + 2 → 2 * M - 2 ≤ c2 + bud) ∧
          M - 2 ≤ s2 ∧ (2 * M ≤ Rtot + 2 → M - 1 ≤ s2 + bud ∨ ∀ hne : items ≠ [], items.getLast hne + 1 ≤ M)) ∨
        s0 ≤ c0 ∨ s1 ≤ c1) →
      (Rtot + (M - 1) ≤ c0 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s1 ∧ (M ≤ c1 ∨ s1 ≤ c1)) ∨ s0 ≤ c0 ∨ s2 ≤ c2 ∨
        ∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      (Rtot + (M - 1) ≤ c1 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s0 ∧ M ≤ c0) ∨ s1 ≤ c1 ∨ s2 ≤ c2 ∨
        ∀ hne : items ≠ [], items.getLast hne + 1 ≤ M) →
      s0 + s1 + s2 = items.sum + Rtot →
      (s0 - c0) + (s1 - c1) + (s2 - c2) ≤ items.sum + bud →
      ∃ B0 B1 B2 : List ℕ,
        (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (items : Multiset ℕ) ∧
        B0.sum ≤ s0 ∧ B1.sum ≤ s1 ∧ B2.sum ≤ s2 ∧
        ((s0 - B0.sum) - c0) + ((s1 - B1.sum) - c1) + ((s2 - B2.sum) - c2) ≤ bud := by
  intro items
  induction items with
  | nil =>
    intro s0 s1 s2 _ _ _ _ _ _ _ hdef
    simp only [List.sum_nil, zero_add] at hdef
    exact ⟨[], [], [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simpa using hdef⟩
  | cons x t ih =>
    intro s0 s1 s2 hbounds hlast h1ex h01s h02s h12s hsum hdef
    by_cases hdone : (s0 - c0) + (s1 - c1) + (s2 - c2) ≤ bud
    · rcases pack3_rem_ok hR (x :: t) s0 s1 s2 hbounds hlast hsum with ⟨B0, B1, B2, hperm, hb0, hb1, hb2⟩
      exact ⟨B0, B1, B2, hperm, hb0, hb1, hb2,
        (by intros; omega : ∀ a b c d e f g h i j, a - d + (b - e) + (c - f) ≤ j → a - g - d + (b - h - e) + (c - i - f) ≤ j)
          s0 s1 s2 c0 c1 c2 B0.sum B1.sum B2.sum bud hdone⟩
    · have hx := hbounds x List.mem_cons_self
      have ht_b : ∀ y ∈ t, 2 ≤ y ∧ y ≤ M := fun y hy => hbounds y (List.mem_cons_of_mem x hy)
      have hlast_lift : ∀ (hl : ∀ hne : x :: t ≠ [], (x :: t).getLast hne + 1 ≤ M),
          ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M := fun hl hne => by
        have h1 := hl (List.cons_ne_nil x t); rw [List.getLast_cons hne] at h1; exact h1
      have hlast_nil : ∀ (hl : ∀ hne : x :: t ≠ [], (x :: t).getLast hne + 1 ≤ M), t.sum = 0 → x + 1 ≤ M := fun hl h0 => by
        cases t with
        | nil => have h1 := hl (List.cons_ne_nil x []); simp only [List.getLast_singleton] at h1; exact h1
        | cons y s => have := ht_b y List.mem_cons_self; simp only [List.sum_cons] at h0; exact False.elim ((by intros; omega : ∀ a b, 2 ≤ a → a + b = 0 → False) _ _ this.1 h0)
      have ht_last : 2 * M ≤ Rtot + 2 ∨ ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
        hlast.imp id hlast_lift
      have ht_1ex_of : ∀ s1', s1' ≤ s1 → (M - 1 ≤ c1 ∨ 1 ≤ bud ∨ s1' ≤ c1 ∨ ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M) :=
        fun s1' hs1' => h1ex.imp id (fun h => h.imp id (fun h => h.imp (fun hle => le_trans hs1' hle) hlast_lift))
      have hsum' : s0 + s1 + s2 = x + t.sum + Rtot := by simpa only [List.sum_cons, Nat.add_assoc] using hsum
      have hdef' : (s0 - c0) + (s1 - c1) + (s2 - c2) ≤ x + t.sum + bud := by simpa only [List.sum_cons, Nat.add_assoc] using hdef
      have ht_cases : t.sum = 0 ∨ 2 ≤ t.sum := by
        cases t with
        | nil => exact Or.inl rfl
        | cons y s => have := ht_b y List.mem_cons_self; exact Or.inr (by simp only [List.sum_cons]; exact le_trans this.1 (Nat.le_add_right _ _))
      have h01_step : (Rtot + (M - 2) ≤ c0 + c1 + bud ∧ (t.sum = 0 → Rtot + (M - 1) ≤ c0 + c1 + bud ∨ 1 ≤ bud ∨ 1 ≤ s2 ∨ x + 1 ≤ M)) ∨
          (Rtot ≤ c0 + c1 + bud ∧ M - 2 ≤ s2 ∧ (t.sum = 0 → M - 1 ≤ s2 + bud ∨ x + 1 ≤ M)) ∨ s0 ≤ c0 ∨ s1 ≤ c1 := by
        rcases h01s with ⟨ha, hb⟩ | ⟨ha, _, _, hd, he⟩ | hc | hc
        · refine Or.inl ⟨ha, fun hz => ?_⟩
          rcases hb with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h.1))
          · exact Or.inr (Or.inr (Or.inr (hlast_nil h hz)))
        · refine Or.inr (Or.inl ⟨ha, hd, fun hz => ?_⟩)
          rcases hlast with h2m | hl
          · rcases he h2m with h | h; exact Or.inl h; exact Or.inr (hlast_nil h hz)
          · exact Or.inr (hlast_nil hl hz)
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr hc))
      have h02_step : (Rtot + (M - 2) ≤ c0 + c2 + bud ∧ (t.sum = 0 → Rtot + (M - 1) ≤ c0 + c2 + bud ∨ 1 ≤ bud ∨ 1 ≤ s1 ∨ x + 1 ≤ M)) ∨
          s0 ≤ c0 ∨ s2 ≤ c2 := by
        rcases h02s with h | h | h | h | h | h
        · exact Or.inl ⟨h02, fun _ => Or.inl h⟩
        · exact Or.inl ⟨h02, fun _ => Or.inr (Or.inl h)⟩
        · exact Or.inl ⟨h02, fun _ => Or.inr (Or.inr (Or.inl h.1))⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨h02, fun hz => Or.inr (Or.inr (Or.inr (hlast_nil h hz)))⟩
      have h12_step : (Rtot + (M - 2) ≤ c1 + c2 + bud ∧ (t.sum = 0 → Rtot + (M - 1) ≤ c1 + c2 + bud ∨ 1 ≤ bud ∨ 1 ≤ s0 ∨ x + 1 ≤ M)) ∨
          s1 ≤ c1 ∨ s2 ≤ c2 := by
        rcases h12s with h | h | h | h | h | h
        · exact Or.inl ⟨h12, fun _ => Or.inl h⟩
        · exact Or.inl ⟨h12, fun _ => Or.inr (Or.inl h)⟩
        · exact Or.inl ⟨h12, fun _ => Or.inr (Or.inr (Or.inl h.1))⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨h12, fun hz => Or.inr (Or.inr (Or.inr (hlast_nil h hz)))⟩
      have h01s_lift : ∀ s0' s1', s0' ≤ s0 → s1' ≤ s1 →
          (Rtot + (M - 2) ≤ c0 + c1 + bud ∧
            (Rtot + (M - 1) ≤ c0 + c1 + bud ∨ 1 ≤ bud ∨ (1 ≤ s2 ∧ M ≤ c2) ∨ ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M)) ∨
          (Rtot ≤ c0 + c1 + bud ∧ 2 * M - 3 ≤ c2 ∧ (2 * M ≤ Rtot + 2 → 2 * M - 2 ≤ c2 + bud) ∧
            M - 2 ≤ s2 ∧ (2 * M ≤ Rtot + 2 → M - 1 ≤ s2 + bud ∨ ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M)) ∨
          s0' ≤ c0 ∨ s1' ≤ c1 := fun s0' s1' h0l h1l => by
        rcases h01s with ⟨ha, hb⟩ | ⟨ha, hb, hc, hd, he⟩ | h | h
        · exact Or.inl ⟨ha, hb.imp id (fun h => h.imp id (fun h => h.imp id hlast_lift))⟩
        · exact Or.inr (Or.inl ⟨ha, hb, hc, hd, fun h2m => (he h2m).imp id hlast_lift⟩)
        · exact Or.inr (Or.inr (Or.inl (le_trans h0l h)))
        · exact Or.inr (Or.inr (Or.inr (le_trans h1l h)))
      by_cases hmax0 : c0 < s0 ∧ s1 - c1 ≤ s0 - c0 ∧ s2 - c2 ≤ s0 - c0
      · have hx0 : x ≤ s0 := (by intros; omega : ∀ M c s x, M - 1 ≤ c → c < s → x ≤ M → x ≤ s) M c0 s0 x hc0 hmax0.1 hx.2
        have hdef_next : ((s0 - x) - c0) + (s1 - c1) + (s2 - c2) ≤ t.sum + bud := by
          by_cases h0' : c0 < s0 - x
          · exact (by intros; omega : ∀ s0 c0 d1 d2 x ts b, s0 - c0 + d1 + d2 ≤ x + ts + b → c0 < s0 - x → s0 - x - c0 + d1 + d2 ≤ ts + b)
              s0 c0 (s1 - c1) (s2 - c2) x t.sum bud hdef' h0'
          · have hst := pack3_cap_step hM3 hx.2 hx0 hmax0.1 hmax0.2.1 hmax0.2.2 hsum' ht_cases
              (fun _ _ => (by intros; omega : ∀ r m c1 c2 b, 3 ≤ m → r + (m - 2) ≤ c1 + c2 + b → r ≤ c1 + c2 + b) Rtot M c1 c2 bud hM3 h12)
              (by rcases h01_step with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact absurd h (not_le_of_gt hmax0.1); exact Or.inr (Or.inr h))
              (by rcases h02_step with h | h | h; exact Or.inl h; exact absurd h (not_le_of_gt hmax0.1); exact Or.inr (Or.inr h))
            exact (by intros; omega : ∀ a b c1 c2 d e, ¬ b < a → c1 + c2 ≤ d + e → a - b + c1 + c2 ≤ d + e) (s0 - x) c0 (s1 - c1) (s2 - c2) t.sum bud h0' hst
        have ht_02s' : Rtot + (M - 1) ≤ c0 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s1 ∧ (M ≤ c1 ∨ s1 ≤ c1)) ∨ s0 - x ≤ c0 ∨ s2 ≤ c2 ∨
            ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
          h02s.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp (fun h => le_trans (Nat.sub_le _ _) h) (fun h => h.imp id hlast_lift))))
        have ht_12s' : Rtot + (M - 1) ≤ c1 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s0 - x ∧ M ≤ c0) ∨ s1 ≤ c1 ∨ s2 ≤ c2 ∨
            ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
          h12s.imp id (fun h => h.imp id (fun h => h.imp (fun ⟨_, hMc0⟩ => ⟨(by intros; omega : ∀ M c s x, M ≤ c → c < s → x ≤ M → 1 ≤ s - x) M c0 s0 x hMc0 hmax0.1 hx.2, hMc0⟩) (fun h => h.imp id (fun h => h.imp id hlast_lift))))
        have hsum_next : (s0 - x) + s1 + s2 = t.sum + Rtot :=
          (by intros; omega : ∀ s0 s1 s2 x ts r, x ≤ s0 → s0 + s1 + s2 = x + ts + r → s0 - x + s1 + s2 = ts + r) s0 s1 s2 x t.sum Rtot hx0 hsum'
        rcases ih (s0 - x) s1 s2 ht_b ht_last (ht_1ex_of s1 le_rfl) (h01s_lift (s0 - x) s1 (Nat.sub_le _ _) le_rfl) ht_02s' ht_12s'
            hsum_next hdef_next with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hd'⟩
        refine ⟨x :: B0, B1, B2, ?_, by simp only [List.sum_cons]; exact (by intros; omega : ∀ x b s, x ≤ s → b ≤ s - x → x + b ≤ s) x B0.sum s0 hx0 hb0,
          hb1, hb2, by simp only [List.sum_cons]; exact (by intros; omega : ∀ s x b c d1 d2 e, s - x - b - c + d1 + d2 ≤ e → s - (x + b) - c + d1 + d2 ≤ e) s0 x B0.sum c0 (s1 - B1.sum - c1) (s2 - B2.sum - c2) bud hd'⟩
        simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
      · by_cases hmax2 : c2 < s2 ∧ s0 - c0 ≤ s2 - c2 ∧ s1 - c1 ≤ s2 - c2
        · have hx2 : x ≤ s2 := (by intros; omega : ∀ M c s x, M - 1 ≤ c → c < s → x ≤ M → x ≤ s) M c2 s2 x hc2 hmax2.1 hx.2
          have hdef_next : (s0 - c0) + (s1 - c1) + ((s2 - x) - c2) ≤ t.sum + bud := by
            by_cases h2' : c2 < s2 - x
            · exact (by intros; omega : ∀ d0 d1 s2 c2 x ts b, d0 + d1 + (s2 - c2) ≤ x + ts + b → c2 < s2 - x → d0 + d1 + (s2 - x - c2) ≤ ts + b)
                (s0 - c0) (s1 - c1) s2 c2 x t.sum bud hdef' h2'
            · have hst := pack3_cap_step hM3 hx.2 hx2 hmax2.1 hmax2.2.1 hmax2.2.2
                ((by intros; omega : ∀ a b c r, a + b + c = r → c + a + b = r) s0 s1 s2 _ hsum') ht_cases
                (fun h0 h1 => by
                  rcases h01_step with ⟨h, _⟩ | ⟨h, _, _⟩ | h | h
                  · exact (by intros; omega : ∀ r m c0 c1 b, 3 ≤ m → r + (m - 2) ≤ c0 + c1 + b → r ≤ c0 + c1 + b) Rtot M c0 c1 bud hM3 h
                  · exact h
                  · exact absurd h (not_le_of_gt h0)
                  · exact absurd h (not_le_of_gt h1))
                (by rcases h02_step with ⟨ha, hb⟩ | h | h
                    · exact Or.inl ⟨(by rw [Nat.add_comm c2 c0]; exact ha), fun hz => (hb hz).imp (fun h => by rw [Nat.add_comm c2 c0]; exact h) id⟩
                    · exact Or.inr (Or.inr h)
                    · exact absurd h (not_le_of_gt hmax2.1))
                (by rcases h12_step with ⟨ha, hb⟩ | h | h
                    · exact Or.inl ⟨(by rw [Nat.add_comm c2 c1]; exact ha), fun hz => (hb hz).imp (fun h => by rw [Nat.add_comm c2 c1]; exact h) id⟩
                    · exact Or.inr (Or.inr h)
                    · exact absurd h (not_le_of_gt hmax2.1))
              exact (by intros; omega : ∀ a b c d e, ¬ b < a → c ≤ d + e → c + (a - b) ≤ d + e) (s2 - x) c2 ((s0 - c0) + (s1 - c1)) t.sum bud h2' hst
          have ht_01s' : (Rtot + (M - 2) ≤ c0 + c1 + bud ∧
              (Rtot + (M - 1) ≤ c0 + c1 + bud ∨ 1 ≤ bud ∨ (1 ≤ s2 - x ∧ M ≤ c2) ∨ ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M)) ∨
              (Rtot ≤ c0 + c1 + bud ∧ 2 * M - 3 ≤ c2 ∧ (2 * M ≤ Rtot + 2 → 2 * M - 2 ≤ c2 + bud) ∧
                M - 2 ≤ s2 - x ∧ (2 * M ≤ Rtot + 2 → M - 1 ≤ (s2 - x) + bud ∨ ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M)) ∨
              s0 ≤ c0 ∨ s1 ≤ c1 := by
            rcases h01s with ⟨ha, hb⟩ | ⟨ha, hb, hc, _, _⟩ | h | h
            · exact Or.inl ⟨ha, hb.imp id (fun h => h.imp id (fun h => h.imp (fun ⟨_, hMc2⟩ => ⟨(by intros; omega : ∀ M c s x, M ≤ c → c < s → x ≤ M → 1 ≤ s - x) M c2 s2 x hMc2 hmax2.1 hx.2, hMc2⟩) hlast_lift))⟩
            · exact Or.inr (Or.inl ⟨ha, hb, hc, (by intros; omega : ∀ M c s x, 3 ≤ M → 2 * M - 3 ≤ c → c < s → x ≤ M → M - 2 ≤ s - x) M c2 s2 x hM3 hb hmax2.1 hx.2,
                fun h2m => Or.inl ((by intros; omega : ∀ M c s x b, 3 ≤ M → 2 * M - 2 ≤ c + b → c < s → x ≤ M → M - 1 ≤ (s - x) + b) M c2 s2 x bud hM3 (hc h2m) hmax2.1 hx.2)⟩)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          have ht_02s' : Rtot + (M - 1) ≤ c0 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s1 ∧ (M ≤ c1 ∨ s1 ≤ c1)) ∨ s0 ≤ c0 ∨ s2 - x ≤ c2 ∨
              ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
            h02s.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp (fun h => le_trans (Nat.sub_le _ _) h) hlast_lift))))
          have ht_12s' : Rtot + (M - 1) ≤ c1 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s0 ∧ M ≤ c0) ∨ s1 ≤ c1 ∨ s2 - x ≤ c2 ∨
              ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
            h12s.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp (fun h => le_trans (Nat.sub_le _ _) h) hlast_lift))))
          have hsum_next : s0 + s1 + (s2 - x) = t.sum + Rtot :=
            (by intros; omega : ∀ s0 s1 s2 x ts r, x ≤ s2 → s0 + s1 + s2 = x + ts + r → s0 + s1 + (s2 - x) = ts + r) s0 s1 s2 x t.sum Rtot hx2 hsum'
          rcases ih s0 s1 (s2 - x) ht_b ht_last (ht_1ex_of s1 le_rfl) ht_01s' ht_02s' ht_12s' hsum_next hdef_next with
            ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hd'⟩
          refine ⟨B0, B1, x :: B2, ?_, hb0, hb1, by simp only [List.sum_cons]; exact (by intros; omega : ∀ x b s, x ≤ s → b ≤ s - x → x + b ≤ s) x B2.sum s2 hx2 hb2,
            by simp only [List.sum_cons]; exact (by intros; omega : ∀ d s x b c e, d + (s - x - b - c) ≤ e → d + (s - (x + b) - c) ≤ e) ((s0 - B0.sum - c0) + (s1 - B1.sum - c1)) s2 x B2.sum c2 bud hd'⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · have hmax1 : c1 < s1 ∧ s0 - c0 < s1 - c1 ∧ s2 - c2 < s1 - c1 :=
            (by intros; omega : ∀ s0 s1 s2 c0 c1 c2 b, ¬ (s0 - c0 + (s1 - c1) + (s2 - c2) ≤ b) →
              ¬ (c0 < s0 ∧ s1 - c1 ≤ s0 - c0 ∧ s2 - c2 ≤ s0 - c0) →
              ¬ (c2 < s2 ∧ s0 - c0 ≤ s2 - c2 ∧ s1 - c1 ≤ s2 - c2) →
              c1 < s1 ∧ s0 - c0 < s1 - c1 ∧ s2 - c2 < s1 - c1) s0 s1 s2 c0 c1 c2 bud hdone hmax0 hmax2
          by_cases hx1 : x ≤ s1
          · have hdef_next : (s0 - c0) + ((s1 - x) - c1) + (s2 - c2) ≤ t.sum + bud := by
              by_cases h1' : c1 < s1 - x
              · exact (by intros; omega : ∀ d0 s1 c1 d2 x ts b, d0 + (s1 - c1) + d2 ≤ x + ts + b → c1 < s1 - x → d0 + (s1 - x - c1) + d2 ≤ ts + b)
                  (s0 - c0) s1 c1 (s2 - c2) x t.sum bud hdef' h1'
              · have hst := pack3_cap_step hM3 hx.2 hx1 hmax1.1 (le_of_lt hmax1.2.1) (le_of_lt hmax1.2.2)
                  ((by intros; omega : ∀ a b c r, a + b + c = r → b + a + c = r) s0 s1 s2 _ hsum') ht_cases
                  (fun _ _ => (by intros; omega : ∀ r m c0 c2 b, 3 ≤ m → r + (m - 2) ≤ c0 + c2 + b → r ≤ c0 + c2 + b) Rtot M c0 c2 bud hM3 h02)
                  (by rcases h01_step with ⟨ha, hb⟩ | ⟨ha, hb, hc⟩ | h | h
                      · exact Or.inl ⟨(by rw [Nat.add_comm c1 c0]; exact ha), fun hz => (hb hz).imp (fun h => by rw [Nat.add_comm c1 c0]; exact h) id⟩
                      · exact Or.inr (Or.inl ⟨(by rw [Nat.add_comm c1 c0]; exact ha), hb, hc⟩)
                      · exact Or.inr (Or.inr h)
                      · exact absurd h (not_le_of_gt hmax1.1))
                  (by rcases h12_step with h | h | h; exact Or.inl h; exact absurd h (not_le_of_gt hmax1.1); exact Or.inr (Or.inr h))
                exact (by intros; omega : ∀ d0 a b d2 ts bu, ¬ b < a → d0 + d2 ≤ ts + bu → d0 + (a - b) + d2 ≤ ts + bu) (s0 - c0) (s1 - x) c1 (s2 - c2) t.sum bud h1' hst
            have ht_02s' : Rtot + (M - 1) ≤ c0 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s1 - x ∧ (M ≤ c1 ∨ s1 - x ≤ c1)) ∨ s0 ≤ c0 ∨ s2 ≤ c2 ∨
                ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
              h02s.imp id (fun h => h.imp id (fun h => h.imp (fun ⟨_, hMc1⟩ =>
                ⟨(by intros; omega : ∀ M c s x, (M ≤ c ∨ s ≤ c) → c < s → x ≤ M → 1 ≤ s - x) M c1 s1 x hMc1 hmax1.1 hx.2,
                 hMc1.imp id (fun h => le_trans (Nat.sub_le _ _) h)⟩) (fun h => h.imp id (fun h => h.imp id hlast_lift))))
            have ht_12s' : Rtot + (M - 1) ≤ c1 + c2 + bud ∨ 1 ≤ bud ∨ (1 ≤ s0 ∧ M ≤ c0) ∨ s1 - x ≤ c1 ∨ s2 ≤ c2 ∨
                ∀ hne : t ≠ [], t.getLast hne + 1 ≤ M :=
              h12s.imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp (fun h => le_trans (Nat.sub_le _ _) h) (fun h => h.imp id hlast_lift))))
            have hsum_next : s0 + (s1 - x) + s2 = t.sum + Rtot :=
              (by intros; omega : ∀ s0 s1 s2 x ts r, x ≤ s1 → s0 + s1 + s2 = x + ts + r → s0 + (s1 - x) + s2 = ts + r) s0 s1 s2 x t.sum Rtot hx1 hsum'
            rcases ih s0 (s1 - x) s2 ht_b ht_last (ht_1ex_of (s1 - x) (Nat.sub_le _ _)) (h01s_lift s0 (s1 - x) le_rfl (Nat.sub_le _ _)) ht_02s' ht_12s'
                hsum_next hdef_next with
              ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hd'⟩
            refine ⟨B0, x :: B1, B2, ?_, hb0, by simp only [List.sum_cons]; exact (by intros; omega : ∀ x b s, x ≤ s → b ≤ s - x → x + b ≤ s) x B1.sum s1 hx1 hb1, hb2,
              by simp only [List.sum_cons]; exact (by intros; omega : ∀ d0 s x b c d2 e, d0 + (s - x - b - c) + d2 ≤ e → d0 + (s - (x + b) - c) + d2 ≤ e) (s0 - B0.sum - c0) s1 x B1.sum c1 (s2 - B2.sum - c2) bud hd'⟩
            simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
          · have hts2 : 2 ≤ t.sum := by
              rcases ht_cases with hz | h2
              · rcases h1ex with h | h | h | hl
                · exact absurd h ((by intros; omega : ∀ M c s x, c < s → ¬ x ≤ s → x ≤ M → ¬ M - 1 ≤ c) M c1 s1 x hmax1.1 hx1 hx.2)
                · exact absurd h ((by intros; omega : ∀ M c1 s1 x s0 c0 s2 c2 b, M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M →
                    s0 - c0 < s1 - c1 → s2 - c2 < s1 - c1 → ¬ (s0 - c0 + (s1 - c1) + (s2 - c2) ≤ b) → ¬ 1 ≤ b) M c1 s1 x s0 c0 s2 c2 bud hc1 hmax1.1 hx1 hx.2 hmax1.2.1 hmax1.2.2 hdone)
                · exact absurd h (not_le_of_gt hmax1.1)
                · exact absurd (hlast_nil hl hz) ((by intros; omega : ∀ M c s x, M - 2 ≤ c → c < s → ¬ x ≤ s → ¬ x + 1 ≤ M) M c1 s1 x hc1 hmax1.1 hx1)
              · exact h2
            have hs0le : s0 ≤ c0 :=
              (by intros; omega : ∀ M c1 s1 x s0 c0, M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M → s0 - c0 < s1 - c1 → s0 ≤ c0) M c1 s1 x s0 c0 hc1 hmax1.1 hx1 hx.2 hmax1.2.1
            have hs2le : s2 ≤ c2 :=
              (by intros; omega : ∀ M c1 s1 x s2 c2, M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M → s2 - c2 < s1 - c1 → s2 ≤ c2) M c1 s1 x s2 c2 hc1 hmax1.1 hx1 hx.2 hmax1.2.2
            have hfit02 : x ≤ s0 ∨ x ≤ s2 := by
              rcases hR with h | h
              · exact (by intros; omega : ∀ M c1 s1 x s0 s2 ts r, 3 ≤ M → M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M →
                  2 ≤ ts → 2 * M ≤ r + 2 → s0 + s1 + s2 = x + ts + r → x ≤ s0 ∨ x ≤ s2) M c1 s1 x s0 s2 t.sum Rtot hM3 hc1 hmax1.1 hx1 hx.2 hts2 h hsum'
              · exact (by intros; omega : ∀ M c1 s1 x s0 s2 ts r, 3 ≤ M → M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M →
                  2 ≤ ts → 2 * M ≤ r + 3 → s0 + s1 + s2 = x + ts + r → x ≤ s0 ∨ x ≤ s2) M c1 s1 x s0 s2 t.sum Rtot hM3 hc1 hmax1.1 hx1 hx.2 hts2 h hsum'
            rcases hfit02 with hx0 | hx2
            · have hsum_next : (s0 - x) + s1 + s2 = t.sum + Rtot :=
                (by intros; omega : ∀ s0 s1 s2 x ts r, x ≤ s0 → s0 + s1 + s2 = x + ts + r → s0 - x + s1 + s2 = ts + r) s0 s1 s2 x t.sum Rtot hx0 hsum'
              have hdef_next : ((s0 - x) - c0) + (s1 - c1) + (s2 - c2) ≤ t.sum + bud :=
                (by intros; omega : ∀ M c1 s1 x s0 c0 s2 c2 ts b, M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M →
                  s0 ≤ c0 → s2 ≤ c2 → 2 ≤ ts → s0 - x - c0 + (s1 - c1) + (s2 - c2) ≤ ts + b) M c1 s1 x s0 c0 s2 c2 t.sum bud hc1 hmax1.1 hx1 hx.2 hs0le hs2le hts2
              rcases ih (s0 - x) s1 s2 ht_b ht_last (ht_1ex_of s1 le_rfl)
                  (Or.inr (Or.inr (Or.inl (le_trans (Nat.sub_le _ _) hs0le))))
                  (Or.inr (Or.inr (Or.inr (Or.inl (le_trans (Nat.sub_le _ _) hs0le)))))
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs2le)))))
                  hsum_next hdef_next with
                ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hd'⟩
              refine ⟨x :: B0, B1, B2, ?_, by simp only [List.sum_cons]; exact (by intros; omega : ∀ x b s, x ≤ s → b ≤ s - x → x + b ≤ s) x B0.sum s0 hx0 hb0,
                hb1, hb2, by simp only [List.sum_cons]; exact (by intros; omega : ∀ s x b c d1 d2 e, s - x - b - c + d1 + d2 ≤ e → s - (x + b) - c + d1 + d2 ≤ e) s0 x B0.sum c0 (s1 - B1.sum - c1) (s2 - B2.sum - c2) bud hd'⟩
              simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
            · have hsum_next : s0 + s1 + (s2 - x) = t.sum + Rtot :=
                (by intros; omega : ∀ s0 s1 s2 x ts r, x ≤ s2 → s0 + s1 + s2 = x + ts + r → s0 + s1 + (s2 - x) = ts + r) s0 s1 s2 x t.sum Rtot hx2 hsum'
              have hdef_next : (s0 - c0) + (s1 - c1) + ((s2 - x) - c2) ≤ t.sum + bud :=
                (by intros; omega : ∀ M c1 s1 x s0 c0 s2 c2 ts b, M - 2 ≤ c1 → c1 < s1 → ¬ x ≤ s1 → x ≤ M →
                  s0 ≤ c0 → s2 ≤ c2 → 2 ≤ ts → s0 - c0 + (s1 - c1) + (s2 - x - c2) ≤ ts + b) M c1 s1 x s0 c0 s2 c2 t.sum bud hc1 hmax1.1 hx1 hx.2 hs0le hs2le hts2
              rcases ih s0 s1 (s2 - x) ht_b ht_last (ht_1ex_of s1 le_rfl)
                  (Or.inr (Or.inr (Or.inl hs0le)))
                  (Or.inr (Or.inr (Or.inr (Or.inl hs0le))))
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (le_trans (Nat.sub_le _ _) hs2le))))))
                  hsum_next hdef_next with
                ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hd'⟩
              refine ⟨B0, B1, x :: B2, ?_, hb0, hb1, by simp only [List.sum_cons]; exact (by intros; omega : ∀ x b s, x ≤ s → b ≤ s - x → x + b ≤ s) x B2.sum s2 hx2 hb2,
                by simp only [List.sum_cons]; exact (by intros; omega : ∀ d s x b c e, d + (s - x - b - c) ≤ e → d + (s - (x + b) - c) ≤ e) ((s0 - B0.sum - c0) + (s1 - B1.sum - c1)) s2 x B2.sum c2 bud hd'⟩
              simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel

private lemma branch4a_m2_r1 {d a1 a2 a3 W1 W2 C1 C2 n1b n1c N : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hW1 : 3 ≤ W1) (hW2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hN : 1 ≤ N) (hR1 : (C1 - 3) + (C2 - 2) + n1c = 1)
    (hRW : (W1 - 3) + (W2 - 2) = N + n1c)
    (hn1b : n1b = N + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + 2 * N + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ (Multiset.replicate N 2 + Multiset.replicate n1c 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_to : b = W1 ::ₘ (([W2] : List ℕ) : Multiset ℕ) + Multiset.replicate n1b 1 := by
    rw [hb_eq]; simp only [Multiset.coe_singleton, mcons_eq_add]; abel
  have hc_to : c = C1 ::ₘ ((([C2] : List ℕ) : Multiset ℕ) + ((List.replicate N 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1) := by
    rw [hc_eq]; simp only [Multiset.coe_singleton, Multiset.coe_replicate, mcons_eq_add]; abel
  have hrep_ge2 : ∀ m, ∀ x ∈ List.replicate m 2, 2 ≤ x := fun m x hx => by rw [(List.mem_replicate.mp hx).2]
  have hrep_sum : ∀ m, (List.replicate m 2).sum = 2 * m := fun m => by simp [Nat.mul_comm]
  have hrep_len : ∀ m, (List.replicate m 2).length = m := fun m => List.length_replicate
  have h2odd : (a1 - 2) % 2 + (a2 - 2) % 2 + (a3 - 2) % 2 = 2 := by
    by_contra hne
    have hall : a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0 := by omega
    have h2dvd : 2 ∣ Nat.gcd a1 (Nat.gcd a2 a3) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hall.1)
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hall.2.1) (Nat.dvd_of_mod_eq_zero hall.2.2))
    rw [hgcd_a] at h2dvd; have := Nat.le_of_dvd (by decide) h2dvd; omega
  have hpar_pick : ∃ at0 at1 at2 : ℕ, a = {at0, at1, at2} ∧ at0 + at1 + at2 = d ∧
      2 ≤ at0 ∧ 2 ≤ at1 ∧ 2 ≤ at2 ∧ at0 ≤ at2 ∧
      (at0 - 1) % 2 = 0 ∧ (at1 - 2) % 2 + (at2 - 2) % 2 = 1 := by
    by_cases ho1 : a1 % 2 = 1
    · exact ⟨a1, a2, a3, ha_eq, hsum, ha1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨a2, a1, a3, by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
        by omega, by omega, ha1, by omega, h23, by omega, by omega⟩
  rcases hpar_pick with ⟨at0, at1, at2, ha', hd', hat0, hat1, hat2, h02, he0, h12o⟩
  obtain ⟨c0, hc0⟩ : ∃ v, v = (at0 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = (at1 - 2) / 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, v = (at2 - 2) / 2 := ⟨_, rfl⟩
  have hcs : c0 + c1 + c2 = N := by omega
  by_cases hK0_ok : (W2 - 2) + c0 ≤ N + n1c
  · refine thetaOpp_exec (K := 2) (f0 := 1) (f1 := 2) (f2 := 2)
      (wb := [W2]) (cb := [C2]) (items := List.replicate N 2)
      (B0 := List.replicate c0 2) (B1 := List.replicate c1 2) (B2 := List.replicate c2 2)
      ha' hb_to hc_to hd'
      le_rfl hW1 hC1 rfl (List.pairwise_singleton _ _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW2)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW12)
      rfl (List.pairwise_singleton _ _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hC2)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hC12)
      (hrep_ge2 N)
      (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_len]; exact hRW)
      (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum, hrep_len]; omega)
      (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum]; omega)
      le_rfl (by decide) (by decide) ⟨by omega, by decide⟩ ⟨hat1, le_rfl⟩ ⟨hat2, le_rfl⟩ rfl (Or.inl rfl)
      (by simp only [Multiset.coe_replicate, ← Multiset.replicate_add, hcs])
      (by rw [hrep_sum]; omega) (by rw [hrep_sum]; omega) (by rw [hrep_sum]; omega)
      (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_len]; exact hK0_ok)
      (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add, hrep_len]; omega)
      (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum]; omega)
      (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _)
      (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum, hrep_len]; omega)
      (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add]; exact Nat.zero_le _)
  · have hW2_3 : 3 ≤ W2 := by omega
    have hpick_ts : ∃ u0 u1 u2 : ℕ, a = {u0, u1, u2} ∧ u0 + u1 + u2 = d ∧
        2 ≤ u0 ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧ (u0 - 2) % 2 = 0 ∧ (u1 - 2) % 2 = 1 ∧ (u2 - 2) % 2 = 1 := by
      by_cases h1e : a1 % 2 = 0
      · exact ⟨a1, a2, a3, ha_eq, hsum, ha1, by omega, by omega, by omega, by omega, by omega⟩
      · by_cases h2e : a2 % 2 = 0
        · exact ⟨a2, a1, a3, by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
            by omega, by omega, ha1, by omega, by omega, by omega, by omega⟩
        · exact ⟨a3, a1, a2, by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
            by omega, by omega, ha1, by omega, by omega, by omega, by omega⟩
    rcases hpick_ts with ⟨u0, u1, u2, ha'', hd'', hu0, hu1, hu2, he0', ho1', ho2'⟩
    obtain ⟨k0, hk0⟩ : ∃ v, v = (u0 - 2) / 2 := ⟨_, rfl⟩
    obtain ⟨k1, hk1⟩ : ∃ v, v = (u1 - 2) / 2 := ⟨_, rfl⟩
    obtain ⟨k2, hk2⟩ : ∃ v, v = (u2 - 2) / 2 := ⟨_, rfl⟩
    have hks : k0 + k1 + k2 = N - 1 := by omega
    have hc_ts : c = (2 : ℕ) ::ₘ C2 ::ₘ C1 ::ₘ
        (((List.replicate k0 2 : List ℕ) : Multiset ℕ) + ((List.replicate k1 2 : List ℕ) : Multiset ℕ) +
          ((List.replicate k2 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1) := by
      rw [hc_eq]; simp only [Multiset.coe_replicate, ← Multiset.replicate_add, hks]
      have hrep : (2 : ℕ) ::ₘ Multiset.replicate (N - 1) 2 = Multiset.replicate N 2 := by
        rw [← Multiset.replicate_succ]; congr 1; omega
      simp only [mcons_eq_add] at hrep ⊢
      calc {C1} + ({C2} + (Multiset.replicate N 2 + Multiset.replicate n1c 1))
          = {C1} + ({C2} + (({2} + Multiset.replicate (N - 1) 2) + Multiset.replicate n1c 1)) := by rw [← hrep]
        _ = {2} + ({C2} + ({C1} + (Multiset.replicate (N - 1) 2 + Multiset.replicate n1c 1))) := by abel
    exact branch4a_ts2_realize ha'' hb_eq hc_ts hd'' hW1 hW2_3 le_rfl hC2 (by omega) hu0 hu1 hu2
      (hrep_ge2 k0) (hrep_ge2 k1) (hrep_ge2 k2)
      (by rw [hrep_sum]; omega) (by rw [hrep_sum]; omega) (by rw [hrep_sum]; omega)
      (by rw [hrep_len, hrep_len, hrep_len]; omega)
      (by rw [hrep_sum, hrep_sum, hrep_sum, hrep_len, hrep_len, hrep_len]; omega)
      (by rw [hrep_sum, hrep_sum, hrep_sum]; omega)
      (by rw [hrep_sum, hrep_sum, hrep_sum]; clear hb_to hc_to ha_eq hb_eq hc_eq ha'' hc_ts hrep_ge2 hrep_sum hrep_len; omega)

private lemma branch4a_m2_r0_3odd {d a1 a2 a3 W1 W2 C1 C2 n1b n1c N : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hW1 : 3 ≤ W1) (hW2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1_3 : C1 = 3) (hC2_2 : C2 = 2) (hn1c0 : n1c = 0)
    (hN2 : 2 ≤ N)
    (hRW : (W1 - 3) + (W2 - 2) = N + n1c)
    (hn1b : n1b = N + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + 2 * N + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ (Multiset.replicate N 2 + Multiset.replicate n1c 1))
    (h3odd : a1 % 2 = 1 ∧ a2 % 2 = 1 ∧ a3 % 2 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hrep_ge2 : ∀ m, ∀ x ∈ List.replicate m 2, 2 ≤ x := fun m x hx => by rw [(List.mem_replicate.mp hx).2]
  have hrep_sum : ∀ m, (List.replicate m 2).sum = 2 * m := fun m => by simp [Nat.mul_comm]
  have hrep_len : ∀ m, (List.replicate m 2).length = m := fun m => List.length_replicate
  by_cases hd11 : a1 = 3 ∧ a2 = 3 ∧ a3 = 5 ∧ W1 = 4 ∧ W2 = 4
  · rcases hd11 with ⟨h1, h2, h3, h4, h5⟩
    have hc_d : c = (3 : ℕ) ::ₘ Multiset.replicate (n1b + 1) 2 := by
      rw [hc_eq, hC1_3, hC2_2, hn1c0]; simp only [Multiset.replicate_zero, add_zero]
      have : (2 : ℕ) ::ₘ Multiset.replicate N 2 = Multiset.replicate (n1b + 1) 2 := by
        rw [← Multiset.replicate_succ]; congr 1; omega
      rw [this]
    exact branch4a_dumb_leaf ha_eq hb_eq hc_d hsum (by omega) h1 h2 h3 h4 h5 (by omega)
  · have hW1_4 : 4 ≤ W1 := by clear hd11; omega
    have ha1_3 : 3 ≤ a1 := by clear hd11; omega
    have hN3 : 3 ≤ N := by
      by_contra hlt
      have : a1 = 3 ∧ a2 = 3 ∧ a3 = 3 := by clear hd11; omega
      rw [this.1, this.2.1, this.2.2] at hgcd_a; simp at hgcd_a
    have hc1_ok : (a1 - 1) / 2 ≤ W1 - 4 := by
      by_contra hbad
      have hnot_eq : ¬ (a1 = a2 ∧ a2 = a3) := by
        rintro ⟨h1, h2⟩; rw [← h2, ← h1, Nat.gcd_self, Nat.gcd_self] at hgcd_a; omega
      clear ha_eq hb_eq hc_eq hrep_ge2 hrep_sum hrep_len hgcd_a
      have hW1_le : W1 ≤ 5 := by clear hd11 hnot_eq; omega
      have hW1_eq : W1 = 4 := by
        by_contra hne
        have hW15 : W1 = 5 := by clear hd11 hnot_eq; omega
        have h1 : a1 = 5 := by clear hd11 hnot_eq; omega
        have h2 : a2 = 5 := by clear hd11 hnot_eq; omega
        have h3 : a3 = 5 := by clear hd11 hnot_eq; omega
        exact hnot_eq ⟨h1.trans h2.symm, h2.trans h3.symm⟩
      have hW2_eq : W2 = 4 := by clear hd11 hnot_eq; omega
      have hN_eq : N = 3 := by clear hd11 hnot_eq; omega
      have ha1_eq : a1 = 3 := by clear hd11 hnot_eq; omega
      have ha2_eq : a2 = 3 := by clear hd11 hnot_eq; omega
      have ha3_eq : a3 = 5 := by clear hd11 hnot_eq; omega
      exact hd11 ⟨ha1_eq, ha2_eq, ha3_eq, hW1_eq, hW2_eq⟩
    clear hd11
    obtain ⟨k0, hk0⟩ : ∃ v, v = (a2 - 3) / 2 := ⟨_, rfl⟩
    obtain ⟨k1, hk1⟩ : ∃ v, v = (a1 - 1) / 2 := ⟨_, rfl⟩
    obtain ⟨k2, hk2⟩ : ∃ v, v = (a3 - 3) / 2 := ⟨_, rfl⟩
    have hks : k0 + k1 + k2 = N - 1 := by clear ha_eq hb_eq hc_eq hrep_ge2 hrep_sum hrep_len; omega
    have hc_f8 : c = (3 : ℕ) ::ₘ (2 : ℕ) ::ₘ (2 : ℕ) ::ₘ
        (((List.replicate k0 2 : List ℕ) : Multiset ℕ) + ((List.replicate k1 2 : List ℕ) : Multiset ℕ) +
          ((List.replicate k2 2 : List ℕ) : Multiset ℕ) + Multiset.replicate 0 1) := by
      rw [hc_eq, hC1_3, hC2_2, hn1c0]
      simp only [Multiset.coe_replicate, Multiset.replicate_zero, add_zero, ← Multiset.replicate_add, hks]
      have hrep : (2 : ℕ) ::ₘ Multiset.replicate (N - 1) 2 = Multiset.replicate N 2 := by
        rw [← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    exact branch4a_fig8_realize (at0 := a2) (at1 := a1) (at2 := a3)
      (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
      hb_eq hc_f8 (by clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      hW1_4 hW2 (by decide) le_rfl le_rfl
      (by clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (hrep_ge2 k0) (hrep_ge2 k1) (hrep_ge2 k2)
      (by rw [hrep_sum]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_sum]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_sum]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_len, hrep_len, hrep_len]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_sum, hrep_sum, hrep_sum, hrep_len, hrep_len, hrep_len]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_sum, hrep_sum, hrep_sum]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_sum, hrep_sum]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (by rw [hrep_sum, hrep_len]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega)
      (Or.inl (by rw [hrep_len]; clear ha_eq hb_eq hc_eq hc_f8 hrep_ge2 hrep_sum hrep_len; omega))

private lemma branch4a_m2_r0 {d a1 a2 a3 W1 W2 C1 C2 n1b n1c N : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hW1 : 3 ≤ W1) (hW2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1_3 : C1 = 3) (hC2_2 : C2 = 2) (hn1c0 : n1c = 0)
    (hN2 : 2 ≤ N)
    (hRW : (W1 - 3) + (W2 - 2) = N + n1c)
    (hn1b : n1b = N + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + 2 * N + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ (Multiset.replicate N 2 + Multiset.replicate n1c 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h3odd : a1 % 2 = 1 ∧ a2 % 2 = 1 ∧ a3 % 2 = 1
  · exact branch4a_m2_r0_3odd ha1 h12 h23 hsum ha_eq hgcd_a hW1 hW2 hW12 hC1_3 hC2_2 hn1c0 hN2 hRW hn1b hd_c hb_eq hc_eq h3odd
  · have hb_to : b = W1 ::ₘ (([W2] : List ℕ) : Multiset ℕ) + Multiset.replicate n1b 1 := by
      rw [hb_eq]; simp only [Multiset.coe_singleton, mcons_eq_add]; abel
    have hc_to : c = C1 ::ₘ ((([C2] : List ℕ) : Multiset ℕ) + ((List.replicate N 2 : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1) := by
      rw [hc_eq]; simp only [Multiset.coe_singleton, Multiset.coe_replicate, mcons_eq_add]; abel
    have hrep_ge2 : ∀ m, ∀ x ∈ List.replicate m 2, 2 ≤ x := fun m x hx => by rw [(List.mem_replicate.mp hx).2]
    have hrep_sum : ∀ m, (List.replicate m 2).sum = 2 * m := fun m => by simp [Nat.mul_comm]
    have hrep_len : ∀ m, (List.replicate m 2).length = m := fun m => List.length_replicate
    have h1odd : ∃ u0 u1 u2 : ℕ, a = {u0, u1, u2} ∧ u0 + u1 + u2 = d ∧
        2 ≤ u0 ∧ 2 ≤ u1 ∧ 2 ≤ u2 ∧ u0 % 2 = 1 ∧ u1 % 2 = 0 ∧ u2 % 2 = 0 := by
      by_cases h1 : a1 % 2 = 1
      · exact ⟨a1, a2, a3, ha_eq, hsum, ha1, by omega, by omega, h1, by omega, by omega⟩
      · by_cases h2 : a2 % 2 = 1
        · exact ⟨a2, a1, a3, by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
            by omega, by omega, ha1, by omega, h2, by omega, by omega⟩
        · exact ⟨a3, a1, a2, by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
            by omega, by omega, ha1, by omega, by omega, by omega, by omega⟩
    rcases h1odd with ⟨u0, u1, u2, ha', hd', hu0, hu1, hu2, ho0, he1, he2⟩
    by_cases hW2_2 : W2 = 2
    · refine thetaOpp_exec (K := 2) (f0 := 1) (f1 := 2) (f2 := 2)
        (wb := [W2]) (cb := [C2]) (items := List.replicate N 2)
        (B0 := List.replicate ((u0 - 1) / 2) 2) (B1 := List.replicate ((u1 - 2) / 2) 2) (B2 := List.replicate ((u2 - 2) / 2) 2)
        ha' hb_to hc_to hd'
        le_rfl hW1 (by omega) rfl (List.pairwise_singleton _ _)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW2)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW12)
        rfl (List.pairwise_singleton _ _)
        (fun x hx => by rw [List.mem_singleton.mp hx]; omega)
        (fun x hx => by rw [List.mem_singleton.mp hx]; omega)
        (hrep_ge2 N)
        (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_len]; exact hRW)
        (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum, hrep_len]; omega)
        (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum]; omega)
        le_rfl (by decide) (by decide) ⟨by omega, by decide⟩ ⟨hu1, le_rfl⟩ ⟨hu2, le_rfl⟩ rfl (Or.inl rfl)
        (by simp only [Multiset.coe_replicate, ← Multiset.replicate_add]; congr 1; omega)
        (by rw [hrep_sum]; omega) (by rw [hrep_sum]; omega) (by rw [hrep_sum]; omega)
        (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_len]; omega)
        (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add, hrep_len]; omega)
        (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum]; omega)
        (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _)
        (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrep_sum, hrep_len]; omega)
        (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add]; exact Nat.zero_le _)
    · have hW2_3 : 3 ≤ W2 := by omega
      obtain ⟨k0, hk0⟩ : ∃ v, v = (u1 - 2) / 2 := ⟨_, rfl⟩
      obtain ⟨k1, hk1⟩ : ∃ v, v = (u2 - 2) / 2 := ⟨_, rfl⟩
      obtain ⟨k2, hk2⟩ : ∃ v, v = (u0 - 3) / 2 := ⟨_, rfl⟩
      have hks : k0 + k1 + k2 = N - 1 := by omega
      have hc_ts : c = (2 : ℕ) ::ₘ (2 : ℕ) ::ₘ (3 : ℕ) ::ₘ
          (((List.replicate k0 2 : List ℕ) : Multiset ℕ) + ((List.replicate k1 2 : List ℕ) : Multiset ℕ) +
            ((List.replicate k2 2 : List ℕ) : Multiset ℕ) + Multiset.replicate 0 1) := by
        rw [hc_eq, hC1_3, hC2_2, hn1c0]
        simp only [Multiset.coe_replicate, Multiset.replicate_zero, add_zero, ← Multiset.replicate_add, hks]
        have hrep : (2 : ℕ) ::ₘ Multiset.replicate (N - 1) 2 = Multiset.replicate N 2 := by
          rw [← Multiset.replicate_succ]; congr 1; omega
        simp only [mcons_eq_add] at hrep ⊢
        calc {3} + ({2} + Multiset.replicate N 2)
            = {3} + ({2} + ({2} + Multiset.replicate (N - 1) 2)) := by rw [← hrep]
          _ = {2} + ({2} + ({3} + Multiset.replicate (N - 1) 2)) := by abel
      exact branch4a_ts2_realize (at0 := u1) (at1 := u2) (at2 := u0)
        (by rw [ha']; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
        hb_eq hc_ts (by clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        hW1 hW2_3 le_rfl le_rfl (by decide) hu1 hu2 hu0
        (hrep_ge2 k0) (hrep_ge2 k1) (hrep_ge2 k2)
        (by rw [hrep_sum]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        (by rw [hrep_sum]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        (by rw [hrep_sum]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        (by rw [hrep_len, hrep_len, hrep_len]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        (by rw [hrep_sum, hrep_sum, hrep_sum, hrep_len, hrep_len, hrep_len]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        (by rw [hrep_sum, hrep_sum, hrep_sum]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)
        (by rw [hrep_sum, hrep_sum, hrep_sum]; clear hb_to hc_to ha_eq hb_eq hc_eq ha' hc_ts hrep_ge2 hrep_sum hrep_len; omega)

private lemma branch4a_m2 {d a1 a2 a3 W1 W2 C1 C2 n1b n1c N : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hW1 : 3 ≤ W1) (hW2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hN : 1 ≤ N) (hR_le1 : (C1 - 3) + (C2 - 2) + n1c ≤ 1)
    (hRW : (W1 - 3) + (W2 - 2) = N + n1c)
    (hn1b : n1b = N + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + 2 * N + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ (Multiset.replicate N 2 + Multiset.replicate n1c 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hR1 : (C1 - 3) + (C2 - 2) + n1c = 1
  · exact branch4a_m2_r1 ha1 h12 h23 hsum ha_eq hgcd_a hW1 hW2 hW12 hC1 hC2 hC12 hN hR1 hRW hn1b hd_c hb_eq hc_eq
  · exact branch4a_m2_r0 hd8 ha1 h12 h23 hsum ha_eq hgcd_a hW1 hW2 hW12
      (by omega) (by omega) (by omega) (by omega) hRW hn1b hd_c hb_eq hc_eq

private lemma branch4a_mge3_fig8_peel {d a1 a2 a3 C1 C2 M n1c c0 c1 c2 RBc : ℕ}
    {tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (hM3 : 3 ≤ M)
    (ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M)
    (hd_c : 5 + M + tail.sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hRBc : RBc = (C1 - 2) + (C2 - 2) + (M - 2))
    (hc0 : c0 = (C2 - 2) + (M - 2)) (hc1 : c1 = C1 - 2) (hc2 : c2 = RBc)
    (hC1M : C1 = M) (hC2M : C2 = M) (ha1M : a1 = M) (hn0 : n1c = 0)
    (hne : tail ≠ []) (hylt : tail.getLast hne + 1 ≤ M) :
    ∃ B0 B1 B2 : List ℕ,
      (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (tail : Multiset ℕ) ∧
      B0.sum ≤ a2 - 2 ∧ B1.sum ≤ a1 - 1 ∧ B2.sum ≤ a3 - 3 ∧
      (((a2 - 2) - B0.sum) - c0) + (((a1 - 1) - B1.sum) - c1) ≤ n1c := by
  obtain ⟨y, hy_def⟩ : ∃ v, v = tail.getLast hne := ⟨_, rfl⟩
  obtain ⟨t', ht'_def⟩ : ∃ v, v = tail.dropLast := ⟨_, rfl⟩
  have ht_sp : tail = t' ++ [y] := by rw [ht'_def, hy_def]; exact (List.dropLast_append_getLast hne).symm
  have hy_b : 2 ≤ y ∧ y ≤ M := by rw [hy_def]; exact ht_b _ (List.getLast_mem hne)
  have hy_lt : y + 1 ≤ M := hy_def ▸ hylt
  have ht'_b : ∀ z ∈ t', 2 ≤ z ∧ z ≤ M := fun z hz => ht_b z (by rw [ht_sp]; exact List.mem_append_left _ hz)
  have ht'_sum : t'.sum + y = tail.sum := by conv_rhs => rw [ht_sp]; simp only [List.sum_append, List.sum_singleton]
  clear hy_def ht'_def hne hylt
  subst C1 C2 a1 n1c
  by_cases hM4 : 4 ≤ M
  · have hsum_p : (a2 - 2) + (M - 1 - y) + (a3 - 3) = t'.sum + RBc := by
      clear ht_b ht'_b ht_sp; omega
    have hdef' : ((a2 - 2) - c0) + ((M - 1 - y) - c1) + ((a3 - 3) - c2) ≤ t'.sum + 0 :=
      (by intros; omega : ∀ x y' z c0 c1 c2 ts rb, x + y' + z = ts + rb → rb = c0 + c1 → c2 = rb →
        y' ≤ c1 → c1 ≤ y' + z → (x - c0) + (y' - c1) + (z - c2) ≤ ts + 0)
        (a2 - 2) (M - 1 - y) (a3 - 3) c0 c1 c2 t'.sum RBc hsum_p
        (by clear ht_b ht'_b ht_sp hsum_p; omega) hc2
        (by clear ht_b ht'_b ht_sp hsum_p; omega) (by clear ht_b ht'_b ht_sp hsum_p; omega)
    rcases pack3_cap_drain (Rtot := RBc) (M := M) (c0 := c0) (c1 := c1) (c2 := c2) (bud := 0)
        hM3 (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega) (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega)
        (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega) (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega)
        (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega) (Or.inl (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega))
        t' (a2 - 2) (M - 1 - y) (a3 - 3) ht'_b (Or.inl (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega))
        (Or.inr (Or.inr (Or.inl (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega))))
        (Or.inr (Or.inr (Or.inr (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega))))
        (Or.inl (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega))
        (Or.inr (Or.inr (Or.inr (Or.inl (by clear ht_b ht'_b ht_sp hsum_p hdef'; omega)))))
        hsum_p hdef' with
      ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hcap⟩
    refine ⟨B0, y :: B1, B2, ?_, hb0, by simp only [List.sum_cons]; clear ht_b ht'_b ht_sp hsum_p hdef' hperm; omega, hb2,
      by simp only [List.sum_cons] at hcap ⊢; clear ht_b ht'_b ht_sp hsum_p hdef' hperm; omega⟩
    rw [ht_sp, ← Multiset.coe_add, ← hperm]; simp only [mcoe_cons, Multiset.coe_singleton, mcons_eq_add]; abel
  · have hM3' : M = 3 := by clear ht_b ht'_b ht_sp; omega
    have hy2 : y = 2 := by clear ht_b ht'_b ht_sp; omega
    have h2bin : ∀ (L : List ℕ) (u0 u2 : ℕ), (∀ z ∈ L, 2 ≤ z ∧ z ≤ 3) → u0 + u2 = L.sum + 3 →
        (1 ≤ u2 ∨ u0 ≤ 2) →
        ∃ A0 A2 : List ℕ, (A0 : Multiset ℕ) + (A2 : Multiset ℕ) = (L : Multiset ℕ) ∧
          A0.sum ≤ u0 ∧ A2.sum ≤ u2 ∧ u0 - A0.sum ≤ 2 := by
      intro L
      induction L with
      | nil =>
        intro u0 u2 _ hs hu
        simp only [List.sum_nil, zero_add] at hs
        exact ⟨[], [], by simp, Nat.zero_le _, Nat.zero_le _,
          by simp only [List.sum_nil, Nat.sub_zero]; exact (by intros; omega : ∀ a b, a + b = 3 → (1 ≤ b ∨ a ≤ 2) → a ≤ 2) u0 u2 hs hu⟩
      | cons z s ihs =>
        intro u0 u2 hzb hs hu
        have hz := hzb z List.mem_cons_self
        have hs' : u0 + u2 = z + s.sum + 3 := by simpa only [List.sum_cons, Nat.add_assoc] using hs
        by_cases h0 : 2 < u0
        · rcases ihs (u0 - z) u2 (fun w hw => hzb w (List.mem_cons_of_mem z hw))
            ((by intros; omega : ∀ a b c d, c ≤ 3 → 2 < a → a + b = c + d + 3 → a - c + b = d + 3) u0 u2 z s.sum hz.2 h0 hs')
            (Or.inl (hu.elim id (fun h => absurd h (not_le_of_gt h0)))) with
            ⟨A0, A2, hp, ha0, ha2, hc'⟩
          refine ⟨z :: A0, A2, ?_, by simp only [List.sum_cons]; exact (by intros; omega : ∀ z a u, z ≤ 3 → 2 < u → a ≤ u - z → z + a ≤ u) z A0.sum u0 hz.2 h0 ha0,
            ha2, by simp only [List.sum_cons]; exact (by intros; omega : ∀ u z a, u - z - a ≤ 2 → u - (z + a) ≤ 2) u0 z A0.sum hc'⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hp]; abel
        · by_cases h2 : z ≤ u2
          · rcases ihs u0 (u2 - z) (fun w hw => hzb w (List.mem_cons_of_mem z hw))
              ((by intros; omega : ∀ a b c d, c ≤ b → a + b = c + d + 3 → a + (b - c) = d + 3) u0 u2 z s.sum h2 hs')
              (Or.inr (le_of_not_gt h0)) with
              ⟨A0, A2, hp, ha0, ha2, hc'⟩
            refine ⟨A0, z :: A2, ?_, ha0, by simp only [List.sum_cons]; exact (by intros; omega : ∀ z a u, z ≤ u → a ≤ u - z → z + a ≤ u) z A2.sum u2 h2 ha2, hc'⟩
            simp only [mcoe_cons, mcons_eq_add]; rw [← hp]; abel
          · rcases ihs (u0 - z) u2 (fun w hw => hzb w (List.mem_cons_of_mem z hw))
              ((by intros; omega : ∀ a b c d, 2 ≤ c → c ≤ 3 → ¬ c ≤ b → a + b = c + d + 3 → a - c + b = d + 3) u0 u2 z s.sum hz.1 hz.2 h2 hs')
              (Or.inr (le_trans (Nat.sub_le _ _) (le_of_not_gt h0))) with
              ⟨A0, A2, hp, ha0, ha2, hc'⟩
            refine ⟨z :: A0, A2, ?_, by simp only [List.sum_cons]; exact (by intros; omega : ∀ a b c d e, 2 ≤ c → c ≤ 3 → ¬ c ≤ b → a + b = c + d + 3 → e ≤ a - c → c + e ≤ a) u0 u2 z s.sum A0.sum hz.1 hz.2 h2 hs' ha0,
              ha2, by simp only [List.sum_cons]; exact (by intros; omega : ∀ u z a, u - z - a ≤ 2 → u - (z + a) ≤ 2) u0 z A0.sum hc'⟩
            simp only [mcoe_cons, mcons_eq_add]; rw [← hp]; abel
    rcases h2bin t' (a2 - 2) (a3 - 3) (fun z hz => by have := ht'_b z hz; clear ht_b ht'_b ht_sp h2bin; omega)
        (by clear ht_b ht'_b ht_sp h2bin; omega) (Or.inl (by clear ht_b ht'_b ht_sp h2bin; omega)) with
      ⟨B0, B2, hperm, hb0, hb2, hc0'⟩
    refine ⟨B0, [y], B2, ?_, hb0, by simp only [List.sum_singleton]; clear ht_b ht'_b ht_sp h2bin hperm; omega, hb2,
      by simp only [List.sum_singleton]; clear ht_b ht'_b ht_sp h2bin hperm; omega⟩
    rw [ht_sp, ← Multiset.coe_add, ← hperm]; simp only [Multiset.coe_singleton, mcons_eq_add]; abel

private lemma branch4a_mge3_fig8_pack {d a1 a2 a3 C1 C2 M n1c : ℕ}
    {tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM3 : 3 ≤ M) (hMC2 : M ≤ C2)
    (ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M)
    (hR_tight : (C1 - 3) + (C2 - 2) + n1c ≤ 2 * M - 3)
    (hd_c : 5 + M + tail.sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hlast_if_eq : C1 = M → C2 = M → n1c = 0 → ∃ hne : tail ≠ [], tail.getLast hne + 1 ≤ M) :
    ∃ B0 B1 B2 : List ℕ,
      (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (tail : Multiset ℕ) ∧
      B0.sum ≤ a2 - 2 ∧ B1.sum ≤ a1 - 1 ∧ B2.sum ≤ a3 - 3 ∧
      (((a2 - 2) - B0.sum) - ((C2 - 2) + (M - 2))) + (((a1 - 1) - B1.sum) - (C1 - 2)) ≤ n1c := by
  obtain ⟨RBc, hRBc⟩ : ∃ v, v = (C1 - 2) + (C2 - 2) + (M - 2) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v, v = (C2 - 2) + (M - 2) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = C1 - 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, v = RBc := ⟨_, rfl⟩
  rw [← hc0, ← hc1]
  have hR_cond : 2 * M ≤ (RBc + n1c) + 2 ∨ 2 * M ≤ (RBc + n1c) + 3 := by
    by_cases hM4 : 4 ≤ M; exact Or.inl (by clear hlast_if_eq; omega); exact Or.inr (by clear hlast_if_eq; omega)
  have hlast_cond : 2 * M ≤ (RBc + n1c) + 2 ∨ ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    by_cases h2 : 2 * M ≤ (RBc + n1c) + 2
    · exact Or.inl h2
    · right; intro hne
      have h1 : C1 = M ∧ C2 = M ∧ n1c = 0 := by clear hlast_if_eq; omega
      rcases hlast_if_eq h1.1 h1.2.1 h1.2.2 with ⟨_, hl⟩; exact hl
  have hlast_or_extra : (C1 > M ∨ n1c ≥ 1) ∨ ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    by_cases h : C1 > M ∨ n1c ≥ 1
    · exact Or.inl h
    · right; intro hne
      have h1 : C1 = M ∧ C2 = M ∧ n1c = 0 := by clear hlast_if_eq; omega
      rcases hlast_if_eq h1.1 h1.2.1 h1.2.2 with ⟨_, hl⟩; exact hl
  have h1ex : M - 1 ≤ c1 ∨ 1 ≤ n1c ∨ a1 - 1 ≤ c1 ∨ ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    rcases hlast_or_extra with h | h
    · by_cases hC1gt : C1 > M
      · exact Or.inl (by clear hlast_if_eq; omega)
      · exact Or.inr (Or.inl (by clear hlast_if_eq; omega))
    · exact Or.inr (Or.inr (Or.inr h))
  by_cases hnil : tail = []
  · subst hnil
    simp only [List.sum_nil, add_zero] at hd_c
    have hnot_allM : ¬ (C1 = M ∧ C2 = M ∧ n1c = 0) := by
      rintro ⟨h1, h2, h3⟩; rcases hlast_if_eq h1 h2 h3 with ⟨hne, _⟩; exact hne rfl
    have hdef0 : ((a2 - 2) - c0) + ((a1 - 1) - c1) ≤ n1c := by
      clear ht_b hlast_if_eq hR_cond hlast_cond hlast_or_extra h1ex
      have : (a2 - 2) + (a1 - 1) + (a3 - 3) = RBc + n1c := by clear hnot_allM; omega
      by_cases h0 : c0 < a2 - 2 <;> by_cases h1 : c1 < a1 - 1 <;> omega
    exact ⟨[], [], [], by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simpa using hdef0⟩
  · have htsum2 : 2 ≤ tail.sum := by
      cases tail with | nil => exact absurd rfl hnil | cons z s => have := ht_b z List.mem_cons_self; simp only [List.sum_cons]; clear hlast_if_eq; omega
    by_cases hpeel : C1 = M ∧ a1 = M ∧ n1c = 0
    · rcases hpeel with ⟨hC1M, ha1M, hn0⟩
      have hC2M : C2 = M := by clear hlast_if_eq; omega
      rcases hlast_if_eq hC1M hC2M hn0 with ⟨hne, hylt⟩
      exact branch4a_mge3_fig8_peel ha1 h12 h23 hsum hM3 ht_b hd_c hRBc hc0 hc1 hc2 hC1M hC2M ha1M hn0 hne hylt
    · by_cases htight1 : C1 = M ∧ a1 = M ∧ 1 ≤ n1c
      · clear hlast_if_eq hpeel
        have hsum_t1 : (a2 - 2) + (a1 - 1) + (a3 - 3) = tail.sum + (RBc + n1c) := by
          clear ht_b hR_cond hlast_cond hlast_or_extra h1ex; omega
        have hdef' : ((a2 - 2) - c0) + ((a1 - 1) - (c1 + 1)) + ((a3 - 3) - c2) ≤ tail.sum + (n1c - 1) :=
          (by intros; omega : ∀ x y z c0 c1 c2 ts nc rb, x + y + z = ts + (rb + nc) → rb = c0 + c1 → c2 = rb →
            y = c1 + 1 → 1 ≤ nc → (x - c0) + (y - (c1 + 1)) + (z - c2) ≤ ts + (nc - 1))
            (a2 - 2) (a1 - 1) (a3 - 3) c0 c1 c2 tail.sum n1c RBc hsum_t1
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1; omega) hc2
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1; omega) htight1.2.2
        rcases pack3_cap_drain (Rtot := RBc + n1c) (M := M) (c0 := c0) (c1 := c1 + 1) (c2 := c2) (bud := n1c - 1)
            hM3
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega)
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega)
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega)
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega)
            (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega) hR_cond
            tail (a2 - 2) (a1 - 1) (a3 - 3) ht_b hlast_cond
            (Or.inl (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega))
            (Or.inr (Or.inr (Or.inr (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega))))
            (Or.inr (Or.inr (Or.inl ⟨by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega,
              Or.inr (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega)⟩)))
            (Or.inr (Or.inr (Or.inr (Or.inl (by clear ht_b hR_cond hlast_cond hlast_or_extra h1ex hsum_t1 hdef'; omega)))))
            hsum_t1 hdef' with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hcap⟩
        exact ⟨B0, B1, B2, hperm, hb0, hb1, hb2,
          (by intros; omega : ∀ a b c d e f, a + (b - (c + 1)) + d ≤ f - 1 → 1 ≤ f → a + (b - c) ≤ f)
            ((a2 - 2 - B0.sum) - c0) (a1 - 1 - B1.sum) c1 ((a3 - 3 - B2.sum) - c2) 0 n1c hcap htight1.2.2⟩
      · have h01s_f8_tail : 2 * M ≤ (RBc + n1c) + 2 → M - 1 ≤ (a3 - 3) + n1c ∨ ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
          intro _
          by_cases hbig : M - 1 ≤ (a3 - 3) + n1c
          · exact Or.inl hbig
          · right; intro hne
            by_cases hts2 : tail.sum = 2
            · have hle : tail.getLast hne ≤ tail.sum := List.le_sum_of_mem (List.getLast_mem hne)
              clear hlast_if_eq hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex; omega
            · have h1 : C1 = M ∧ C2 = M ∧ n1c = 0 := by clear hlast_if_eq hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex; omega
              rcases hlast_if_eq h1.1 h1.2.1 h1.2.2 with ⟨_, hl⟩; exact hl
        clear hlast_if_eq
        have hsum_gen : (a2 - 2) + (a1 - 1) + (a3 - 3) = tail.sum + (RBc + n1c) := by
          clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail; omega
        have hc1_le : c1 ≤ (a1 - 1) + (a3 - 3) := by
          clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen; omega
        have hc0_le : c0 ≤ (a2 - 2) + (a3 - 3) := by
          clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le; omega
        have hdef' : ((a2 - 2) - c0) + ((a1 - 1) - c1) + ((a3 - 3) - c2) ≤ tail.sum + n1c :=
          (by intros; omega : ∀ x y z c0 c1 c2 rb T, x + y + z = T + rb → rb = c0 + c1 → c2 = rb →
            c1 ≤ y + z → c0 ≤ x + z → (x - c0) + (y - c1) + (z - c2) ≤ T)
            (a2 - 2) (a1 - 1) (a3 - 3) c0 c1 c2 RBc (tail.sum + n1c)
            (by rw [hsum_gen]; omega) (by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le; omega)
            hc2 hc1_le hc0_le
        rcases pack3_cap_drain (Rtot := RBc + n1c) (M := M) (c0 := c0) (c1 := c1) (c2 := c2) (bud := n1c)
            hM3 (by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega)
            (by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega)
            (by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega)
            (by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega)
            (by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega) hR_cond
            tail (a2 - 2) (a1 - 1) (a3 - 3) ht_b hlast_cond h1ex
            (Or.inr (Or.inl ⟨by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega,
              by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega,
              fun h2m => by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega,
              by clear ht_b hpeel htight1 hR_cond hlast_cond hlast_or_extra h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega, h01s_f8_tail⟩))
            (by rcases hlast_or_extra with h | h; exact Or.inl (by clear ht_b hpeel htight1 hR_cond hlast_cond h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            (by rcases hlast_or_extra with h | h
                · rcases h with hC1gt | hn1
                  · exact Or.inl (by clear ht_b hpeel htight1 hR_cond hlast_cond h1ex h01s_f8_tail hsum_gen hc1_le hc0_le hdef'; omega)
                  · exact Or.inr (Or.inl hn1)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            hsum_gen hdef' with
          ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hcap⟩
        exact ⟨B0, B1, B2, hperm, hb0, hb1, hb2, le_trans (Nat.le_add_right _ _) hcap⟩

private lemma branch4a_mge3_fig8 {d a1 a2 a3 W1 W2 C1 C2 M n1b n1c : ℕ} {a b c : Multiset ℕ}
    {tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hW1 : 3 ≤ W1) (hW2_2 : W2 = 2)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM3 : 3 ≤ M) (hMC2 : M ≤ C2)
    (ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M)
    (hR_tight : (C1 - 3) + (C2 - 2) + n1c ≤ 2 * M - 3)
    (hRW : (W1 - 3) + (W2 - 2) = (tail.length + 1) + n1c)
    (hn1b : n1b = (M - 1) + (tail.sum - tail.length) + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + M + tail.sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ M ::ₘ ((tail : Multiset ℕ) + Multiset.replicate n1c 1))
    (hlast_if_eq : C1 = M → C2 = M → n1c = 0 → ∃ hne : tail ≠ [], tail.getLast hne + 1 ≤ M) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht_ge2 : ∀ x ∈ tail, 2 ≤ x := fun x hx => (ht_b x hx).1
  have ht_sl : tail.length ≤ tail.sum := by have := exL_sum_add tail ht_ge2; omega
  have hW1_4 : 4 ≤ W1 :=
    (by intros; omega : ∀ W1 W2 l nc, W2 = 2 → (W1 - 3) + (W2 - 2) = (l + 1) + nc → 4 ≤ W1) W1 W2 tail.length n1c hW2_2 hRW
  rcases branch4a_mge3_fig8_pack ha1 h12 h23 hsum hC1 hC2 hC12 hM3 hMC2 ht_b hR_tight hd_c hlast_if_eq with
    ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hcap⟩
  clear hlast_if_eq
  have hB_len : B0.length + B1.length + B2.length = tail.length := by
    have := congrArg Multiset.card hperm; simpa [Nat.add_assoc] using this
  have hB_sum : B0.sum + B1.sum + B2.sum = tail.sum := by
    have := congrArg Multiset.sum hperm; simpa [Nat.add_assoc] using this
  have hB0_ge2 : ∀ x ∈ B0, 2 ≤ x := fun x hx => ht_ge2 x (Multiset.mem_coe.mp (by
    rw [← hperm]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))))
  have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => ht_ge2 x (Multiset.mem_coe.mp (by
    rw [← hperm]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))))
  have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => ht_ge2 x (Multiset.mem_coe.mp (by
    rw [← hperm]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
  have hB0_sl : B0.length ≤ B0.sum := by have := exL_sum_add B0 hB0_ge2; omega
  have hB1_sl : B1.length ≤ B1.sum := by have := exL_sum_add B1 hB1_ge2; omega
  have hB2_sl : B2.length ≤ B2.sum := by have := exL_sum_add B2 hB2_ge2; omega
  have hc_f8 : c = C2 ::ₘ M ::ₘ C1 ::ₘ
      ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate n1c 1) := by
    rw [hc_eq, hperm]; simp only [mcons_eq_add]; abel
  exact branch4a_fig8_realize
    (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
    hb_eq hc_f8 (by omega) hW1_4 (by omega) hC2 (by omega) (by omega) (by omega) (by omega) (by omega)
    hB0_ge2 hB1_ge2 hB2_ge2 hb0 hb1 hb2 (by omega) (by omega) (by omega) hcap
    (by omega) (Or.inr hW2_2)

private lemma branch4a_mge3_ts2_pack {d a1 a2 a3 W1 W2 C1 C2 M n1c : ℕ}
    {tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (hW1 : 3 ≤ W1) (hW2_3 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM3 : 3 ≤ M) (hMC2 : M ≤ C2)
    (ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M)
    (hR_tight : (C1 - 3) + (C2 - 2) + n1c ≤ 2 * M - 3)
    (hRW : (W1 - 3) + (W2 - 2) = (tail.length + 1) + n1c)
    (hd_c : 5 + M + tail.sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hdump : ¬ (a1 - 1 ≤ (C1 - 3) + n1c ∧ a1 - 1 ≤ (W1 - 3) + (C1 - 3) ∧ M + tail.sum ≤ a3 - 2))
    (h22 : ¬ (a1 = 2 ∧ a2 = 2 ∧ C1 = 3 ∧ C2 = 3 ∧ M = 3 ∧ n1c = 0))
    (hlast_if_eq : C1 = M → C2 = M → n1c = 0 → ∃ hne : tail ≠ [], tail.getLast hne + 1 ≤ M) :
    ∃ B0 B1 B2 : List ℕ,
      (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = (tail : Multiset ℕ) ∧
      B0.sum ≤ a1 - 2 ∧ B1.sum ≤ a2 - 2 ∧ B2.sum ≤ a3 - 2 ∧
      (((a1 - 2) - B0.sum) - ((M - 2) + (C2 - 2))) +
        (((a2 - 2) - B1.sum) - ((M - 2) + (C1 - 2))) +
        (((a3 - 2) - B2.sum) - ((C2 - 2) + (C1 - 2))) ≤ n1c := by
  obtain ⟨RBc, hRBc⟩ : ∃ v, v = (C1 - 2) + (C2 - 2) + (M - 2) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ v, v = (M - 2) + (C2 - 2) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = (M - 2) + (C1 - 2) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, v = (C2 - 2) + (C1 - 2) := ⟨_, rfl⟩
  rw [← hc0, ← hc1, ← hc2]
  have hR_cond : 2 * M ≤ (RBc + n1c) + 2 ∨ 2 * M ≤ (RBc + n1c) + 3 := by
    by_cases hM4 : 4 ≤ M; exact Or.inl (by clear hlast_if_eq hdump h22; omega); exact Or.inr (by clear hlast_if_eq hdump h22; omega)
  have hlast_cond : 2 * M ≤ (RBc + n1c) + 2 ∨ ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    by_cases h2 : 2 * M ≤ (RBc + n1c) + 2
    · exact Or.inl h2
    · right; intro hne
      have h1 : C1 = M ∧ C2 = M ∧ n1c = 0 := by clear hlast_if_eq hdump h22; omega
      rcases hlast_if_eq h1.1 h1.2.1 h1.2.2 with ⟨_, hl⟩; exact hl
  have hlast_or_extra : (C1 > M ∨ n1c ≥ 1) ∨ ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    by_cases h : C1 > M ∨ n1c ≥ 1
    · exact Or.inl h
    · right; intro hne
      have h1 : C1 = M ∧ C2 = M ∧ n1c = 0 := by clear hlast_if_eq hdump h22; omega
      rcases hlast_if_eq h1.1 h1.2.1 h1.2.2 with ⟨_, hl⟩; exact hl
  clear hlast_if_eq
  have hdef : ((a1 - 2) - c0) + ((a2 - 2) - c1) + ((a3 - 2) - c2) ≤ tail.sum + n1c := by
    clear ht_b hR_cond hlast_cond hlast_or_extra
    have hs_tot : (a1 - 2) + (a2 - 2) + (a3 - 2) = tail.sum + RBc + n1c := by clear hdump h22; omega
    by_cases hbad : tail.sum + n1c < (a3 - 2) - c2 ∧ a1 - 2 ≤ c0 ∧ a2 - 2 ≤ c1
    · have ha12_le : a1 + a2 ≤ M + 1 := by clear hdump h22; omega
      have ha3_big : M + tail.sum ≤ a3 - 2 := by clear hdump h22; omega
      have hC1_eq3 : C1 = 3 := by
        by_contra hne; apply hdump; refine ⟨?_, ?_, ha3_big⟩ <;> (clear hdump h22; omega)
      have hC2_eq3 : C2 = 3 := by clear hdump h22; omega
      have hM_eq3 : M = 3 := by clear hdump h22; omega
      have ha1_eq2 : a1 = 2 := by clear hdump h22; omega
      have ha2_eq2 : a2 = 2 := by clear hdump h22; omega
      have hn1c_eq0 : n1c = 0 := by
        by_contra hne; apply hdump; refine ⟨?_, ?_, ha3_big⟩ <;> (clear hdump h22; omega)
      exact False.elim (h22 ⟨ha1_eq2, ha2_eq2, hC1_eq3, hC2_eq3, hM_eq3, hn1c_eq0⟩)
    · clear hdump h22
      have hbad' : ¬ (tail.sum + n1c < (a3 - 2) - ((C2 - 2) + (C1 - 2)) ∧ a1 - 2 ≤ (M - 2) + (C2 - 2) ∧ a2 - 2 ≤ (M - 2) + (C1 - 2)) := by
        rw [← hc0, ← hc1, ← hc2]; exact hbad
      rw [hc0, hc1, hc2]
      exact (by intros; omega : ∀ x y z a b m T, x ≤ y → y ≤ z → 1 ≤ m → m ≤ b → b ≤ a → a + b ≤ 2 * m + 2 →
        x + y + z = T + (a + b + m) → ¬ (T < z - (b + a) ∧ x ≤ m + b ∧ y ≤ m + a) →
        (x - (m + b)) + (y - (m + a)) + (z - (b + a)) ≤ T)
        (a1 - 2) (a2 - 2) (a3 - 2) (C1 - 2) (C2 - 2) (M - 2) (tail.sum + n1c)
        (by clear hbad hbad'; omega) (by clear hbad hbad'; omega) (by clear hbad hbad'; omega)
        (by clear hbad hbad'; omega) (by clear hbad hbad'; omega) (by clear hbad hbad'; omega)
        (by clear hbad hbad'; omega) hbad'
  clear hdump h22
  have h01s_ts : (RBc + n1c) + (M - 1) ≤ c0 + c1 + n1c ∨ 1 ≤ n1c ∨ (1 ≤ a3 - 2 ∧ M ≤ c2) ∨
      ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    rcases hlast_or_extra with h | h
    · by_cases hn : 1 ≤ n1c
      · exact Or.inr (Or.inl hn)
      · exact Or.inr (Or.inr (Or.inl ⟨by clear hR_cond hlast_cond hdef; omega, by clear hR_cond hlast_cond hdef; omega⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  have h02s_ts : (RBc + n1c) + (M - 1) ≤ c0 + c2 + n1c ∨ 1 ≤ n1c ∨ (1 ≤ a2 - 2 ∧ (M ≤ c1 ∨ a2 - 2 ≤ c1)) ∨ a1 - 2 ≤ c0 ∨ a3 - 2 ≤ c2 ∨
      ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    rcases hlast_or_extra with h | h
    · by_cases hn : 1 ≤ n1c
      · exact Or.inr (Or.inl hn)
      · by_cases ha2_3 : 3 ≤ a2
        · exact Or.inr (Or.inr (Or.inl ⟨by clear hR_cond hlast_cond hdef h01s_ts; omega, Or.inl (by clear hR_cond hlast_cond hdef h01s_ts; omega)⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by clear hR_cond hlast_cond hdef h01s_ts; omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have h12s_ts : (RBc + n1c) + (M - 1) ≤ c1 + c2 + n1c ∨ 1 ≤ n1c ∨ (1 ≤ a1 - 2 ∧ M ≤ c0) ∨ a2 - 2 ≤ c1 ∨ a3 - 2 ≤ c2 ∨
      ∀ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
    rcases hlast_or_extra with h | h
    · by_cases hn : 1 ≤ n1c
      · exact Or.inr (Or.inl hn)
      · exact Or.inl (by clear hR_cond hlast_cond hdef h01s_ts h02s_ts; omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hc0_ge : M - 1 ≤ c0 := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  have hc1_ge : M - 1 ≤ c1 := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  have hc2_ge : M - 1 ≤ c2 := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  have h01_le : (RBc + n1c) + (M - 2) ≤ c0 + c1 + n1c := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  have h02_le : (RBc + n1c) + (M - 2) ≤ c0 + c2 + n1c := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  have h12_le : (RBc + n1c) + (M - 2) ≤ c1 + c2 + n1c := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  have hs_ts : (a1 - 2) + (a2 - 2) + (a3 - 2) = tail.sum + (RBc + n1c) := by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega
  exact pack3_cap_drain (Rtot := RBc + n1c) (M := M) (c0 := c0) (c1 := c1) (c2 := c2) (bud := n1c)
      hM3 hc0_ge (by clear ht_b hR_cond hlast_cond hlast_or_extra hdef h01s_ts h02s_ts h12s_ts; omega)
      hc2_ge h02_le h12_le hR_cond
      tail (a1 - 2) (a2 - 2) (a3 - 2) ht_b hlast_cond (Or.inl hc1_ge)
      (Or.inl ⟨h01_le, h01s_ts⟩) h02s_ts h12s_ts hs_ts hdef

private lemma branch4a_mge3_ts2 {d a1 a2 a3 W1 W2 C1 C2 M n1b n1c : ℕ} {a b c : Multiset ℕ}
    {tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hW1 : 3 ≤ W1) (hW2_3 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM3 : 3 ≤ M) (hMC2 : M ≤ C2)
    (ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M)
    (hR_tight : (C1 - 3) + (C2 - 2) + n1c ≤ 2 * M - 3)
    (hRW : (W1 - 3) + (W2 - 2) = (tail.length + 1) + n1c)
    (hn1b : n1b = (M - 1) + (tail.sum - tail.length) + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + M + tail.sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ M ::ₘ ((tail : Multiset ℕ) + Multiset.replicate n1c 1))
    (hdump : ¬ (a1 - 1 ≤ (C1 - 3) + n1c ∧ a1 - 1 ≤ (W1 - 3) + (C1 - 3) ∧ M + tail.sum ≤ a3 - 2))
    (hlast_if_eq : C1 = M → C2 = M → n1c = 0 → ∃ hne : tail ≠ [], tail.getLast hne + 1 ≤ M) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht_ge2 : ∀ x ∈ tail, 2 ≤ x := fun x hx => (ht_b x hx).1
  have ht_sl : tail.length ≤ tail.sum := by have := exL_sum_add tail ht_ge2; clear hlast_if_eq hdump; omega
  by_cases h22 : a1 = 2 ∧ a2 = 2 ∧ C1 = 3 ∧ C2 = 3 ∧ M = 3 ∧ n1c = 0
  · rcases h22 with ⟨ha1_2, ha2_2, hC1_3, hC2_3, hM_3, hn0⟩
    rcases hlast_if_eq (hC1_3.trans hM_3.symm) (hC2_3.trans hM_3.symm) hn0 with ⟨hne, hylt⟩
    clear hlast_if_eq hdump
    have hy2 : tail.getLast hne = 2 := by have := ht_b _ (List.getLast_mem hne); omega
    obtain ⟨t', ht'_def⟩ : ∃ v, v = tail.dropLast := ⟨_, rfl⟩
    have ht_sp : tail = t' ++ [2] := by rw [ht'_def, ← hy2]; exact (List.dropLast_append_getLast hne).symm
    have ht'_ge2 : ∀ x ∈ t', 2 ≤ x := fun x hx => ht_ge2 x (by rw [ht_sp]; exact List.mem_append_left _ hx)
    have ht'_sl : t'.length ≤ t'.sum := by have := exL_sum_add t' ht'_ge2; omega
    have hc_ts : c = (2 : ℕ) ::ₘ (3 : ℕ) ::ₘ (3 : ℕ) ::ₘ
        ((([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) + ((3 :: t' : List ℕ) : Multiset ℕ) + Multiset.replicate 0 1) := by
      rw [hc_eq, hC1_3, hC2_3, hM_3, hn0, ht_sp]
      simp only [Multiset.coe_nil, Multiset.replicate_zero, zero_add, add_zero, mcoe_cons,
        ← Multiset.coe_add, mcons_eq_add]; abel
    have hsp_sum : tail.sum = t'.sum + 2 := by rw [ht_sp]; simp only [List.sum_append, List.sum_singleton]
    have hsp_len : tail.length = t'.length + 1 := by rw [ht_sp]; simp only [List.length_append, List.length_singleton]
    exact branch4a_ts2_realize ha_eq hb_eq hc_ts hsum hW1 hW2_3 le_rfl (by decide) (by decide)
      ha1 (by omega) (by omega)
      (fun _ hx => by simp at hx) (fun _ hx => by simp at hx)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | ht'; decide; exact ht'_ge2 x ht')
      (by simp only [List.sum_nil]; exact Nat.zero_le _) (by simp only [List.sum_nil]; exact Nat.zero_le _)
      (by simp only [List.sum_cons]; omega)
      (by simp only [List.length_nil, List.length_cons]; omega)
      (by simp only [List.sum_nil, List.length_nil, List.sum_cons, List.length_cons]; omega)
      (by simp only [List.sum_nil, List.sum_cons]; omega)
      (by simp only [List.sum_nil, List.sum_cons]; omega)
  · rcases branch4a_mge3_ts2_pack ha1 h12 h23 hsum hW1 hW2_3 hW12 hC1 hC2 hC12 hM3 hMC2
        ht_b hR_tight hRW hd_c hdump h22 hlast_if_eq with
      ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hcap⟩
    clear hlast_if_eq hdump h22
    have hB_len : B0.length + B1.length + B2.length = tail.length := by
      have := congrArg Multiset.card hperm; simpa [Nat.add_assoc] using this
    have hB_sum : B0.sum + B1.sum + B2.sum = tail.sum := by
      have := congrArg Multiset.sum hperm; simpa [Nat.add_assoc] using this
    have hB0_ge2 : ∀ x ∈ B0, 2 ≤ x := fun x hx => ht_ge2 x (Multiset.mem_coe.mp (by
      rw [← hperm]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx))))))
    have hB1_ge2 : ∀ x ∈ B1, 2 ≤ x := fun x hx => ht_ge2 x (Multiset.mem_coe.mp (by
      rw [← hperm]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))))
    have hB2_ge2 : ∀ x ∈ B2, 2 ≤ x := fun x hx => ht_ge2 x (Multiset.mem_coe.mp (by
      rw [← hperm]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hx))))
    have hB0_sl : B0.length ≤ B0.sum := by have := exL_sum_add B0 hB0_ge2; omega
    have hB1_sl : B1.length ≤ B1.sum := by have := exL_sum_add B1 hB1_ge2; omega
    have hB2_sl : B2.length ≤ B2.sum := by have := exL_sum_add B2 hB2_ge2; omega
    have hc_ts : c = M ::ₘ C2 ::ₘ C1 ::ₘ
        ((B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) + Multiset.replicate n1c 1) := by
      rw [hc_eq, hperm]; simp only [mcons_eq_add]; abel
    have hRW_ts : (W1 - 3) + (W2 - 3) = B0.length + B1.length + B2.length + n1c := by
      clear ha_eq hb_eq hc_eq hc_ts hperm ht_b ht_ge2 hB0_ge2 hB1_ge2 hB2_ge2 hcap; omega
    have hn1b_ts : n1b = (B0.sum - B0.length) + (B1.sum - B1.length) + (B2.sum - B2.length) +
        ((M - 2) + (C2 - 2) + (C1 - 2)) := by
      clear ha_eq hb_eq hc_eq hc_ts hperm ht_b ht_ge2 hB0_ge2 hB1_ge2 hB2_ge2 hcap hRW_ts; omega
    have he_ts : ((a1 - 2) - B0.sum) + ((a2 - 2) - B1.sum) + ((a3 - 2) - B2.sum) =
        ((M - 2) + (C2 - 2) + (C1 - 2)) + n1c := by
      clear ha_eq hb_eq hc_eq hc_ts hperm ht_b ht_ge2 hB0_ge2 hB1_ge2 hB2_ge2 hcap hRW_ts hn1b_ts; omega
    exact branch4a_ts2_realize ha_eq hb_eq hc_ts hsum hW1 hW2_3 (le_trans (by decide) hM3) hC2 (le_trans (by decide) hC1)
      ha1 (le_trans ha1 h12) (le_trans ha1 (le_trans h12 h23))
      hB0_ge2 hB1_ge2 hB2_ge2 hb0 hb1 hb2 hRW_ts hn1b_ts he_ts hcap

private lemma branch4a_mge3_tight {d a1 a2 a3 W1 W2 C1 C2 M n1b n1c : ℕ} {a b c : Multiset ℕ}
    {tail : List ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_c : c.gcd = 1)
    (hW1 : 3 ≤ W1) (hW2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1 : 3 ≤ C1) (hC2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM3 : 3 ≤ M) (hMC2 : M ≤ C2)
    (ht_pw : tail.Pairwise (· ≥ ·)) (ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M)
    (hR_tight : (C1 - 3) + (C2 - 2) + n1c ≤ 2 * M - 3)
    (hRW : (W1 - 3) + (W2 - 2) = (tail.length + 1) + n1c)
    (hn1b : n1b = (M - 1) + (tail.sum - tail.length) + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + M + tail.sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = C1 ::ₘ C2 ::ₘ M ::ₘ ((tail : Multiset ℕ) + Multiset.replicate n1c 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht_ge2 : ∀ x ∈ tail, 2 ≤ x := fun x hx => (ht_b x hx).1
  have ht_sl : tail.length ≤ tail.sum := by have := exL_sum_add tail ht_ge2; omega
  by_cases hdump : a1 - 1 ≤ (C1 - 3) + n1c ∧ a1 - 1 ≤ (W1 - 3) + (C1 - 3) ∧ M + tail.sum ≤ a3 - 2
  · have hb_to : b = W1 ::ₘ (([W2] : List ℕ) : Multiset ℕ) + Multiset.replicate n1b 1 := by
      rw [hb_eq]; simp only [Multiset.coe_singleton, mcons_eq_add]; abel
    have hc_to : c = C1 ::ₘ ((([C2] : List ℕ) : Multiset ℕ) + ((M :: tail : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1) := by
      rw [hc_eq]; simp only [mcoe_cons, Multiset.coe_singleton, mcons_eq_add]; abel
    exact thetaOpp_exec (K := 2) (f0 := 1) (f1 := 2) (f2 := 2)
      (wb := [W2]) (cb := [C2]) (items := M :: tail) (B0 := []) (B1 := []) (B2 := M :: tail)
      ha_eq hb_to hc_to hsum le_rfl hW1 hC1
      rfl (List.pairwise_singleton _ _) (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      rfl (List.pairwise_singleton _ _) (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | ht; omega; exact ht_ge2 x ht)
      (by simp [exL]; omega) (by simp [exL]; omega) (by simp [exL]; omega)
      le_rfl (by decide) (by decide) ⟨by omega, by decide⟩ ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩ rfl (Or.inl rfl)
      (by simp) (by simp) (by simp) (by simp; exact hdump.2.2)
      (by simp [exL]; omega) (by simp [exL])
      (by simp [exL]; omega) (by simp [exL])
      (by simp [exL]; omega) (by simp [exL])
  · have hlast_if_eq : C1 = M → C2 = M → n1c = 0 →
        ∃ hne : tail ≠ [], tail.getLast hne + 1 ≤ M := by
      intro h1 h2 hn0
      have hc_ne : c ≠ 0 := by rw [hc_eq]; exact Multiset.cons_ne_zero
      rcases exists_ne_of_gcd_one hgcd_c hc_ne (by omega : 2 ≤ M) with ⟨y, hyc, hyne⟩
      rw [hc_eq, h1, h2, hn0, Multiset.replicate_zero, add_zero] at hyc
      simp only [Multiset.mem_cons, Multiset.mem_coe] at hyc
      have hyt : y ∈ tail := by rcases hyc with rfl | rfl | rfl | h; exact absurd rfl hyne; exact absurd rfl hyne; exact absurd rfl hyne; exact h
      have hne : tail ≠ [] := List.ne_nil_of_mem hyt
      have hylt : y + 1 ≤ M := by have := ht_b y hyt; omega
      have hlast_le : tail.getLast hne ≤ y := by
        have hsp : tail = tail.dropLast ++ [tail.getLast hne] := (List.dropLast_append_getLast hne).symm
        have hpw' := hsp ▸ ht_pw
        have hmem_l : y ∈ tail.dropLast ∨ y = tail.getLast hne := by rw [hsp] at hyt; simp at hyt; exact hyt
        rcases hmem_l with hdl | rfl
        · exact (List.pairwise_append.mp hpw').2.2 y hdl _ List.mem_cons_self
        · exact le_rfl
      exact ⟨hne, by omega⟩
    by_cases hW2_2 : W2 = 2
    · exact branch4a_mge3_fig8 ha1 h12 h23 hsum ha_eq hW1 hW2_2 hC1 hC2 hC12 hM3 hMC2
        ht_b hR_tight hRW hn1b hd_c hb_eq hc_eq hlast_if_eq
    · exact branch4a_mge3_ts2 ha1 h12 h23 hsum ha_eq hW1 (by omega) hW12 hC1 hC2 hC12 hM3 hMC2
        ht_b hR_tight hRW hn1b hd_c hb_eq hc_eq hdump hlast_if_eq

private lemma branch4a_4a1_allM_divS0 {d a1 a2 a3 W1 W2 C1 C2 M n1c N R K0 S0 : ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (hW1_4 : 4 ≤ W1) (hW2_2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1_3 : 3 ≤ C1) (hC2_2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM2 : 2 ≤ M) (hMC2 : M ≤ C2) (hN1 : 1 ≤ N)
    (h2M : 2 * M ≤ R + 2)
    (hR : R = (C1 - 3) + (C2 - 2) + n1c)
    (hK0 : K0 = W1 - 3) (hS0 : S0 = (W1 - 3) + (C1 - 3))
    (hRW : (W1 - 3) + (W2 - 2) = N + n1c)
    (hd_c : 5 + N * M + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hS0M : M ≤ S0 + 1) :
    ((a1 - 1) - S0 + M - 2) / (M - 1) ≤ (a1 - 1) / M := by
  by_cases hS0_M : M ≤ S0
  · rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    obtain ⟨q, hq⟩ : ∃ v, v = (a1 - 1) / M := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ v, v = (a1 - 1) % M := ⟨_, rfl⟩
    have hqr : M * q + r = a1 - 1 := by rw [hq, hr]; exact Nat.div_add_mod (a1 - 1) M
    have hrl : r < M := by rw [hr]; exact Nat.mod_lt _ (by omega)
    have hqr_le : q + r ≤ S0 := by
      by_cases hq0 : q = 0
      · omega
      · by_cases hq1 : q = 1
        · omega
        · have h2K : N + n1c ≤ 2 * K0 + 1 := by omega
          have h2C : R ≤ 2 * (C1 - 3) + 1 + n1c := by omega
          have hSC : K0 + (C1 - 3) = S0 := by omega
          have h3qr : 3 * (M * q + r) ≤ N * M + R + 2 := by omega
          have hNM_raw : (N + n1c) * M ≤ (2 * K0 + 1) * M := Nat.mul_le_mul_right M h2K
          have hK_m' : K0 * (M - 1) + K0 = K0 * M := by
            calc K0 * (M - 1) + K0 = K0 * (M - 1) + K0 * 1 := by rw [mul_one]
              _ = K0 * ((M - 1) + 1) := by rw [← Nat.mul_add]
              _ = K0 * M := by congr 1; omega
          have hS_m : S0 * (M - 1) + S0 = S0 * M := by
            calc S0 * (M - 1) + S0 = S0 * (M - 1) + S0 * 1 := by rw [mul_one]
              _ = S0 * ((M - 1) + 1) := by rw [← Nat.mul_add]
              _ = S0 * M := by congr 1; omega
          have hr_m : r * (M - 1) ≤ (M - 1) * (M - 1) := Nat.mul_le_mul_right (M - 1) (by omega)
          have hM_m : M * (M - 1) = (M - 1) * (M - 1) + (M - 1) := by
            calc M * (M - 1) = ((M - 1) + 1) * (M - 1) := by congr 1; omega
              _ = (M - 1) * (M - 1) + 1 * (M - 1) := Nat.add_mul _ _ _
              _ = (M - 1) * (M - 1) + (M - 1) := by rw [one_mul]
          have hSM : M * (M - 1) ≤ S0 * (M - 1) := Nat.mul_le_mul_right (M - 1) hS0_M
          have hslack : N * M + n1c + 1 ≤ 2 * (K0 * M) + M ∨ K0 + M ≤ S0 + 2 := by
            by_cases hn1 : 1 ≤ n1c
            · left
              have h1 : n1c + 1 ≤ n1c * M := by
                have := Nat.mul_le_mul_left n1c hM2; omega
              rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc] at hNM_raw; omega
            · right; omega
          have hNM : N * M + n1c ≤ 2 * (K0 * M) + M := by
            have h1 : n1c ≤ n1c * M := Nat.le_mul_of_pos_right n1c (by omega)
            rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc] at hNM_raw; omega
          have hK_m : K0 * (M - 1) + M * (M - 1) ≤ (S0 + 3) * (M - 1) := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (M - 1) (by omega)
          by_contra hgt
          have hq_ge : (S0 + 1) * M ≤ (q + r) * M := Nat.mul_le_mul_right M (by omega)
          have hqr_id : M * q + r + r * (M - 1) = (q + r) * M := by
            have h1 : r + r * (M - 1) = r * M := by
              calc r + r * (M - 1) = r * 1 + r * (M - 1) := by rw [mul_one]
                _ = r * (1 + (M - 1)) := by rw [← Nat.mul_add]
                _ = r * M := by congr 1; omega
            rw [Nat.add_mul, Nat.mul_comm M q, Nat.add_assoc, h1]
          rw [Nat.add_mul, one_mul] at hq_ge
          rw [Nat.add_mul] at hK_m
          rcases hslack with hsl | hsl
          · clear ha1 h12 h23 hsum hW1_4 hW2_2 hW12 hC1_3 hC2_2 hC12 hMC2 h2M hR hK0 hRW hd_c hq hr hqr hS0 hNM_raw
            omega
          · have hK_m2 : K0 * (M - 1) + M * (M - 1) ≤ (S0 + 2) * (M - 1) := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (M - 1) hsl
            rw [Nat.add_mul] at hK_m2
            clear ha1 h12 h23 hsum hW1_4 hW2_2 hW12 hC1_3 hC2_2 hC12 hMC2 h2M hR hK0 hRW hd_c hq hr hqr hS0 hNM_raw hK_m
            omega
    have hm : (M - 1) * q + q = M * q := by
      calc (M - 1) * q + q = (M - 1) * q + 1 * q := by rw [one_mul]
        _ = ((M - 1) + 1) * q := by rw [← Nat.add_mul]
        _ = M * q := by congr 1; omega
    rw [← hq]; omega
  · have hS0_eq : S0 = M - 1 := by omega
    have hs0_lt : a1 - 1 < 2 * M - 1 := by
      have hN_le : N ≤ 2 := by
        have : (W1 - 3) + (C1 - M) = 2 := by omega
        have : W1 ≤ 5 := by omega
        omega
      have hNM2 : N * M ≤ 2 * M := Nat.mul_le_mul_right M hN_le
      by_cases hM3 : 3 ≤ M
      · have : R ≤ 2 * M - 1 := by
          have : (W1 - 3) + (C1 - M) = 2 := by omega
          omega
        omega
      · have hM2e : M = 2 := by omega
        subst hM2e; omega
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    by_cases hltM : a1 - 1 < M
    · have : (a1 - 1) - S0 = 0 := by omega
      omega
    · have : 1 ≤ (a1 - 1) / M := Nat.div_pos (by omega) (by omega)
      have : (M - 1) * 1 ≤ (M - 1) * ((a1 - 1) / M) := Nat.mul_le_mul_left (M - 1) this
      rw [mul_one] at this; omega

private lemma branch4a_4a1_allM {d a1 a2 a3 W1 W2 C1 C2 M n1c N R C0 K0 S0 : ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (hW1_4 : 4 ≤ W1) (hW2_2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1_3 : 3 ≤ C1) (hC2_2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM2 : 2 ≤ M) (hMC2 : M ≤ C2) (hN1 : 1 ≤ N)
    (h2M : 2 * M ≤ R + 2)
    (hR : R = (C1 - 3) + (C2 - 2) + n1c)
    (hC0 : C0 = (C1 - 3) + n1c)
    (hK0 : K0 = W1 - 3) (hS0 : S0 = (W1 - 3) + (C1 - 3))
    (hRW : (W1 - 3) + (W2 - 2) = N + n1c)
    (hd_c : 5 + N * M + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hS0M : M ≤ S0 + 1) :
    ∃ kk0 kk1 kk2 : ℕ, kk0 + kk1 + kk2 = N ∧
      kk0 * M ≤ a1 - 1 ∧ kk1 * M ≤ a2 - 2 ∧ kk2 * M ≤ a3 - 2 ∧
      (a1 - 1) - kk0 * M ≤ C0 ∧ kk0 ≤ K0 ∧ ((a1 - 1) - kk0 * M) + kk0 ≤ S0 := by
  have hK0_pos : 1 ≤ K0 := by omega
  have hC0M : M ≤ C0 + 1 := by omega
  have h3s0 : 3 * (a1 - 1) ≤ N * M + R + 2 := by omega
  have hN_fit : N ≤ (a1 - 1) / M + (a2 - 2) / M + (a3 - 2) / M := by
    have h0 := Nat.lt_div_mul_add (a := a1 - 1) (b := M) (by omega)
    have h1 := Nat.lt_div_mul_add (a := a2 - 2) (b := M) (by omega)
    have h2 := Nat.lt_div_mul_add (a := a3 - 2) (b := M) (by omega)
    by_contra hlt
    have hmul : (((a1 - 1) / M + (a2 - 2) / M + (a3 - 2) / M) + 1) * M ≤ N * M := Nat.mul_le_mul_right M (by omega)
    simp only [Nat.add_mul, one_mul] at hmul; omega
  have hcond : ∀ lo0, lo0 = max (((a1 - 1) - C0 + M - 1) / M) (((a1 - 1) - S0 + M - 2) / (M - 1)) →
      lo0 ≤ min K0 ((a1 - 1) / M) ∧ lo0 ≤ N ∧ N ≤ min K0 ((a1 - 1) / M) + (a2 - 2) / M + (a3 - 2) / M := by
    intro lo0 hlo0
    have hdiv_C0 : ((a1 - 1) - C0 + M - 1) / M ≤ (a1 - 1) / M := by
      by_cases hle : a1 - 1 ≤ C0
      · have : (a1 - 1) - C0 + M - 1 = M - 1 := by omega
        rw [this, Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
      · exact Nat.div_le_div_right (by omega)
    have hdiv_S0 : ((a1 - 1) - S0 + M - 2) / (M - 1) ≤ (a1 - 1) / M :=
      branch4a_4a1_allM_divS0 ha1 h12 h23 hsum hW1_4 hW2_2 hW12 hC1_3 hC2_2 hC12 hM2 hMC2 hN1 h2M hR hK0 hS0 hRW hd_c hS0M
    have hdiv_C0K : ((a1 - 1) - C0 + M - 1) / M ≤ K0 := by
      clear hN_fit hdiv_C0 hdiv_S0 hlo0
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hNM : N * M ≤ (2 * K0 + 1) * M := Nat.mul_le_mul_right M (by omega)
      have h2C : R ≤ 2 * C0 + 1 := by omega
      have hKM2 : 1 * 2 ≤ K0 * M := Nat.mul_le_mul hK0_pos hM2
      rw [Nat.add_mul, one_mul, Nat.mul_assoc] at hNM
      rw [Nat.mul_comm M K0]; omega
    have hdiv_S0K : ((a1 - 1) - S0 + M - 2) / (M - 1) ≤ K0 := by
      clear hN_fit hdiv_C0 hdiv_S0 hdiv_C0K hlo0
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      by_cases hM3 : 3 ≤ M
      · have hNM : N * M + n1c ≤ 2 * (K0 * M) + M := by
          have h1 : (N + n1c) * M ≤ (2 * K0 + 1) * M := Nat.mul_le_mul_right M (by omega)
          have h2 : n1c ≤ n1c * M := Nat.le_mul_of_pos_right n1c (by omega)
          rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc] at h1; omega
        have h2C : R ≤ 2 * (C1 - 3) + 1 + n1c := by omega
        have hSC : K0 + (C1 - 3) = S0 := by omega
        have hkm : (M - 1) * K0 + K0 = K0 * M := by
          calc (M - 1) * K0 + K0 = (M - 1) * K0 + 1 * K0 := by rw [one_mul]
            _ = ((M - 1) + 1) * K0 := by rw [← Nat.add_mul]
            _ = M * K0 := by congr 1; omega
            _ = K0 * M := Nat.mul_comm _ _
        have hKM2 : 2 * 1 ≤ (M - 1) * K0 := Nat.mul_le_mul (by omega) hK0_pos
        omega
      · have hM2e : M = 2 := by omega
        subst hM2e; omega
    have hN_fitK : N ≤ K0 + (a2 - 2) / M + (a3 - 2) / M := by
      clear hdiv_C0 hdiv_S0 hdiv_C0K hdiv_S0K hlo0
      by_cases hK : K0 ≤ (a1 - 1) / M
      · have h1 : (a1 - 1) / M ≤ (a2 - 2) / M + 1 := by
          have hdiv := Nat.lt_div_mul_add (a := a2 - 2) (b := M) (by omega)
          have hmul := Nat.div_mul_le_self (a1 - 1) M
          by_contra hlt
          have hm2 := Nat.mul_le_mul_right M (by omega : (a2 - 2) / M + 2 ≤ (a1 - 1) / M)
          rw [Nat.add_mul] at hm2; omega
        have h2 : (a1 - 1) / M ≤ (a3 - 2) / M + 1 := by
          have hdiv := Nat.lt_div_mul_add (a := a3 - 2) (b := M) (by omega)
          have hmul := Nat.div_mul_le_self (a1 - 1) M
          by_contra hlt
          have hm2 := Nat.mul_le_mul_right M (by omega : (a3 - 2) / M + 2 ≤ (a1 - 1) / M)
          rw [Nat.add_mul] at hm2; omega
        have : N ≤ 2 * K0 + 1 := by omega
        by_cases hK2' : 2 ≤ K0
        · omega
        · have hK1 : K0 = 1 := by omega
          by_contra hlt
          have h2' := Nat.lt_div_mul_add (a := a2 - 2) (b := M) (by omega)
          have h3' := Nat.lt_div_mul_add (a := a3 - 2) (b := M) (by omega)
          have h20 : (a2 - 2) / M = 0 := by
            by_contra hpos
            have h3ge := Nat.div_le_div_right (c := M) (by omega : a2 - 2 ≤ a3 - 2)
            omega
          have h3mul : ((a3 - 2) / M + 1) * M ≤ (N - 1) * M := Nat.mul_le_mul_right M (by omega)
          have hN1m : (N - 1) * M + M = N * M := by
            calc (N - 1) * M + M = (N - 1) * M + 1 * M := by rw [one_mul]
              _ = ((N - 1) + 1) * M := by rw [← Nat.add_mul]
              _ = N * M := by congr 1; omega
          simp only [h20, zero_mul, zero_add] at h2'
          rw [Nat.add_mul, one_mul] at h3mul
          omega
      · omega
    have hlo_N : lo0 ≤ N := by
      clear hN_fit hdiv_C0 hdiv_S0 hdiv_C0K hdiv_S0K hN_fitK
      have hA : ((a1 - 1) - C0 + M - 1) / M ≤ N := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have h2C : R ≤ 2 * C0 + 1 := by omega
        have hNM2 : 1 * 2 ≤ N * M := Nat.mul_le_mul hN1 hM2
        rw [Nat.mul_comm M N]; omega
      have hB : ((a1 - 1) - S0 + M - 2) / (M - 1) ≤ N := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hkm : (M - 1) * N + N = N * M := by
          calc (M - 1) * N + N = (M - 1) * N + 1 * N := by rw [one_mul]
            _ = ((M - 1) + 1) * N := by rw [← Nat.add_mul]
            _ = M * N := by congr 1; omega
            _ = N * M := Nat.mul_comm _ _
        have h2S : R + N ≤ 2 * S0 + 2 := by omega
        have hMN1 : 1 * 1 ≤ (M - 1) * N := Nat.mul_le_mul (by omega) hN1
        omega
      rw [hlo0]; exact max_le hA hB
    exact ⟨by rw [hlo0]; exact le_min (max_le hdiv_C0K hdiv_S0K) (max_le hdiv_C0 hdiv_S0),
      hlo_N, by rcases min_choice K0 ((a1 - 1) / M) with h | h <;> rw [h]; exact hN_fitK; exact hN_fit⟩
  exact pack3_all_M_one_bin (M := M) (R := R) (C0 := C0) hM2 N (a1 - 1) (a2 - 2) (a3 - 2) K0 S0
    (by clear hN_fit hcond; omega)
    (by
      clear hN_fit hcond
      have h2C : R ≤ 2 * C0 + 1 := by omega
      rcases min_choice K0 N with h | h <;> rw [h]
      · have hNM : N * M ≤ (2 * K0 + 1) * M := Nat.mul_le_mul_right M (by omega)
        have hKM2 : 1 * 2 ≤ K0 * M := Nat.mul_le_mul hK0_pos hM2
        rw [Nat.add_mul, one_mul, Nat.mul_assoc] at hNM; omega
      · have hNM2 : 1 * 2 ≤ N * M := Nat.mul_le_mul hN1 hM2; omega)
    (by
      clear hN_fit hcond
      rcases min_choice K0 N with h | h <;> rw [h]
      · by_cases hM3 : 3 ≤ M
        · have hNM : N * M + n1c ≤ 2 * (K0 * M) + M := by
            have h1 : (N + n1c) * M ≤ (2 * K0 + 1) * M := Nat.mul_le_mul_right M (by omega)
            have h2 : n1c ≤ n1c * M := Nat.le_mul_of_pos_right n1c (by omega)
            rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc] at h1; omega
          have h2C : R ≤ 2 * (C1 - 3) + 1 + n1c := by omega
          have hkm : K0 * (M - 1) + K0 = K0 * M := by
            calc K0 * (M - 1) + K0 = K0 * (M - 1) + K0 * 1 := by rw [mul_one]
              _ = K0 * ((M - 1) + 1) := by rw [← Nat.mul_add]
              _ = K0 * M := by congr 1; omega
          have hKM2 : 1 * 2 ≤ K0 * (M - 1) := Nat.mul_le_mul hK0_pos (by omega)
          omega
        · have hM2e : M = 2 := by omega
          subst hM2e; omega
      · have h2S : R + N ≤ 2 * S0 + 2 := by omega
        have hkm : N * (M - 1) + N = N * M := by
          calc N * (M - 1) + N = N * (M - 1) + N * 1 := by rw [mul_one]
            _ = N * ((M - 1) + 1) := by rw [← Nat.mul_add]
            _ = N * M := by congr 1; omega
        have h1 : 1 * 1 ≤ N * (M - 1) := Nat.mul_le_mul hN1 (by omega)
        omega)
    hN_fit
    hcond

private lemma branch4a_4a1_main {d a1 a2 a3 W1 W2 C1 C2 M n1b n1c : ℕ} {a b c : Multiset ℕ}
    {tail : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hW1_4 : 4 ≤ W1) (hW2_2 : 2 ≤ W2) (hW12 : W2 ≤ W1)
    (hC1_3 : 3 ≤ C1) (hC2_2 : 2 ≤ C2) (hC12 : C2 ≤ C1)
    (hM2 : 2 ≤ M) (hMC2 : M ≤ C2)
    (hit_pw : (M :: tail).Pairwise (· ≥ ·))
    (hit_ge2 : ∀ x ∈ M :: tail, 2 ≤ x)
    (hMT_b : ∀ x ∈ M :: tail, 2 ≤ x ∧ x ≤ M)
    (h2M : 2 * M ≤ (C1 - 3) + (C2 - 2) + n1c + 2)
    (hRW : (W1 - 3) + (W2 - 2) = (M :: tail).length + n1c)
    (hn1b : n1b = ((M :: tail).sum - (M :: tail).length) + ((C1 - 3) + (C2 - 2)))
    (hd_c : 5 + (M :: tail).sum + ((C1 - 3) + (C2 - 2)) + n1c = d)
    (hb_to : b = W1 ::ₘ (([W2] : List ℕ) : Multiset ℕ) + Multiset.replicate n1b 1)
    (hc_to : c = C1 ::ₘ ((([C2] : List ℕ) : Multiset ℕ) + ((M :: tail : List ℕ) : Multiset ℕ) + Multiset.replicate n1c 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨R, hR⟩ : ∃ v, v = (C1 - 3) + (C2 - 2) + n1c := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ v, v = (C1 - 3) + n1c := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ v, v = W1 - 3 := ⟨_, rfl⟩
  obtain ⟨S0, hS0⟩ : ∃ v, v = (W1 - 3) + (C1 - 3) := ⟨_, rfl⟩
  have hK0_pos : 1 ≤ K0 := by omega
  have hC0M : M ≤ C0 + 1 := by omega
  have hS0M : M ≤ S0 + 1 := by
    by_contra hbad
    have : W1 = 4 ∧ C1 = M := by omega
    have : (M :: tail).length + n1c ≤ 3 := by omega
    simp at this; omega
  have hpack : ∃ B0 B1 B2 : List ℕ,
      (B0 : Multiset ℕ) + (B1 : Multiset ℕ) + (B2 : Multiset ℕ) = ((M :: tail : List ℕ) : Multiset ℕ) ∧
      B0.sum ≤ a1 - 1 ∧ B1.sum ≤ a2 - 2 ∧ B2.sum ≤ a3 - 2 ∧
      (a1 - 1) - B0.sum ≤ C0 ∧ B0.length ≤ K0 ∧ ((a1 - 1) - B0.sum) + B0.length ≤ S0 := by
    by_cases hlast : (M :: tail).getLast (List.cons_ne_nil M tail) + 1 ≤ M
    · have hM3 : 3 ≤ M := by have := hMT_b _ (List.getLast_mem (List.cons_ne_nil M tail)); omega
      have hlast_all : ∀ hne : (M :: tail) ≠ [], (M :: tail).getLast hne + 1 ≤ M := fun _ => hlast
      have h3K0 : (M :: tail).length ≤ 3 * K0 := by omega
      have htake3 : (M :: tail).sum ≤ 3 * ((M :: tail).take K0).sum := sum_le_mul_take hit_pw hK0_pos h3K0
      have hsub3 : (M :: tail).sum - (M :: tail).length ≤ 3 * (((M :: tail).take K0).sum - min K0 (M :: tail).length) :=
        sum_sub_len_le_mul_take hit_pw hit_ge2 hK0_pos h3K0
      have hT0_ge : 2 * min K0 (M :: tail).length ≤ ((M :: tail).take K0).sum := sum_take_ge_len_mul2 hit_ge2 K0
      have htsl : (M :: tail).length ≤ (M :: tail).sum := by have := exL_sum_add (M :: tail) hit_ge2; omega
      have h0C : a1 - 1 ≤ C0 + ((M :: tail).take K0).sum := by
        have h3s0 : 3 * (a1 - 1) ≤ (M :: tail).sum + R + 2 := by omega
        have h3C0 : R ≤ 3 * C0 := by omega
        omega
      have h0S : (a1 - 1) + min K0 (M :: tail).length ≤ S0 + ((M :: tail).take K0).sum := by
        have h3s0 : 3 * (a1 - 1) ≤ (M :: tail).sum + R + 2 := by omega
        have h3S0 : (M :: tail).length + R + 2 ≤ 3 * S0 + 3 := by omega
        by_cases hbig : (M :: tail).length + R + 2 ≤ 3 * S0
        · omega
        · have htake1 : M ≤ ((M :: tail).take K0).sum := by
            cases K0 with | zero => omega | succ k => simp
          by_cases hKL : (M :: tail).length ≤ K0
          · rw [List.take_of_length_le hKL, Nat.min_eq_right hKL]; omega
          · have hK1_or : K0 = 1 ∨ 2 ≤ K0 := by omega
            rcases hK1_or with hK1 | hK2
            · have hN3 : (M :: tail).length ≤ 3 := by omega
              have hsum_le : (M :: tail).sum ≤ 3 * M - 1 := by
                have hsp := (List.dropLast_append_getLast (List.cons_ne_nil M tail)).symm
                have hdl_le : ∀ z ∈ (M :: tail).dropLast, z ≤ M := fun z hz =>
                  (hMT_b z (by rw [hsp]; exact List.mem_append_left _ hz)).2
                have hdl_sum : ∀ (A : List ℕ), (∀ z ∈ A, z ≤ M) → A.sum ≤ A.length * M := by
                  intro A hA; induction A with | nil => simp | cons z s ihs =>
                    have := hA z List.mem_cons_self; have := ihs (fun w hw => hA w (List.mem_cons_of_mem z hw))
                    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at *; omega
                have h1 := hdl_sum _ hdl_le
                have hlen_dl : ((M :: tail).dropLast).length + 1 = (M :: tail).length := by
                  conv_rhs => rw [hsp]
                  simp only [List.length_append, List.length_singleton]
                have hsum_sp : ((M :: tail).dropLast).sum + (M :: tail).getLast (List.cons_ne_nil M tail) = (M :: tail).sum := by
                  conv_rhs => rw [hsp]
                  simp only [List.sum_append, List.sum_singleton]
                have hmul : ((M :: tail).dropLast).length * M ≤ 2 * M := Nat.mul_le_mul_right M (by omega)
                omega
              have : 3 * (a1 - 1) ≤ (3 * M - 1) + (2 * (C1 - 3) + 2) + 2 := by omega
              rw [Nat.min_eq_left (by omega : K0 ≤ (M :: tail).length)]
              omega
            · have h1 := sum_sub_len_le_mul_take hit_pw hit_ge2 hK0_pos h3K0
              have : 2 * S0 + 2 ≥ (M :: tail).length + R := by omega
              omega
      exact pack3_one_bin_ok (R := R) (M := M) (RB0 := C1 - 3) (C0 := C0)
        (by omega) (by omega) hC0M (by omega)
        (M :: tail) (a1 - 1) (a2 - 2) (a3 - 2) K0 S0 hMT_b hlast_all (by omega) (by omega) h0C h0S
    · have hallM : M :: tail = List.replicate (M :: tail).length M := by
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
      have hN1 : 1 ≤ N := by rw [hN]; simp
      have hsumM : (M :: tail).sum = N * M := by rw [hallM, ← hN, List.sum_replicate, smul_eq_mul]
      rcases branch4a_4a1_allM ha1 h12 h23 hsum hW1_4 hW2_2 hW12 hC1_3 hC2_2 hC12 hM2 hMC2 hN1
          (by omega) hR hC0 hK0 hS0 (by omega) (by rw [← hsumM]; exact hd_c) hS0M with
        ⟨kk0, kk1, kk2, hks, h0m, h1m, h2m, hC0', hK0', hS0'⟩
      refine ⟨List.replicate kk0 M, List.replicate kk1 M, List.replicate kk2 M, ?_,
        by simp only [List.sum_replicate, smul_eq_mul]; exact h0m,
        by simp only [List.sum_replicate, smul_eq_mul]; exact h1m,
        by simp only [List.sum_replicate, smul_eq_mul]; exact h2m,
        by simp only [List.sum_replicate, smul_eq_mul]; exact hC0',
        by simp only [List.length_replicate]; exact hK0',
        by simp only [List.sum_replicate, smul_eq_mul, List.length_replicate]; exact hS0'⟩
      rw [hallM, ← hN]; simp only [Multiset.coe_replicate, ← Multiset.replicate_add, hks]
  rcases hpack with ⟨B0, B1, B2, hperm, hb0, hb1, hb2, hC0', hK0', hS0'⟩
  have hB_len : B0.length + B1.length + B2.length = (M :: tail).length := by
    have := congrArg Multiset.card hperm; simpa [Nat.add_assoc] using this
  have hB_sum : B0.sum + B1.sum + B2.sum = (M :: tail).sum := by
    have := congrArg Multiset.sum hperm; simpa [Nat.add_assoc] using this
  have htsl : (M :: tail).length ≤ (M :: tail).sum := by have := exL_sum_add (M :: tail) hit_ge2; omega
  exact thetaOpp_exec (K := 2) (f0 := 1) (f1 := 2) (f2 := 2)
    (wb := [W2]) (cb := [C2]) (items := M :: tail) (B0 := B0) (B1 := B1) (B2 := B2)
    ha_eq hb_to hc_to hsum le_rfl (by omega) hC1_3
    rfl (List.pairwise_singleton _ _) (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
    rfl (List.pairwise_singleton _ _) (fun x hx => by simp at hx; omega) (fun x hx => by simp at hx; omega)
    hit_ge2
    (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact hRW)
    (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact hn1b)
    (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact hd_c)
    le_rfl (by decide) (by decide) ⟨by omega, by decide⟩ ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩ rfl (Or.inl rfl)
    hperm hb0 hb1 hb2
    (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega)
    (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add]; omega)
    (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega)
    (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _)
    (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega)
    (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add]; exact Nat.zero_le _)

private lemma branch4a_h2 {d a1 a2 a3 : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (hK2 : (b.filter (2 ≤ ·)).card = 2) (hC1_ex : ∃ y ∈ c, 3 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf := branch_ge2_facts hb hc hcard h1bc hk
  set K := (b.filter (2 ≤ ·)).card
  set k2c := (c.filter (2 ≤ ·)).card
  set n1b := b.count 1
  set n1c := c.count 1
  rcases hf with ⟨hbcard, hccard, hn1_ge, h2K_le, hK_ge1, hMb_ex⟩
  have hb_drop := toDesc_drop_eq_ones hb.1
  have hc_drop := toDesc_drop_eq_ones hc.1
  let bg := (toDesc b).take 2
  let cg := (toDesc c).take k2c
  have hbg_len : bg.length = 2 := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hcg_len : cg.length = k2c := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hbg_pw : bg.Pairwise (· ≥ ·) := (toDesc_pairwise b).sublist (List.take_sublist _ _)
  have hcg_pw : cg.Pairwise (· ≥ ·) := (toDesc_pairwise c).sublist (List.take_sublist _ _)
  have hbg_ge2 : ∀ x ∈ bg, 2 ≤ x := toDesc_take_ge2 (by omega)
  have hcg_ge2 : ∀ y ∈ cg, 2 ≤ y := toDesc_take_ge2 le_rfl
  have hb_sp : b = (bg : Multiset ℕ) + Multiset.replicate n1b 1 := by
    have h1 : b = (bg : Multiset ℕ) + ((toDesc b).drop 2 : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have h2 := hb_drop.2
    change ((toDesc b).drop K : Multiset ℕ) = Multiset.replicate n1b 1 at h2
    rw [hK2] at h2; rw [h2] at h1; exact h1
  have hc_sp : c = (cg : Multiset ℕ) + Multiset.replicate n1c 1 := by
    have h1 : c = (cg : Multiset ℕ) + ((toDesc c).drop k2c : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    rw [hc_drop.2] at h1; exact h1
  rcases List.length_eq_two.mp hbg_len with ⟨W1, W2, hbg_eq⟩
  have hk2c_ge2 : 2 ≤ k2c := by omega
  rcases List.exists_cons_of_ne_nil (l := cg) (by intro h; rw [h] at hcg_len; simp at hcg_len; omega) with ⟨C1, cg1, hcg_c1⟩
  rcases List.exists_cons_of_ne_nil (l := cg1) (by
    intro h; have := congrArg List.length hcg_c1; rw [hcg_len, h] at this; simp at this; omega) with ⟨C2, items, hcg_c2⟩
  have hcg_eq : cg = C1 :: C2 :: items := by rw [hcg_c1, hcg_c2]
  have hW1_3 : 3 ≤ W1 := by
    rcases hMb_ex with ⟨x, hxb, hx3⟩
    have hx_in : x ∈ bg := by
      rw [hb_sp, Multiset.mem_add] at hxb
      rcases hxb with h | h; exact Multiset.mem_coe.mp h; exfalso; have := (Multiset.mem_replicate.mp h).2; omega
    have := list_head_ge_all (hbg_eq ▸ hbg_pw) x (hbg_eq ▸ hx_in); omega
  have hW2_2 : 2 ≤ W2 := hbg_ge2 W2 (by rw [hbg_eq]; simp)
  have hW12 : W2 ≤ W1 := (List.pairwise_cons.mp (hbg_eq ▸ hbg_pw)).1 W2 (by simp)
  have hC1_3 : 3 ≤ C1 := by
    rcases hC1_ex with ⟨y, hyc, hy3⟩
    have hy_in : y ∈ cg := by
      rw [hc_sp, Multiset.mem_add] at hyc
      rcases hyc with h | h; exact Multiset.mem_coe.mp h; exfalso; have := (Multiset.mem_replicate.mp h).2; omega
    have := list_head_ge_all (hcg_eq ▸ hcg_pw) y (hcg_eq ▸ hy_in); omega
  have hC2_2 : 2 ≤ C2 := hcg_ge2 C2 (by rw [hcg_eq]; simp)
  have hC12 : C2 ≤ C1 := (List.pairwise_cons.mp (hcg_eq ▸ hcg_pw)).1 C2 (by simp)
  have hit_pw : items.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp (hcg_eq ▸ hcg_pw)).2).2
  have hit_le : ∀ x ∈ items, x ≤ C2 := (List.pairwise_cons.mp (List.pairwise_cons.mp (hcg_eq ▸ hcg_pw)).2).1
  have hit_ge2 : ∀ x ∈ items, 2 ≤ x := fun x hx => hcg_ge2 x (by rw [hcg_eq]; simp [hx])
  have hit_sl : items.length ≤ items.sum := by have := exL_sum_add items hit_ge2; omega
  have hb_eq : b = W1 ::ₘ W2 ::ₘ Multiset.replicate n1b 1 := by
    rw [hb_sp, hbg_eq]; simp only [mcoe_cons, Multiset.coe_nil, zero_add, mcons_eq_add]; abel
  have hc_eq : c = C1 ::ₘ C2 ::ₘ ((items : Multiset ℕ) + Multiset.replicate n1c 1) := by
    rw [hc_sp, hcg_eq]; simp only [mcoe_cons, mcons_eq_add]; abel
  have hb_sum : W1 + W2 + n1b = d := by
    have := hb.2.1; rw [hb_eq] at this; simp at this; omega
  have hc_sum : C1 + C2 + items.sum + n1c = d := by
    have := hc.2.1; rw [hc_eq] at this; simp at this; omega
  have hk2c_eq : k2c = items.length + 2 := by
    have := congrArg List.length hcg_eq; rw [hcg_len] at this; simp at this; omega
  have hRW : (W1 - 3) + (W2 - 2) = items.length + n1c := by omega
  have hn1b : n1b = (items.sum - items.length) + ((C1 - 3) + (C2 - 2)) := by omega
  have hd_c : 5 + items.sum + ((C1 - 3) + (C2 - 2)) + n1c = d := by omega
  have hgcd_c : c.gcd = 1 := hc.2.2.2
  have hb_to : b = W1 ::ₘ (([W2] : List ℕ) : Multiset ℕ) + Multiset.replicate n1b 1 := by
    rw [hb_eq]; simp only [Multiset.coe_singleton, mcons_eq_add]; abel
  have hc_to : c = C1 ::ₘ ((([C2] : List ℕ) : Multiset ℕ) + (items : Multiset ℕ) + Multiset.replicate n1c 1) := by
    rw [hc_eq]; simp only [Multiset.coe_singleton, mcons_eq_add]; abel
  clear hb hc hcard h1bc hk hK2 hC1_ex hbcard hccard hn1_ge h2K_le hK_ge1 hMb_ex hb_drop hc_drop hbg_len hcg_len
    hbg_pw hcg_pw hbg_ge2 hcg_ge2 hb_sp hc_sp hbg_eq hcg_c1 hcg_c2 hcg_eq hk2c_ge2 hb_sum hc_sum hk2c_eq bg cg cg1 K k2c
  cases items with
  | nil =>
    simp only [List.length_nil, List.sum_nil, add_zero, zero_add, Nat.sub_zero] at hRW hn1b hd_c
    have ha1_le_C0 : a1 - 1 ≤ (C1 - 3) + n1c := by
      by_contra hbad
      have : a1 = 3 ∧ a2 = 3 ∧ a3 = 3 := by omega
      rw [this.1, this.2.1, this.2.2] at hgcd_a; simp at hgcd_a
    have ha1_le_S0 : a1 - 1 ≤ (W1 - 3) + (C1 - 3) := by
      by_contra hbad
      have : a1 = 3 ∧ a2 = 3 ∧ a3 = 3 := by omega
      rw [this.1, this.2.1, this.2.2] at hgcd_a; simp at hgcd_a
    exact thetaOpp_exec (K := 2) (f0 := 1) (f1 := 2) (f2 := 2)
      (wb := [W2]) (cb := [C2]) (items := []) (B0 := []) (B1 := []) (B2 := [])
      ha_eq hb_to hc_to hsum le_rfl hW1_3 hC1_3
      rfl (List.pairwise_singleton _ _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW2_2)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW12)
      rfl (List.pairwise_singleton _ _)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hC2_2)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hC12)
      (fun _ hx => by simp at hx)
      (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, add_zero, zero_add]; exact hRW)
      (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, Nat.sub_zero, add_zero, zero_add]; exact hn1b)
      (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact hd_c)
      le_rfl (by decide) (by decide) ⟨by omega, by decide⟩ ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩ rfl (Or.inl rfl)
      (by simp) (by simp only [List.sum_nil]; exact Nat.zero_le _) (by simp only [List.sum_nil]; exact Nat.zero_le _) (by simp only [List.sum_nil]; exact Nat.zero_le _)
      (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, add_zero, zero_add]; omega)
      (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, List.length_nil, zero_add]; exact Nat.zero_le _)
      (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.sub_zero]; omega)
      (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _)
      (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, add_zero, Nat.sub_zero]; omega)
      (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add]; exact Nat.zero_le _)
  | cons M tail =>
    have hM2 : 2 ≤ M := hit_ge2 M List.mem_cons_self
    have hMC2 : M ≤ C2 := hit_le M List.mem_cons_self
    have hMT_b : ∀ x ∈ M :: tail, 2 ≤ x ∧ x ≤ M := fun x hx =>
      ⟨hit_ge2 x hx, list_head_ge_all hit_pw x hx⟩
    by_cases h2M : 2 * M ≤ (C1 - 3) + (C2 - 2) + n1c + 2
    · by_cases hW1_3' : W1 = 3
      · have hW2_3 : W2 = 3 := by simp only [List.length_cons] at hRW; omega
        have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hRW; omega)
        have hn1c0 : n1c = 0 := by simp only [htail_nil, List.length_singleton] at hRW; omega
        subst htail_nil
        simp only [List.length_singleton, List.sum_singleton] at hRW hn1b hd_c
        by_cases hfit0 : a1 - 1 ≤ C1 - 3 ∧ M ≤ a3 - 2
        · exact thetaOpp_exec (K := 2) (f0 := 1) (f1 := 2) (f2 := 2)
            (wb := [W2]) (cb := [C2]) (items := [M]) (B0 := []) (B1 := []) (B2 := [M])
            ha_eq hb_to hc_to hsum le_rfl hW1_3 hC1_3
            rfl (List.pairwise_singleton _ _)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW2_2)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact hW12)
            rfl (List.pairwise_singleton _ _)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact hC2_2)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact hC12)
            hit_ge2
            (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, add_zero]; exact hRW)
            (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton, add_zero]; exact hn1b)
            (by simp only [exL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact hd_c)
            le_rfl (by decide) (by decide) ⟨by omega, by decide⟩ ⟨by omega, le_rfl⟩ ⟨by omega, le_rfl⟩ rfl (Or.inl rfl)
            (by simp) (by simp only [List.sum_nil]; exact Nat.zero_le _) (by simp only [List.sum_nil]; exact Nat.zero_le _)
            (by simp only [List.sum_singleton]; exact hfit0.2)
            (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, List.length_singleton, add_zero]; omega)
            (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, List.length_nil, zero_add]; exact Nat.zero_le _)
            (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.sum_singleton, add_zero, Nat.sub_zero]; omega)
            (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil]; exact Nat.zero_le _)
            (by simp only [exL, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, List.length_singleton, add_zero, Nat.sub_zero]; omega)
            (by simp only [exL, Nat.sub_self, Nat.reduceSub, List.drop_zero, List.drop_succ_cons, List.drop_nil, List.map_nil, List.sum_nil, zero_add]; exact Nat.zero_le _)
        · have hc_ts : c = M ::ₘ C2 ::ₘ C1 ::ₘ
              ((([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) + Multiset.replicate 0 1) := by
            rw [hc_eq, hn1c0]; simp only [mcoe_cons, Multiset.coe_nil, Multiset.replicate_zero, add_zero, mcons_eq_add]; abel
          have hnot333 : ¬ (a1 = 3 ∧ a2 = 3 ∧ a3 = 3) := by
            rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hgcd_a; simp at hgcd_a
          have hcap1 : a1 - 2 ≤ (M - 2) + (C2 - 2) := by
            clear ha_eq hb_eq hc_eq hb_to hc_to hc_ts hit_pw hit_le hit_ge2 hit_sl hMT_b hgcd_a hgcd_c
            omega
          have hcap2 : a2 - 2 ≤ (M - 2) + (C1 - 2) := by
            clear ha_eq hb_eq hc_eq hb_to hc_to hc_ts hit_pw hit_le hit_ge2 hit_sl hMT_b hgcd_a hgcd_c
            omega
          have hcap3 : a3 - 2 ≤ (C2 - 2) + (C1 - 2) := by
            clear ha_eq hb_eq hc_eq hb_to hc_to hc_ts hit_pw hit_le hit_ge2 hit_sl hMT_b hgcd_a hgcd_c
            omega
          exact branch4a_ts2_realize ha_eq hb_eq hc_ts hsum hW1_3 (by omega) hM2 hC2_2 (by omega) ha1 (by omega) (by omega)
            (fun _ hx => by simp at hx) (fun _ hx => by simp at hx) (fun _ hx => by simp at hx)
            (by simp only [List.sum_nil]; exact Nat.zero_le _) (by simp only [List.sum_nil]; exact Nat.zero_le _) (by simp only [List.sum_nil]; exact Nat.zero_le _)
            (by simp only [List.length_nil]; omega) (by simp only [List.sum_nil, List.length_nil]; omega)
            (by simp only [List.sum_nil, Nat.sub_zero]; omega)
            (by simp only [List.sum_nil, Nat.sub_zero]; omega)
      · exact branch4a_4a1_main ha1 h12 h23 hsum ha_eq (by omega) hW2_2 hW12 hC1_3 hC2_2 hC12
          hM2 hMC2 hit_pw hit_ge2 hMT_b h2M hRW hn1b hd_c hb_to hc_to
    · by_cases hM2' : M = 2
      · have hall2 : M :: tail = List.replicate (M :: tail).length 2 := by
          rw [List.eq_replicate_iff]
          exact ⟨rfl, fun x hx => by have := hMT_b x hx; omega⟩
        obtain ⟨N, hN⟩ : ∃ v, v = (M :: tail).length := ⟨_, rfl⟩
        have hsum2 : (M :: tail).sum = 2 * N := by rw [hall2, ← hN, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
        have hc_m2 : c = C1 ::ₘ C2 ::ₘ (Multiset.replicate N 2 + Multiset.replicate n1c 1) := by
          rw [hc_eq, hall2, ← hN, Multiset.coe_replicate]
        have hN_pos : 1 ≤ N := by rw [hN]; simp only [List.length_cons]; omega
        exact branch4a_m2 hd8 ha1 h12 h23 hsum ha_eq hgcd_a hW1_3 hW2_2 hW12 hC1_3 hC2_2 hC12
          hN_pos (by omega) (by rw [hN]; exact hRW)
          (by rw [← hN, hsum2] at hn1b; omega)
          (by rw [hsum2] at hd_c; exact hd_c) hb_eq hc_m2
      · have hM3 : 3 ≤ M := by omega
        have ht_pw : tail.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hit_pw).2
        have ht_b : ∀ x ∈ tail, 2 ≤ x ∧ x ≤ M := fun x hx => hMT_b x (List.mem_cons_of_mem M hx)
        have ht_ge2 : ∀ x ∈ tail, 2 ≤ x := fun x hx => (ht_b x hx).1
        have ht_sl : tail.length ≤ tail.sum := by have := exL_sum_add tail ht_ge2; omega
        have hc_m3 : c = C1 ::ₘ C2 ::ₘ M ::ₘ ((tail : Multiset ℕ) + Multiset.replicate n1c 1) := by
          rw [hc_eq]; simp only [mcoe_cons, mcons_eq_add]; abel
        exact branch4a_mge3_tight hd8 ha1 h12 h23 hsum ha_eq hgcd_c hW1_3 hW2_2 hW12 hC1_3 hC2_2 hC12
          hM3 hMC2 ht_pw ht_b (by omega) (by simp only [List.length_cons] at hRW; exact hRW)
          (by simp only [List.sum_cons, List.length_cons] at hn1b; omega)
          (by simp only [List.sum_cons] at hd_c; omega) hb_eq hc_m3

end OMA.H2_aist_zieve_three_branch_points

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d a1 a2 a3 hd8 ha1 h12 h23 hsum a b c ha hb hc ha_eq h1bc _ _ hcard hk hK2 hC1
  have hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ha.2.2.2, Multiset.dvd_gcd]
    intro x hx
    rw [ha_eq] at hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  exact OMA.H2_aist_zieve_three_branch_points.branch4a_h2 hd8 ha1 h12 h23 hsum ha_eq hgcd_a
    hb hc hcard h1bc hk hK2 hC1
