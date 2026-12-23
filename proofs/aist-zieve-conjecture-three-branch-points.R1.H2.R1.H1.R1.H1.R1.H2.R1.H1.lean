import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Proof of hypothesis H1 of reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Proves H1 (Branches 1-3: K >= a1 + a2 - 1, K = 1, or forall y in c, y <= 2) unconditionally
-- for all d >= 8 using four subdivided 3-face base cores (ThetaOpp, Fig8, ThetaSame / K_{2,3},
-- DumbEven), the single-face forest constructor grow_face, HasTriCore with Hall surplus flow,
-- greedy 3-bin star packing, and a sliding-window 2-arc vertex assignment lemma.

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

private def HasFaceCore (d f0 : ℕ) (a_other W_act B_act b_fixed c_fixed : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (f : Fin d) (wL bL : List (Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x f = f0 ∧ fullCycleType x = f0 ::ₘ a_other ∧
    wL.Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ u ∈ wL, x.SameCycle f (y u)) ∧
    (wL.map (oL y) : Multiset ℕ) = W_act ∧
    fullCycleType y = W_act + b_fixed ∧
    bL.Pairwise (fun a b => ¬ z.SameCycle a b) ∧
    (∀ e ∈ bL, x.SameCycle f (y e)) ∧
    (bL.map (oL z) : Multiset ℕ) = B_act ∧
    fullCycleType z = B_act + c_fixed

private lemma face_opW {d f0 w : ℕ} {a_other W_rest B_act b_fixed c_fixed : Multiset ℕ}
    (h : HasFaceCore d f0 a_other (w ::ₘ W_rest) B_act b_fixed c_fixed) :
    HasFaceCore (d + 1) (f0 + 1) a_other ((w + 1) ::ₘ W_rest) (1 ::ₘ B_act) b_fixed c_fixed := by
  rcases h with ⟨x, y, z, f, wL, bL, hxyz, htr, hof, hfx, hwpw, hwf, hwmap, hfy, hbpw, hbf, hbmap, hfz⟩
  have hwmem : w ∈ (wL.map (oL y) : Multiset ℕ) := by rw [hwmap]; simp
  rw [Multiset.mem_coe, List.mem_map] at hwmem
  rcases hwmem with ⟨u, hu_mem, hu_len⟩
  rcases lift_opW hxyz htr u with
    ⟨hmul, htr', hfx', hfy', hfz', _, hoz0, hx_ij, _, hx_se, hface_e, hface_0,
     hy_ij, hy_ne, hy_se, hz_ij, hz_oL, hz_not0⟩
  let x' := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y' := ext0 y * swap u.succ (0 : Fin (d + 1))
  let z' := ext0 z
  have huf : x.SameCycle f (y u) := hwf u hu_mem
  have hofx : oL x (y u) = f0 := by rw [← oL_of_sameCycle huf, hof]
  have hof' : oL x' f.succ = f0 + 1 := by
    rw [hx_se f huf.symm, hof]
  have hfx_eq : fullCycleType x' = (f0 + 1) ::ₘ a_other := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {f0} = ((f0 + 1) ::ₘ a_other) + {f0} := by
      calc fullCycleType x' + {f0} = f0 ::ₘ a_other + {f0 + 1} := hfx'
        _ = (f0 + 1) ::ₘ a_other + {f0} := by
          simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = ((w + 1) ::ₘ W_rest) + b_fixed := by
    rw [hu_len, hfy] at hfy'
    have h1 : fullCycleType y' + {w} = (((w + 1) ::ₘ W_rest) + b_fixed) + {w} := by
      calc fullCycleType y' + {w} = (w ::ₘ W_rest + b_fixed) + {w + 1} := hfy'
        _ = ((w + 1) ::ₘ W_rest + b_fixed) + {w} := by
          simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfz_eq : fullCycleType z' = (1 ::ₘ B_act) + c_fixed := by
    rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hwmap' : ((wL.map Fin.succ).map (oL y') : Multiset ℕ) = (w + 1) ::ₘ W_rest := by
    have hupd := list_map_update_one hu_mem hwpw (f := oL y) (f' := fun v => oL y' v.succ)
      (hy_se u (SameCycle.refl y u)) (fun v _ hnv => hy_ne v hnv)
    rw [List.map_map]
    rw [hwmap, hu_len] at hupd
    have h1 : ((wL.map (oL y' ∘ Fin.succ)) : Multiset ℕ) + {w} = ((w + 1) ::ₘ W_rest) + {w} := by
      calc ((wL.map (oL y' ∘ Fin.succ)) : Multiset ℕ) + {w}
        = w ::ₘ W_rest + {w + 1} := hupd
        _ = (w + 1) ::ₘ W_rest + {w} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hbmap' : (((0 :: bL.map Fin.succ).map (oL z')) : Multiset ℕ) = 1 ::ₘ B_act := by
    simp only [z', List.map_cons, List.map_map, mcoe_cons, hoz0]
    congr 1
    have : List.map (oL (ext0 z) ∘ Fin.succ) bL = bL.map (oL z) := by
      apply List.map_congr_left; intro e _; exact hz_oL e
    rw [this, hbmap]
  refine ⟨x', y', z', f.succ, wL.map Fin.succ, 0 :: bL.map Fin.succ,
    hmul, htr', hof', hfx_eq, ?_, ?_, hwmap', hfy_eq, ?_, ?_, hbmap', hfz_eq⟩
  · exact List.Pairwise.map _ (fun a b hab => by simpa [y', hy_ij] using hab) hwpw
  · intro v hv
    rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
    exact (hface_e f e).mpr (hwf e he)
  · rw [List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b hab => by simpa [z', hz_ij] using hab) hbpw⟩
    intro v hv
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    exact hz_not0 e
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact (hface_0 f).mpr huf
    · rcases List.mem_map.mp hv' with ⟨e, he, rfl⟩
      exact (hface_e f e).mpr (hbf e he)

private lemma face_opB {d f0 v : ℕ} {a_other W_act B_rest b_fixed c_fixed : Multiset ℕ}
    (h : HasFaceCore d f0 a_other W_act (v ::ₘ B_rest) b_fixed c_fixed) :
    HasFaceCore (d + 1) (f0 + 1) a_other (1 ::ₘ W_act) ((v + 1) ::ₘ B_rest) b_fixed c_fixed := by
  rcases h with ⟨x, y, z, f, wL, bL, hxyz, htr, hof, hfx, hwpw, hwf, hwmap, hfy, hbpw, hbf, hbmap, hfz⟩
  have hbmem : v ∈ (bL.map (oL z) : Multiset ℕ) := by rw [hbmap]; simp
  rw [Multiset.mem_coe, List.mem_map] at hbmem
  rcases hbmem with ⟨u, hu_mem, hu_len⟩
  rcases lift_opB hxyz htr u with
    ⟨hmul, htr', hfx', hfy', hfz', hoy0, _, hx_ij, _, hx_se, hface_e, hface_0,
     hy_ij, hy_oL, hy_not0, hz_ij, hz_ne, hz_se⟩
  let x' := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y' := ext0 y
  let z' := swap u.succ (0 : Fin (d + 1)) * ext0 z
  have huf : x.SameCycle f (y u) := hbf u hu_mem
  have hofx : oL x (y u) = f0 := by rw [← oL_of_sameCycle huf, hof]
  have hof' : oL x' f.succ = f0 + 1 := by
    rw [hx_se f huf.symm, hof]
  have hfx_eq : fullCycleType x' = (f0 + 1) ::ₘ a_other := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {f0} = ((f0 + 1) ::ₘ a_other) + {f0} := by
      calc fullCycleType x' + {f0} = f0 ::ₘ a_other + {f0 + 1} := hfx'
        _ = (f0 + 1) ::ₘ a_other + {f0} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = (1 ::ₘ W_act) + b_fixed := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = ((v + 1) ::ₘ B_rest) + c_fixed := by
    rw [hu_len, hfz] at hfz'
    have h1 : fullCycleType z' + {v} = (((v + 1) ::ₘ B_rest) + c_fixed) + {v} := by
      calc fullCycleType z' + {v} = (v ::ₘ B_rest + c_fixed) + {v + 1} := hfz'
        _ = ((v + 1) ::ₘ B_rest + c_fixed) + {v} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hwmap' : (((0 :: wL.map Fin.succ).map (oL y')) : Multiset ℕ) = 1 ::ₘ W_act := by
    simp only [y', List.map_cons, List.map_map, mcoe_cons, hoy0]
    congr 1
    have : List.map (oL (ext0 y) ∘ Fin.succ) wL = wL.map (oL y) := by
      apply List.map_congr_left; intro e _; exact hy_oL e
    rw [this, hwmap]
  have hbmap' : ((bL.map Fin.succ).map (oL z') : Multiset ℕ) = (v + 1) ::ₘ B_rest := by
    have hupd := list_map_update_one hu_mem hbpw (f := oL z) (f' := fun e => oL z' e.succ)
      (hz_se u (SameCycle.refl z u)) (fun e _ hne => hz_ne e hne)
    rw [List.map_map]
    rw [hbmap, hu_len] at hupd
    have h1 : ((bL.map (oL z' ∘ Fin.succ)) : Multiset ℕ) + {v} = ((v + 1) ::ₘ B_rest) + {v} := by
      calc ((bL.map (oL z' ∘ Fin.succ)) : Multiset ℕ) + {v}
        = v ::ₘ B_rest + {v + 1} := hupd
        _ = (v + 1) ::ₘ B_rest + {v} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  refine ⟨x', y', z', f.succ, 0 :: wL.map Fin.succ, bL.map Fin.succ,
    hmul, htr', hof', hfx_eq, ?_, ?_, hwmap', hfy_eq, ?_, ?_, hbmap', hfz_eq⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b hab => by simpa [y', hy_ij] using hab) hwpw⟩
    intro e he
    rcases List.mem_map.mp he with ⟨w, _, rfl⟩
    exact hy_not0 w
  · intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact (hface_0 f).mpr huf
    · rcases List.mem_map.mp he' with ⟨w, hw, rfl⟩
      exact (hface_e f w).mpr (hwf w hw)
  · exact List.Pairwise.map _ (fun a b hab => by simpa [z', hz_ij] using hab) hbpw
  · intro e he
    rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
    exact (hface_e f w).mpr (hbf w hw)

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

private lemma grow_face {d f0 : ℕ} {a_other b_fixed c_fixed : Multiset ℕ}
    {w0 b0 : List ℕ}
    (hbase : HasFaceCore d f0 a_other (w0 : Multiset ℕ) (b0 : Multiset ℕ) b_fixed c_fixed)
    (S : ℕ) :
    ∀ (wg bg : List ℕ) (b_rem c_rem : Multiset ℕ),
      List.Forall₂ (· ≤ ·) w0 wg → List.Forall₂ (· ≤ ·) b0 bg →
      (∀ x ∈ b_rem, 1 ≤ x) → (∀ y ∈ c_rem, 1 ≤ y) →
      (wg.sum - w0.sum) + b_rem.sum = S →
      (bg.sum - b0.sum) + c_rem.sum = S →
      b_rem.card + c_rem.card = S →
      (S = 0 ∨ 1 ≤ (wg.sum - w0.sum) + (bg.sum - b0.sum)) →
      HasFaceCore (d + S) (f0 + S) a_other ((wg : Multiset ℕ) + b_rem)
        ((bg : Multiset ℕ) + c_rem) b_fixed c_fixed := by
  induction S with
  | zero =>
    intro wg bg b_rem c_rem hwf hbf _ _ hws hbs hcard _
    have hwl := list_forall2_le_sum hwf
    have hbl := list_forall2_le_sum hbf
    have hbr : b_rem = 0 := Multiset.card_eq_zero.mp (by omega)
    have hcr : c_rem = 0 := Multiset.card_eq_zero.mp (by omega)
    have hwg : wg = w0 := (list_forall2_eq_of_sum_eq hwf (by omega)).symm
    have hbg : bg = b0 := (list_forall2_eq_of_sum_eq hbf (by omega)).symm
    subst hbr; subst hcr; subst hwg; subst hbg
    simpa using hbase
  | succ S ih =>
    intro wg bg b_rem c_rem hwf hbf hbpos hcpos hws hbs hcard hconn
    have hwl := list_forall2_le_sum hwf
    have hbl := list_forall2_le_sum hbf
    have hR : 1 ≤ (wg.sum - w0.sum) + (bg.sum - b0.sum) := by omega
    have hhas1 : 1 ∈ b_rem ∨ 1 ∈ c_rem := by
      by_contra hno1
      push Not at hno1
      have h2b : 2 * b_rem.card ≤ b_rem.sum :=
        multiset_sum_ge_two_card (fun x hx => by have := hbpos x hx; have : x ≠ 1 := fun h => hno1.1 (h ▸ hx); omega)
      have h2c : 2 * c_rem.card ≤ c_rem.sum :=
        multiset_sum_ge_two_card (fun y hy => by have := hcpos y hy; have : y ≠ 1 := fun h => hno1.2 (h ▸ hy); omega)
      omega
    by_cases hc1 : 1 ∈ c_rem
    · obtain ⟨c', hc_eq⟩ := Multiset.exists_cons_of_mem hc1
      by_cases hb2 : ∃ x ∈ b_rem, 2 ≤ x
      · rcases hb2 with ⟨x, hx_mem, hx2⟩
        obtain ⟨b', hb_eq⟩ := Multiset.exists_cons_of_mem hx_mem
        have hrec := ih wg bg ((x - 1) ::ₘ b') c' hwf hbf
          (fun u hu => by
            rcases Multiset.mem_cons.mp hu with rfl | hu'
            · omega
            · exact hbpos u (hb_eq ▸ Multiset.mem_cons_of_mem hu'))
          (fun v hv => hcpos v (hc_eq ▸ Multiset.mem_cons_of_mem hv))
          (by rw [hb_eq] at hws; simp at hws ⊢; omega)
          (by rw [hc_eq] at hbs; simp at hbs ⊢; omega)
          (by rw [hb_eq, hc_eq] at hcard; simp at hcard ⊢; omega)
          (Or.inr hR)
        have hstep := face_opW (w := x - 1) (W_rest := (wg : Multiset ℕ) + b')
          (by
            have heq : ((wg : Multiset ℕ) + ((x - 1) ::ₘ b')) = (x - 1) ::ₘ ((wg : Multiset ℕ) + b') := by
              simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
            rwa [← heq])
        have hW : ((x - 1 + 1) ::ₘ ((wg : Multiset ℕ) + b')) = (wg : Multiset ℕ) + b_rem := by
          rw [hb_eq, show x - 1 + 1 = x by omega]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        have hB : 1 ::ₘ ((bg : Multiset ℕ) + c') = (bg : Multiset ℕ) + c_rem := by
          rw [hc_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        rw [hW, hB] at hstep
        simpa [Nat.add_assoc] using hstep
      · push Not at hb2
        have hball1 : ∀ x ∈ b_rem, x = 1 := fun x hx => by
          have := hbpos x hx; have := hb2 x hx; omega
        have hbsum : b_rem.sum = b_rem.card := multiset_sum_eq_card_of_all_one hball1
        have hcsum_ge : c_rem.card ≤ c_rem.sum := multiset_sum_ge_card hcpos
        have hRW_pos : w0.sum < wg.sum := by
          by_contra hle
          have h0 : wg.sum - w0.sum = 0 := by omega
          have hbc : b_rem.card = S + 1 := by omega
          have hcc : c_rem.card = 0 := by omega
          have : c_rem = 0 := Multiset.card_eq_zero.mp hcc
          rw [this] at hc1; simp at hc1
        rcases list_forall2_dec hwf hRW_pos with ⟨wg', k, R, hwf', hsum', hwg', hwg⟩
        have hconn' : S = 0 ∨ 1 ≤ (wg'.sum - w0.sum) + (bg.sum - b0.sum) := by
          by_cases hS0 : S = 0
          · exact Or.inl hS0
          · right
            by_contra hlt
            have hRW1 : wg.sum - w0.sum = 1 := by omega
            have hRB0 : bg.sum - b0.sum = 0 := by omega
            have hbc : b_rem.card = S := by omega
            have hcc : c_rem.card = 1 := by omega
            rw [hc_eq] at hcc hbs
            simp only [Multiset.card_cons, Multiset.sum_cons] at hcc hbs
            have hc0 : c' = 0 := Multiset.card_eq_zero.mp (by omega)
            rw [hc0] at hbs; simp at hbs; omega
        have hrec := ih wg' bg b_rem c' hwf' hbf hbpos
          (fun v hv => hcpos v (hc_eq ▸ Multiset.mem_cons_of_mem hv))
          (by omega) (by rw [hc_eq] at hbs; simp at hbs ⊢; omega)
          (by rw [hc_eq] at hcard; simp at hcard ⊢; omega) hconn'
        have hstep := face_opW (w := k) (W_rest := R + b_rem)
          (by
            have heq : ((wg' : Multiset ℕ) + b_rem) = k ::ₘ (R + b_rem) := by
              rw [hwg']; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
            rwa [← heq])
        have hW : ((k + 1) ::ₘ (R + b_rem)) = (wg : Multiset ℕ) + b_rem := by
          rw [hwg]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        have hB : 1 ::ₘ ((bg : Multiset ℕ) + c') = (bg : Multiset ℕ) + c_rem := by
          rw [hc_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        rw [hW, hB] at hstep
        simpa [Nat.add_assoc] using hstep
    · have hb1 : 1 ∈ b_rem := hhas1.resolve_right hc1
      obtain ⟨b', hb_eq⟩ := Multiset.exists_cons_of_mem hb1
      by_cases hc2 : ∃ y ∈ c_rem, 2 ≤ y
      · rcases hc2 with ⟨y, hy_mem, hy2⟩
        obtain ⟨c', hc_eq⟩ := Multiset.exists_cons_of_mem hy_mem
        have hrec := ih wg bg b' ((y - 1) ::ₘ c') hwf hbf
          (fun u hu => hbpos u (hb_eq ▸ Multiset.mem_cons_of_mem hu))
          (fun v hv => by
            rcases Multiset.mem_cons.mp hv with rfl | hv'
            · omega
            · exact hcpos v (hc_eq ▸ Multiset.mem_cons_of_mem hv'))
          (by rw [hb_eq] at hws; simp at hws ⊢; omega)
          (by rw [hc_eq] at hbs; simp at hbs ⊢; omega)
          (by rw [hb_eq, hc_eq] at hcard; simp at hcard ⊢; omega)
          (Or.inr hR)
        have hstep := face_opB (v := y - 1) (B_rest := (bg : Multiset ℕ) + c')
          (by
            have heq : ((bg : Multiset ℕ) + ((y - 1) ::ₘ c')) = (y - 1) ::ₘ ((bg : Multiset ℕ) + c') := by
              simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
            rwa [← heq])
        have hW : 1 ::ₘ ((wg : Multiset ℕ) + b') = (wg : Multiset ℕ) + b_rem := by
          rw [hb_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        have hB : ((y - 1 + 1) ::ₘ ((bg : Multiset ℕ) + c')) = (bg : Multiset ℕ) + c_rem := by
          rw [hc_eq, show y - 1 + 1 = y by omega]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        rw [hW, hB] at hstep
        simpa [Nat.add_assoc] using hstep
      · push Not at hc2
        have hcall1 : ∀ y ∈ c_rem, y = 1 := fun y hy => by
          have := hcpos y hy; have := hc2 y hy; omega
        have hcsum : c_rem.sum = c_rem.card := multiset_sum_eq_card_of_all_one hcall1
        have hRB_pos : b0.sum < bg.sum := by
          by_contra hle
          have h0 : bg.sum - b0.sum = 0 := by omega
          have hcc : c_rem.card = S + 1 := by omega
          have hbc : b_rem.card = 0 := by omega
          have : b_rem = 0 := Multiset.card_eq_zero.mp hbc
          rw [this] at hb1; simp at hb1
        rcases list_forall2_dec hbf hRB_pos with ⟨bg', k, R, hbf', hsum', hbg', hbg⟩
        have hconn' : S = 0 ∨ 1 ≤ (wg.sum - w0.sum) + (bg'.sum - b0.sum) := by
          by_cases hS0 : S = 0
          · exact Or.inl hS0
          · right
            by_contra hlt
            have hRB1 : bg.sum - b0.sum = 1 := by omega
            have hRW0 : wg.sum - w0.sum = 0 := by omega
            have hcc : c_rem.card = S := by omega
            have hbc : b_rem.card = 1 := by omega
            rw [hb_eq] at hbc hws
            simp only [Multiset.card_cons, Multiset.sum_cons] at hbc hws
            have hb0 : b' = 0 := Multiset.card_eq_zero.mp (by omega)
            rw [hb0] at hws; simp at hws; omega
        have hrec := ih wg bg' b' c_rem hwf hbf'
          (fun u hu => hbpos u (hb_eq ▸ Multiset.mem_cons_of_mem hu)) hcpos
          (by rw [hb_eq] at hws; simp at hws ⊢; omega) (by omega)
          (by rw [hb_eq] at hcard; simp at hcard ⊢; omega) hconn'
        have hstep := face_opB (v := k) (B_rest := R + c_rem)
          (by
            have heq : ((bg' : Multiset ℕ) + c_rem) = k ::ₘ (R + c_rem) := by
              rw [hbg']; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
            rwa [← heq])
        have hW : 1 ::ₘ ((wg : Multiset ℕ) + b') = (wg : Multiset ℕ) + b_rem := by
          rw [hb_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        have hB : ((k + 1) ::ₘ (R + c_rem)) = (bg : Multiset ℕ) + c_rem := by
          rw [hbg]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        rw [hW, hB] at hstep
        simpa [Nat.add_assoc] using hstep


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

private lemma tri_to_faceCore_f3 {d f1 f2 f3 : ℕ}
    {W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix : Multiset ℕ}
    (h : HasTriCore d f1 f2 f3 W_all W_12 W_13 W_23 B_all B_12 B_13 B_23 bFix cFix) :
    HasFaceCore d f3 {f1, f2} (W_all + W_13 + W_23) (B_all + B_13 + B_23)
      (W_12 + bFix) (B_12 + cFix) := by
  rcases h with ⟨x, y, z, g1, g2, g3, wAll, w12, w13, w23, bAll, b12, b13, b23,
    hxyz, htr, _, _, _, _, _, ho3, hfx,
    hwpw, hwAll, _, hw13, hw23, hmW_all, _, hmW_13, hmW_23, hfy,
    hbpw, hbAll, _, hb13, hb23, hmB_all, _, hmB_13, hmB_23, hfz⟩
  have hfx' : fullCycleType x = f3 ::ₘ ({f1, f2} : Multiset ℕ) := by
    rw [hfx]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfy' : fullCycleType y = (W_all + W_13 + W_23) + (W_12 + bFix) := by rw [hfy]; abel
  have hfz' : fullCycleType z = (B_all + B_13 + B_23) + (B_12 + cFix) := by rw [hfz]; abel
  have hwpw_sub : (wAll.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).Pairwise
      (fun u v => ¬ y.SameCycle u v) := by
    have : (wAll.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)).Sublist
        (wAll.map (·.1) ++ w12.map (·.1) ++ w13.map (·.1) ++ w23.map (·.1)) := by
      have s1 : (wAll.map (·.1)).Sublist (wAll.map (·.1) ++ w12.map (·.1)) := List.sublist_append_left _ _
      exact (s1.append (List.Sublist.refl _)).append (List.Sublist.refl _)
    exact hwpw.sublist this
  have hbpw_sub : (bAll.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).Pairwise
      (fun u v => ¬ z.SameCycle u v) := by
    have : (bAll.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)).Sublist
        (bAll.map (·.1) ++ b12.map (·.1) ++ b13.map (·.1) ++ b23.map (·.1)) := by
      have s1 : (bAll.map (·.1)).Sublist (bAll.map (·.1) ++ b12.map (·.1)) := List.sublist_append_left _ _
      exact (s1.append (List.Sublist.refl _)).append (List.Sublist.refl _)
    exact hbpw.sublist this
  refine ⟨x, y, z, g3, wAll.map (·.2.2) ++ w13.map (·.2) ++ w23.map (·.2),
    bAll.map (·.2.2) ++ b13.map (·.2) ++ b23.map (·.2),
    hxyz, htr, ho3, hfx', ?_, ?_, ?_, hfy', ?_, ?_, ?_, hfz'⟩
  · apply pairwise_sameCycle_congr _ hwpw_sub
    exact forall2_append (forall2_append (forall2_map_sameCycle (fun p hp => (hwAll p hp).2.1))
      (forall2_map_sameCycle (fun p hp => (hw13 p hp).1)))
      (forall2_map_sameCycle (fun p hp => (hw23 p hp).1))
  · intro u hu
    simp only [List.mem_append, List.mem_map] at hu
    rcases hu with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact (hwAll p hp).2.2.2.2
    · exact (hw13 p hp).2.2
    · exact (hw23 p hp).2.2
  · simp only [List.map_append, List.map_map, ← Multiset.coe_add]
    have h1 : List.map (oL y ∘ fun p : Fin d × Fin d × Fin d => p.2.2) wAll = wAll.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => (oL_of_sameCycle (hwAll p hp).2.1).symm)
    have h2 : List.map (oL y ∘ fun p : Fin d × Fin d => p.2) w13 = w13.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => (oL_of_sameCycle (hw13 p hp).1).symm)
    have h3 : List.map (oL y ∘ fun p : Fin d × Fin d => p.2) w23 = w23.map (fun p => oL y p.1) :=
      List.map_congr_left (fun p hp => (oL_of_sameCycle (hw23 p hp).1).symm)
    rw [h1, h2, h3, hmW_all, hmW_13, hmW_23]
  · apply pairwise_sameCycle_congr _ hbpw_sub
    exact forall2_append (forall2_append (forall2_map_sameCycle (fun p hp => (hbAll p hp).2.1))
      (forall2_map_sameCycle (fun p hp => (hb13 p hp).1)))
      (forall2_map_sameCycle (fun p hp => (hb23 p hp).1))
  · intro u hu
    simp only [List.mem_append, List.mem_map] at hu
    rcases hu with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact (hbAll p hp).2.2.2.2
    · exact (hb13 p hp).2.2
    · exact (hb23 p hp).2.2
  · simp only [List.map_append, List.map_map, ← Multiset.coe_add]
    have h1 : List.map (oL z ∘ fun p : Fin d × Fin d × Fin d => p.2.2) bAll = bAll.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => (oL_of_sameCycle (hbAll p hp).2.1).symm)
    have h2 : List.map (oL z ∘ fun p : Fin d × Fin d => p.2) b13 = b13.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => (oL_of_sameCycle (hb13 p hp).1).symm)
    have h3 : List.map (oL z ∘ fun p : Fin d × Fin d => p.2) b23 = b23.map (fun p => oL z p.1) :=
      List.map_congr_left (fun p hp => (oL_of_sameCycle (hb23 p hp).1).symm)
    rw [h1, h2, h3, hmB_all, hmB_13, hmB_23]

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

private lemma base_dumbEven22_faceCore :
    HasFaceCore 10 6 {2, 2} {3, 3, 2, 2} {2, 2, 2, 2, 2} 0 0 := by
  rcases base_dumbEven_raw with ⟨x, y, z, hxyz, htr, ho1, ho5, ho0, h15, h10, h50,
    hfx, hfy, hfz, hoy0, hoy4, hy04, hy01, hy43, hoz0, hoz4, hoz2, hz04, hz02, hz42, hz01, hz45,
    hf1y0, hf0y1, hf00, hf5y4, hf0y3, hf0y5, hf0y2, hf04⟩
  -- Subdivide edge 0 (separates g3=0 and g1=1), then edge 4.succ.succ (separates g3 and g2=5)!
  have hne0 : ¬ x.SameCycle 0 (y 0) := fun h => h10 (hf1y0.trans h.symm)
  rcases lift_subdiv_facts hxyz htr 0 hne0 with
    ⟨hxyz1, htr1, hfy1, hfz1, hfx1, hx1_ij, hx1_su, hx1_syu, hx1_ne, hface1_e, hface1_0, _,
     _, _, hface1_B, hy1_ij, hy1_oL, hy1_not0, _, hy1_oL0, hz1_ij, hz1_oL, hz1_not0, _, hz1_oL0⟩
  let y1 := ext2 y * swap (0 : Fin 8) 1
  let z1 := swap (0 : Fin 6).succ.succ 0 * (swap (0 : Fin 6).succ.succ 1 * ext2 z * swap (0 : Fin 6).succ.succ 1)
  let x1 := (y1 * z1)⁻¹
  let shB1 : Fin 6 → Fin 8 := fun v => if v = 0 then 1 else v.succ.succ
  have hox_y0 : oL x (y 0) = 1 := by rw [← oL_of_sameCycle hf1y0, ho1]
  have hfx1_eq : fullCycleType x1 = {2, 1, 5} := by
    rw [ho0, hox_y0, hfx] at hfx1
    have h1 : fullCycleType x1 + {4, 1} = ({2, 1, 5} : Multiset ℕ) + {4, 1} := by
      calc fullCycleType x1 + {4, 1} = {1, 1, 4} + {5, 2} := hfx1
        _ = {2, 1, 5} + {4, 1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hne4 : ¬ x1.SameCycle (4 : Fin 6).succ.succ (y1 (4 : Fin 6).succ.succ) := fun h => by
    have h1 : x1.SameCycle (0 : Fin 6).succ.succ (4 : Fin 6).succ.succ := (hx1_ij 0 4).mpr hf04
    have h2 : x1.SameCycle (5 : Fin 6).succ.succ (y1 (4 : Fin 6).succ.succ) := (hface1_e 5 4).mpr hf5y4
    exact h50 ((hx1_ij 5 0).mp (h2.trans (h.symm.trans h1.symm)))
  rcases lift_subdiv_facts hxyz1 htr1 (4 : Fin 6).succ.succ hne4 with
    ⟨hxyz2, htr2, hfy2, hfz2, hfx2, hx2_ij, hx2_su, hx2_syu, hx2_ne, hface2_e, hface2_0, _,
     _, _, hface2_B, hy2_ij, hy2_oL, hy2_not0, _, hy2_oL0, hz2_ij, hz2_oL, hz2_not0, _, hz2_oL0⟩
  let u2 : Fin 10 := (4 : Fin 6).succ.succ.succ.succ
  let y2 := ext2 y1 * swap (0 : Fin 10) 1
  let z2 := swap u2 0 * (swap u2 1 * ext2 z1 * swap u2 1)
  let x2 := (y2 * z2)⁻¹
  let shB2 : Fin 8 → Fin 10 := fun v => if v = (4 : Fin 6).succ.succ then 1 else v.succ.succ
  have ho1_0 : oL x1 (0 : Fin 6).succ.succ = 5 := by rw [hx1_su 0 (SameCycle.refl _ _), ho0]
  have ho1_4 : oL x1 (4 : Fin 6).succ.succ = 5 := by rw [← oL_of_sameCycle ((hx1_ij 0 4).mpr hf04), ho1_0]
  have ho1_5 : oL x1 (5 : Fin 6).succ.succ = 1 := by
    rw [hx1_ne 5 (fun h => h50 h.symm) (fun h => h15 (hf1y0.trans h)), ho5]
  have ho1_y4 : oL x1 (y1 (4 : Fin 6).succ.succ) = 1 := by
    rw [← oL_of_sameCycle ((hface1_e 5 4).mpr hf5y4), ho1_5]
  have hfx2_eq : fullCycleType x2 = 6 ::ₘ ({2, 2} : Multiset ℕ) := by
    rw [ho1_4, ho1_y4, hfx1_eq] at hfx2
    have h1 : fullCycleType x2 + {5, 1} = (6 ::ₘ ({2, 2} : Multiset ℕ)) + {5, 1} := by
      calc fullCycleType x2 + {5, 1} = {2, 1, 5} + {6, 2} := hfx2
        _ = (6 ::ₘ ({2, 2} : Multiset ℕ)) + {5, 1} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy2_eq : fullCycleType y2 = {3, 3, 2, 2} + 0 := by
    rw [hfy2, hfy1, hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz2_eq : fullCycleType z2 = {2, 2, 2, 2, 2} + 0 := by
    rw [hfz2, hfz1, hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have ho2_0 : oL x2 (0 : Fin 6).succ.succ.succ.succ = 6 := by
    rw [hx2_su (0 : Fin 6).succ.succ ((hx1_ij 0 4).mpr hf04).symm, ho1_0]
  -- 4 white corners on face g3 = 0_4: 1_4 (deg 3), 3_4 (deg 3), 0_2 (deg 2), 0 (deg 2)
  -- 5 black corners on face g3 = 0_4: shB2 (shB1 1) (deg 2), shB2 (shB1 5) (deg 2), shB2 (shB1 2) (deg 2),
  --                                   shB2 0 (deg 2), 0 (deg 2)
  let g3 : Fin 10 := (0 : Fin 6).succ.succ.succ.succ
  let wL : List (Fin 10) := [(1 : Fin 6).succ.succ.succ.succ, (3 : Fin 6).succ.succ.succ.succ, (0 : Fin 8).succ.succ, 0]
  let bL : List (Fin 10) := [shB2 (shB1 1), shB2 (shB1 5), shB2 (shB1 2), shB2 0, 0]
  refine ⟨x2, y2, z2, g3, wL, bL, hxyz2, htr2, ho2_0, hfx2_eq, ?_, ?_, ?_, hfy2_eq, ?_, ?_, ?_, hfz2_eq⟩
  · -- wL pairwise
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil)))
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact fun h => hy04 (hy01.trans (((hy1_ij 1 3).mp ((hy2_ij _ _).mp h)).trans hy43.symm))
      · exact fun h => hy1_not0 1 (((hy2_ij _ _).mp h).symm)
      · exact fun h => hy2_not0 (1 : Fin 6).succ.succ h.symm
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact fun h => hy1_not0 3 (((hy2_ij _ _).mp h).symm)
      · exact fun h => hy2_not0 (3 : Fin 6).succ.succ h.symm
    · intro v hv; simp at hv; subst hv
      exact fun h => hy2_not0 0 h.symm
  · intro u hu; simp only [wL, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact (hface2_e _ _).mpr ((hface1_e _ _).mpr hf0y1)
    · exact (hface2_e _ _).mpr ((hface1_e _ _).mpr hf0y3)
    · exact (hface2_e _ _).mpr ((hface1_0 0).mpr hf00)
    · exact (hface2_0 _).mpr ((hx1_ij 0 4).mpr hf04)
  · have h1 : oL y2 (1 : Fin 6).succ.succ.succ.succ = 3 := by
      rw [hy2_oL, hy1_oL, ← oL_of_sameCycle hy01, hoy0]
    have h2 : oL y2 (3 : Fin 6).succ.succ.succ.succ = 3 := by
      rw [hy2_oL, hy1_oL, ← oL_of_sameCycle hy43, hoy4]
    have h3 : oL y2 (0 : Fin 8).succ.succ = 2 := by rw [hy2_oL, hy1_oL0]
    have h4 : oL y2 0 = 2 := hy2_oL0
    simp only [wL, List.map_cons, List.map_nil, h1, h2, h3, h4]; rfl
  · -- bL pairwise
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil))))
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact fun h => hz04 (hz01.trans (((hz1_ij 1 5).mp ((hz2_ij _ _).mp h)).trans hz45.symm))
      · exact fun h => hz02 (hz01.trans ((hz1_ij 1 2).mp ((hz2_ij _ _).mp h)))
      · exact fun h => hz1_not0 1 (((hz2_ij _ _).mp h).symm)
      · exact fun h => hz2_not0 (shB1 1) h.symm
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact fun h => hz42 (hz45.trans ((hz1_ij 5 2).mp ((hz2_ij _ _).mp h)))
      · exact fun h => hz1_not0 5 (((hz2_ij _ _).mp h).symm)
      · exact fun h => hz2_not0 (shB1 5) h.symm
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact fun h => hz1_not0 2 (((hz2_ij _ _).mp h).symm)
      · exact fun h => hz2_not0 (shB1 2) h.symm
    · intro v hv; simp at hv; subst hv
      exact fun h => hz2_not0 0 h.symm
  · intro u hu; simp only [bL, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact (hface2_B _ _).mpr ((hface1_B _ _).mpr hf0y1)
    · exact (hface2_B _ _).mpr ((hface1_B _ _).mpr hf0y5)
    · exact (hface2_B _ _).mpr ((hface1_B _ _).mpr hf0y2)
    · exact (hface2_B _ _).mpr ((hface1_0 0).mpr hf00)
    · exact (hface2_0 _).mpr ((hx1_ij 0 4).mpr hf04)
  · have h1 : oL z2 (shB2 (shB1 1)) = 2 := by rw [hz2_oL, hz1_oL, ← oL_of_sameCycle hz01, hoz0]
    have h2 : oL z2 (shB2 (shB1 5)) = 2 := by rw [hz2_oL, hz1_oL, ← oL_of_sameCycle hz45, hoz4]
    have h3 : oL z2 (shB2 (shB1 2)) = 2 := by rw [hz2_oL, hz1_oL, hoz2]
    have h4 : oL z2 (shB2 0) = 2 := by rw [hz2_oL, hz1_oL0]
    have h5 : oL z2 0 = 2 := hz2_oL0
    simp only [bL, List.map_cons, List.map_nil, h1, h2, h3, h4, h5]; rfl


/-! ### Section 5: Core Wrappers, Multiset Helpers, and Combinatorial Lemmas -/

private lemma face_to_realizable {d f0 : ℕ} {a_other W B bf cf : Multiset ℕ}
    (h : HasFaceCore d f0 a_other W B bf cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f0 ::ₘ a_other ∧ fullCycleType y = W + bf ∧
      fullCycleType z = B + cf ∧ x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, _, hfx, _, _, _, hfy, _, _, _, hfz⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma realize_face_bundle {d0 f0 d : ℕ} {a_other bf cf a b c b_rem c_rem : Multiset ℕ}
    {w0 wg b0 bg : List ℕ} {S : ℕ}
    (hbase : HasFaceCore d0 f0 a_other (w0 : Multiset ℕ) (b0 : Multiset ℕ) bf cf)
    (hwf : List.Forall₂ (· ≤ ·) w0 wg) (hbf : List.Forall₂ (· ≤ ·) b0 bg)
    (hbpos : ∀ x ∈ b_rem, 1 ≤ x) (hcpos : ∀ y ∈ c_rem, 1 ≤ y)
    (hws : (wg.sum - w0.sum) + b_rem.sum = S)
    (hbs : (bg.sum - b0.sum) + c_rem.sum = S)
    (hcard : b_rem.card + c_rem.card = S)
    (hconn : S = 0 ∨ 1 ≤ (wg.sum - w0.sum) + (bg.sum - b0.sum))
    (hd : d0 + S = d)
    (ha : a = (f0 + S) ::ₘ a_other)
    (hb : b = ((wg : Multiset ℕ) + b_rem) + bf)
    (hc : c = ((bg : Multiset ℕ) + c_rem) + cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := grow_face hbase S wg bg b_rem c_rem hwf hbf hbpos hcpos hws hbs hcard hconn
  have h2 := face_to_realizable h1
  rw [← ha, ← hb, ← hc] at h2
  exact realizable_cast hd h2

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

private lemma branch_a_sorted {d : ℕ} {a : Multiset ℕ} (ha : Branch d a) (hcard : a.card = 3)
    (hno1 : 1 ∉ a) :
    ∃ a1 a2 a3 : ℕ, 2 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a1 + a2 + a3 = d ∧
      a = {a1, a2, a3} ∧ Nat.gcd a1 (Nat.gcd a2 a3) = 1 := by
  have hpos : ∀ x ∈ a, 2 ≤ x := fun x hx => by
    have h1 := ha.1 x hx
    have hne : x ≠ 1 := fun h => hno1 (h ▸ hx)
    omega
  have hlen : (toDesc a).length = 3 := by rw [toDesc_length, hcard]
  rcases List.length_eq_three.mp hlen with ⟨a3, a2, a1, hlist⟩
  have hpw := toDesc_pairwise a
  rw [hlist] at hpw
  have h23 : a2 ≤ a3 := (List.pairwise_cons.mp hpw).1 a2 (by simp)
  have h12 : a1 ≤ a2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 a1 (by simp)
  have hcoe : a = {a1, a2, a3} := by
    have := toDesc_coe a
    rw [hlist] at this
    rw [← this]
    simp only [mcoe_cons, Multiset.coe_nil, Multiset.insert_eq_cons, mcons_eq_add]
    abel
  have ha1 : 2 ≤ a1 := hpos a1 (by rw [hcoe]; simp)
  have hsum : a1 + a2 + a3 = d := by
    have := ha.2.1; rw [hcoe] at this; simp at this; omega
  have hgcd : Nat.gcd a1 (Nat.gcd a2 a3) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ha.2.2.2, Multiset.dvd_gcd]
    intro x hx
    rw [hcoe] at hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  exact ⟨a1, a2, a3, ha1, h12, h23, hsum, hcoe, hgcd⟩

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

/-! ### Section 6A: Branch 1 (`K ≥ a1 + a2 - 1`) — Single-Face `grow_face` -/

private lemma branch1A {d a1 a2 a3 : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (hsum : a1 + a2 + a3 = d) (ha_eq : a = {a1, a2, a3})
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c)
    (hKge : a1 + a2 - 1 ≤ (b.filter (2 ≤ ·)).card)
    (hk2c_ge : a1 + a2 - 1 ≤ (c.filter (2 ≤ ·)).card)
    (ha12_le_a3 : a1 + a2 ≤ a3)
    (hMb : ∃ x ∈ b, 3 ≤ x) (hMc : ∃ y ∈ c, 3 ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1_in_drop : ∀ (M : Multiset ℕ) (k : ℕ), k ≤ (M.filter (2 ≤ ·)).card → 1 ∈ M →
      1 ∈ ((toDesc M).drop k : Multiset ℕ) := by
    intro M k hkle h1M
    have hsplit : M = ((toDesc M).take k : Multiset ℕ) + ((toDesc M).drop k : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    rw [hsplit, Multiset.mem_add] at h1M
    rcases h1M with h | h
    · exfalso; have := toDesc_take_ge2 hkle 1 (Multiset.mem_coe.mp h); omega
    · exact h
  have hsum_lt_2card : ∀ (M : Multiset ℕ), (∀ x ∈ M, x ≤ 2) → 1 ∈ M → M.sum < 2 * M.card := by
    intro M hle h1M
    rcases Multiset.exists_cons_of_mem h1M with ⟨s, rfl⟩
    have hs := multiset_sum_le_two_card (fun y hy => hle y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.sum_cons, Multiset.card_cons]; omega
  have hcore0 := tri_to_faceCore_f3 (core_thetaOpp 0 (a1 - 1) (a2 - 1))
  have hdim0 : 3 + 2 * 0 + 2 * (a1 - 1) + 2 * (a2 - 1) = 2 * (a1 + a2) - 1 := by omega
  have hf1 : 1 + 0 + (a1 - 1) = a1 := by omega
  have hf2 : 1 + 0 + (a2 - 1) = a2 := by omega
  have hf3 : 1 + (a1 - 1) + (a2 - 1) = a1 + a2 - 1 := by omega
  let n := a1 + a2 - 1
  let w0 := 3 :: List.replicate (n - 1) 2
  let b0 := 3 :: List.replicate (n - 1) 2
  have hW_eq : (([3] : List ℕ) : Multiset ℕ) + (List.replicate (a1 - 1) 2 : Multiset ℕ) +
      (List.replicate (a2 - 1) 2 : Multiset ℕ) = (w0 : Multiset ℕ) := by
    simp only [w0, mcoe_cons, Multiset.coe_singleton, Multiset.coe_replicate, mcons_eq_add]
    rw [add_assoc, ← Multiset.replicate_add]
    congr 2; omega
  rw [hf3, hf1, hf2, hW_eq] at hcore0
  have hcore : HasFaceCore (2 * (a1 + a2) - 1) n {a1, a2} (w0 : Multiset ℕ) (b0 : Multiset ℕ) 0 0 := by
    have : ((List.replicate 0 2 : List ℕ) : Multiset ℕ) + 0 = 0 := by simp
    rw [this] at hcore0
    simpa [hdim0, b0, w0] using hcore0
  let wg := (toDesc b).take n
  let bg := (toDesc c).take n
  let b_rem : Multiset ℕ := ((toDesc b).drop n : Multiset ℕ)
  let c_rem : Multiset ℕ := ((toDesc c).drop n : Multiset ℕ)
  have hle_bc : n ≤ b.card ∧ n ≤ c.card :=
    ⟨hKge.trans (Multiset.card_le_card (Multiset.filter_le _ _)),
     hk2c_ge.trans (Multiset.card_le_card (Multiset.filter_le _ _))⟩
  have hwg_len : wg.length = n := List.length_take_of_le (by rw [toDesc_length]; exact hle_bc.1)
  have hbg_len : bg.length = n := List.length_take_of_le (by rw [toDesc_length]; exact hle_bc.2)
  have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 hKge
  have hbg_ge2 : ∀ y ∈ bg, 2 ≤ y := toDesc_take_ge2 hk2c_ge
  have hwf : List.Forall₂ (· ≤ ·) w0 wg :=
    forall2_cons_replicate_two hwg_len (by omega) hwg_ge2 (fun a' t' ht' => by
      cases hdb : toDesc b with
      | nil => simp [wg, hdb] at ht'
      | cons h tl =>
        have hn1' : n = (n - 1) + 1 := by omega
        dsimp only [wg] at ht'
        rw [hdb, hn1'] at ht'; simp at ht'
        exact toDesc_head_ge_of_exists hMb (ht'.1 ▸ hdb))
  have hbf : List.Forall₂ (· ≤ ·) b0 bg :=
    forall2_cons_replicate_two hbg_len (by omega) hbg_ge2 (fun a' t' ht' => by
      cases hdc : toDesc c with
      | nil => simp [bg, hdc] at ht'
      | cons h tl =>
        have hn1' : n = (n - 1) + 1 := by omega
        dsimp only [bg] at ht'
        rw [hdc, hn1'] at ht'; simp at ht'
        exact toDesc_head_ge_of_exists hMc (ht'.1 ▸ hdc))
  have hb_split : b = (wg : Multiset ℕ) + b_rem := by
    simp only [wg, b_rem, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hc_split : c = (bg : Multiset ℕ) + c_rem := by
    simp only [bg, c_rem, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hw0_sum : w0.sum = 2 * n + 1 := by simp [w0]; omega
  have hb0_sum : b0.sum = 2 * n + 1 := by simp [b0]; omega
  have hwg_ge_w0 : w0.sum ≤ wg.sum := list_sum_le_of_forall2 hwf
  have hbg_ge_b0 : b0.sum ≤ bg.sum := list_sum_le_of_forall2 hbf
  have hb_sum : wg.sum + b_rem.sum = d := by
    have := congrArg Multiset.sum hb_split; rw [hb.2.1] at this; simpa using this.symm
  have hc_sum : bg.sum + c_rem.sum = d := by
    have := congrArg Multiset.sum hc_split; rw [hc.2.1] at this; simpa using this.symm
  have hb_card : n + b_rem.card = b.card := by
    have := congrArg Multiset.card hb_split; simp [hwg_len] at this; omega
  have hc_card : n + c_rem.card = c.card := by
    have := congrArg Multiset.card hc_split; simp [hbg_len] at this; omega
  let S := d - (2 * (a1 + a2) - 1)
  have hconn : S = 0 ∨ 1 ≤ (wg.sum - w0.sum) + (bg.sum - b0.sum) := by
    right; by_contra h0
    have hw0eq : wg.sum = w0.sum := by omega
    have hb0eq : bg.sum = b0.sum := by omega
    have h3sum : ∀ L : List ℕ, (∀ u ∈ L, 3 ≤ u) → 3 * L.length ≤ L.sum := fun L hL => by
      induction L with
      | nil => simp
      | cons u t iht =>
        have := hL u List.mem_cons_self
        have := iht (fun v hv => hL v (List.mem_cons_of_mem u hv))
        simp; omega
    have hb_rem_le2 : ∀ x ∈ b_rem, x ≤ 2 := fun x hx => by
      have hdrop_mem : x ∈ (toDesc b).drop n := Multiset.mem_coe.mp hx
      have hlast_le2 : ∃ u ∈ wg, u ≤ 2 := by
        by_contra hall; push Not at hall
        have := h3sum wg (fun u hu => by have := hall u hu; omega)
        rw [hwg_len] at this; omega
      rcases hlast_le2 with ⟨u, hu, hu2⟩
      exact le_trans (list_take_drop_ge (toDesc_pairwise b) n u hu x hdrop_mem) hu2
    have hc_rem_le2 : ∀ y ∈ c_rem, y ≤ 2 := fun y hy => by
      have hdrop_mem : y ∈ (toDesc c).drop n := Multiset.mem_coe.mp hy
      have hlast_le2 : ∃ u ∈ bg, u ≤ 2 := by
        by_contra hall; push Not at hall
        have := h3sum bg (fun u hu => by have := hall u hu; omega)
        rw [hbg_len] at this; omega
      rcases hlast_le2 with ⟨u, hu, hu2⟩
      exact le_trans (list_take_drop_ge (toDesc_pairwise c) n u hu y hdrop_mem) hu2
    have hlt : b_rem.sum + c_rem.sum < 2 * (b_rem.card + c_rem.card) := by
      rcases h1bc with h1b | h1c
      · have := hsum_lt_2card b_rem hb_rem_le2 (h1_in_drop b n hKge h1b)
        have := multiset_sum_le_two_card hc_rem_le2; omega
      · have := hsum_lt_2card c_rem hc_rem_le2 (h1_in_drop c n hk2c_ge h1c)
        have := multiset_sum_le_two_card hb_rem_le2; omega
    omega
  have ha_f : a = (n + S) ::ₘ {a1, a2} := by
    rw [ha_eq]
    have hna : n + S = a3 := by omega
    rw [hna]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  exact realize_face_bundle (S := S) hcore hwf hbf
    (fun x hx => hb.1 x (by rw [hb_split]; exact Multiset.mem_add.mpr (Or.inr hx)))
    (fun y hy => hc.1 y (by rw [hc_split]; exact Multiset.mem_add.mpr (Or.inr hy)))
    (by omega) (by omega) (by omega) hconn (by omega) ha_f
    (by rw [add_zero]; exact hb_split) (by rw [add_zero]; exact hc_split)

private lemma branch1B {d a1 a2 a3 K k2c n1b n1c : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (hsum : a1 + a2 + a3 = d) (ha_eq : a = {a1, a2, a3})
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (hKeq : K = (b.filter (2 ≤ ·)).card) (hKge : a1 + a2 - 1 ≤ K)
    (hbcard : K + n1b = b.card) (hccard : k2c + n1c = c.card)
    (hk2c_eq : k2c = K + n1b + 1) (hn1c_pos : 1 ≤ n1c) (ha12_le_a3 : a1 + a2 ≤ a3)
    (hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1)
    (hc_sum : 2 * k2c + n1c = d) (hMb4 : ∃ x ∈ b, 4 ≤ x) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcore0 := tri_to_faceCore_f3 (core_fig8 (a1 - 1) (a2 - 1))
  have hdim0 : 4 + 2 * (a1 - 1) + 2 * (a2 - 1) = 2 * (a1 + a2) := by omega
  have hf1 : 1 + (a1 - 1) = a1 := by omega
  have hf2 : 1 + (a2 - 1) = a2 := by omega
  have hf3 : 2 + (a1 - 1) + (a2 - 1) = a1 + a2 := by omega
  let nW := a1 + a2 - 1
  let nB := a1 + a2
  let w0 := 4 :: List.replicate (nW - 1) 2
  let b0 := List.replicate nB 2
  have hW_eq : (([4] : List ℕ) : Multiset ℕ) + (List.replicate (a1 - 1) 2 : Multiset ℕ) +
      (List.replicate (a2 - 1) 2 : Multiset ℕ) = (w0 : Multiset ℕ) := by
    simp only [w0, mcoe_cons, Multiset.coe_singleton, Multiset.coe_replicate, mcons_eq_add]
    rw [add_assoc, ← Multiset.replicate_add]; congr 2; omega
  have hB_eq : (([] : List ℕ) : Multiset ℕ) + (List.replicate (a1 - 1 + 1) 2 : Multiset ℕ) +
      (List.replicate (a2 - 1 + 1) 2 : Multiset ℕ) = (b0 : Multiset ℕ) := by
    simp only [b0, Multiset.coe_nil, zero_add, Multiset.coe_replicate]
    rw [← Multiset.replicate_add]; congr 1; omega
  rw [hf1, hf2, hf3, hW_eq, hB_eq] at hcore0
  have hcore : HasFaceCore (2 * (a1 + a2)) nB {a1, a2} (w0 : Multiset ℕ) (b0 : Multiset ℕ) 0 0 := by
    have h00 : (([] : List ℕ) : Multiset ℕ) + 0 = 0 := by simp
    rw [h00] at hcore0
    simpa [hdim0, nB] using hcore0
  let wg := (toDesc b).take nW
  let b_rem : Multiset ℕ := ((toDesc b).drop nW : Multiset ℕ)
  let c_rem : Multiset ℕ := Multiset.replicate (k2c - nB) 2 + Multiset.replicate n1c 1
  have hwg_len : wg.length = nW := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 (by omega)
  have hwf : List.Forall₂ (· ≤ ·) w0 wg :=
    forall2_cons_replicate_two hwg_len (by omega) hwg_ge2 (fun a' t' ht' => by
      cases hdb : toDesc b with
      | nil => simp [wg, hdb] at ht'
      | cons h tl =>
        have hn1' : nW = (nW - 1) + 1 := by omega
        dsimp only [wg] at ht'
        rw [hdb, hn1'] at ht'; simp at ht'
        exact toDesc_head_ge_of_exists hMb4 (ht'.1 ▸ hdb))
  have hb_split : b = (wg : Multiset ℕ) + b_rem := by
    simp only [wg, b_rem, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hc_split : c = (b0 : Multiset ℕ) + c_rem := by
    rw [hcsplit]; simp only [b0, c_rem, Multiset.coe_replicate]
    rw [← add_assoc, ← Multiset.replicate_add]; congr 2; omega
  have hw0_sum : w0.sum = 2 * nW + 2 := by simp [w0]; omega
  have hwg_ge_w0 : w0.sum ≤ wg.sum := list_sum_le_of_forall2 hwf
  have hb_sum : wg.sum + b_rem.sum = d := by
    have := congrArg Multiset.sum hb_split; rw [hb.2.1] at this; simpa using this.symm
  have hb_card : nW + b_rem.card = b.card := by
    have := congrArg Multiset.card hb_split; simp [hwg_len] at this; omega
  have hc_rem_sum : c_rem.sum = 2 * (k2c - nB) + n1c := by simp [c_rem]; omega
  have hc_rem_card : c_rem.card = (k2c - nB) + n1c := by simp [c_rem]
  let S := d - 2 * (a1 + a2)
  have hconn : S = 0 ∨ 1 ≤ (wg.sum - w0.sum) + (b0.sum - b0.sum) := by
    by_cases hS0 : S = 0
    · exact Or.inl hS0
    · right; by_contra h0
      have hw0eq : wg.sum = w0.sum := by omega
      have hb_rem_le2 : ∀ x ∈ b_rem, x ≤ 2 := fun x hx => by
        have hdrop_mem : x ∈ (toDesc b).drop nW := Multiset.mem_coe.mp hx
        have hex2 : ∃ u ∈ wg, u ≤ 2 := by
          by_contra hall; push Not at hall
          have h3 : ∀ L : List ℕ, (∀ u ∈ L, 3 ≤ u) → 3 * L.length ≤ L.sum := fun L hL => by
            induction L with
            | nil => simp
            | cons u t iht =>
              have := hL u List.mem_cons_self
              have := iht (fun v hv => hL v (List.mem_cons_of_mem u hv)); simp; omega
          have hwg3 := h3 wg (fun u hu => by have := hall u hu; omega)
          rw [hwg_len] at hwg3; omega
        rcases hex2 with ⟨u, hu, hu2⟩
        exact le_trans (list_take_drop_ge (toDesc_pairwise b) nW u hu x hdrop_mem) hu2
      have hb_rem_sum_le : b_rem.sum ≤ 2 * b_rem.card := multiset_sum_le_two_card hb_rem_le2
      omega
  have ha_f : a = (nB + S) ::ₘ {a1, a2} := by
    rw [ha_eq]
    have hna : nB + S = a3 := by omega
    rw [hna]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hws : (wg.sum - w0.sum) + b_rem.sum = S := by omega
  have hbs : (b0.sum - b0.sum) + c_rem.sum = S := by rw [Nat.sub_self, zero_add, hc_rem_sum]; omega
  have hcd : b_rem.card + c_rem.card = S := by omega
  exact realize_face_bundle (S := S) hcore hwf (forall2_le_refl _)
    (fun x hx => hb.1 x (by rw [hb_split]; exact Multiset.mem_add.mpr (Or.inr hx)))
    (fun y hy => hc.1 y (by rw [hc_split]; exact Multiset.mem_add.mpr (Or.inr hy)))
    hws hbs hcd hconn (by omega) ha_f
    (by rw [add_zero]; exact hb_split) (by rw [add_zero]; exact hc_split)

private lemma branch1C_i {d a3 K k2c n1b n1c : ℕ} {a b c : Multiset ℕ}
    (hsum : 2 + 2 + a3 = d) (ha_eq : a = {2, 2, a3})
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (hKeq : K = (b.filter (2 ≤ ·)).card) (hKge : 3 ≤ K)
    (hbcard : K + n1b = b.card) (hccard : k2c + n1c = c.card)
    (hk2c_eq : k2c = K + n1b + 1) (hn1c_pos : 1 ≤ n1c)
    (hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1)
    (hc_sum : 2 * k2c + n1c = d) (hn3b : b.count 3 = n1b + n1c + 2)
    (htake_count3 : ∀ k, k ≤ K → 3 ≤ k → ∃ t, (toDesc b).take k = 3 :: 3 :: 3 :: t) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hK4 : 4 ≤ K := by
    by_contra hK3
    have hKe : K = 3 := by omega
    by_cases hn1b0 : n1b = 0
    · have hne := exists_ne_of_gcd_one hb.2.2.2 (by intro h0; rw [h0] at hbcard; simp at hbcard; omega) (k := 3) (by omega)
      rcases hne with ⟨y, hyb, hyne⟩
      have hlt : b.count 3 < b.card := by
        have hfilt_lt : b.filter (3 = ·) < b := by
          refine lt_of_le_of_ne (Multiset.filter_le _ _) ?_
          intro heq
          have : y ∈ b.filter (3 = ·) := by rw [heq]; exact hyb
          exact hyne (Multiset.mem_filter.mp this).2.symm
        rw [Multiset.count_eq_card_filter_eq]
        exact Multiset.card_lt_card hfilt_lt
      omega
    · have hleK : b.count 3 ≤ K := by
        rw [hKeq, Multiset.count_eq_card_filter_eq]
        exact Multiset.card_le_card (Multiset.monotone_filter_right b (fun x hx => by omega))
      omega
  have hd11 : 11 ≤ d := by omega
  let w0 : List ℕ := [3, 3, 2, 2]
  let b0 : List ℕ := [2, 2, 2, 2, 2]
  have hcore : HasFaceCore 10 6 {2, 2} (w0 : Multiset ℕ) (b0 : Multiset ℕ) 0 0 :=
    base_dumbEven22_faceCore
  let wg := (toDesc b).take 4
  let b_rem : Multiset ℕ := ((toDesc b).drop 4 : Multiset ℕ)
  let c_rem : Multiset ℕ := Multiset.replicate (k2c - 5) 2 + Multiset.replicate n1c 1
  have hwg_len : wg.length = 4 := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 (by omega)
  rcases htake_count3 4 hK4 (by omega) with ⟨t4, ht4⟩
  change wg = 3 :: 3 :: 3 :: t4 at ht4
  have hwf : List.Forall₂ (· ≤ ·) w0 wg := by
    rcases List.length_eq_one_iff.mp (show t4.length = 1 by
      have := congrArg List.length ht4; rw [hwg_len] at this; simp at this; omega) with ⟨x4, rfl⟩
    have hx4 : 2 ≤ x4 := hwg_ge2 x4 (by rw [ht4]; simp)
    rw [ht4]
    exact List.Forall₂.cons le_rfl (List.Forall₂.cons le_rfl (List.Forall₂.cons (by omega) (List.Forall₂.cons hx4 List.Forall₂.nil)))
  have hw0_s : w0.sum = 10 := rfl
  have hwg_gt : w0.sum + 1 ≤ wg.sum := by
    rcases List.length_eq_one_iff.mp (show t4.length = 1 by
      have := congrArg List.length ht4; rw [hwg_len] at this; simp at this; omega) with ⟨x4, rfl⟩
    have hx4 : 2 ≤ x4 := hwg_ge2 x4 (by rw [ht4]; simp)
    simp only [wg, ht4, w0, List.sum_cons, List.sum_nil]; omega
  have hb_split : b = (wg : Multiset ℕ) + b_rem := by
    simp only [wg, b_rem, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hc_split : c = (b0 : Multiset ℕ) + c_rem := by
    rw [hcsplit]; simp only [b0, c_rem]
    have hb0_rep : (([2, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) = Multiset.replicate 5 2 := by
      simp only [← Multiset.coe_replicate]; rfl
    rw [hb0_rep, ← add_assoc, ← Multiset.replicate_add]; congr 2; omega
  have hb_sum : wg.sum + b_rem.sum = d := by
    have := congrArg Multiset.sum hb_split; rw [hb.2.1] at this; simpa using this.symm
  have hb_card : 4 + b_rem.card = b.card := by
    have := congrArg Multiset.card hb_split; simp [hwg_len] at this; omega
  have hc_rem_sum : c_rem.sum = 2 * (k2c - 5) + n1c := by simp [c_rem]; omega
  have hc_rem_card : c_rem.card = (k2c - 5) + n1c := by simp [c_rem]
  have ha_f : a = (6 + (d - 10)) ::ₘ {2, 2} := by
    rw [ha_eq]
    have h6 : 6 + (d - 10) = a3 := by omega
    rw [h6]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hws : (wg.sum - w0.sum) + b_rem.sum = d - 10 := by omega
  have hbs : (b0.sum - b0.sum) + c_rem.sum = d - 10 := by rw [Nat.sub_self, zero_add, hc_rem_sum]; omega
  have hcd : b_rem.card + c_rem.card = d - 10 := by omega
  exact realize_face_bundle (S := d - 10) hcore hwf (forall2_le_refl _)
    (fun x hx => hb.1 x (by rw [hb_split]; exact Multiset.mem_add.mpr (Or.inr hx)))
    (fun y hy => hc.1 y (by rw [hc_split]; exact Multiset.mem_add.mpr (Or.inr hy)))
    hws hbs hcd (Or.inr (by omega)) (by omega) ha_f
    (by rw [add_zero]; exact hb_split) (by rw [add_zero]; exact hc_split)

private lemma branch1C_ii {d a1 a2 a3 K k2c n1b n1c : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (ha2_ge3 : 3 ≤ a2) (hsum : a1 + a2 + a3 = d) (ha_eq : a = {a1, a2, a3})
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (hKeq : K = (b.filter (2 ≤ ·)).card) (hKge : a1 + a2 - 1 ≤ K)
    (hbcard : K + n1b = b.card) (hccard : k2c + n1c = c.card)
    (hk2c_eq : k2c = K + n1b + 1) (hn1c_pos : 1 ≤ n1c) (ha12_le_a3 : a1 + a2 ≤ a3)
    (hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1)
    (hc_sum : 2 * k2c + n1c = d)
    (htake_count3 : ∀ k, k ≤ K → 3 ≤ k → ∃ t, (toDesc b).take k = 3 :: 3 :: 3 :: t) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcore0 := tri_to_faceCore_f3 (core_thetaSame 0 (a1 - 2) (a2 - 2))
  have hdim0 : 6 + 2 * 0 + 2 * (a1 - 2) + 2 * (a2 - 2) = 2 * (a1 + a2) - 2 := by omega
  have hf1 : 2 + 0 + (a1 - 2) = a1 := by omega
  have hf2 : 2 + 0 + (a2 - 2) = a2 := by omega
  have hf3 : 2 + (a1 - 2) + (a2 - 2) = a1 + a2 - 2 := by omega
  let nW := a1 + a2 - 2
  let w0 := 3 :: 3 :: List.replicate (nW - 2) 2
  let b0 := List.replicate nW 2
  have hW_eq : (([3, 3] : List ℕ) : Multiset ℕ) + (List.replicate (a1 - 2) 2 : Multiset ℕ) +
      (List.replicate (a2 - 2) 2 : Multiset ℕ) = (w0 : Multiset ℕ) := by
    simp only [w0, mcoe_cons, Multiset.coe_nil, Multiset.coe_replicate, mcons_eq_add, add_zero]
    have hrep : Multiset.replicate (a1 - 2) 2 + Multiset.replicate (a2 - 2) 2 =
        Multiset.replicate (nW - 2) 2 := by
      rw [← Multiset.replicate_add]; congr 1; omega
    rw [← hrep]; abel
  have hB_eq : (([] : List ℕ) : Multiset ℕ) + (List.replicate (a1 - 2 + 1) 2 : Multiset ℕ) +
      (List.replicate (a2 - 2 + 1) 2 : Multiset ℕ) = (b0 : Multiset ℕ) := by
    simp only [b0, Multiset.coe_nil, zero_add, Multiset.coe_replicate]
    rw [← Multiset.replicate_add]; congr 1; omega
  have hcf_eq : ((List.replicate (0 + 1) 2 : List ℕ) : Multiset ℕ) + 0 = ({2} : Multiset ℕ) := by simp
  have hbf_eq : ((List.replicate 0 2 : List ℕ) : Multiset ℕ) + 0 = 0 := by simp
  rw [hf3, hf1, hf2, hW_eq, hB_eq, hcf_eq, hbf_eq] at hcore0
  have hcore : HasFaceCore (2 * (a1 + a2) - 2) nW {a1, a2} (w0 : Multiset ℕ) (b0 : Multiset ℕ) 0 {2} := by
    simpa [hdim0, nW] using hcore0
  let wg := (toDesc b).take nW
  let b_rem : Multiset ℕ := ((toDesc b).drop nW : Multiset ℕ)
  let c_rem : Multiset ℕ := Multiset.replicate (k2c - nW - 1) 2 + Multiset.replicate n1c 1
  have hwg_len : wg.length = nW := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 (by omega)
  rcases htake_count3 nW (by omega) (by omega) with ⟨t3, ht3⟩
  change wg = 3 :: 3 :: 3 :: t3 at ht3
  have hwf : List.Forall₂ (· ≤ ·) w0 wg := by
    have ht3_len : t3.length = nW - 3 := by
      have := congrArg List.length ht3; rw [hwg_len] at this; simp at this; omega
    have ht3_ge2 : ∀ x ∈ t3, 2 ≤ x := fun x hx => hwg_ge2 x (by rw [ht3]; simp [hx])
    have hw0_eq : w0 = 3 :: 3 :: 2 :: List.replicate (nW - 3) 2 := by
      simp only [w0]; have : nW - 2 = (nW - 3) + 1 := by omega
      rw [this, List.replicate_succ]
    rw [hw0_eq, ht3]
    exact List.Forall₂.cons le_rfl (List.Forall₂.cons le_rfl (List.Forall₂.cons (by omega)
      (forall2_replicate_two ht3_len ht3_ge2)))
  have hw0_s : w0.sum = 2 * nW + 2 := by simp [w0]; omega
  have hwg_gt : w0.sum + 1 ≤ wg.sum := by
    have ht3_len : t3.length = nW - 3 := by
      have := congrArg List.length ht3; rw [hwg_len] at this; simp at this; omega
    have ht3_sum : 2 * t3.length ≤ t3.sum := by
      have := exL_sum_add t3 (fun x hx => hwg_ge2 x (by rw [ht3]; simp [hx])); omega
    have hwg_s : wg.sum = 9 + t3.sum := by rw [ht3]; simp; omega
    omega
  have hb_split : b = (wg : Multiset ℕ) + b_rem := by
    simp only [wg, b_rem, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hc_split : c = ((b0 : Multiset ℕ) + c_rem) + {2} := by
    rw [hcsplit]; simp only [b0, c_rem, Multiset.coe_replicate]
    have hrep : Multiset.replicate nW 2 + Multiset.replicate (k2c - nW - 1) 2 + {2} =
        Multiset.replicate k2c 2 := by
      rw [← Multiset.replicate_add]
      have : ({2} : Multiset ℕ) = Multiset.replicate 1 2 := by simp
      rw [this, ← Multiset.replicate_add]; congr 1; omega
    calc Multiset.replicate k2c 2 + Multiset.replicate n1c 1
        = (Multiset.replicate nW 2 + Multiset.replicate (k2c - nW - 1) 2 + {2}) + Multiset.replicate n1c 1 := by rw [hrep]
      _ = (Multiset.replicate nW 2 + (Multiset.replicate (k2c - nW - 1) 2 + Multiset.replicate n1c 1)) + {2} := by abel
  have hb_sum : wg.sum + b_rem.sum = d := by
    have := congrArg Multiset.sum hb_split; rw [hb.2.1] at this; simpa using this.symm
  have hb_card : nW + b_rem.card = b.card := by
    have := congrArg Multiset.card hb_split; simp [hwg_len] at this; omega
  have hc_rem_sum : c_rem.sum = 2 * (k2c - nW - 1) + n1c := by simp [c_rem]; omega
  have hc_rem_card : c_rem.card = (k2c - nW - 1) + n1c := by simp [c_rem]
  have ha_f : a = (nW + (d - (2 * (a1 + a2) - 2))) ::ₘ {a1, a2} := by
    rw [ha_eq]
    have hna : nW + (d - (2 * (a1 + a2) - 2)) = a3 := by omega
    rw [hna]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hws : (wg.sum - w0.sum) + b_rem.sum = d - (2 * (a1 + a2) - 2) := by omega
  have hbs : (b0.sum - b0.sum) + c_rem.sum = d - (2 * (a1 + a2) - 2) := by rw [Nat.sub_self, zero_add, hc_rem_sum]; omega
  have hcd : b_rem.card + c_rem.card = d - (2 * (a1 + a2) - 2) := by omega
  exact realize_face_bundle (S := d - (2 * (a1 + a2) - 2)) hcore hwf (forall2_le_refl _)
    (fun x hx => hb.1 x (by rw [hb_split]; exact Multiset.mem_add.mpr (Or.inr hx)))
    (fun y hy => hc.1 y (by rw [hc_split]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hy)))))
    hws hbs hcd (Or.inr (by omega)) (by omega) ha_f
    (by rw [add_zero]; exact hb_split) hc_split

private lemma branch1_h2 {d a1 a2 a3 : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (hKge : a1 + a2 - 1 ≤ (b.filter (2 ≤ ·)).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf := branch_ge2_facts hb hc hcard h1bc hk
  set K := (b.filter (2 ≤ ·)).card
  set k2c := (c.filter (2 ≤ ·)).card
  set n1b := b.count 1
  set n1c := c.count 1
  rcases hf with ⟨hbcard, hccard, hn1, h2K, hK1, hMb⟩
  have ha12_le_a3 : a1 + a2 ≤ a3 := by omega
  by_cases hMc : ∃ y ∈ c, 3 ≤ y
  · exact branch1A ha1 h12 hsum ha_eq hb hc hcard h1bc hKge (by omega) ha12_le_a3 hMb hMc
  · push Not at hMc
    have hc_le2 : ∀ y ∈ c, y ≤ 2 := fun y hy => by have := hMc y hy; omega
    have hn1c_pos : 1 ≤ n1c := by
      have hex_ne := exists_ne_of_gcd_one hc.2.2.2 (by
        intro h0; have := hc.2.1; rw [h0] at this; simp at this; omega) (k := 2) le_rfl
      rcases hex_ne with ⟨y, hyc, hyne⟩
      have h1 := hc.1 y hyc; have h2 := hc_le2 y hyc
      have : y = 1 := by omega
      subst this; exact Multiset.count_pos.mpr hyc
    have hc_ex0 : excess c = 0 := by
      simp only [excess, Multiset.sum_eq_zero_iff, Multiset.mem_map]
      rintro _ ⟨y, hy, rfl⟩; have := hc_le2 y hy; omega
    have hc_id := excess_identity c hc.1
    have hk2c_eq : k2c = K + n1b + 1 := by
      have := hc.2.1; omega
    have hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1 := by
      have h1 := multiset_filter_ge2_split c hc.1
      have h2 : c.filter (2 ≤ ·) = Multiset.replicate k2c 2 := by
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun y hy => ?_⟩
        have hmem := (Multiset.mem_filter.mp hy).1
        have hge2 := (Multiset.mem_filter.mp hy).2
        have hle := hc_le2 y hmem; omega
      rwa [h2] at h1
    have hc_sum : 2 * k2c + n1c = d := by
      have := congrArg Multiset.sum hcsplit; rw [hc.2.1] at this; simp at this; omega
    by_cases hMb4 : ∃ x ∈ b, 4 ≤ x
    · exact branch1B ha1 h12 hsum ha_eq hb hc hcard rfl hKge hbcard hccard hk2c_eq hn1c_pos ha12_le_a3 hcsplit hc_sum hMb4
    · push Not at hMb4
      have hb_le3 : ∀ x ∈ b, x ≤ 3 := fun x hx => by have := hMb4 x hx; omega
      have hex_b_eq : excess b = b.count 3 := excess_eq_count3_of_le3 b hb_le3
      have hb_id := excess_identity b hb.1
      have hn3b : b.count 3 = n1b + n1c + 2 := by
        have hbd := hb.2.1; have hcd := hc.2.1; omega
      have h3_le_n3b : 3 ≤ b.count 3 := by omega
      have htake_count3 : ∀ k, k ≤ K → 3 ≤ k →
          ∃ t, (toDesc b).take k = 3 :: 3 :: 3 :: t := by
        intro k hkK hk3
        have hlen : ((toDesc b).take k).length = k := List.length_take_of_le (by rw [toDesc_length]; omega)
        have h1 : ∀ i (hi : i < 3), ((toDesc b).take k)[i]'(by omega) = 3 := by
          intro i hi
          have hmem : ((toDesc b).take k)[i]'(by omega) ∈ b := mem_toDesc.mp (List.mem_of_mem_take (List.getElem_mem _))
          have hle := hb_le3 _ hmem
          by_contra hne
          have hlt : ((toDesc b).take k)[i]'(by omega) < 3 := by omega
          have hsplit' : b = ((toDesc b).take i : Multiset ℕ) + ((toDesc b).drop i : Multiset ℕ) := by
            rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
          have hcnt_drop : (((toDesc b).drop i : Multiset ℕ)).count 3 = 0 := by
            rw [Multiset.count_eq_zero]
            intro h3in
            have h3d : 3 ∈ (toDesc b).drop i := Multiset.mem_coe.mp h3in
            have hi_lt : i < (toDesc b).length := by rw [toDesc_length]; omega
            have hget_eq : (toDesc b)[i]'hi_lt = ((toDesc b).take k)[i]'(by omega) := by
              rw [List.getElem_take]
            have hdrop_le : ∀ y ∈ (toDesc b).drop i, y ≤ (toDesc b)[i]'hi_lt := by
              have hpw := toDesc_pairwise b
              have hhead : (toDesc b).drop i = (toDesc b)[i]'hi_lt :: (toDesc b).drop (i + 1) :=
                List.drop_eq_getElem_cons hi_lt
              have hpw_d : ((toDesc b).drop i).Pairwise (· ≥ ·) := hpw.sublist (List.drop_sublist i _)
              rw [hhead] at hpw_d ⊢
              exact list_head_ge_all hpw_d
            have := hdrop_le 3 h3d; omega
          have hcnt_take : (((toDesc b).take i : Multiset ℕ)).count 3 ≤ i := by
            have := Multiset.count_le_card 3 ((toDesc b).take i : Multiset ℕ)
            rw [Multiset.coe_card, List.length_take_of_le (by rw [toDesc_length]; omega)] at this
            exact this
          have hcnt_tot : b.count 3 = (((toDesc b).take i : Multiset ℕ)).count 3 + (((toDesc b).drop i : Multiset ℕ)).count 3 := by
            conv_lhs => rw [hsplit']; rw [Multiset.count_add]
          omega
        rcases List.exists_cons_of_ne_nil (l := (toDesc b).take k) (by intro h; rw [h] at hlen; simp at hlen; omega) with ⟨x0, r0, h0'⟩
        rcases List.exists_cons_of_ne_nil (l := r0) (by
          intro h; have := congrArg List.length h0'; rw [hlen, h] at this; simp at this; omega) with ⟨x1, r1, h1'⟩
        rcases List.exists_cons_of_ne_nil (l := r1) (by
          intro h; have := congrArg List.length h0'; rw [hlen, h1', h] at this; simp at this; omega) with ⟨x2, r2, h2'⟩
        have hfull : (toDesc b).take k = x0 :: x1 :: x2 :: r2 := by rw [h0', h1', h2']
        have hx0 : x0 = 3 := by have := h1 0 (by omega); simp [hfull] at this; exact this
        have hx1 : x1 = 3 := by have := h1 1 (by omega); simp [hfull] at this; exact this
        have hx2 : x2 = 3 := by have := h1 2 (by omega); simp [hfull] at this; exact this
        exact ⟨r2, by rw [hfull, hx0, hx1, hx2]⟩
      by_cases h22 : a1 = 2 ∧ a2 = 2
      · rcases h22 with ⟨rfl, rfl⟩
        exact branch1C_i hsum ha_eq hb hc hcard rfl hKge hbcard hccard hk2c_eq hn1c_pos hcsplit hc_sum hn3b htake_count3
      · exact branch1C_ii ha1 (by omega) hsum ha_eq hb hc hcard rfl hKge hbcard hccard hk2c_eq hn1c_pos ha12_le_a3 hcsplit hc_sum htake_count3

/-! ### Section 6B: Branch 2 (`K = 1`) — `ThetaOpp(1,1,1)` + `Fig8(1,1)` -/

private lemma fig8_phase1 {B1 B2 : ℕ} (hB2 : 2 ≤ B2) (hB12 : B2 ≤ B1) :
    ∀ (p r0 r1 r2 : ℕ),
      (∃ q0 q1 q2 : ℕ, q0 + q1 + q2 = p ∧
        q0 * B2 ≤ r0 ∧ q1 * B2 ≤ r1 ∧ q2 * B2 ≤ r2 ∧
        (q0 = 0 ∨ (r1 - q1 * B2 ≤ B2 - 1 ∧ r2 - q2 * B2 ≤ B2 - 1))) ∨
      (p * B2 > r0 + r1 + r2 - (r0 % B2 + r1 % B2 + r2 % B2)) := by
  intro p
  induction p with
  | zero =>
    intro r0 r1 r2
    exact Or.inl ⟨0, 0, 0, rfl, by simp, by simp, by simp, Or.inl rfl⟩
  | succ p ih =>
    intro r0 r1 r2
    by_cases h1 : B2 ≤ r1
    · rcases ih r0 (r1 - B2) r2 with ⟨q0, q1, q2, hq, h0, h1', h2', hor⟩ | hfail
      · left; refine ⟨q0, q1 + 1, q2, by omega, h0, by rw [Nat.add_mul, one_mul]; omega, h2', ?_⟩
        rcases hor with rfl | ⟨h1b, h2b⟩
        · exact Or.inl rfl
        · right; exact ⟨by rw [Nat.add_mul, one_mul]; omega, h2b⟩
      · right
        have hmod : (r1 - B2) % B2 = r1 % B2 := by rw [Nat.mod_eq_sub_mod h1]
        rw [hmod] at hfail
        have h1m : r1 % B2 ≤ r1 - B2 := by
          have hdiv := Nat.div_add_mod r1 B2
          have hq1 : 1 ≤ r1 / B2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hB2le : B2 ≤ B2 * (r1 / B2) := Nat.le_mul_of_pos_right B2 (by omega)
          omega
        have := Nat.mod_le r0 B2; have := Nat.mod_le r2 B2
        rw [Nat.add_mul, one_mul]; omega
    · by_cases h2 : B2 ≤ r2
      · rcases ih r0 r1 (r2 - B2) with ⟨q0, q1, q2, hq, h0, h1', h2', hor⟩ | hfail
        · left; refine ⟨q0, q1, q2 + 1, by omega, h0, h1', by rw [Nat.add_mul, one_mul]; omega, ?_⟩
          rcases hor with rfl | ⟨h1b, h2b⟩
          · exact Or.inl rfl
          · right; exact ⟨h1b, by rw [Nat.add_mul, one_mul]; omega⟩
        · right
          have hmod : (r2 - B2) % B2 = r2 % B2 := by rw [Nat.mod_eq_sub_mod h2]
          rw [hmod] at hfail
          have h2m : r2 % B2 ≤ r2 - B2 := by
            have hdiv := Nat.div_add_mod r2 B2
            have hq2 : 1 ≤ r2 / B2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            have hB2le : B2 ≤ B2 * (r2 / B2) := Nat.le_mul_of_pos_right B2 (by omega)
            omega
          have := Nat.mod_le r0 B2; have := Nat.mod_le r1 B2
          rw [Nat.add_mul, one_mul]; omega
      · by_cases h0 : B2 ≤ r0
        · rcases ih (r0 - B2) r1 r2 with ⟨q0, q1, q2, hq, h0', h1', h2', _⟩ | hfail
          · left; refine ⟨q0 + 1, q1, q2, by omega, by rw [Nat.add_mul, one_mul]; omega, h1', h2', Or.inr ⟨by omega, by omega⟩⟩
          · right
            have hmod : (r0 - B2) % B2 = r0 % B2 := by rw [Nat.mod_eq_sub_mod h0]
            rw [hmod] at hfail
            have h0m : r0 % B2 ≤ r0 - B2 := by
              have hdiv := Nat.div_add_mod r0 B2
              have hq0 : 1 ≤ r0 / B2 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
              have hB2le : B2 ≤ B2 * (r0 / B2) := Nat.le_mul_of_pos_right B2 (by omega)
              omega
            have := Nat.mod_le r1 B2; have := Nat.mod_le r2 B2
            rw [Nat.add_mul, one_mul]; omega
        · right
          have hm0 : r0 % B2 = r0 := Nat.mod_eq_of_lt (by omega)
          have hm1 : r1 % B2 = r1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : r2 % B2 = r2 := Nat.mod_eq_of_lt (by omega)
          rw [hm0, hm1, hm2, Nat.sub_self, Nat.add_mul, one_mul]; omega

private lemma fig8_phase2 {B1 B2 n1c : ℕ} (hB2 : 2 ≤ B2) (hB12 : B2 ≤ B1) :
    ∀ (t : List ℕ) (r0 r1 r2 : ℕ),
      (∀ y ∈ t, 2 ≤ y ∧ y < B2) →
      t.sum + (B1 - 2) + (B2 - 2) + n1c = r0 + r1 + r2 →
      ∃ B0 Bi1 Bi2 : List ℕ,
        (B0 : Multiset ℕ) + (Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) = (t : Multiset ℕ) ∧
        B0.sum ≤ r0 ∧ Bi1.sum ≤ r1 ∧ Bi2.sum ≤ r2 ∧
        ((r1 - Bi1.sum ≤ B1 - 2 ∧ r2 - Bi2.sum ≤ B2 - 2) ∨
         (B0.sum = 0 ∧ (Bi1.sum = 0 ∨ B1 - B2 ≤ r1 - Bi1.sum) ∧
           (r1 ≤ B2 - 1 → r2 ≤ B2 - 1 → t ≠ [] →
             (r1 - Bi1.sum ≤ B1 - 2 ∧ r2 - Bi2.sum ≤ B2 - 2) ∨
             (B1 = B2 ∧ r1 = B2 - 1 ∧ r2 = B2 - 1)))) := by
  intro t
  induction t with
  | nil =>
    intro r0 r1 r2 _ _
    refine ⟨[], [], [], by simp, by simp, by simp, by simp, ?_⟩
    by_cases hok : r1 ≤ B1 - 2 ∧ r2 ≤ B2 - 2
    · exact Or.inl (by simpa using hok)
    · exact Or.inr ⟨rfl, Or.inl rfl, fun _ _ hne => absurd rfl hne⟩
  | cons y rest ih =>
    intro r0 r1 r2 hlt hsum
    have hy := hlt y List.mem_cons_self
    have hrest : ∀ z ∈ rest, 2 ≤ z ∧ z < B2 := fun z hz => hlt z (List.mem_cons_of_mem y hz)
    have hsum' : y + rest.sum + (B1 - 2) + (B2 - 2) + n1c = r0 + r1 + r2 := by simpa using hsum
    by_cases h1gt : B1 - 2 < r1
    · by_cases h2gt : B2 - 2 < r2 ∧ r2 - (B2 - 2) > r1 - (B1 - 2)
      · rcases ih r0 r1 (r2 - y) hrest (by omega) with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, hcase⟩
        refine ⟨B0, Bi1, y :: Bi2, ?_, hb0, hb1, by simp; omega, ?_⟩
        · simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · rcases hcase with ⟨ha, hb⟩ | ⟨hB0, hBi1, _⟩
          · exact Or.inl ⟨ha, by simp; omega⟩
          · exact Or.inr ⟨hB0, hBi1, fun hr1 hr2 _ => by omega⟩
      · rcases ih r0 (r1 - y) r2 hrest (by omega) with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, hcase⟩
        refine ⟨B0, y :: Bi1, Bi2, ?_, hb0, by simp; omega, hb2, ?_⟩
        · simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · rcases hcase with ⟨ha, hb⟩ | ⟨hB0, hBi1, _⟩
          · exact Or.inl ⟨by simp; omega, hb⟩
          · right
            have hBi1' : B1 - B2 ≤ r1 - (y :: Bi1).sum := by
              rcases hBi1 with h0 | hge
              · simp [h0]; omega
              · simp; omega
            refine ⟨hB0, Or.inr hBi1', fun hr1 hr2 _ => ?_⟩
            by_cases hr2_le : r2 ≤ B2 - 2
            · exact Or.inl ⟨by simp; omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega, by omega⟩
    · by_cases h2gt : B2 - 2 < r2
      · rcases ih r0 r1 (r2 - y) hrest (by omega) with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, hcase⟩
        refine ⟨B0, Bi1, y :: Bi2, ?_, hb0, hb1, by simp; omega, ?_⟩
        · simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · rcases hcase with ⟨ha, hb⟩ | ⟨hB0, hBi1, _⟩
          · exact Or.inl ⟨ha, by simp; omega⟩
          · exact Or.inr ⟨hB0, hBi1, fun _ hr2 _ => Or.inl ⟨by omega, by simp; omega⟩⟩
      · have hfit : y ≤ r0 ∨ y ≤ r1 ∨ y ≤ r2 := by omega
        rcases hfit with hy0 | hy1 | hy2
        · rcases ih (r0 - y) r1 r2 hrest (by omega) with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, _⟩
          refine ⟨y :: B0, Bi1, Bi2, ?_, by simp; omega, hb1, hb2, Or.inl ⟨by omega, by omega⟩⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · rcases ih r0 (r1 - y) r2 hrest (by omega) with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, _⟩
          refine ⟨B0, y :: Bi1, Bi2, ?_, hb0, by simp; omega, hb2, Or.inl ⟨by simp; omega, by omega⟩⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel
        · rcases ih r0 r1 (r2 - y) hrest (by omega) with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, _⟩
          refine ⟨B0, Bi1, y :: Bi2, ?_, hb0, hb1, by simp; omega, Or.inl ⟨by omega, by simp; omega⟩⟩
          simp only [mcoe_cons, mcons_eq_add]; rw [← hperm]; abel

private lemma list_split_max_eq {B2 : ℕ} (L : List ℕ) (hpw : L.Pairwise (· ≥ ·))
    (hle : ∀ x ∈ L, x ≤ B2) :
    L = List.replicate (L.count B2) B2 ++ L.drop (L.count B2) ∧
    ∀ y ∈ L.drop (L.count B2), y < B2 := by
  induction L with
  | nil => simp
  | cons x s ih =>
    have hx : x ≤ B2 := hle x List.mem_cons_self
    rcases ih (List.pairwise_cons.mp hpw).2 (fun z hz => hle z (List.mem_cons_of_mem x hz)) with ⟨hs_eq, hs_lt⟩
    by_cases hxB : x = B2
    · subst x
      have hcnt : (B2 :: s).count B2 = s.count B2 + 1 := by simp [List.count_cons]
      rw [hcnt, List.replicate_succ, List.drop_succ_cons]
      exact ⟨by simp [← hs_eq], hs_lt⟩
    · have hcnt0 : (x :: s).count B2 = 0 := by
        rw [List.count_eq_zero]; intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact hxB h.symm
        · have := (List.pairwise_cons.mp hpw).1 B2 h; omega
      refine ⟨by rw [hcnt0]; simp, fun y hy => ?_⟩
      rw [hcnt0, List.drop_zero] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · have := (List.pairwise_cons.mp hpw).1 y hy'; omega

private lemma fig8_pack_arith {B1 B2 n1c fo fi1 fi2 q0 q1 q2 r0' r1' r2' b0s b1s b2s b0ts b1ts b2ts : ℕ}
    {t_ne_nil : Prop}
    (hB2 : 2 ≤ B2) (hB12 : B2 ≤ B1) (h2C : B1 + n1c ≤ 2 * B2)
    (hfo : 2 ≤ fo) (hfi1 : 2 ≤ fi1) (hfi2 : 2 ≤ fi2)
    (hfo_ge : (fi1 ≤ fo ∧ fi2 ≤ fo) ∨ (B2 ≤ fo ∧ fi2 ≤ fo ∧ ¬ (B2 ∣ fi1)))
    (hgcd_a : ¬ (fo = B2 ∧ fi1 = B2 ∧ fi2 = B2))
    (hsum_b : b0s + b1s + b2s + (B1 - 2) + (B2 - 2) + n1c = (fo - 2) + (fi1 - 1) + (fi2 - 1))
    (hb0s : b0s = q0 * B2 + b0ts) (hb1s : b1s = q1 * B2 + b1ts) (hb2s : b2s = q2 * B2 + b2ts)
    (hq0 : q0 * B2 ≤ fo - 2) (hq1 : q1 * B2 ≤ fi1 - 1) (hq2 : q2 * B2 ≤ fi2 - 1)
    (hr0' : r0' = (fo - 2) - q0 * B2) (hr1' : r1' = (fi1 - 1) - q1 * B2) (hr2' : r2' = (fi2 - 1) - q2 * B2)
    (hb0t : b0ts ≤ r0') (hb1t : b1ts ≤ r1') (hb2t : b2ts ≤ r2')
    (hb0_le : b0s ≤ fo - 2) (hb1_le : b1s ≤ fi1 - 1) (hb2_le : b2s ≤ fi2 - 1)
    (hq_case : q0 = 0 ∨ (r1' ≤ B2 - 1 ∧ r2' ≤ B2 - 1))
    (hres2 : (r1' - b1ts ≤ B1 - 2 ∧ r2' - b2ts ≤ B2 - 2) ∨
      (b0ts = 0 ∧ (b1ts = 0 ∨ B1 - B2 ≤ r1' - b1ts) ∧
        (r1' ≤ B2 - 1 → r2' ≤ B2 - 1 → t_ne_nil →
          (r1' - b1ts ≤ B1 - 2 ∧ r2' - b2ts ≤ B2 - 2) ∨ (B1 = B2 ∧ r1' = B2 - 1 ∧ r2' = B2 - 1))))
    (ht_nil_imp : ¬ t_ne_nil → b1ts = 0 ∧ b2ts = 0 ∧ ¬ (n1c = 0 ∧ B1 = B2)) :
    (((fi1 - 1) - b1s ≤ (B1 - 2) + n1c ∧ (fi2 - 1) - b2s ≤ (B2 - 2) + n1c) ∨
     ((fi1 - 1) - b1s ≤ (B2 - 2) + n1c ∧ (fi2 - 1) - b2s ≤ (B1 - 2) + n1c)) ∨
    (B2 ∣ fi1 ∧ B2 ∣ fi2) := by
  rcases hres2 with ⟨h1ok, h2ok⟩ | ⟨hB0t0, hB1t_inv, htight⟩
  · left; left; exact ⟨by clear hfo_ge hgcd_a hq_case ht_nil_imp; omega, by clear hfo_ge hgcd_a hq_case ht_nil_imp; omega⟩
  · rcases hq_case with hq0_zero | ⟨hr1_le, hr2_le⟩
    · by_cases hgood : ((fi1 - 1) - b1s ≤ (B1 - 2) + n1c ∧ (fi2 - 1) - b2s ≤ (B2 - 2) + n1c) ∨
          ((fi1 - 1) - b1s ≤ (B2 - 2) + n1c ∧ (fi2 - 1) - b2s ≤ (B1 - 2) + n1c)
      · exact Or.inl hgood
      · exfalso
        have hB0_zero : b0s = 0 := by rw [hb0s, hq0_zero, hB0t0]; simp
        have hrem_sum : (fo - 2) + ((fi1 - 1) - b1s) + ((fi2 - 1) - b2s) = (B1 - 2) + (B2 - 2) + n1c := by
          clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp hgood hb0s hb1s hb2s hq0 hq1 hq2 hr0' hr1' hr2' hb0t hb1t hb2t; omega
        rcases hfo_ge with ⟨hfi1_fo, hfi2_fo⟩ | ⟨hfo_B2, hfi2_fo, hndvd1⟩
        · apply hgcd_a
          clear hB1t_inv htight ht_nil_imp hb0s hb1s hb2s hq0 hq1 hq2 hr0' hr1' hr2' hb0t hb1t hb2t
          exact ⟨by omega, by omega, by omega⟩
        · have hr1_eq : (fi1 - 1) - b1s = B2 - 1 ∧ B1 = 2 * B2 := by
            clear hgcd_a hB1t_inv htight ht_nil_imp hb0s hb1s hb2s hq0 hq1 hq2 hr0' hr1' hr2' hb0t hb1t hb2t hndvd1; omega
          have hB1t0 : b1ts = 0 := by
            rcases hB1t_inv with h0 | hge
            · exact h0
            · clear hgcd_a htight ht_nil_imp hgood hndvd1; omega
          exact hndvd1 ⟨q1 + 1, by have : B2 * (q1 + 1) = q1 * B2 + B2 := (by ring); clear hgcd_a hB1t_inv htight ht_nil_imp hgood hndvd1; omega⟩
    · by_cases hn1c0 : n1c = 0
      · by_cases ht_ne : t_ne_nil
        · rcases htight hr1_le hr2_le ht_ne with ⟨h1ok, h2ok⟩ | ⟨_, hr1eq, hr2eq⟩
          · left; left; exact ⟨by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega, by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩
          · right
            exact ⟨⟨q1 + 1, by have : B2 * (q1 + 1) = q1 * B2 + B2 := (by ring); clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩,
                   ⟨q2 + 1, by have : B2 * (q2 + 1) = q2 * B2 + B2 := (by ring); clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩⟩
        · rcases ht_nil_imp ht_ne with ⟨hB1t0, hB2t0, hne_c⟩
          have hB1gt : B2 < B1 := by
            by_contra hle; exact hne_c ⟨hn1c0, by omega⟩
          by_cases hr2_le' : r2' ≤ B2 - 2
          · left; left; exact ⟨by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega, by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩
          · by_cases hr1_le' : r1' ≤ B2 - 2
            · left; right; exact ⟨by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega, by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩
            · right
              exact ⟨⟨q1 + 1, by have : B2 * (q1 + 1) = q1 * B2 + B2 := (by ring); clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩,
                     ⟨q2 + 1, by have : B2 * (q2 + 1) = q2 * B2 + B2 := (by ring); clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩⟩
      · left; left; exact ⟨by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega, by clear hfo_ge hgcd_a hB1t_inv htight ht_nil_imp; omega⟩

private lemma fig8_pack_attempt {B1 B2 n1c fo fi1 fi2 : ℕ}
    (hB2 : 2 ≤ B2) (hB12 : B2 ≤ B1) (h2C : B1 + n1c ≤ 2 * B2)
    (hfo : 2 ≤ fo) (hfi1 : 2 ≤ fi1) (hfi2 : 2 ≤ fi2)
    (hfo_ge : (fi1 ≤ fo ∧ fi2 ≤ fo) ∨ (B2 ≤ fo ∧ fi2 ≤ fo ∧ ¬ (B2 ∣ fi1)))
    (items : List ℕ) (hpw : items.Pairwise (· ≥ ·))
    (hit : ∀ x ∈ items, 2 ≤ x ∧ x ≤ B2)
    (hsum : items.sum + (B1 - 2) + (B2 - 2) + n1c = (fo - 2) + (fi1 - 1) + (fi2 - 1))
    (hgcd_c : ¬ (n1c = 0 ∧ B1 = B2 ∧ ∀ x ∈ items, x = B2))
    (hgcd_a : ¬ (fo = B2 ∧ fi1 = B2 ∧ fi2 = B2)) :
    (∃ B0 Bi1 Bi2 : List ℕ,
      (B0 : Multiset ℕ) + (Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) = (items : Multiset ℕ) ∧
      B0.sum ≤ fo - 2 ∧ Bi1.sum ≤ fi1 - 1 ∧ Bi2.sum ≤ fi2 - 1 ∧
      (((fi1 - 1) - Bi1.sum ≤ (B1 - 2) + n1c ∧ (fi2 - 1) - Bi2.sum ≤ (B2 - 2) + n1c) ∨
       ((fi1 - 1) - Bi1.sum ≤ (B2 - 2) + n1c ∧ (fi2 - 1) - Bi2.sum ≤ (B1 - 2) + n1c))) ∨
    (B2 ∣ fi1 ∧ B2 ∣ fi2) := by
  obtain ⟨p, hp⟩ : ∃ p, p = items.count B2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = items.drop p := ⟨_, rfl⟩
  have hsp := list_split_max_eq items hpw (fun x hx => (hit x hx).2)
  have hsplit_it : items = List.replicate p B2 ++ t := by rw [ht, hp]; exact hsp.1
  have ht_lt : ∀ y ∈ t, 2 ≤ y ∧ y < B2 := fun y hy =>
    ⟨(hit y (by rw [hsplit_it]; exact List.mem_append.mpr (Or.inr hy))).1,
     by rw [ht, hp] at hy; exact hsp.2 y hy⟩
  have hsum_split : p * B2 + t.sum = items.sum := by
    rw [hsplit_it, List.sum_append, List.sum_replicate, smul_eq_mul]
  rcases fig8_phase1 hB2 hB12 p (fo - 2) (fi1 - 1) (fi2 - 1) with
    ⟨q0, q1, q2, hq, hq0, hq1, hq2, hq_case⟩ | hfail
  · obtain ⟨r0', hr0'⟩ : ∃ r, r = (fo - 2) - q0 * B2 := ⟨_, rfl⟩
    obtain ⟨r1', hr1'⟩ : ∃ r, r = (fi1 - 1) - q1 * B2 := ⟨_, rfl⟩
    obtain ⟨r2', hr2'⟩ : ∃ r, r = (fi2 - 1) - q2 * B2 := ⟨_, rfl⟩
    have hsum2 : t.sum + (B1 - 2) + (B2 - 2) + n1c = r0' + r1' + r2' := by
      have hmul : q0 * B2 + q1 * B2 + q2 * B2 = p * B2 := by rw [← Nat.add_mul, ← Nat.add_mul, hq]
      clear hsp hsplit_it ht_lt hpw hit hgcd_c hgcd_a hfo_ge; omega
    rcases fig8_phase2 (B1 := B1) (B2 := B2) (n1c := n1c) hB2 hB12 t r0' r1' r2' ht_lt hsum2 with
      ⟨B0t, B1t, B2t, hperm_t, hb0t, hb1t, hb2t, hres2⟩
    obtain ⟨B0, hB0_def⟩ : ∃ B0, B0 = List.replicate q0 B2 ++ B0t := ⟨_, rfl⟩
    obtain ⟨Bi1, hB1_def⟩ : ∃ Bi1, Bi1 = List.replicate q1 B2 ++ B1t := ⟨_, rfl⟩
    obtain ⟨Bi2, hB2_def⟩ : ∃ Bi2, Bi2 = List.replicate q2 B2 ++ B2t := ⟨_, rfl⟩
    have hperm_all : (B0 : Multiset ℕ) + (Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) = (items : Multiset ℕ) := by
      rw [hsplit_it, hB0_def, hB1_def, hB2_def]
      simp only [← Multiset.coe_add, Multiset.coe_replicate]
      have hrep : Multiset.replicate q0 B2 + Multiset.replicate q1 B2 + Multiset.replicate q2 B2 =
          Multiset.replicate p B2 := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add, hq]
      calc (Multiset.replicate q0 B2 + (B0t : Multiset ℕ)) +
            (Multiset.replicate q1 B2 + (B1t : Multiset ℕ)) +
            (Multiset.replicate q2 B2 + (B2t : Multiset ℕ))
          = (Multiset.replicate q0 B2 + Multiset.replicate q1 B2 + Multiset.replicate q2 B2) +
            ((B0t : Multiset ℕ) + (B1t : Multiset ℕ) + (B2t : Multiset ℕ)) := by abel
        _ = Multiset.replicate p B2 + (t : Multiset ℕ) := by rw [hrep, hperm_t]
    have hB0s : B0.sum = q0 * B2 + B0t.sum := by rw [hB0_def]; simp
    have hB1s : Bi1.sum = q1 * B2 + B1t.sum := by rw [hB1_def]; simp
    have hB2s : Bi2.sum = q2 * B2 + B2t.sum := by rw [hB2_def]; simp
    have hB0_le : B0.sum ≤ fo - 2 := by
      rw [hB0s]; have h1 := Nat.add_le_add_left hb0t (q0 * B2); rw [hr0'] at h1
      exact h1.trans (Nat.add_sub_of_le hq0).le
    have hB1_le : Bi1.sum ≤ fi1 - 1 := by
      rw [hB1s]; have h1 := Nat.add_le_add_left hb1t (q1 * B2); rw [hr1'] at h1
      exact h1.trans (Nat.add_sub_of_le hq1).le
    have hB2_le : Bi2.sum ≤ fi2 - 1 := by
      rw [hB2s]; have h1 := Nat.add_le_add_left hb2t (q2 * B2); rw [hr2'] at h1
      exact h1.trans (Nat.add_sub_of_le hq2).le
    have hB_sum_all : B0.sum + Bi1.sum + Bi2.sum = items.sum := by
      have := congrArg Multiset.sum hperm_all; simp at this; clear hsp hsplit_it ht_lt hpw hit hperm_all hperm_t; omega
    have hsum_b : B0.sum + Bi1.sum + Bi2.sum + (B1 - 2) + (B2 - 2) + n1c = (fo - 2) + (fi1 - 1) + (fi2 - 1) := by
      rw [hB_sum_all]; exact hsum
    have hq_case' : q0 = 0 ∨ (r1' ≤ B2 - 1 ∧ r2' ≤ B2 - 1) := by
      rcases hq_case with h0 | ⟨h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨by rw [hr1']; exact h1, by rw [hr2']; exact h2⟩
    have ht_nil_imp : ¬ (t ≠ []) → B1t.sum = 0 ∧ B2t.sum = 0 ∧ ¬ (n1c = 0 ∧ B1 = B2) := by
      intro hnt
      have ht_nil : t = [] := not_not.mp hnt
      have hts := congrArg Multiset.sum hperm_t
      rw [ht_nil] at hts; simp at hts
      refine ⟨by omega, by omega, ?_⟩
      rintro ⟨hn0, hB1eq⟩
      apply hgcd_c
      refine ⟨hn0, hB1eq, fun x hx => ?_⟩
      rw [hsplit_it, ht_nil, List.append_nil] at hx
      exact (List.mem_replicate.mp hx).2
    rcases fig8_pack_arith hB2 hB12 h2C hfo hfi1 hfi2 hfo_ge hgcd_a hsum_b
        hB0s hB1s hB2s hq0 hq1 hq2 hr0' hr1' hr2' hb0t hb1t hb2t hB0_le hB1_le hB2_le
        hq_case' hres2 ht_nil_imp with hgood | hdvd
    · left; exact ⟨B0, Bi1, Bi2, hperm_all, hB0_le, hB1_le, hB2_le, hgood⟩
    · exact Or.inr hdvd
  · have hdiv : B2 ∣ ((fo - 2) + (fi1 - 1) + (fi2 - 1) - ((fo - 2) % B2 + (fi1 - 1) % B2 + (fi2 - 1) % B2)) := by
      have h0 := Nat.div_add_mod (fo - 2) B2
      have h1 := Nat.div_add_mod (fi1 - 1) B2
      have h2 := Nat.div_add_mod (fi2 - 1) B2
      refine ⟨(fo - 2) / B2 + (fi1 - 1) / B2 + (fi2 - 1) / B2, ?_⟩
      rw [Nat.mul_add, Nat.mul_add]
      clear hsp hsplit_it ht_lt hpw hit hgcd_c hgcd_a hfo_ge hfail hsum hsum_split; omega
    rcases hdiv with ⟨qtot, hqtot⟩
    have hq_lt : qtot < p :=
      Nat.lt_of_mul_lt_mul_left (by rw [← hqtot, mul_comm B2 p]; exact hfail)
    have hB2_mul : B2 * qtot + B2 ≤ p * B2 := by
      calc B2 * qtot + B2 = (qtot + 1) * B2 := by ring
        _ ≤ p * B2 := Nat.mul_le_mul_right B2 hq_lt
    have hm0 : (fo - 2) % B2 ≤ B2 - 1 := by have := Nat.mod_lt (fo - 2) (by omega : 0 < B2); omega
    have hm1 : (fi1 - 1) % B2 ≤ B2 - 1 := by have := Nat.mod_lt (fi1 - 1) (by omega : 0 < B2); omega
    have hm2 : (fi2 - 1) % B2 ≤ B2 - 1 := by have := Nat.mod_lt (fi2 - 1) (by omega : 0 < B2); omega
    have hmod_ge : (fo - 2) % B2 + (fi1 - 1) % B2 + (fi2 - 1) % B2 ≥ B2 + t.sum + (B1 - 2) + (B2 - 2) + n1c := by
      have := Nat.mod_le (fo - 2) B2; have := Nat.mod_le (fi1 - 1) B2; have := Nat.mod_le (fi2 - 1) B2
      clear hsp hsplit_it ht_lt hpw hit hgcd_c hgcd_a hfo_ge hfail; omega
    have ht_nil : t = [] := by
      cases htc : t with
      | nil => rfl
      | cons y ys =>
        have hy := (ht_lt y (by rw [htc]; exact List.mem_cons_self)).1
        have hts : 2 ≤ t.sum := by rw [htc]; simp; omega
        clear hsp hsplit_it ht_lt hpw hit hgcd_c hgcd_a hfo_ge hfail; omega
    have ht0 : t.sum = 0 := by rw [ht_nil]; simp
    by_cases h0 : n1c = 0 ∧ B1 = B2
    · exfalso; apply hgcd_c
      refine ⟨h0.1, h0.2, fun x hx => ?_⟩
      rw [hsplit_it, ht_nil, List.append_nil] at hx
      exact (List.mem_replicate.mp hx).2
    · have hm1_eq : (fi1 - 1) % B2 = B2 - 1 := by
        clear hsp hsplit_it ht_lt hpw hit hgcd_c hgcd_a hfo_ge hfail; omega
      have hm2_eq : (fi2 - 1) % B2 = B2 - 1 := by
        clear hsp hsplit_it ht_lt hpw hit hgcd_c hgcd_a hfo_ge hfail; omega
      right
      exact ⟨⟨(fi1 - 1) / B2 + 1, by have := Nat.div_add_mod (fi1 - 1) B2; rw [Nat.mul_add, mul_one]; omega⟩,
             ⟨(fi2 - 1) / B2 + 1, by have := Nat.div_add_mod (fi2 - 1) B2; rw [Nat.mul_add, mul_one]; omega⟩⟩

private lemma branch2_fig8_realize {d fo fi1 fi2 Mb B1 B2 n1b n1c : ℕ} {a b c : Multiset ℕ}
    {items B0 Bi1 Bi2 : List ℕ}
    (hMb : 4 ≤ Mb) (hB2 : 2 ≤ B2) (hB12 : B2 ≤ B1)
    (hfo : 2 ≤ fo) (hfi1 : 2 ≤ fi1) (hfi2 : 2 ≤ fi2)
    (hd : fo + fi1 + fi2 = d) (hd_c : B1 + B2 + items.sum + n1c = d)
    (ha : a = {fi1, fi2, fo})
    (hb : b = Mb ::ₘ Multiset.replicate n1b 1)
    (hc : c = B1 ::ₘ B2 ::ₘ ((items : Multiset ℕ) + Multiset.replicate n1c 1))
    (hMb_eq : Mb = items.length + n1c + 4)
    (hn1b_eq : n1b = (items.sum - items.length) + (B1 - 2) + (B2 - 2))
    (hit_ge2 : ∀ x ∈ items, 2 ≤ x)
    (hperm : (B0 : Multiset ℕ) + (Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) = (items : Multiset ℕ))
    (hB0 : B0.sum ≤ fo - 2) (hBi1 : Bi1.sum ≤ fi1 - 1) (hBi2 : Bi2.sum ≤ fi2 - 1)
    (hcap : ((fi1 - 1) - Bi1.sum ≤ (B1 - 2) + n1c ∧ (fi2 - 1) - Bi2.sum ≤ (B2 - 2) + n1c) ∨
            ((fi1 - 1) - Bi1.sum ≤ (B2 - 2) + n1c ∧ (fi2 - 1) - Bi2.sum ≤ (B1 - 2) + n1c)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hB0_ge : ∀ x ∈ B0, 2 ≤ x := fun x hx => hit_ge2 x (Multiset.mem_coe.mp (by rw [← hperm]; simp [hx]))
  have hB1_ge : ∀ x ∈ Bi1, 2 ≤ x := fun x hx => hit_ge2 x (Multiset.mem_coe.mp (by rw [← hperm]; simp [hx]))
  have hB2_ge : ∀ x ∈ Bi2, 2 ≤ x := fun x hx => hit_ge2 x (Multiset.mem_coe.mp (by rw [← hperm]; simp [hx]))
  have hlen_sum : B0.length + Bi1.length + Bi2.length = items.length := by
    have := congrArg Multiset.card hperm; simp at this; clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge; omega
  have hsum_sum : B0.sum + Bi1.sum + Bi2.sum = items.sum := by
    have := congrArg Multiset.sum hperm; simp at this; clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge; omega
  have hsub_sum : (Bi1.sum - Bi1.length) + (Bi2.sum - Bi2.length) + (B0.sum - B0.length) = items.sum - items.length := by
    have := exL_sum_add B0 hB0_ge; have := exL_sum_add Bi1 hB1_ge; have := exL_sum_add Bi2 hB2_ge
    have := exL_sum_add items hit_ge2; clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge; omega
  have he_sum : ((fi1 - 1) - Bi1.sum) + ((fi2 - 1) - Bi2.sum) + ((fo - 2) - B0.sum) = (B1 - 2) + (B2 - 2) + n1c := by
    clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge; omega
  have hrun : ∀ (C1 C2 : ℕ), 2 ≤ C1 → 2 ≤ C2 → ({C1, C2} : Multiset ℕ) = {B1, B2} →
      (fi1 - 1) - Bi1.sum ≤ (C1 - 2) + n1c → (fi2 - 1) - Bi2.sum ≤ (C2 - 2) + n1c →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro C1 C2 hC1 hC2 hCeq hc1 hc2
    have hCsum : C1 + C2 = B1 + B2 := by
      have := congrArg Multiset.sum hCeq; simp at this
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq; omega
    obtain ⟨e0, he0⟩ : ∃ e, e = (fi1 - 1) - Bi1.sum := ⟨_, rfl⟩
    obtain ⟨e1, he1⟩ : ∃ e, e = (fi2 - 1) - Bi2.sum := ⟨_, rfl⟩
    obtain ⟨e2, he2⟩ : ∃ e, e = (fo - 2) - B0.sum := ⟨_, rfl⟩
    have he_sum' : e0 + e1 + e2 = (C1 - 2) + (C2 - 2) + n1c := by
      rw [he0, he1, he2]; clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c; omega
    have hsp_lo0 : e0 - (C1 - 2) ≤ n1c := by rw [he0]; clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c; omega
    have hsp_lo1 : e1 - (C2 - 2) ≤ n1c := by rw [he1]; clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c; omega
    have hsp_sum1 : (e0 - (C1 - 2)) + (e1 - (C2 - 2)) ≤ n1c := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2; omega
    have hsp_sum2 : n1c ≤ e0 + e1 + e2 := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2; omega
    rcases split_three_bounds (n1c := n1c) (e0 := e0) (e1 := e1) (e2 := e2)
        (lo0 := e0 - (C1 - 2)) (lo1 := e1 - (C2 - 2)) (hi0 := e0) (hi1 := e1)
        (Nat.sub_le _ _) (Nat.sub_le _ _)
        le_rfl le_rfl hsp_sum1 hsp_sum2 with
      ⟨lW1, lW2, lW3, hWsum, hlo0, hhi0, hlo1, hhi1, hl3⟩
    obtain ⟨lB1, hlB1⟩ : ∃ l, l = e0 - lW1 := ⟨_, rfl⟩
    obtain ⟨lB2, hlB2⟩ : ∃ l, l = e1 - lW2 := ⟨_, rfl⟩
    obtain ⟨lB3, hlB3⟩ : ∃ l, l = e2 - lW3 := ⟨_, rfl⟩
    have hWsum_p : (Bi1.length + lW1) + (Bi2.length + lW2) + (B0.length + lW3) = Mb - 4 := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hsum_sum hsub_sum hn1b_eq hd hd_c he_sum hc1 hc2 hlB1 hlB2 hlB3; omega
    have hW1_p : Bi1.length + lW1 ≤ Mb - 4 := by omega
    have hW2_p : Bi2.length + lW2 ≤ Mb - 4 := by omega
    have hW3_p : B0.length + lW3 ≤ Mb - 4 := by omega
    have hBsum_p : lB1 + lB2 + lB3 = (C1 - 2) + (C2 - 2) := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2 hWsum_p hW1_p hW2_p hW3_p; omega
    have hB1c_p : lB1 ≤ C1 - 2 := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2 hWsum_p hW1_p hW2_p hW3_p; omega
    have hB2c_p : lB2 ≤ C2 - 2 := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2 hWsum_p hW1_p hW2_p hW3_p; omega
    have hB3c_p : lB3 ≤ (C1 - 2) + (C2 - 2) := by omega
    have hf1_p : 1 + (Bi1.sum + lW1) + lB1 = fi1 := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he1 he2 hB0 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2 hlB2 hlB3 hWsum_p hW1_p hW2_p hW3_p hBsum_p hB1c_p hB2c_p hB3c_p; omega
    have hf2_p : 1 + (Bi2.sum + lW2) + lB2 = fi2 := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he2 hB0 hBi1 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2 hlB1 hlB3 hWsum_p hW1_p hW2_p hW3_p hBsum_p hB1c_p hB2c_p hB3c_p hf1_p; omega
    have hf3_p : 2 + (B0.sum + lW3) + lB3 = fo := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd hd_c he_sum hc1 hc2 hlB1 hlB2 hWsum_p hW1_p hW2_p hW3_p hBsum_p hB1c_p hB2c_p hB3c_p hf1_p hf2_p; omega
    have hdt_p : 4 + (Bi1.sum + lW1 + lB1) + (Bi2.sum + lW2 + lB2) + (B0.sum + lW3 + lB3) = d := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hsub_sum hMb_eq hn1b_eq hd_c he_sum hc1 hc2 hlB1 hlB2 hlB3 hWsum_p hW1_p hW2_p hW3_p hBsum_p hB1c_p hB2c_p hB3c_p; omega
    have hn1b_p : (Bi1.sum - Bi1.length) + (Bi2.sum - Bi2.length) + (B0.sum - B0.length) + (lB1 + lB2 + lB3) = n1b := by
      clear ha hb hc hit_ge2 hperm hB0_ge hB1_ge hB2_ge hCeq hcap he0 he1 he2 hB0 hBi1 hBi2 hlen_sum hsum_sum hMb_eq hd hd_c he_sum hc1 hc2 hlB1 hlB2 hlB3 hWsum_p hW1_p hW2_p hW3_p hB1c_p hB2c_p hB3c_p hf1_p hf2_p hf3_p hdt_p; omega
    have hcore := core_fig8 0 0
    have hb_eq' : b = (([Mb] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
        (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
        (0 + Multiset.replicate ((Bi1.sum - Bi1.length) + (Bi2.sum - Bi2.length) + (B0.sum - B0.length) + (lB1 + lB2 + lB3)) 1) := by
      rw [hb, hn1b_p]; simp only [Multiset.coe_singleton, Multiset.coe_nil, add_zero, zero_add, mcons_eq_add]
    have hc_eq' : c = (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
        (([C1] : List ℕ) : Multiset ℕ) + (([C2] : List ℕ) : Multiset ℕ) +
        ((Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) + (B0 : Multiset ℕ) + Multiset.replicate (lW1 + lW2 + lW3) 1 + 0) := by
      rw [hc, hWsum, ← hperm]
      simp only [Multiset.coe_nil, Multiset.coe_singleton, zero_add, add_zero, mcons_eq_add]
      have hpair : ({C1} : Multiset ℕ) + {C2} = {B1} + {B2} := by
        simpa only [Multiset.insert_eq_cons, mcons_eq_add] using hCeq
      calc {B1} + ({B2} + (((B0 : Multiset ℕ) + (Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ)) + Multiset.replicate n1c 1))
          = ({B1} + {B2}) + ((Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) + (B0 : Multiset ℕ) + Multiset.replicate n1c 1) := by abel
        _ = ({C1} + {C2}) + ((Bi1 : Multiset ℕ) + (Bi2 : Multiset ℕ) + (B0 : Multiset ℕ) + Multiset.replicate n1c 1) := by rw [← hpair]
    exact realize_star_pack_bundle hcore
      [Mb] [] [] [] [] [] [C1] [C2]
      (List.Forall₂.cons hMb List.Forall₂.nil) List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
      List.Forall₂.nil List.Forall₂.nil (List.Forall₂.cons hC1 List.Forall₂.nil) (List.Forall₂.cons hC2 List.Forall₂.nil)
      Bi1 Bi2 B0
      (fun x hx => le_trans (by decide : 1 ≤ 2) (hB1_ge x hx))
      (fun x hx => le_trans (by decide : 1 ≤ 2) (hB2_ge x hx))
      (fun x hx => le_trans (by decide : 1 ≤ 2) (hB0_ge x hx))
      lW1 lW2 lW3 lB1 lB2 lB3
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hWsum_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hW1_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hW2_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hW3_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hBsum_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hB1c_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hB2c_p)
      (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, one_mul, Nat.sub_self, add_zero, zero_add]; exact hB3c_p)
      (by simp only [mul_zero, add_zero]; exact hdt_p)
      (by simp only [add_zero]; rw [hf1_p, hf2_p, hf3_p, ha])
      hb_eq' hc_eq'
  rcases hcap with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hrun B1 B2 (le_trans hB2 hB12) hB2 rfl h1 h2
  · exact hrun B2 B1 hB2 (le_trans hB2 hB12) (by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel) h1 h2

private lemma split_cherries_leaves {n1b n1c s0 s1 s2 : ℕ}
    (hsum : 2 * n1b + n1c = s0 + s1 + s2)
    (hodd : s0 % 2 + s1 % 2 + s2 % 2 ≤ n1c) :
    ∃ c0 c1 c2 l0 l1 l2 : ℕ,
      c0 + c1 + c2 = n1b ∧ l0 + l1 + l2 = n1c ∧
      2 * c0 + l0 = s0 ∧ 2 * c1 + l1 = s1 ∧ 2 * c2 + l2 = s2 := by
  have hle : n1b ≤ s0 / 2 + s1 / 2 + s2 / 2 := by omega
  rcases split_three_simple (n1c := n1b) (e0 := s0 / 2) (e1 := s1 / 2) (e2 := s2 / 2) hle with
    ⟨c0, c1, c2, hcs, hc0, hc1, hc2⟩
  exact ⟨c0, c1, c2, s0 - 2 * c0, s1 - 2 * c1, s2 - 2 * c2, hcs, by omega, by omega, by omega, by omega⟩

private lemma branch2_theta {d a1 a2 a3 Mb n1b n1c c0 : ℕ} {a b c : Multiset ℕ} {ct : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = Mb ::ₘ Multiset.replicate n1b 1)
    (hc_eq : c = c0 ::ₘ ((ct : Multiset ℕ) + Multiset.replicate n1c 1))
    (hMb_ge5 : 5 ≤ Mb) (hMb_sum : Mb + n1b = d) (hct_sum : c0 + ct.sum + n1c = d)
    (hMb_eq : Mb = ct.length + n1c + 3)
    (hct_ge2 : ∀ y ∈ ct, 2 ≤ y) (hc0_3 : 3 ≤ c0)
    (hbound : ∀ y ∈ ct, 2 * y ≤ (c0 - 3 + n1c) + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases greedy_pack_3_ok (R := c0 - 3 + n1c) ct (a1 - 1) (a2 - 1) (a3 - 1) hbound
      (by clear ha_eq hb_eq hc_eq hct_ge2 hbound; omega) with
    ⟨B1, B2, B3, hperm, hb1, hb2, hb3⟩
  have hB1_ge : ∀ x ∈ B1, 2 ≤ x := fun x hx => hct_ge2 x (Multiset.mem_coe.mp (by rw [← hperm]; simp [hx]))
  have hB2_ge : ∀ x ∈ B2, 2 ≤ x := fun x hx => hct_ge2 x (Multiset.mem_coe.mp (by rw [← hperm]; simp [hx]))
  have hB3_ge : ∀ x ∈ B3, 2 ≤ x := fun x hx => hct_ge2 x (Multiset.mem_coe.mp (by rw [← hperm]; simp [hx]))
  have hlen_s : B1.length + B2.length + B3.length = ct.length := by
    have := congrArg Multiset.card hperm; simp at this
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hsum_s : B1.sum + B2.sum + B3.sum = ct.sum := by
    have := congrArg Multiset.sum hperm; simp at this
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hsub_s : (B1.sum - B1.length) + (B2.sum - B2.length) + (B3.sum - B3.length) = ct.sum - ct.length := by
    have := exL_sum_add B1 hB1_ge; have := exL_sum_add B2 hB2_ge
    have := exL_sum_add B3 hB3_ge; have := exL_sum_add ct hct_ge2
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hct_le : ct.length ≤ ct.sum := by have := exL_sum_add ct hct_ge2; clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have he_sum : ((a1 - 1) - B1.sum) + ((a2 - 1) - B2.sum) + ((a3 - 1) - B3.sum) = (c0 - 3) + n1c := by
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  rcases split_three_simple (n1c := n1c) (e0 := (a1 - 1) - B1.sum) (e1 := (a2 - 1) - B2.sum) (e2 := (a3 - 1) - B3.sum)
      (by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega) with
    ⟨lW1, lW2, lW3, hWsum, hlw1, hlw2, hlw3⟩
  obtain ⟨lB1, hlB1⟩ : ∃ l, l = ((a1 - 1) - B1.sum) - lW1 := ⟨_, rfl⟩
  obtain ⟨lB2, hlB2⟩ : ∃ l, l = ((a2 - 1) - B2.sum) - lW2 := ⟨_, rfl⟩
  obtain ⟨lB3, hlB3⟩ : ∃ l, l = ((a3 - 1) - B3.sum) - lW3 := ⟨_, rfl⟩
  have hMb3 : 3 ≤ Mb := by omega
  have hWsum_p : (B1.length + lW1) + (B2.length + lW2) + (B3.length + lW3) = Mb - 3 := by
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hW1_p : B1.length + lW1 ≤ Mb - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hW2_p : B2.length + lW2 ≤ Mb - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hW3_p : B3.length + lW3 ≤ Mb - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hBsum_p : lB1 + lB2 + lB3 = c0 - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hB1c_p : lB1 ≤ c0 - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hB2c_p : lB2 ≤ c0 - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hB3c_p : lB3 ≤ c0 - 3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hdt_p : 3 + (B1.sum + lW1 + lB1) + (B2.sum + lW2 + lB2) + (B3.sum + lW3 + lB3) = d := by
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hf1_p : 1 + (B1.sum + lW1) + lB1 = a1 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hf2_p : 1 + (B2.sum + lW2) + lB2 = a2 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hf3_p : 1 + (B3.sum + lW3) + lB3 = a3 := by clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hn1b_p : (B1.sum - B1.length) + (B2.sum - B2.length) + (B3.sum - B3.length) + (lB1 + lB2 + lB3) = n1b := by
    clear ha_eq hb_eq hc_eq hct_ge2 hbound hperm hB1_ge hB2_ge hB3_ge; omega
  have hcore := core_thetaOpp 0 0 0
  have hb_eq' : b = (([Mb] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (0 + Multiset.replicate ((B1.sum - B1.length) + (B2.sum - B2.length) + (B3.sum - B3.length) + (lB1 + lB2 + lB3)) 1) := by
    rw [hb_eq, hn1b_p]; simp only [Multiset.coe_singleton, Multiset.coe_nil, add_zero, zero_add, mcons_eq_add]
  have hc_eq' : c = (([c0] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      ((B1 : Multiset ℕ) + (B2 : Multiset ℕ) + (B3 : Multiset ℕ) + Multiset.replicate (lW1 + lW2 + lW3) 1 + 0) := by
    rw [hc_eq, hWsum, ← hperm]
    simp only [Multiset.coe_singleton, Multiset.coe_nil, add_zero, mcons_eq_add]
  exact realize_star_pack_bundle hcore
    [Mb] [] [] [] [c0] [] [] []
    (List.Forall₂.cons hMb3 List.Forall₂.nil) List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    (List.Forall₂.cons hc0_3 List.Forall₂.nil) List.Forall₂.nil List.Forall₂.nil List.Forall₂.nil
    B1 B2 B3
    (fun x hx => le_trans (by decide : 1 ≤ 2) (hB1_ge x hx))
    (fun x hx => le_trans (by decide : 1 ≤ 2) (hB2_ge x hx))
    (fun x hx => le_trans (by decide : 1 ≤ 2) (hB3_ge x hx))
    lW1 lW2 lW3 lB1 lB2 lB3
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hWsum_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hW1_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hW2_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hW3_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hBsum_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hB1c_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hB2c_p)
    (by simp only [List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, zero_mul, Nat.sub_self, add_zero, zero_add]; exact hB3c_p)
    (by simp only [mul_zero, add_zero]; exact hdt_p)
    (by simp only [add_zero]; rw [hf1_p, hf2_p, hf3_p, ha_eq])
    hb_eq' hc_eq'

private lemma branch2_h2 {d a1 a2 a3 : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (hc3 : 3 ≤ c.card) (hc4 : c.card + 4 ≤ d)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (hK1 : (b.filter (2 ≤ ·)).card = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf := branch_ge2_facts hb hc hcard h1bc hk
  set k2c := (c.filter (2 ≤ ·)).card
  set n1b := b.count 1
  set n1c := c.count 1
  rcases hf with ⟨hbcard, hccard, hn1, _, _, hMb_ex⟩
  rw [hK1] at hbcard
  have hb_drop := toDesc_drop_eq_ones hb.1
  rw [hK1] at hb_drop
  have htake1_len : ((toDesc b).take 1).length = 1 := List.length_take_of_le (by rw [toDesc_length]; omega)
  rcases List.length_eq_one_iff.mp htake1_len with ⟨Mb, hMb_take⟩
  have hb_eq : b = Mb ::ₘ Multiset.replicate n1b 1 := by
    have hsplit : b = ((toDesc b).take 1 : Multiset ℕ) + ((toDesc b).drop 1 : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    rw [hMb_take, hb_drop.2] at hsplit; simpa using hsplit
  have hMb_sum : Mb + n1b = d := by
    have := congrArg Multiset.sum hb_eq; rw [hb.2.1] at this; simpa using this.symm
  have hMb_ge5 : 5 ≤ Mb := by omega
  have hc_drop := toDesc_drop_eq_ones hc.1
  let cg := (toDesc c).take k2c
  have hcg_len : cg.length = k2c := List.length_take_of_le (by rw [toDesc_length]; omega)
  have hcg_pw : cg.Pairwise (· ≥ ·) := (toDesc_pairwise c).sublist (List.take_sublist _ _)
  have hcg_ge2 : ∀ y ∈ cg, 2 ≤ y := toDesc_take_ge2 le_rfl
  have hc_eq : c = (cg : Multiset ℕ) + Multiset.replicate n1c 1 := by
    have hsplit : c = (cg : Multiset ℕ) + ((toDesc c).drop k2c : Multiset ℕ) := by
      rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    rw [hc_drop.2] at hsplit; exact hsplit
  have hcg_sum : cg.sum + n1c = d := by
    have := congrArg Multiset.sum hc_eq; rw [hc.2.1] at this; simpa using this.symm
  have hcg_pos : 1 ≤ k2c := by omega
  rcases List.exists_cons_of_ne_nil (l := cg) (by intro h; rw [h] at hcg_len; simp at hcg_len; omega) with ⟨c0, ct, hcg_cons⟩
  have hc0_ge2 : 2 ≤ c0 := hcg_ge2 c0 (by rw [hcg_cons]; exact List.mem_cons_self)
  have hct_ge2 : ∀ y ∈ ct, 2 ≤ y := fun y hy => hcg_ge2 y (by rw [hcg_cons]; exact List.mem_cons_of_mem c0 hy)
  have hct_pw : ct.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (hcg_cons ▸ hcg_pw)).2
  have hct_le_c0 : ∀ y ∈ ct, y ≤ c0 := fun y hy => (List.pairwise_cons.mp (hcg_cons ▸ hcg_pw)).1 y hy
  have hct_len : ct.length + 1 = k2c := by have := congrArg List.length hcg_cons; rw [hcg_len] at this; simp at this; omega
  have hct_sum : c0 + ct.sum + n1c = d := by rw [hcg_cons] at hcg_sum; simp at hcg_sum; omega
  have hc_eq1 : c = c0 ::ₘ ((ct : Multiset ℕ) + Multiset.replicate n1c 1) := by
    rw [hc_eq, hcg_cons]; simp only [mcoe_cons, mcons_eq_add]; abel
  have hMb_eq1 : Mb = ct.length + n1c + 3 := by omega
  cases hct : ct with
  | nil =>
    rw [hct] at hct_sum hMb_eq1 hc_eq1 hct_ge2
    simp only [List.sum_nil, add_zero, List.length_nil] at hct_sum hMb_eq1
    have hc0_3 : 3 ≤ c0 := by omega
    exact branch2_theta ha1 h12 h23 hsum ha_eq hb_eq hc_eq1 hMb_ge5 hMb_sum (by simpa using hct_sum)
      (by simpa using hMb_eq1) hct_ge2 hc0_3 (fun y hy => by simp at hy)
  | cons c1 rest =>
    have hc1_ge2 : 2 ≤ c1 := hct_ge2 c1 (by rw [hct]; exact List.mem_cons_self)
    have hc1_le_c0 : c1 ≤ c0 := hct_le_c0 c1 (by rw [hct]; exact List.mem_cons_self)
    have hrest_pw : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (hct ▸ hct_pw)).2
    have hrest_ge2 : ∀ y ∈ rest, 2 ≤ y := fun y hy => hct_ge2 y (by rw [hct]; exact List.mem_cons_of_mem c1 hy)
    have hrest_le_c1 : ∀ y ∈ rest, y ≤ c1 := fun y hy => (List.pairwise_cons.mp (hct ▸ hct_pw)).1 y hy
    have hrest_len : rest.length + 2 = k2c := by rw [hct] at hct_len; simp at hct_len; omega
    have hrest_sum : c0 + c1 + rest.sum + n1c = d := by rw [hct] at hct_sum; simp at hct_sum; omega
    have hc_eq2 : c = c0 ::ₘ c1 ::ₘ ((rest : Multiset ℕ) + Multiset.replicate n1c 1) := by
      rw [hc_eq, hcg_cons, hct]; simp only [mcoe_cons, mcons_eq_add]; abel
    have hMb_eq : Mb = rest.length + n1c + 4 := by omega
    have hn1b_eq : n1b = (rest.sum - rest.length) + (c0 - 2) + (c1 - 2) := by
      have := exL_sum_add rest hrest_ge2; omega
    by_cases hc0_eq2 : c0 = 2
    · have hc1_eq2 : c1 = 2 := by omega
      have hrest_all2 : rest = List.replicate rest.length 2 := by
        rw [List.eq_replicate_iff]
        exact ⟨rfl, fun y hy => by have := hrest_ge2 y hy; have := hrest_le_c1 y hy; omega⟩
      have hrest_s : rest.sum = 2 * rest.length := by rw [hrest_all2]; simp; omega
      have hn1c_pos : 1 ≤ n1c := by
        have hne := exists_ne_of_gcd_one hc.2.2.2 (by intro h0; rw [h0] at hccard; simp at hccard; omega) (k := 2) le_rfl
        rcases hne with ⟨y, hyc, hyne⟩
        have h1 := hc.1 y hyc
        have hle : y ≤ 2 := by
          rw [hc_eq2, hc0_eq2, hc1_eq2, hrest_all2] at hyc
          simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe, List.mem_replicate,
            Multiset.mem_replicate] at hyc
          rcases hyc with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
        have : y = 1 := by omega
        subst this; exact Multiset.count_pos.mpr hyc
      have hpick : ∃ fo fi1 fi2 : ℕ, 2 ≤ fo ∧ 2 ≤ fi1 ∧ 2 ≤ fi2 ∧ fo + fi1 + fi2 = d ∧
          a = {fi1, fi2, fo} ∧ (fi1 - 1) % 2 + (fi2 - 1) % 2 + (fo - 2) % 2 ≤ n1c := by
        have hd_2 : 2 * (rest.length + 2) + n1c = d := by
          clear hb hc h1bc hk hb_drop hc_drop hcg_pw hcg_ge2 hct_pw hct_ge2 hct_le_c0 hrest_pw hrest_ge2 hrest_le_c1 hrest_all2 hc_eq hc_eq1 hc_eq2 hb_eq ha_eq hgcd_a; omega
        have hpar_pick : ∀ (x1 x2 x3 m r : ℕ), 2 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 →
            x1 + x2 + x3 = 2 * m + r → 1 ≤ r →
            ((x1 - 1) % 2 + (x2 - 1) % 2 + (x3 - 2) % 2 ≤ r) ∨
            ((x2 - 1) % 2 + (x3 - 1) % 2 + (x1 - 2) % 2 ≤ r) ∨
            ((x1 - 1) % 2 + (x3 - 1) % 2 + (x2 - 2) % 2 ≤ r) := by
          intro x1 x2 x3 m r hx1 hx12 hx23 hs hr
          by_cases hr2 : 2 ≤ r
          · left; omega
          · by_cases h1e : x1 % 2 = 0
            · right; left; omega
            · by_cases h2e : x2 % 2 = 0
              · right; right; omega
              · left; omega
        rcases hpar_pick a1 a2 a3 (rest.length + 2) n1c ha1 h12 h23 (by omega) hn1c_pos with h | h | h
        · exact ⟨a3, a1, a2, by omega, ha1, by omega, by omega, ha_eq, h⟩
        · exact ⟨a1, a2, a3, ha1, by omega, by omega, by omega,
            by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel, h⟩
        · exact ⟨a2, a1, a3, by omega, ha1, by omega, by omega,
            by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel, h⟩
      rcases hpick with ⟨fo, fi1, fi2, hfo, hfi1, hfi2, hfd, ha', hodd⟩
      rcases split_cherries_leaves (n1b := rest.length) (n1c := n1c)
          (s0 := fi1 - 1) (s1 := fi2 - 1) (s2 := fo - 2) (by omega) hodd with
        ⟨k0, k1, k2, l0, l1, l2, hks, hls, hs0, hs1, hs2⟩
      refine branch2_fig8_realize (B0 := List.replicate k2 2) (Bi1 := List.replicate k0 2) (Bi2 := List.replicate k1 2)
        (by omega) hc1_ge2 hc1_le_c0 hfo hfi1 hfi2 hfd hrest_sum ha' hb_eq hc_eq2 hMb_eq hn1b_eq hrest_ge2
        ?_ (by simp; omega) (by simp; omega) (by simp; omega) (Or.inl ⟨by simp; omega, by simp; omega⟩)
      rw [hrest_all2]; simp only [Multiset.coe_replicate]
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
    · have hc0_3 : 3 ≤ c0 := by omega
      by_cases h2B : 2 * c1 + 1 ≤ c0 + n1c
      · exact branch2_theta ha1 h12 h23 hsum ha_eq hb_eq hc_eq1 hMb_ge5 hMb_sum hct_sum hMb_eq1
          hct_ge2 hc0_3 (fun y hy => by
            rw [hct] at hy
            rcases List.mem_cons.mp hy with rfl | hmem
            · omega
            · have := hrest_le_c1 y hmem; omega)
      · have h2C : c0 + n1c ≤ 2 * c1 := by omega
        have hgcd_c : ¬ (n1c = 0 ∧ c0 = c1 ∧ ∀ x ∈ rest, x = c1) := by
          rintro ⟨hn0, hc01, hall⟩
          have hne := exists_ne_of_gcd_one hc.2.2.2 (by intro h0; rw [h0] at hccard; simp at hccard; omega) (k := c1) hc1_ge2
          rcases hne with ⟨y, hyc, hyne⟩
          rw [hc_eq2, hn0, Multiset.replicate_zero, add_zero] at hyc
          simp only [Multiset.mem_cons, Multiset.mem_coe] at hyc
          rcases hyc with rfl | rfl | hyr
          · exact hyne hc01
          · exact hyne rfl
          · exact hyne (hall y hyr)
        have hgcd_a' : ∀ u v w : ℕ, ({u, v, w} : Multiset ℕ) = a → ¬ (u = c1 ∧ v = c1 ∧ w = c1) := by
          rintro u v w heq ⟨hu, hv, hw⟩
          rw [hu, hv, hw] at heq
          have hdvd : c1 ∣ Nat.gcd a1 (Nat.gcd a2 a3) := by
            have ha3' : ({c1, c1, c1} : Multiset ℕ) = {a1, a2, a3} := heq.trans ha_eq
            have hmem : ∀ x ∈ ({a1, a2, a3} : Multiset ℕ), x = c1 := fun x hx => by
              rw [← ha3'] at hx; simpa using hx
            have h1 : a1 = c1 := hmem a1 (by simp)
            have h2 : a2 = c1 := hmem a2 (by simp)
            have h3 : a3 = c1 := hmem a3 (by simp)
            rw [h1, h2, h3]; simp
          rw [hgcd_a] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
        have hsum_f8_1 : rest.sum + (c0 - 2) + (c1 - 2) + n1c = (a3 - 2) + (a2 - 1) + (a1 - 1) :=
          (by intros; omega : ∀ r0 r1 rs nc x1 x2 x3 d0, 2 ≤ r0 → 2 ≤ r1 → 2 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 →
            x1 + x2 + x3 = d0 → r0 + r1 + rs + nc = d0 → rs + (r0 - 2) + (r1 - 2) + nc = (x3 - 2) + (x2 - 1) + (x1 - 1))
            c0 c1 rest.sum n1c a1 a2 a3 d (le_trans hc1_ge2 hc1_le_c0) hc1_ge2 ha1 h12 h23 hsum hrest_sum
        have htry1 := fig8_pack_attempt (B1 := c0) (B2 := c1) (n1c := n1c) (fo := a3) (fi1 := a2) (fi2 := a1)
          hc1_ge2 hc1_le_c0 h2C (by omega) (by omega) ha1 (Or.inl ⟨h23, by omega⟩)
          rest hrest_pw (fun x hx => ⟨hrest_ge2 x hx, hrest_le_c1 x hx⟩) hsum_f8_1 hgcd_c
          (hgcd_a' a3 a2 a1 (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel))
        rcases htry1 with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, hcap⟩ | ⟨hd2, hd1⟩
        · exact branch2_fig8_realize (by omega) hc1_ge2 hc1_le_c0 (by omega) (by omega) ha1
            (by omega) hrest_sum
            (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
            hb_eq hc_eq2 hMb_eq hn1b_eq hrest_ge2 hperm hb0 hb1 hb2 hcap
        · have hndvd3 : ¬ (c1 ∣ a3) := fun hd3 => by
            have hdvd : c1 ∣ Nat.gcd a1 (Nat.gcd a2 a3) := Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3)
            rw [hgcd_a] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
          have hc1_le_a2 : c1 ≤ a2 := Nat.le_of_dvd (by omega) hd2
          have hsum_f8_2 : rest.sum + (c0 - 2) + (c1 - 2) + n1c = (a2 - 2) + (a3 - 1) + (a1 - 1) :=
            (by intros; omega : ∀ r0 r1 rs nc x1 x2 x3 d0, 2 ≤ r0 → 2 ≤ r1 → 2 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 →
              x1 + x2 + x3 = d0 → r0 + r1 + rs + nc = d0 → rs + (r0 - 2) + (r1 - 2) + nc = (x2 - 2) + (x3 - 1) + (x1 - 1))
              c0 c1 rest.sum n1c a1 a2 a3 d (le_trans hc1_ge2 hc1_le_c0) hc1_ge2 ha1 h12 h23 hsum hrest_sum
          have htry2 := fig8_pack_attempt (B1 := c0) (B2 := c1) (n1c := n1c) (fo := a2) (fi1 := a3) (fi2 := a1)
            hc1_ge2 hc1_le_c0 h2C (by omega) (by omega) ha1 (Or.inr ⟨hc1_le_a2, h12, hndvd3⟩)
            rest hrest_pw (fun x hx => ⟨hrest_ge2 x hx, hrest_le_c1 x hx⟩) hsum_f8_2 hgcd_c
            (hgcd_a' a2 a3 a1 (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel))
          rcases htry2 with ⟨B0, Bi1, Bi2, hperm, hb0, hb1, hb2, hcap⟩ | ⟨hd3, _⟩
          · exact branch2_fig8_realize (by omega) hc1_ge2 hc1_le_c0 (by omega) (by omega) ha1
              (by omega) hrest_sum
              (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
              hb_eq hc_eq2 hMb_eq hn1b_eq hrest_ge2 hperm hb0 hb1 hb2 hcap
          · exact absurd hd3 hndvd3

/-! ### Section 6C: Branch 3A (`2 ≤ K ≤ a1+a2-2`, `M_c = 2`, `bg[1] = 2`) -/

private lemma branch3a_i {d a1 a2 a3 K k2c n1b n1c Mb k1 k2 f_grow : ℕ} {a b c : Multiset ℕ}
    (hsum : a1 + a2 + a3 = d) (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = Mb ::ₘ Multiset.replicate (K - 1) 2 + Multiset.replicate n1b 1)
    (hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1)
    (hK2 : 2 ≤ K) (hk2c_eq : k2c = K + n1b + 1) (hn1c_pos : 1 ≤ n1c)
    (hc_sum : 2 * k2c + n1c = d)
    (hMb_eq : Mb = n1b + n1c + 4) (ha3_le : a3 ≤ K + 1)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk12 : k1 + k2 = a3) (hlt : k2 < f_grow)
    (ha_f : a = {k1, a3, f_grow}) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hS_eq : f_grow - k2 = d - 2 * a3 := by
    have := congrArg Multiset.sum ha_f; rw [ha_eq] at this; simp at this
    clear ha_eq hb_eq hcsplit ha_f; omega
  have hS_pos : 1 ≤ d - 2 * a3 := by clear ha_eq hb_eq hcsplit ha_f; omega
  have hkg : k2 + (d - 2 * a3) = f_grow := by clear ha_eq hb_eq hcsplit ha_f; omega
  have hcore0 := tri_to_faceCore_f3 (tri_swap23 (core_fig8 (k1 - 1) (k2 - 1)))
  have hdim0 : 4 + 2 * (k1 - 1) + 2 * (k2 - 1) = 2 * a3 := by clear ha_eq hb_eq hcsplit ha_f hcore0; omega
  have hf1 : 1 + (k1 - 1) = k1 := by omega
  have hf2 : 2 + (k1 - 1) + (k2 - 1) = a3 := by omega
  have hf3 : 1 + (k2 - 1) = k2 := by omega
  let w0 := 4 :: List.replicate (k2 - 1) 2
  let b0 := List.replicate k2 2
  have hW_eq : (([4] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (List.replicate (k2 - 1) 2 : Multiset ℕ) = (w0 : Multiset ℕ) := by
    simp only [w0, mcoe_cons, Multiset.coe_singleton, Multiset.coe_nil, add_zero, mcons_eq_add]
  have hB_eq : (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (List.replicate (k2 - 1 + 1) 2 : Multiset ℕ) = (b0 : Multiset ℕ) := by
    simp only [b0, Multiset.coe_nil, zero_add, Multiset.coe_replicate]; congr 1; omega
  have hbf_eq : (List.replicate (k1 - 1) 2 : Multiset ℕ) + 0 = Multiset.replicate (k1 - 1) 2 := by
    simp only [Multiset.coe_replicate, add_zero]
  have hcf_eq : (List.replicate (k1 - 1 + 1) 2 : Multiset ℕ) + 0 = Multiset.replicate k1 2 := by
    simp only [Multiset.coe_replicate, add_zero]; congr 1; omega
  rw [hf1, hf2, hf3, hW_eq, hB_eq, hbf_eq, hcf_eq] at hcore0
  have hcore : HasFaceCore (2 * a3) k2 {k1, a3} (w0 : Multiset ℕ) (b0 : Multiset ℕ)
      (Multiset.replicate (k1 - 1) 2) (Multiset.replicate k1 2) := by
    simpa [hdim0] using hcore0
  let wg := Mb :: List.replicate (k2 - 1) 2
  let b_rem : Multiset ℕ := Multiset.replicate (K + 1 - a3) 2 + Multiset.replicate n1b 1
  let c_rem : Multiset ℕ := Multiset.replicate (k2c - a3) 2 + Multiset.replicate n1c 1
  have hwf : List.Forall₂ (· ≤ ·) w0 wg := List.Forall₂.cons (by omega) (forall2_le_refl _)
  have hb_sp : b = ((wg : Multiset ℕ) + b_rem) + Multiset.replicate (k1 - 1) 2 := by
    rw [hb_eq]; simp only [wg, b_rem, mcoe_cons, Multiset.coe_replicate, mcons_eq_add]
    have hrep : Multiset.replicate (k2 - 1) 2 + Multiset.replicate (K + 1 - a3) 2 +
        Multiset.replicate (k1 - 1) 2 = Multiset.replicate (K - 1) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
    calc ({Mb} + Multiset.replicate (K - 1) 2) + Multiset.replicate n1b 1
        = ({Mb} + (Multiset.replicate (k2 - 1) 2 + Multiset.replicate (K + 1 - a3) 2 +
            Multiset.replicate (k1 - 1) 2)) + Multiset.replicate n1b 1 := by rw [hrep]
      _ = (({Mb} + Multiset.replicate (k2 - 1) 2) +
            (Multiset.replicate (K + 1 - a3) 2 + Multiset.replicate n1b 1)) +
          Multiset.replicate (k1 - 1) 2 := by abel
  have hc_sp : c = ((b0 : Multiset ℕ) + c_rem) + Multiset.replicate k1 2 := by
    rw [hcsplit]; simp only [b0, c_rem, Multiset.coe_replicate]
    have hrep : Multiset.replicate k2 2 + Multiset.replicate (k2c - a3) 2 +
        Multiset.replicate k1 2 = Multiset.replicate k2c 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
    calc Multiset.replicate k2c 2 + Multiset.replicate n1c 1
        = (Multiset.replicate k2 2 + Multiset.replicate (k2c - a3) 2 +
            Multiset.replicate k1 2) + Multiset.replicate n1c 1 := by rw [hrep]
      _ = (Multiset.replicate k2 2 + (Multiset.replicate (k2c - a3) 2 + Multiset.replicate n1c 1)) +
          Multiset.replicate k1 2 := by abel
  have hws : (wg.sum - w0.sum) + b_rem.sum = d - 2 * a3 := by
    simp only [wg, w0, b_rem, List.sum_cons, List.sum_replicate, smul_eq_mul, Multiset.sum_add,
      Multiset.sum_replicate]
    clear ha_eq hb_eq hcsplit ha_f hcore0 hcore hwf hb_sp hc_sp hW_eq hB_eq hbf_eq hcf_eq; omega
  have hbs : (b0.sum - b0.sum) + c_rem.sum = d - 2 * a3 := by
    simp only [Nat.sub_self, zero_add, c_rem, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    clear ha_eq hb_eq hcsplit ha_f hcore0 hcore hwf hb_sp hc_sp hW_eq hB_eq hbf_eq hcf_eq; omega
  have hcd : b_rem.card + c_rem.card = d - 2 * a3 := by
    simp only [b_rem, c_rem, Multiset.card_add, Multiset.card_replicate]
    clear ha_eq hb_eq hcsplit ha_f hcore0 hcore hwf hb_sp hc_sp hW_eq hB_eq hbf_eq hcf_eq; omega
  have hwg_gt : 1 ≤ (wg.sum - w0.sum) + (b0.sum - b0.sum) := by
    simp only [wg, w0, List.sum_cons, List.sum_replicate, smul_eq_mul, Nat.sub_self, add_zero]; omega
  have ha_fin : a = (k2 + (d - 2 * a3)) ::ₘ ({k1, a3} : Multiset ℕ) := by
    rw [ha_f, hkg]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  exact realize_face_bundle (S := d - 2 * a3) hcore hwf (forall2_le_refl _)
    (fun x hx => by simp only [b_rem, Multiset.mem_add, Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
    (fun y hy => by simp only [c_rem, Multiset.mem_add, Multiset.mem_replicate] at hy; rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)
    hws hbs hcd (Or.inr hwg_gt) (by omega) ha_fin hb_sp hc_sp

private lemma branch3a_ii {d a1 a2 a3 K k2c n1b n1c Mb : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = Mb ::ₘ Multiset.replicate (K - 1) 2 + Multiset.replicate n1b 1)
    (hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1)
    (hK2 : 2 ≤ K) (hKle : K ≤ a1 + a2 - 2) (hk2c_eq : k2c = K + n1b + 1)
    (hn1c_pos : 1 ≤ n1c) (hc_sum : 2 * k2c + n1c = d) (hMb_eq : Mb = n1b + n1c + 4)
    (ha3_gt : K + 1 < a3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpick : ∃ k1 k2 : ℕ, 1 ≤ k1 ∧ k1 ≤ a1 ∧ 1 ≤ k2 ∧ k2 ≤ a2 ∧
      k1 + k2 = K + 1 ∧ (a1 - k1) % 2 = 0 := by
    let k1_lo := max 1 (K + 1 - a2)
    by_cases he : (a1 - k1_lo) % 2 = 0
    · exact ⟨k1_lo, K + 1 - k1_lo, by omega, by omega, by omega, by omega, by omega, he⟩
    · exact ⟨k1_lo + 1, K + 1 - (k1_lo + 1), by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases hpick with ⟨k1, k2, hk1_ge, hk1_le, hk2_ge, hk2_le, hk12, hs1_even⟩
  have hodd : (a1 - k1) % 2 + (a2 - k2) % 2 + (a3 - (K + 1)) % 2 ≤ n1c := by
    clear ha_eq hb_eq hcsplit; omega
  rcases split_cherries_leaves (n1b := n1b) (n1c := n1c)
      (s0 := a1 - k1) (s1 := a2 - k2) (s2 := a3 - (K + 1)) (by clear ha_eq hb_eq hcsplit; omega) hodd with
    ⟨c0, c1, c2, l0, l1, l2, hcs, hls, hs0, hs1, hs2⟩
  have hMb4 : 4 ≤ Mb := by omega
  have hWsum_p : (c0 + l0) + (c1 + l1) + (c2 + l2) = Mb - 4 := by clear ha_eq hb_eq hcsplit; omega
  have hW1_p : c0 + l0 ≤ Mb - 4 := by clear ha_eq hb_eq hcsplit; omega
  have hW2_p : c1 + l1 ≤ Mb - 4 := by clear ha_eq hb_eq hcsplit; omega
  have hW3_p : c2 + l2 ≤ Mb - 4 := by clear ha_eq hb_eq hcsplit; omega
  have hdt_p : 4 + 2 * (k1 - 1) + 2 * (k2 - 1) + (c0 * 2 + l0 + 0) + (c1 * 2 + l1 + 0) + (c2 * 2 + l2 + 0) = d := by
    clear ha_eq hb_eq hcsplit; omega
  have hf1_p : 1 + (k1 - 1) + (c0 * 2 + l0) + 0 = a1 := by clear ha_eq hb_eq hcsplit; omega
  have hf2_p : 1 + (k2 - 1) + (c1 * 2 + l1) + 0 = a2 := by clear ha_eq hb_eq hcsplit; omega
  have hf3_p : 2 + (k1 - 1) + (k2 - 1) + (c2 * 2 + l2) + 0 = a3 := by clear ha_eq hb_eq hcsplit; omega
  have hcore := core_fig8 (k1 - 1) (k2 - 1)
  have hrep_w : (([Mb] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      ((List.replicate (k1 - 1) 2 : List ℕ) : Multiset ℕ) +
      ((List.replicate (k2 - 1) 2 : List ℕ) : Multiset ℕ) +
      (0 + Multiset.replicate (((List.replicate c0 2).sum - (List.replicate c0 2).length) +
        ((List.replicate c1 2).sum - (List.replicate c1 2).length) +
        ((List.replicate c2 2).sum - (List.replicate c2 2).length) + (0 + 0 + 0)) 1) = b := by
    rw [hb_eq]; simp only [Multiset.coe_singleton, Multiset.coe_nil, Multiset.coe_replicate, add_zero, zero_add, mcons_eq_add]
    have h1' : Multiset.replicate (k1 - 1) 2 + Multiset.replicate (k2 - 1) 2 = Multiset.replicate (K - 1) 2 := by
      rw [← Multiset.replicate_add]; congr 1; omega
    have h2' : ((List.replicate c0 2).sum - (List.replicate c0 2).length) +
        ((List.replicate c1 2).sum - (List.replicate c1 2).length) +
        ((List.replicate c2 2).sum - (List.replicate c2 2).length) = n1b := by
      simp only [List.sum_replicate, List.length_replicate, smul_eq_mul]; omega
    rw [h2']; calc {Mb} + Multiset.replicate (k1 - 1) 2 + Multiset.replicate (k2 - 1) 2 + Multiset.replicate n1b 1
        = ({Mb} + (Multiset.replicate (k1 - 1) 2 + Multiset.replicate (k2 - 1) 2)) + Multiset.replicate n1b 1 := by abel
      _ = ({Mb} + Multiset.replicate (K - 1) 2) + Multiset.replicate n1b 1 := by rw [h1']
  have hrep_c : (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      ((List.replicate (k1 - 1 + 1) 2 : List ℕ) : Multiset ℕ) +
      ((List.replicate (k2 - 1 + 1) 2 : List ℕ) : Multiset ℕ) +
      (((List.replicate c0 2 : List ℕ) : Multiset ℕ) + ((List.replicate c1 2 : List ℕ) : Multiset ℕ) +
        ((List.replicate c2 2 : List ℕ) : Multiset ℕ) + Multiset.replicate (l0 + l1 + l2) 1 + 0) = c := by
    rw [hcsplit, hls]; simp only [Multiset.coe_nil, Multiset.coe_replicate, zero_add, add_zero]
    have h1' : Multiset.replicate (k1 - 1 + 1) 2 + Multiset.replicate (k2 - 1 + 1) 2 +
        Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2 = Multiset.replicate k2c 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1; omega
    calc Multiset.replicate (k1 - 1 + 1) 2 + Multiset.replicate (k2 - 1 + 1) 2 +
          (Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2 + Multiset.replicate n1c 1)
        = (Multiset.replicate (k1 - 1 + 1) 2 + Multiset.replicate (k2 - 1 + 1) 2 +
            Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2) + Multiset.replicate n1c 1 := by abel
      _ = Multiset.replicate k2c 2 + Multiset.replicate n1c 1 := by rw [h1']
  exact realize_star_pack_bundle hcore
    [Mb] [] (List.replicate (k1 - 1) 2) (List.replicate (k2 - 1) 2)
    [] [] (List.replicate (k1 - 1 + 1) 2) (List.replicate (k2 - 1 + 1) 2)
    (List.Forall₂.cons hMb4 List.Forall₂.nil) List.Forall₂.nil
    (forall2_le_refl _) (forall2_le_refl _)
    List.Forall₂.nil List.Forall₂.nil
    (forall2_le_refl _) (forall2_le_refl _)
    (List.replicate c0 2) (List.replicate c1 2) (List.replicate c2 2)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; decide)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; decide)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; decide)
    l0 l1 l2 0 0 0
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, Nat.sub_self, add_zero, zero_add]; exact hWsum_p)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, Nat.sub_self, add_zero, zero_add]; exact hW1_p)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, Nat.sub_self, add_zero, zero_add]; exact hW2_p)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, Nat.sub_self, add_zero, zero_add]; exact hW3_p)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add])
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_replicate, smul_eq_mul]; exact hdt_p)
    (by simp only [List.sum_replicate, smul_eq_mul]; rw [hf1_p, hf2_p, hf3_p, ha_eq])
    hrep_w.symm hrep_c.symm

private lemma branch3a_h2 {d a1 a2 a3 : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (hK2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hKle : (b.filter (2 ≤ ·)).card ≤ a1 + a2 - 2)
    (hc_le2 : ∀ y ∈ c, y ≤ 2)
    {Mb : ℕ} (hb_eq : b = Mb ::ₘ Multiset.replicate ((b.filter (2 ≤ ·)).card - 1) 2 + Multiset.replicate (b.count 1) 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf := branch_ge2_facts hb hc hcard h1bc hk
  set K := (b.filter (2 ≤ ·)).card
  set k2c := (c.filter (2 ≤ ·)).card
  set n1b := b.count 1
  set n1c := c.count 1
  rcases hf with ⟨hbcard, hccard, hn1, h2K, _, _⟩
  have hn1c_pos : 1 ≤ n1c := by
    have hne := exists_ne_of_gcd_one hc.2.2.2 (by intro h0; rw [h0] at hccard; simp at hccard; omega) (k := 2) le_rfl
    rcases hne with ⟨y, hyc, hyne⟩
    have := hc.1 y hyc; have := hc_le2 y hyc
    have : y = 1 := by omega
    subst this; exact Multiset.count_pos.mpr hyc
  have hc_ex0 : excess c = 0 := by
    simp only [excess, Multiset.sum_eq_zero_iff, Multiset.mem_map]
    rintro _ ⟨y, hy, rfl⟩; have := hc_le2 y hy; omega
  have hc_id := excess_identity c hc.1
  have hk2c_eq : k2c = K + n1b + 1 := by have := hc.2.1; omega
  have hcsplit : c = Multiset.replicate k2c 2 + Multiset.replicate n1c 1 := by
    have h1 := multiset_filter_ge2_split c hc.1
    have h2 : c.filter (2 ≤ ·) = Multiset.replicate k2c 2 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun y hy => ?_⟩
      have := (Multiset.mem_filter.mp hy).2; have := hc_le2 y (Multiset.mem_filter.mp hy).1; omega
    rwa [h2] at h1
  have hb_sum : Mb + 2 * (K - 1) + n1b = d := by
    have := congrArg Multiset.sum hb_eq; rw [hb.2.1] at this; simp at this; omega
  have hc_sum : 2 * k2c + n1c = d := by
    have := congrArg Multiset.sum hcsplit; rw [hc.2.1] at this; simp at this; omega
  have hMb_eq : Mb = n1b + n1c + 4 := by omega
  by_cases ha3_le : a3 ≤ K + 1
  · by_cases h2lt3 : a2 < a3
    · exact branch3a_i (k1 := a2) (k2 := a3 - a2) (f_grow := a1)
        hsum ha_eq hb_eq hcsplit hK2 hk2c_eq hn1c_pos hc_sum hMb_eq ha3_le
        (by omega) (by omega) (by omega) (by omega)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
    · have ha1_lt : a1 < a3 := by
        by_contra hge
        have h1eq : a1 = a3 := by omega
        have h2eq : a2 = a3 := by omega
        rw [h1eq, h2eq] at hgcd_a; simp at hgcd_a; omega
      exact branch3a_i (k1 := a1) (k2 := a3 - a1) (f_grow := a2)
        hsum ha_eq hb_eq hcsplit hK2 hk2c_eq hn1c_pos hc_sum hMb_eq ha3_le
        (by omega) (by omega) (by omega) (by omega)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
  · exact branch3a_ii ha1 h12 h23 hsum ha_eq hb_eq hcsplit hK2 hKle hk2c_eq hn1c_pos hc_sum hMb_eq (by omega)

/-! ### Section 6D: Branch 3B (`2 ≤ K ≤ a1+a2-2`, `M_c = 2`, `bg[1] ≥ 3`) -/

private lemma branch3b_ts_realize {d a1 a2 a3 f1 f2 f3 K n1b n1c W1 W2 : ℕ} {a b c : Multiset ℕ}
    {wb wb_z w13T w23T : List ℕ}
    {k0 k1 kz s0 s1 s2 RW wz e13 e23 wex c0 c1 c2 l0 l1 l2 u0 u1 u2 : ℕ}
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1)
    (hd : a1 + a2 + a3 = d) (hK : 2 ≤ K) (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2)
    (hf1_lo : 2 ≤ f1) (hf2_lo : 2 ≤ f2) (hf3_lo : 2 ≤ f3)
    (hf1_hi : f1 ≤ a1 ∧ f1 ≤ K) (hf2_hi : f2 ≤ a2 ∧ f2 ≤ K) (hf3_hi : f3 ≤ a3 ∧ f3 ≤ K)
    (hk0 : k0 = K - f1) (hk1 : k1 = K - f2) (hkz : kz = K - f3) (hk_sum : k0 + k1 + kz = K - 2)
    (hs0 : s0 = a1 - f1) (hs1 : s1 = a2 - f2) (hs2 : s2 = a3 - f3)
    (hwb_z_len : wb_z.length = kz) (hwb_z_ge2 : ∀ x ∈ wb_z, 2 ≤ x)
    (hw13_len : w13T.length = k1) (hw13_ge2 : ∀ x ∈ w13T, 2 ≤ x)
    (hw23_len : w23T.length = k0) (hw23_ge2 : ∀ x ∈ w23T, 2 ≤ x)
    (hwb_m : (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) = (wb : Multiset ℕ))
    (hwz_def : wz = exL wb_z) (he13 : e13 = exL w13T) (he23 : e23 = exL w23T)
    (hsub_all : wz + e13 + e23 = wex) (hex_tot' : (W1 - 3) + (W2 - 3) + wex = RW)
    (hcs : c0 + c1 + c2 = n1b) (hls : l0 + l1 + l2 = n1c)
    (hc0_hi : c0 ≤ s0 / 2) (hc1_hi : c1 ≤ s1 / 2) (hc2_hi : c2 ≤ s2 / 2)
    (hl0 : l0 = s0 - 2 * c0) (hl1 : l1 = s1 - 2 * c1) (hl2 : l2 = s2 - 2 * c2)
    (hu0 : u0 = c0 + l0) (hu1 : u1 = c1 + l1) (hu2 : u2 = c2 + l2) (hu_sum : u0 + u1 + u2 = RW)
    (hw23_ex : e23 + u0 ≤ RW) (hw13_ex : e13 + u1 ≤ RW) (hu2_ok : wz + u2 ≤ RW) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hwb_z_eq : wb_z.sum - kz * 2 = wz := by
    have h := exL_sum_add wb_z hwb_z_ge2; rw [hwb_z_len, ← hwz_def] at h
    exact (by intros; omega : ∀ a b c, a + 2 * b = c → c - b * 2 = a) wz kz wb_z.sum h
  have hw13_eq : w13T.sum - k1 * 2 = e13 := by
    have h := exL_sum_add w13T hw13_ge2; rw [hw13_len, ← he13] at h
    exact (by intros; omega : ∀ a b c, a + 2 * b = c → c - b * 2 = a) e13 k1 w13T.sum h
  have hw23_eq : w23T.sum - k0 * 2 = e23 := by
    have h := exL_sum_add w23T hw23_ge2; rw [hw23_len, ← he23] at h
    exact (by intros; omega : ∀ a b c, a + 2 * b = c → c - b * 2 = a) e23 k0 w23T.sum h
  have hWsum_p : (c0 + l0) + (c1 + l1) + (c2 + l2) =
      ((W1 + W2) - 6) + (wb_z.sum - kz * 2) + (w13T.sum - k1 * 2) + (w23T.sum - k0 * 2) := by
    rw [hwb_z_eq, hw13_eq, hw23_eq, ← hu0, ← hu1, ← hu2, hu_sum]
    exact (by intros; omega : ∀ w1 w2 z a b x r, 3 ≤ w1 → 3 ≤ w2 → z + a + b = x →
      (w1 - 3) + (w2 - 3) + x = r → r = (w1 + w2 - 6) + z + a + b) W1 W2 wz e13 e23 wex RW hW1 hW2 hsub_all hex_tot'
  have hW1_p : c0 + l0 ≤ ((W1 + W2) - 6) + (wb_z.sum - kz * 2) + (w13T.sum - k1 * 2) := by
    rw [hwb_z_eq, hw13_eq, ← hu0]
    exact (by intros; omega : ∀ w1 w2 z a b x r u, 3 ≤ w1 → 3 ≤ w2 → z + a + b = x →
      (w1 - 3) + (w2 - 3) + x = r → b + u ≤ r → u ≤ (w1 + w2 - 6) + z + a) W1 W2 wz e13 e23 wex RW u0 hW1 hW2 hsub_all hex_tot' hw23_ex
  have hW2_p : c1 + l1 ≤ ((W1 + W2) - 6) + (wb_z.sum - kz * 2) + (w23T.sum - k0 * 2) := by
    rw [hwb_z_eq, hw23_eq, ← hu1]
    exact (by intros; omega : ∀ w1 w2 z a b x r u, 3 ≤ w1 → 3 ≤ w2 → z + a + b = x →
      (w1 - 3) + (w2 - 3) + x = r → a + u ≤ r → u ≤ (w1 + w2 - 6) + z + b) W1 W2 wz e13 e23 wex RW u1 hW1 hW2 hsub_all hex_tot' hw13_ex
  have hW3_p : c2 + l2 ≤ ((W1 + W2) - 6) + (w13T.sum - k1 * 2) + (w23T.sum - k0 * 2) := by
    rw [hw13_eq, hw23_eq, ← hu2]
    exact (by intros; omega : ∀ w1 w2 z a b x r u, 3 ≤ w1 → 3 ≤ w2 → z + a + b = x →
      (w1 - 3) + (w2 - 3) + x = r → z + u ≤ r → u ≤ (w1 + w2 - 6) + a + b) W1 W2 wz e13 e23 wex RW u2 hW1 hW2 hsub_all hex_tot' hu2_ok
  have hf1_p : 2 + kz + k1 + (c0 * 2 + l0) + 0 = a1 := by
    rw [hl0]
    exact (by intros; omega : ∀ a f k0 k1 kz K s c, 2 ≤ f → f ≤ a → f ≤ K → s = a - f →
      c ≤ s / 2 → k0 = K - f → k0 + k1 + kz = K - 2 → 2 + kz + k1 + (c * 2 + (s - 2 * c)) + 0 = a)
      a1 f1 k0 k1 kz K s0 c0 hf1_lo hf1_hi.1 hf1_hi.2 hs0 hc0_hi hk0 hk_sum
  have hf2_p : 2 + kz + k0 + (c1 * 2 + l1) + 0 = a2 := by
    rw [hl1]
    exact (by intros; omega : ∀ a f k0 k1 kz K s c, 2 ≤ f → f ≤ a → f ≤ K → s = a - f →
      c ≤ s / 2 → k1 = K - f → k0 + k1 + kz = K - 2 → 2 + kz + k0 + (c * 2 + (s - 2 * c)) + 0 = a)
      a2 f2 k0 k1 kz K s1 c1 hf2_lo hf2_hi.1 hf2_hi.2 hs1 hc1_hi hk1 hk_sum
  have hf3_p : 2 + k1 + k0 + (c2 * 2 + l2) + 0 = a3 := by
    rw [hl2]
    exact (by intros; omega : ∀ a f k0 k1 kz K s c, 2 ≤ f → f ≤ a → f ≤ K → s = a - f →
      c ≤ s / 2 → kz = K - f → k0 + k1 + kz = K - 2 → 2 + k1 + k0 + (c * 2 + (s - 2 * c)) + 0 = a)
      a3 f3 k0 k1 kz K s2 c2 hf3_lo hf3_hi.1 hf3_hi.2 hs2 hc2_hi hkz hk_sum
  have hdt_p : 6 + 2 * kz + 2 * k1 + 2 * k0 + (c0 * 2 + l0 + 0) + (c1 * 2 + l1 + 0) + (c2 * 2 + l2 + 0) = d :=
    (by intros; omega : ∀ kz k1 k0 x0 x1 x2 a1 a2 a3 d,
      2 + kz + k1 + x0 + 0 = a1 → 2 + kz + k0 + x1 + 0 = a2 → 2 + k1 + k0 + x2 + 0 = a3 →
      a1 + a2 + a3 = d → 6 + 2 * kz + 2 * k1 + 2 * k0 + (x0 + 0) + (x1 + 0) + (x2 + 0) = d)
      kz k1 k0 (c0 * 2 + l0) (c1 * 2 + l1) (c2 * 2 + l2) a1 a2 a3 d hf1_p hf2_p hf3_p hd
  have hcore := core_thetaSame kz k1 k0
  have hb_eq' : b = (([W1, W2] : List ℕ) : Multiset ℕ) + (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) +
      (0 + Multiset.replicate (((List.replicate c0 2).sum - (List.replicate c0 2).length) +
        ((List.replicate c1 2).sum - (List.replicate c1 2).length) +
        ((List.replicate c2 2).sum - (List.replicate c2 2).length) + (0 + 0 + 0)) 1) := by
    rw [hb_eq]; simp only [mcoe_cons, Multiset.coe_nil, zero_add, add_zero, mcons_eq_add]
    have hn1b' : ((List.replicate c0 2).sum - (List.replicate c0 2).length) +
        ((List.replicate c1 2).sum - (List.replicate c1 2).length) +
        ((List.replicate c2 2).sum - (List.replicate c2 2).length) = n1b := by
      simp only [List.sum_replicate, List.length_replicate, smul_eq_mul]
      exact (by intros; omega : ∀ a b c n, a + b + c = n → (a * 2 - a) + (b * 2 - b) + (c * 2 - c) = n) c0 c1 c2 n1b hcs
    rw [hn1b']
    calc {W1} + ({W2} + ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
        = ({W1} + {W2}) + (wb : Multiset ℕ) + Multiset.replicate n1b 1 := by abel
      _ = ({W1} + {W2}) + ((wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ)) + Multiset.replicate n1b 1 := by rw [← hwb_m]
      _ = ({W1} + {W2}) + (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) + Multiset.replicate n1b 1 := by abel
  have hc_eq' : c = (([] : List ℕ) : Multiset ℕ) + ((List.replicate (kz + 1) 2 : List ℕ) : Multiset ℕ) +
      ((List.replicate (k1 + 1) 2 : List ℕ) : Multiset ℕ) + ((List.replicate (k0 + 1) 2 : List ℕ) : Multiset ℕ) +
      (((List.replicate c0 2 : List ℕ) : Multiset ℕ) + ((List.replicate c1 2 : List ℕ) : Multiset ℕ) +
        ((List.replicate c2 2 : List ℕ) : Multiset ℕ) + Multiset.replicate (l0 + l1 + l2) 1 + 0) := by
    rw [hc_eq, hls]; simp only [Multiset.coe_nil, Multiset.coe_replicate, zero_add, add_zero]
    have hrep_n : (kz + 1) + (k1 + 1) + (k0 + 1) + c0 + c1 + c2 = K + n1b + 1 :=
      (by intros; omega : ∀ k0 k1 kz c0 c1 c2 K nb, 2 ≤ K → k0 + k1 + kz = K - 2 → c0 + c1 + c2 = nb →
        (kz + 1) + (k1 + 1) + (k0 + 1) + c0 + c1 + c2 = K + nb + 1) k0 k1 kz c0 c1 c2 K n1b hK hk_sum hcs
    have hrep : Multiset.replicate (kz + 1) 2 + Multiset.replicate (k1 + 1) 2 + Multiset.replicate (k0 + 1) 2 +
        Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2 =
        Multiset.replicate (K + n1b + 1) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add,
          ← Multiset.replicate_add, ← Multiset.replicate_add, hrep_n]
    calc Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1
        = (Multiset.replicate (kz + 1) 2 + Multiset.replicate (k1 + 1) 2 + Multiset.replicate (k0 + 1) 2 +
            Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2) + Multiset.replicate n1c 1 := by rw [← hrep]
      _ = Multiset.replicate (kz + 1) 2 + Multiset.replicate (k1 + 1) 2 + Multiset.replicate (k0 + 1) 2 +
            (Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2 + Multiset.replicate n1c 1) := by abel
  exact realize_star_pack_bundle hcore
    [W1, W2] wb_z w13T w23T [] (List.replicate (kz + 1) 2) (List.replicate (k1 + 1) 2) (List.replicate (k0 + 1) 2)
    (List.Forall₂.cons hW1 (List.Forall₂.cons hW2 List.Forall₂.nil))
    (forall2_replicate_two hwb_z_len hwb_z_ge2)
    (forall2_replicate_two hw13_len hw13_ge2)
    (forall2_replicate_two hw23_len hw23_ge2)
    List.Forall₂.nil (forall2_le_refl _) (forall2_le_refl _) (forall2_le_refl _)
    (List.replicate c0 2) (List.replicate c1 2) (List.replicate c2 2)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; decide)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; decide)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; decide)
    l0 l1 l2 0 0 0
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; exact hWsum_p)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; exact hW1_p)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; exact hW2_p)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; exact hW3_p)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add])
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_replicate, smul_eq_mul]; exact hdt_p)
    (by simp only [List.sum_replicate, smul_eq_mul]; rw [hf1_p, hf2_p, hf3_p, ha_eq])
    hb_eq' hc_eq'

private lemma branch3b_thetaSame_exec {d a1 a2 a3 f1 f2 f3 K n1b n1c : ℕ} {a b c : Multiset ℕ}
    {W1 W2 : ℕ} {wb : List ℕ}
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hc_eq : c = Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1)
    (hd : a1 + a2 + a3 = d) (hd_c : 2 * (K + n1b + 1) + n1c = d)
    (hK : 2 ≤ K) (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hwb_len : wb.length = K - 2) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W2)
    (hex_tot : (W1 - 3) + (W2 - 3) + exL wb = n1b + n1c)
    (hf1_lo : 2 ≤ f1) (hf2_lo : 2 ≤ f2) (hf3_lo : 2 ≤ f3)
    (hf1_hi : f1 ≤ a1 ∧ f1 ≤ K) (hf2_hi : f2 ≤ a2 ∧ f2 ≤ K) (hf3_hi : f3 ≤ a3 ∧ f3 ≤ K)
    (hf_sum : f1 + f2 + f3 = 2 * K + 2)
    (hodd : (a1 - f1) % 2 + (a2 - f2) % 2 + (a3 - f3) % 2 ≤ n1c)
    (hz : f3 = K ∨ f3 = a3)
    (h0_ok : ((a1 - f1) + 1) / 2 + exL ((wb.drop (K - f3)).drop (K - f2)) ≤ n1b + n1c)
    (h1_ok : ((a2 - f2) + 1) / 2 + exL ((wb.drop (K - f3)).drop (K - f1)) ≤ n1b + n1c)
    (hw0_s : exL ((wb.drop (K - f3)).drop (K - f2)) ≤ (a2 - f2) + (a3 - f3))
    (hw1_s : exL ((wb.drop (K - f3)).drop (K - f1)) ≤ (a1 - f1) + (a3 - f3)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨k0, hk0⟩ : ∃ v, v = K - f1 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ v, v = K - f2 := ⟨_, rfl⟩
  obtain ⟨kz, hkz⟩ : ∃ v, v = K - f3 := ⟨_, rfl⟩
  obtain ⟨s0, hs0⟩ : ∃ v, v = a1 - f1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v, v = a2 - f2 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ v, v = a3 - f3 := ⟨_, rfl⟩
  obtain ⟨RW, hRW⟩ : ∃ v, v = n1b + n1c := ⟨_, rfl⟩
  obtain ⟨wb_z, hwb_z_def⟩ : ∃ v, v = wb.take kz := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ v, v = wb.drop kz := ⟨_, rfl⟩
  have hL_len : L.length = k0 + k1 := by
    rw [hL_def, List.length_drop, hwb_len]
    clear ha_eq hb_eq hc_eq hwb_pw hwb_ge2 hwb_le h0_ok h1_ok hw0_s hw1_s hex_tot hwb_z_def hL_def; omega
  have hL_pw : L.Pairwise (· ≥ ·) := hL_def ▸ hwb_pw.sublist (List.drop_sublist _ _)
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx => hwb_ge2 x (List.mem_of_mem_drop (hL_def ▸ hx))
  have hL_le : ∀ x ∈ L, x ≤ W1 := fun x hx => le_trans (hwb_le x (List.mem_of_mem_drop (hL_def ▸ hx))) hW12
  have hwb_z_len : wb_z.length = kz := by
    rw [hwb_z_def]; exact List.length_take_of_le (by clear ha_eq hb_eq hc_eq hwb_pw hwb_ge2 hwb_le h0_ok h1_ok hw0_s hw1_s hex_tot hwb_z_def hL_def hL_pw hL_ge2 hL_le; omega)
  have hwb_z_ge2 : ∀ x ∈ wb_z, 2 ≤ x := fun x hx => hwb_ge2 x (List.mem_of_mem_take (hwb_z_def ▸ hx))
  obtain ⟨w0, hw0_def⟩ : ∃ v, v = exL (L.drop k1) := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ v, v = exL (L.drop k0) := ⟨_, rfl⟩
  obtain ⟨wz, hwz_def⟩ : ∃ v, v = exL wb_z := ⟨_, rfl⟩
  obtain ⟨wex, hwex_def⟩ : ∃ v, v = exL wb := ⟨_, rfl⟩
  obtain ⟨lex, hlex_def⟩ : ∃ v, v = exL L := ⟨_, rfl⟩
  have hex_split : wz + lex = wex := by
    rw [hwz_def, hlex_def, hwex_def, hwb_z_def, hL_def, ← exL_append, List.take_append_drop]
  have hex_tot' : (W1 - 3) + (W2 - 3) + wex = RW := by rw [hwex_def, hRW]; exact hex_tot
  have h0_ok' : (s0 + 1) / 2 + w0 ≤ RW := by
    rw [hs0, hw0_def, hL_def, hk1, hkz, hRW]; exact h0_ok
  have h1_ok' : (s1 + 1) / 2 + w1 ≤ RW := by
    rw [hs1, hw1_def, hL_def, hk0, hkz, hRW]; exact h1_ok
  have hw0_s' : w0 ≤ s1 + s2 := by
    rw [hw0_def, hL_def, hk1, hkz, hs1, hs2]; exact hw0_s
  have hw1_s' : w1 ≤ s0 + s2 := by
    rw [hw1_def, hL_def, hk0, hkz, hs0, hs2]; exact hw1_s
  have hw01_le : w0 + w1 ≤ RW := by
    have h1 := exL_two_smallest_sum hL_pw hL_len
    rw [← hw0_def, ← hw1_def, ← hlex_def] at h1
    clear ha_eq hb_eq hc_eq hwb_pw hwb_ge2 hwb_le hL_pw hL_ge2 hL_le hwb_z_ge2 h0_ok h1_ok hw0_s hw1_s hex_tot hwb_z_def hL_def hw0_def hw1_def hwz_def hwex_def hlex_def
    omega
  have hs_sum : s0 + s1 + s2 = 2 * n1b + n1c := by
    clear ha_eq hb_eq hc_eq hwb_pw hwb_ge2 hwb_le hL_pw hL_ge2 hL_le hwb_z_ge2 h0_ok h1_ok hw0_s hw1_s hex_tot hwb_z_def hL_def hw0_def hw1_def hwz_def hwex_def hlex_def hodd hw01_le h0_ok' h1_ok' hw0_s' hw1_s' hex_tot' hex_split; omega
  have hodd' : s0 % 2 + s1 % 2 + s2 % 2 ≤ n1c := by rw [hs0, hs1, hs2]; exact hodd
  obtain ⟨lo0, hlo0_def⟩ : ∃ v, v = s0 + w0 - RW := ⟨_, rfl⟩
  obtain ⟨lo1, hlo1_def⟩ : ∃ v, v = s1 + w1 - RW := ⟨_, rfl⟩
  have hsp1 : lo0 ≤ s0 / 2 := by
    have : ∀ (s w r : ℕ), (s + 1) / 2 + w ≤ r → s + w - r ≤ s / 2 := by intros; omega
    rw [hlo0_def]; exact this s0 w0 RW h0_ok'
  have hsp2 : lo1 ≤ s1 / 2 := by
    have : ∀ (s w r : ℕ), (s + 1) / 2 + w ≤ r → s + w - r ≤ s / 2 := by intros; omega
    rw [hlo1_def]; exact this s1 w1 RW h1_ok'
  have hsp3 : lo0 + lo1 ≤ n1b := by
    have : ∀ (s0 s1 s2 w0 w1 nb nc rw : ℕ), rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
        w0 + w1 ≤ rw → w0 ≤ s1 + s2 → w1 ≤ s0 + s2 →
        (s0 + w0 - rw) + (s1 + w1 - rw) ≤ nb := by intros; omega
    rw [hlo0_def, hlo1_def]; exact this s0 s1 s2 w0 w1 n1b n1c RW hRW hs_sum hw01_le hw0_s' hw1_s'
  have hsp4 : n1b ≤ s0 / 2 + s1 / 2 + s2 / 2 := by
    have : ∀ (s0 s1 s2 nb nc : ℕ), s0 + s1 + s2 = 2 * nb + nc →
        s0 % 2 + s1 % 2 + s2 % 2 ≤ nc → nb ≤ s0 / 2 + s1 / 2 + s2 / 2 := by intros; omega
    exact this s0 s1 s2 n1b n1c hs_sum hodd'
  rcases split_three_bounds (n1c := n1b) (e0 := s0 / 2) (e1 := s1 / 2) (e2 := s2 / 2)
      (lo0 := lo0) (lo1 := lo1) (hi0 := s0 / 2) (hi1 := s1 / 2)
      hsp1 hsp2 le_rfl le_rfl hsp3 hsp4 with
    ⟨c0, c1, c2, hcs, hlo0, hc0_hi, hlo1, hc1_hi, hc2_hi⟩
  obtain ⟨l0, hl0⟩ : ∃ l, l = s0 - 2 * c0 := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l, l = s1 - 2 * c1 := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l, l = s2 - 2 * c2 := ⟨_, rfl⟩
  have hls : l0 + l1 + l2 = n1c := by
    have : ∀ (s0 s1 s2 c0 c1 c2 nb nc : ℕ), s0 + s1 + s2 = 2 * nb + nc → c0 + c1 + c2 = nb →
        c0 ≤ s0 / 2 → c1 ≤ s1 / 2 → c2 ≤ s2 / 2 → (s0 - 2 * c0) + (s1 - 2 * c1) + (s2 - 2 * c2) = nc := by intros; omega
    rw [hl0, hl1, hl2]; exact this s0 s1 s2 c0 c1 c2 n1b n1c hs_sum hcs hc0_hi hc1_hi hc2_hi
  obtain ⟨u0, hu0⟩ : ∃ u, u = c0 + l0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u, u = c1 + l1 := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, u = c2 + l2 := ⟨_, rfl⟩
  have hu_sum : u0 + u1 + u2 = RW := by
    rw [hu0, hu1, hu2]
    exact (by intros; omega : ∀ a b c d e f g h r, a + b + c = g → d + e + f = h → r = g + h →
      (a + d) + (b + e) + (c + f) = r) c0 c1 c2 l0 l1 l2 n1b n1c RW hcs hls hRW
  have hu0_ok : w0 + u0 ≤ RW := by
    have : ∀ (s0 c0 w0 rw : ℕ), c0 ≤ s0 / 2 → s0 + w0 - rw ≤ c0 → w0 + (c0 + (s0 - 2 * c0)) ≤ rw := by intros; omega
    rw [hu0, hl0]; exact this s0 c0 w0 RW hc0_hi (hlo0_def ▸ hlo0)
  have hu1_ok : w1 + u1 ≤ RW := by
    have : ∀ (s1 c1 w1 rw : ℕ), c1 ≤ s1 / 2 → s1 + w1 - rw ≤ c1 → w1 + (c1 + (s1 - 2 * c1)) ≤ rw := by intros; omega
    rw [hu1, hl1]; exact this s1 c1 w1 RW hc1_hi (hlo1_def ▸ hlo1)
  have hk_sum : k0 + k1 + kz = K - 2 := by
    rw [hk0, hk1, hkz]
    exact (by intros; omega : ∀ f1 f2 f3 K, f1 ≤ K → f2 ≤ K → f3 ≤ K → f1 + f2 + f3 = 2 * K + 2 →
      (K - f1) + (K - f2) + (K - f3) = K - 2) f1 f2 f3 K hf1_hi.2 hf2_hi.2 hf3_hi.2 hf_sum
  have hu2_ok : wz + u2 ≤ RW := by
    rcases hz with hf3K | hf3a3
    · have hkz0 : kz = 0 := by rw [hkz, hf3K, Nat.sub_self]
      have hnil : wb_z = [] := by rw [hwb_z_def, hkz0]; simp
      have hwz0 : wz = 0 := by rw [hwz_def, hnil]; simp [exL]
      rw [hwz0, zero_add]; exact (by intros; omega : ∀ a b c r, a + b + c = r → c ≤ r) u0 u1 u2 RW hu_sum
    · have hs20 : s2 = 0 := by rw [hs2, hf3a3, Nat.sub_self]
      have hc20 : c2 = 0 := by rw [hs20] at hc2_hi; exact Nat.eq_zero_of_le_zero hc2_hi
      have hl20 : l2 = 0 := by rw [hl2, hs20, hc20]
      have hu20 : u2 = 0 := by rw [hu2, hc20, hl20]
      rw [hu20, add_zero]
      exact (by intros; omega : ∀ w1 w2 z l x r, z + l = x → (w1 - 3) + (w2 - 3) + x = r → z ≤ r)
        W1 W2 wz lex wex RW hex_split hex_tot'
  have ha_r : exL L + ((W1 - 3) + (W2 - 3) + exL wb_z) = RW := by
    rw [← hlex_def, ← hwz_def]
    exact (by intros; omega : ∀ a b z l x r, z + l = x → a + b + x = r → l + (a + b + z) = r)
      (W1 - 3) (W2 - 3) wz lex wex RW hex_split hex_tot'
  have ha_wb : W1 - 3 ≤ (W1 - 3) + (W2 - 3) + exL wb_z :=
    le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have ha_u : u0 + u1 ≤ RW := (by intros; omega : ∀ a b c r, a + b + c = r → a + b ≤ r) u0 u1 u2 RW hu_sum
  have ha_h0 : exL (L.drop k1) + u0 ≤ RW := by rw [← hw0_def]; exact hu0_ok
  have ha_h1 : exL (L.drop k0) + u1 ≤ RW := by rw [← hw1_def]; exact hu1_ok
  rcases assign_two_arcs hL_pw hL_ge2 (H := W1) (k0 := k0) (k1 := k1)
      (W_bonus := (W1 - 3) + (W2 - 3) + exL wb_z) (R := RW) (u0 := u0) (u1 := u1)
      hL_le hL_len ha_r ha_wb ha_u ha_h0 ha_h1 with
    ⟨w23T, w13T, hw23_len, hw13_len, hAB_coe, hw23_ge2, hw13_ge2, hw23_ex, hw13_ex⟩
  obtain ⟨e13, he13⟩ : ∃ v, v = exL w13T := ⟨_, rfl⟩
  obtain ⟨e23, he23⟩ : ∃ v, v = exL w23T := ⟨_, rfl⟩
  have hsub_all : wz + e13 + e23 = wex := by
    have h1s : w23T.sum + w13T.sum = L.sum := by
      have := congrArg Multiset.sum hAB_coe; simpa using this
    have h2s : lex + 2 * (k0 + k1) = L.sum := by
      have := exL_sum_add L hL_ge2; rw [hL_len, ← hlex_def] at this; exact this
    have hw13_s : e13 + 2 * k1 = w13T.sum := by
      have := exL_sum_add w13T hw13_ge2; rw [hw13_len, ← he13] at this; exact this
    have hw23_s : e23 + 2 * k0 = w23T.sum := by
      have := exL_sum_add w23T hw23_ge2; rw [hw23_len, ← he23] at this; exact this
    exact (by intros; omega : ∀ a b c d e f g i j, a + 2 * b = c → d + 2 * e = f →
      g + 2 * (e + b) = f + c → j + g = i → j + a + d = i)
      e13 k1 w13T.sum e23 k0 w23T.sum lex wex wz
      hw13_s hw23_s (by rw [h1s]; exact h2s) hex_split
  have hwb_m : (wb_z : Multiset ℕ) + (w13T : Multiset ℕ) + (w23T : Multiset ℕ) = (wb : Multiset ℕ) := by
    have h1' : (wb_z : Multiset ℕ) + (L : Multiset ℕ) = (wb : Multiset ℕ) := by
      rw [hwb_z_def, hL_def, Multiset.coe_add, List.take_append_drop]
    rw [← h1', ← hAB_coe]; abel
  exact branch3b_ts_realize ha_eq hb_eq hc_eq hd hK hW1 hW2 hf1_lo hf2_lo hf3_lo hf1_hi hf2_hi hf3_hi
    hk0 hk1 hkz hk_sum hs0 hs1 hs2 hwb_z_len hwb_z_ge2 hw13_len hw13_ge2 hw23_len hw23_ge2 hwb_m
    hwz_def he13 he23 hsub_all hex_tot' hcs hls hc0_hi hc1_hi hc2_hi hl0 hl1 hl2 hu0 hu1 hu2 hu_sum
    (he23 ▸ hw23_ex) (he13 ▸ hw13_ex) hu2_ok

private lemma branch3b_spec1 {d a1 a2 a3 n1b W1 W2 : ℕ} {a b c : Multiset ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ (0 + Multiset.replicate n1b 1))
    (hcsplit : c = Multiset.replicate (2 + n1b + 1) 2 + Multiset.replicate 1 1)
    (hd_c : 2 * (2 + n1b + 1) + 1 = d)
    (hex_tot : (W1 - 3) + (W2 - 3) = n1b + 1)
    (ho1 : a1 % 2 = 1) (ho2 : a2 % 2 = 1) (ho3 : a3 % 2 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ha1_ge3 : 3 ≤ a1 := by omega
  have hRW_ge3 : 3 ≤ n1b + 1 := by
    by_contra hlt
    have : d = 9 := by omega
    have : a1 = 3 ∧ a2 = 3 ∧ a3 = 3 := by omega
    rw [this.1, this.2.1, this.2.2] at hgcd_a; simp at hgcd_a
  have hW1_4 : 4 ≤ W1 := by omega
  obtain ⟨c0, hc0⟩ : ∃ v, v = (a2 - 3) / 2 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ v, v = (a1 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v, v = (a3 - 3) / 2 := ⟨_, rfl⟩
  have hcore := core_fig8 1 0
  have hb_eq' : b = (([W1] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (([W2] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      (0 + Multiset.replicate (((List.replicate c0 2).sum - (List.replicate c0 2).length) +
        ((List.replicate c1 2).sum - (List.replicate c1 2).length) +
        ((List.replicate c2 2).sum - (List.replicate c2 2).length) + (0 + 0 + 0)) 1) := by
    rw [hb_eq]; simp only [Multiset.coe_singleton, Multiset.coe_nil, zero_add, add_zero, mcons_eq_add]
    have : ((List.replicate c0 2).sum - (List.replicate c0 2).length) +
        ((List.replicate c1 2).sum - (List.replicate c1 2).length) +
        ((List.replicate c2 2).sum - (List.replicate c2 2).length) = n1b := by
      simp only [List.sum_replicate, List.length_replicate, smul_eq_mul]; omega
    rw [this]; abel
  have hc_eq' : c = (([] : List ℕ) : Multiset ℕ) + (([] : List ℕ) : Multiset ℕ) +
      ((List.replicate (1 + 1) 2 : List ℕ) : Multiset ℕ) + ((List.replicate (0 + 1) 2 : List ℕ) : Multiset ℕ) +
      (((List.replicate c0 2 : List ℕ) : Multiset ℕ) + ((List.replicate c1 2 : List ℕ) : Multiset ℕ) +
        ((List.replicate c2 2 : List ℕ) : Multiset ℕ) + Multiset.replicate (1 + 0 + 0) 1 + 0) := by
    rw [hcsplit]; simp only [Multiset.coe_nil, Multiset.coe_replicate, zero_add, add_zero]
    have hrep : Multiset.replicate (1 + 1) 2 + Multiset.replicate (0 + 1) 2 + Multiset.replicate c0 2 +
        Multiset.replicate c1 2 + Multiset.replicate c2 2 = Multiset.replicate (2 + n1b + 1) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1; omega
    calc Multiset.replicate (2 + n1b + 1) 2 + Multiset.replicate 1 1
        = (Multiset.replicate (1 + 1) 2 + Multiset.replicate (0 + 1) 2 + Multiset.replicate c0 2 +
            Multiset.replicate c1 2 + Multiset.replicate c2 2) + Multiset.replicate 1 1 := by rw [← hrep]
      _ = Multiset.replicate (1 + 1) 2 + Multiset.replicate (0 + 1) 2 +
          (Multiset.replicate c0 2 + Multiset.replicate c1 2 + Multiset.replicate c2 2 + Multiset.replicate 1 1) := by abel
  exact realize_star_pack_bundle hcore
    [W1] [] [W2] [] [] [] (List.replicate (1 + 1) 2) (List.replicate (0 + 1) 2)
    (List.Forall₂.cons hW1_4 List.Forall₂.nil) List.Forall₂.nil
    (List.Forall₂.cons (by omega) List.Forall₂.nil) List.Forall₂.nil
    List.Forall₂.nil List.Forall₂.nil (forall2_le_refl _) (forall2_le_refl _)
    (List.replicate c0 2) (List.replicate c1 2) (List.replicate c2 2)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
    (fun x hx => by rw [(List.mem_replicate.mp hx).2]; omega)
    1 0 0 0 0 0
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; omega)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; omega)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; omega)
    (by simp only [List.length_replicate, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, add_zero, zero_add]; omega)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add])
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_nil, List.sum_replicate, Nat.sub_self, add_zero, zero_add]; exact le_rfl)
    (by simp only [List.sum_replicate, smul_eq_mul]; omega)
    (by
      have h1' : 1 + 1 + ((List.replicate c0 2).sum + 1) + 0 = a2 := by simp only [List.sum_replicate, smul_eq_mul]; omega
      have h2' : 1 + 0 + ((List.replicate c1 2).sum + 0) + 0 = a1 := by simp only [List.sum_replicate, smul_eq_mul]; omega
      have h3' : 2 + 1 + 0 + ((List.replicate c2 2).sum + 0) + 0 = a3 := by simp only [List.sum_replicate, smul_eq_mul]; omega
      rw [h1', h2', h3', ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
    hb_eq' hc_eq'

private lemma branch3b_caseA_pick {a1 a2 a3 K n1b n1c : ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hK2 : 2 ≤ K) (hKle : K ≤ a1 + a2 - 2) (hn1c_pos : 1 ≤ n1c) (hRW2 : 2 ≤ n1b + n1c)
    (hsum_eq : a1 + a2 + a3 = 2 * (K + n1b + 1) + n1c)
    (hbrA : 2 * a1 ≤ K + 2 ∨ (a1 < K ∧ a1 + a3 ≤ K + a2)) :
    ∃ f2 f3 : ℕ,
      a1 ≤ K ∧
      (2 ≤ f2 ∧ f2 ≤ a2 ∧ f2 ≤ K) ∧
      (2 ≤ f3 ∧ f3 ≤ a3 ∧ f3 ≤ K) ∧
      f2 + f3 + a1 = 2 * K + 2 ∧
      2 * (K - f2) ≤ K - 2 ∧
      2 * (K - f3) ≤ K - 2 ∧
      (a2 - f2) % 2 + (a3 - f3) % 2 + (a1 - a1) % 2 ≤ n1c ∧
      a2 - f2 ≤ (a3 - f3) + 1 ∧
      (f3 = K ∨ a3 - f3 ≤ (a2 - f2) + 1) := by
  have ha1_leK : a1 ≤ K := by rcases hbrA with h | h <;> omega
  by_cases hdiff : a3 - a2 ≤ a1 - 2
  · obtain ⟨rem23, hrem23⟩ : ∃ v, v = 2 * K + 2 - a1 := ⟨_, rfl⟩
    obtain ⟨f3, hf3⟩ : ∃ v, v = (rem23 + a3 - a2) / 2 := ⟨_, rfl⟩
    obtain ⟨f2, hf2⟩ : ∃ v, v = rem23 - f3 := ⟨_, rfl⟩
    have hlow : K + 2 ≤ rem23 - (a3 - a2) := by rcases hbrA with h | h <;> omega
    have hhigh : K + 3 ≤ rem23 + a3 - a2 ∨ K = 2 := by rcases hbrA with h | h <;> omega
    clear hbrA
    have hpar : (a2 - f2) % 2 + (a3 - f3) % 2 + (a1 - a1) % 2 ≤ n1c := by
      by_cases hn2 : 2 ≤ n1c <;> omega
    exact ⟨f2, f3, ha1_leK, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      by omega, by omega, by rcases hhigh with h | h <;> omega, hpar, by omega, Or.inr (by omega)⟩
  · have h2a1 : 2 * a1 ≤ K + 2 := by rcases hbrA with h | h <;> omega
    clear hbrA
    have hpar : (a2 - (K + 2 - a1)) % 2 + (a3 - K) % 2 + (a1 - a1) % 2 ≤ n1c := by
      by_cases hn2 : 2 ≤ n1c <;> omega
    exact ⟨K + 2 - a1, K, ha1_leK, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, le_rfl⟩,
      by omega, by omega, by omega, hpar, by omega, Or.inl rfl⟩

private lemma branch3b_caseA {d a1 a2 a3 K n1b n1c W1 W2 : ℕ} {a b c : Multiset ℕ} {wb : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hcsplit : c = Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1)
    (hd_c : 2 * (K + n1b + 1) + n1c = d)
    (hK2 : 2 ≤ K) (hKle : K ≤ a1 + a2 - 2) (hn1c_pos : 1 ≤ n1c) (hRW2 : 2 ≤ n1b + n1c)
    (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hwb_len : wb.length = K - 2) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W2)
    (hex_tot : (W1 - 3) + (W2 - 3) + exL wb = n1b + n1c)
    (hwb_avg2 : ∀ (j : ℕ), j ≤ K - 2 → (K - 2) * exL (wb.drop (K - 2 - j)) ≤ j * (n1b + n1c))
    (hbrA : 2 * a1 ≤ K + 2 ∨ (a1 < K ∧ a1 + a3 ≤ K + a2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsum_eq : a1 + a2 + a3 = 2 * (K + n1b + 1) + n1c := by omega
  rcases branch3b_caseA_pick ha1 h12 h23 hK2 hKle hn1c_pos hRW2 hsum_eq hbrA with
    ⟨f2, f3, ha1_leK, hf2_b, hf3_b, h23_sum, h2k1, h2k2, hodd, hs12_a, hs12_b⟩
  obtain ⟨RW, hRW⟩ : ∃ v, v = n1b + n1c := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ v, v = exL ((wb.drop (K - a1)).drop (K - f3)) := ⟨_, rfl⟩
  obtain ⟨w2, hw2_def⟩ : ∃ v, v = exL ((wb.drop (K - a1)).drop (K - f2)) := ⟨_, rfl⟩
  have hw1_half : 2 * w1 ≤ RW := by
    rw [hw1_def, List.drop_drop]
    have heq : (K - a1) + (K - f3) = K - 2 - (K - f2) := by omega
    rw [heq]
    by_cases hK2' : K = 2
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
    · have h1 := hwb_avg2 (K - f2) (by omega)
      rw [← hRW] at h1
      exact mul2_le_of_mul_le (by omega) h1 h2k1
  have hw2_half : 2 * w2 ≤ RW := by
    rw [hw2_def, List.drop_drop]
    have heq : (K - a1) + (K - f2) = K - 2 - (K - f3) := by omega
    rw [heq]
    by_cases hK2' : K = 2
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [exL]
    · have h1 := hwb_avg2 (K - f3) (by omega)
      rw [← hRW] at h1
      exact mul2_le_of_mul_le (by omega) h1 h2k2
  have hw2_zero_if_K : f3 = K → w2 = 0 := by
    intro hf3K; rw [hw2_def, List.drop_drop]
    have : wb.length ≤ (K - a1) + (K - f2) := by omega
    rw [List.drop_eq_nil_of_le this]; simp [exL]
  have h0_ok : ((a2 - f2) + 1) / 2 + w1 ≤ n1b + n1c := by
    clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hwb_avg2 hex_tot hw1_def hw2_def hw2_zero_if_K hbrA; omega
  have h1_ok : ((a3 - f3) + 1) / 2 + w2 ≤ n1b + n1c := by
    rcases hs12_b with hf3K | hle
    · have hw20 := hw2_zero_if_K hf3K
      clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hwb_avg2 hex_tot hw1_def hw2_def hw2_zero_if_K hbrA; omega
    · clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hwb_avg2 hex_tot hw1_def hw2_def hw2_zero_if_K hbrA; omega
  have hw0_s : w1 ≤ (a3 - f3) + (a1 - a1) := by
    clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hwb_avg2 hex_tot hw1_def hw2_def hw2_zero_if_K hbrA; omega
  have hw1_s : w2 ≤ (a2 - f2) + (a1 - a1) := by
    rcases hs12_b with hf3K | hle
    · rw [hw2_zero_if_K hf3K]; exact Nat.zero_le _
    · clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hwb_avg2 hex_tot hw1_def hw2_def hw2_zero_if_K hbrA; omega
  exact branch3b_thetaSame_exec (a1 := a2) (a2 := a3) (a3 := a1) (f1 := f2) (f2 := f3) (f3 := a1)
    (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
    hb_eq hcsplit (by omega) hd_c hK2 hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot
    hf2_b.1 hf3_b.1 ha1 ⟨hf2_b.2.1, hf2_b.2.2⟩ ⟨hf3_b.2.1, hf3_b.2.2⟩ ⟨le_rfl, ha1_leK⟩
    h23_sum hodd (Or.inr rfl)
    (by rw [← hw1_def]; exact h0_ok)
    (by rw [← hw2_def]; exact h1_ok)
    (by rw [← hw1_def]; exact hw0_s)
    (by rw [← hw2_def]; exact hw1_s)

private lemma branch3b_caseB_pick {a1 a2 a3 K n1b n1c : ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hK2 : 2 ≤ K) (hKle : K ≤ a1 + a2 - 2) (hn1c_pos : 1 ≤ n1c) (hRW2 : 2 ≤ n1b + n1c)
    (hsum_eq : a1 + a2 + a3 = 2 * (K + n1b + 1) + n1c)
    (hspec1 : ¬ (K = 2 ∧ n1c = 1 ∧ a1 % 2 = 1 ∧ a2 % 2 = 1 ∧ a3 % 2 = 1))
    (hnot_eq : ¬ (a1 = K ∧ a2 = K ∧ a3 = K))
    (h2a1 : K + 3 ≤ 2 * a1) (hdual : K ≤ a1 ∨ K + a2 < a1 + a3) :
    ∃ f1 f2 f3 : ℕ, ∃ nf : Prop,
      (2 ≤ f1 ∧ f1 ≤ a1 ∧ f1 ≤ K) ∧
      (2 ≤ f2 ∧ f2 ≤ a2 ∧ f2 ≤ K) ∧
      (2 ≤ f3 ∧ f3 ≤ a3 ∧ f3 ≤ K) ∧
      f1 + f2 + f3 = 2 * K + 2 ∧
      (a1 - f1) % 2 + (a2 - f2) % 2 + (a3 - f3) % 2 ≤ n1c ∧
      (f3 = K ∨ f3 = a3) ∧
      2 * (K - f1) + 1 ≤ K ∧
      (2 * (K - f2) ≤ K - 2 ∨
       (nf ∧ K % 2 = 1 ∧ 2 * (K - f2) + 1 ≤ K) ∨
       (nf ∧ K % 2 = 0 ∧ 2 * (K - f2) = K)) ∧
      a1 - f1 ≤ (a2 - f2) + (a3 - f3) ∧
      (a2 - f2 ≤ (a1 - f1) + (a3 - f3) ∨
       (nf ∧ a2 - f2 = (a1 - f1) + (a3 - f3) + 1)) ∧
      (nf → n1c = 1 ∧ 3 ≤ K ∧ (a1 - f1) % 2 = 0 ∧ (a2 - f2) % 2 = 0 ∧ (a3 - f3) % 2 = 1 ∧
        (K % 2 = 0 → 2 * (K - f2) = K → f1 = f2 + 2 ∧ f3 = K)) := by
  obtain ⟨f3, hf3⟩ : ∃ v, v = min a3 K := ⟨_, rfl⟩
  have hf3_p : f3 ≤ a3 ∧ f3 ≤ K ∧ (f3 = K ∨ f3 = a3) := by
    rw [hf3]; rcases min_choice a3 K with h | h
    · exact ⟨min_le_left _ _, min_le_right _ _, Or.inr h⟩
    · exact ⟨min_le_left _ _, min_le_right _ _, Or.inl h⟩
  obtain ⟨rem12, hrem12⟩ : ∃ v, v = 2 * K + 2 - f3 := ⟨_, rfl⟩
  obtain ⟨f1_0, hf1_0⟩ : ∃ v, v = rem12 / 2 := ⟨_, rfl⟩
  obtain ⟨f2_0, hf2_0⟩ : ∃ v, v = rem12 - f1_0 := ⟨_, rfl⟩
  have h12_sum : f1_0 + f2_0 + f3 = 2 * K + 2 := by clear hspec1 hdual hf3; omega
  have hs_bal : a2 - f2_0 ≤ (a1 - f1_0) + (a3 - f3) := by
    clear hspec1 hnot_eq hf3
    rcases hf3_p.2.2 with hK | ha3 <;> rcases hdual with h1 | h2 <;> omega
  have hs0_bal : a1 - f1_0 ≤ (a2 - f2_0) + (a3 - f3) := by
    clear hspec1 hf3
    rcases hf3_p.2.2 with hK | ha3
    · by_cases hlt : K < a3
      · omega
      · have ha3K : a3 = K := by omega
        by_cases h12' : a1 < a2
        · omega
        · exfalso; apply hnot_eq
          rcases hdual with h1 | h2 <;> exact ⟨by omega, by omega, ha3K⟩
    · rcases hdual with h1 | h2 <;> omega
  clear hnot_eq
  by_cases hnf : n1c = 1 ∧ (a1 - f1_0) % 2 = 1 ∧ (a2 - f2_0) % 2 = 1 ∧ (a3 - f3) % 2 = 1
  · have hK3 : 3 ≤ K := by
      by_contra hlt; have hK_2 : K = 2 := by clear hspec1 hdual hf3; omega
      exact hspec1 ⟨hK_2, hnf.1, by clear hspec1 hdual hf3; omega, by clear hspec1 hdual hf3; omega, by clear hspec1 hdual hf3; omega⟩
    clear hspec1 hf3
    have hf1_lt : f1_0 < a1 := by rcases hf3_p.2.2 with hK | ha3 <;> omega
    have hf1_ltK : f1_0 < K := by rcases hf3_p.2.2 with hK | ha3 <;> omega
    clear hdual
    refine ⟨f1_0 + 1, f2_0 - 1, f3, True,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, hf3_p.1, hf3_p.2.1⟩,
      by omega, by omega, hf3_p.2.2, by omega, ?_, by omega, ?_, ?_⟩
    · by_cases h2k : 2 * (K - (f2_0 - 1)) ≤ K - 2
      · exact Or.inl h2k
      · by_cases hKo : K % 2 = 1
        · exact Or.inr (Or.inl ⟨trivial, hKo, by omega⟩)
        · exact Or.inr (Or.inr ⟨trivial, by omega, by omega⟩)
    · by_cases hle : a2 - (f2_0 - 1) ≤ (a1 - (f1_0 + 1)) + (a3 - f3)
      · exact Or.inl hle
      · exact Or.inr ⟨trivial, by omega⟩
    · intro _
      exact ⟨hnf.1, hK3, by omega, by omega, by omega, fun hKe h2k => ⟨by omega, by rcases hf3_p.2.2 with hK | ha3 <;> omega⟩⟩
  · clear hspec1 hdual hf3
    have hpar : (a1 - f1_0) % 2 + (a2 - f2_0) % 2 + (a3 - f3) % 2 ≤ n1c := by
      by_cases hn2 : 2 ≤ n1c
      · by_cases hn3 : 3 ≤ n1c <;> omega
      · omega
    clear hnf
    refine ⟨f1_0, f2_0, f3, False,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, hf3_p.1, hf3_p.2.1⟩,
      h12_sum, hpar, hf3_p.2.2, by omega, Or.inl (by omega), hs0_bal, Or.inl hs_bal, fun h => False.elim h⟩

private lemma branch3b_caseB_main {d a1 a2 a3 f1 f2 f3 K n1b n1c W1 W2 RW w0 w1 : ℕ}
    {a b c : Multiset ℕ} {wb : List ℕ} {nf : Prop}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3})
    (hb_eq : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hcsplit : c = Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1)
    (hd_c : 2 * (K + n1b + 1) + n1c = d)
    (hK2 : 2 ≤ K) (hn1c_pos : 1 ≤ n1c) (hRW2 : 2 ≤ n1b + n1c)
    (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hwb_len : wb.length = K - 2) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W2)
    (hex_tot : (W1 - 3) + (W2 - 3) + exL wb = n1b + n1c)
    (hf1_b : 2 ≤ f1 ∧ f1 ≤ a1 ∧ f1 ≤ K) (hf2_b : 2 ≤ f2 ∧ f2 ≤ a2 ∧ f2 ≤ K) (hf3_b : 2 ≤ f3 ∧ f3 ≤ a3 ∧ f3 ≤ K)
    (hf_sum : f1 + f2 + f3 = 2 * K + 2)
    (hodd : (a1 - f1) % 2 + (a2 - f2) % 2 + (a3 - f3) % 2 ≤ n1c)
    (hz : f3 = K ∨ f3 = a3)
    (hs0_le : a1 - f1 ≤ (a2 - f2) + (a3 - f3))
    (hs1_le : a2 - f2 ≤ (a1 - f1) + (a3 - f3) ∨ (nf ∧ a2 - f2 = (a1 - f1) + (a3 - f3) + 1))
    (hnf_props : nf → n1c = 1 ∧ 3 ≤ K ∧ (a1 - f1) % 2 = 0 ∧ (a2 - f2) % 2 = 0 ∧ (a3 - f3) % 2 = 1 ∧
      (K % 2 = 0 → 2 * (K - f2) = K → f1 = f2 + 2 ∧ f3 = K))
    (hRW : RW = n1b + n1c)
    (hw0_def : w0 = exL ((wb.drop (K - f3)).drop (K - f2)))
    (hw1_def : w1 = exL ((wb.drop (K - f3)).drop (K - f1)))
    (hw0_bound : 2 * w0 ≤ RW + 1)
    (hw1_case : 2 * w1 ≤ RW ∨ (nf ∧ 2 * w1 ≤ RW + 1) ∨
      (nf ∧ K % 2 = 0 ∧ 2 * (K - f2) = K ∧ 2 * w1 = RW + 2 ∧ K - 2 ≤ RW))
    (hcrit : ¬ (nf ∧ K % 2 = 0 ∧ 2 * (K - f2) = K ∧ 2 * w1 = RW + 2 ∧ K - 2 ≤ RW ∧
      (a2 - f2) = (a1 - f1) + (a3 - f3) + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hs_sum_b : (a1 - f1) + (a2 - f2) + (a3 - f3) = 2 * n1b + n1c :=
    (by intros; omega : ∀ a1 a2 a3 f1 f2 f3 K nb nc d, f1 ≤ a1 → f2 ≤ a2 → f3 ≤ a3 →
      a1 + a2 + a3 = d → 2 * (K + nb + 1) + nc = d → f1 + f2 + f3 = 2 * K + 2 →
      (a1 - f1) + (a2 - f2) + (a3 - f3) = 2 * nb + nc)
      a1 a2 a3 f1 f2 f3 K n1b n1c d hf1_b.2.1 hf2_b.2.1 hf3_b.2.1 hsum hd_c hf_sum
  have hRW2' : 2 ≤ RW := hRW ▸ hRW2
  have h0_ok : ((a1 - f1) + 1) / 2 + w0 ≤ n1b + n1c := by
    have : ∀ (s0 s1 s2 w0 nb nc rw : ℕ), rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
        s0 ≤ s1 + s2 → 2 * w0 ≤ rw + 1 → 1 ≤ nc → (s0 + 1) / 2 + w0 ≤ rw := by intros; omega
    rw [← hRW]; exact this (a1 - f1) (a2 - f2) (a3 - f3) w0 n1b n1c RW hRW hs_sum_b hs0_le hw0_bound hn1c_pos
  have hw0_s : w0 ≤ (a2 - f2) + (a3 - f3) := by
    have : ∀ (s0 s1 s2 w0 nb nc rw : ℕ), rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
        s0 ≤ s1 + s2 → 2 * w0 ≤ rw + 1 → 1 ≤ nc → 2 ≤ rw → w0 ≤ s1 + s2 := by intros; omega
    exact this (a1 - f1) (a2 - f2) (a3 - f3) w0 n1b n1c RW hRW hs_sum_b hs0_le hw0_bound hn1c_pos hRW2'
  have h1_ok : ((a2 - f2) + 1) / 2 + w1 ≤ n1b + n1c := by
    rw [← hRW]
    rcases hw1_case with h2w | ⟨hnf, h2w1⟩ | ⟨hnf, hKeven, h2k1, h2w1_2, hKRW⟩
    · rcases hs1_le with h1l | ⟨hnf', h1e⟩
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 ≤ s0 + s2 → 2 * w1 ≤ rw → 1 ≤ nc → (s1 + 1) / 2 + w1 ≤ rw)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1l h2w hn1c_pos
      · rcases hnf_props hnf' with ⟨hn1c1, _, _, he1, _, _⟩
        exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 = s0 + s2 + 1 → 2 * w1 ≤ rw → nc = 1 → s1 % 2 = 0 → (s1 + 1) / 2 + w1 ≤ rw)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1e h2w hn1c1 he1
    · rcases hnf_props hnf with ⟨hn1c1, _, _, he1, _, _⟩
      rcases hs1_le with h1l | ⟨_, h1e⟩
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 ≤ s0 + s2 → 2 * w1 ≤ rw + 1 → nc = 1 → (s1 + 1) / 2 + w1 ≤ rw)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1l h2w1 hn1c1
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 = s0 + s2 + 1 → 2 * w1 ≤ rw + 1 → nc = 1 → s1 % 2 = 0 → (s1 + 1) / 2 + w1 ≤ rw)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1e h2w1 hn1c1 he1
    · rcases hnf_props hnf with ⟨hn1c1, _, _, he1, _, _⟩
      rcases hs1_le with h1l | ⟨_, h1e⟩
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 ≤ s0 + s2 → 2 * w1 = rw + 2 → nc = 1 → s1 % 2 = 0 → (s1 + 1) / 2 + w1 ≤ rw)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1l h2w1_2 hn1c1 he1
      · exact absurd ⟨hnf, hKeven, h2k1, h2w1_2, hKRW, h1e⟩ hcrit
  have hw1_s : w1 ≤ (a1 - f1) + (a3 - f3) := by
    rcases hw1_case with h2w | ⟨hnf, h2w1⟩ | ⟨hnf, hKeven, h2k1, h2w1_2, hKRW⟩
    · rcases hs1_le with h1l | ⟨hnf', h1e⟩
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 ≤ s0 + s2 → 2 * w1 ≤ rw → 1 ≤ nc → w1 ≤ s0 + s2)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1l h2w hn1c_pos
      · rcases hnf_props hnf' with ⟨hn1c1, _, _, _, _, _⟩
        exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 = s0 + s2 + 1 → 2 * w1 ≤ rw → nc = 1 → 2 ≤ rw → w1 ≤ s0 + s2)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1e h2w hn1c1 hRW2'
    · rcases hnf_props hnf with ⟨hn1c1, _, _, _, _, _⟩
      rcases hs1_le with h1l | ⟨_, h1e⟩
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 ≤ s0 + s2 → 2 * w1 ≤ rw + 1 → nc = 1 → 2 ≤ rw → w1 ≤ s0 + s2)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1l h2w1 hn1c1 hRW2'
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 = s0 + s2 + 1 → 2 * w1 ≤ rw + 1 → nc = 1 → 2 ≤ rw → w1 ≤ s0 + s2)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1e h2w1 hn1c1 hRW2'
    · rcases hnf_props hnf with ⟨hn1c1, _, _, he1, _, _⟩
      rcases hs1_le with h1l | ⟨_, h1e⟩
      · exact (by intros; omega : ∀ s0 s1 s2 w1 nb nc rw, rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 ≤ s0 + s2 → 2 * w1 = rw + 2 → nc = 1 → s1 % 2 = 0 → 2 ≤ rw → w1 ≤ s0 + s2)
            (a1 - f1) (a2 - f2) (a3 - f3) w1 n1b n1c RW hRW hs_sum_b h1l h2w1_2 hn1c1 he1 hRW2'
      · exact absurd ⟨hnf, hKeven, h2k1, h2w1_2, hKRW, h1e⟩ hcrit
  exact branch3b_thetaSame_exec (f1 := f1) (f2 := f2) (f3 := f3)
    ha_eq hb_eq hcsplit hsum hd_c hK2 hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot
    hf1_b.1 hf2_b.1 hf3_b.1 ⟨hf1_b.2.1, hf1_b.2.2⟩ ⟨hf2_b.2.1, hf2_b.2.2⟩ ⟨hf3_b.2.1, hf3_b.2.2⟩
    hf_sum hodd hz
    (by rw [← hw0_def]; exact h0_ok)
    (by rw [← hw1_def]; exact h1_ok)
    (by rw [← hw0_def]; exact hw0_s)
    (by rw [← hw1_def]; exact hw1_s)

private lemma branch3b_caseB {d a1 a2 a3 K n1b n1c W1 W2 : ℕ} {a b c : Multiset ℕ} {wb : List ℕ}
    (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1))
    (hcsplit : c = Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1)
    (hd_c : 2 * (K + n1b + 1) + n1c = d)
    (hK2 : 2 ≤ K) (hKle : K ≤ a1 + a2 - 2) (hn1c_pos : 1 ≤ n1c) (hRW2 : 2 ≤ n1b + n1c)
    (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hwb_len : wb.length = K - 2) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W2)
    (hex_tot : (W1 - 3) + (W2 - 3) + exL wb = n1b + n1c)
    (hbg_avg : ∀ (j : ℕ), j ≤ K - 2 → K * exL (wb.drop (K - 2 - j)) ≤ j * (n1b + n1c + 2))
    (hwb_avg2 : ∀ (j : ℕ), j ≤ K - 2 → (K - 2) * exL (wb.drop (K - 2 - j)) ≤ j * (n1b + n1c))
    (hspec1 : ¬ (K = 2 ∧ n1c = 1 ∧ a1 % 2 = 1 ∧ a2 % 2 = 1 ∧ a3 % 2 = 1))
    (h2a1 : K + 3 ≤ 2 * a1) (hdual : K ≤ a1 ∨ K + a2 < a1 + a3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsum_eq : a1 + a2 + a3 = 2 * (K + n1b + 1) + n1c := by omega
  have hnot_eq : ¬ (a1 = K ∧ a2 = K ∧ a3 = K) := by
    rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at hgcd_a; simp at hgcd_a; omega
  rcases branch3b_caseB_pick ha1 h12 h23 hK2 hKle hn1c_pos hRW2 hsum_eq hspec1 hnot_eq h2a1 hdual with
    ⟨f1, f2, f3, nf, hf1_b, hf2_b, hf3_b, hf_sum, hodd, hz, h2k0, h2k1_or, hs0_le, hs1_le, hnf_props⟩
  obtain ⟨RW, hRW⟩ : ∃ v, v = n1b + n1c := ⟨_, rfl⟩
  obtain ⟨w0, hw0_def⟩ : ∃ v, v = exL ((wb.drop (K - f3)).drop (K - f2)) := ⟨_, rfl⟩
  obtain ⟨w1, hw1_def⟩ : ∃ v, v = exL ((wb.drop (K - f3)).drop (K - f1)) := ⟨_, rfl⟩
  have hw0_drop : w0 = exL (wb.drop (K - 2 - (K - f1))) := by
    have heq : (K - f3) + (K - f2) = K - 2 - (K - f1) :=
      (by intros; omega : ∀ f1 f2 f3 K, 2 ≤ f1 → f1 ≤ K → f2 ≤ K → f3 ≤ K → f1 + f2 + f3 = 2 * K + 2 →
        (K - f3) + (K - f2) = K - 2 - (K - f1)) f1 f2 f3 K hf1_b.1 hf1_b.2.2 hf2_b.2.2 hf3_b.2.2 hf_sum
    rw [hw0_def, List.drop_drop, heq]
  have hw1_drop : w1 = exL (wb.drop (K - 2 - (K - f2))) := by
    have heq : (K - f3) + (K - f1) = K - 2 - (K - f2) :=
      (by intros; omega : ∀ f1 f2 f3 K, 2 ≤ f2 → f1 ≤ K → f2 ≤ K → f3 ≤ K → f1 + f2 + f3 = 2 * K + 2 →
        (K - f3) + (K - f1) = K - 2 - (K - f2)) f1 f2 f3 K hf2_b.1 hf1_b.2.2 hf2_b.2.2 hf3_b.2.2 hf_sum
    rw [hw1_def, List.drop_drop, heq]
  have hw0_bound : 2 * w0 ≤ RW + 1 := by
    have h1 := hbg_avg (K - f1)
      ((by intros; omega : ∀ f K, 2 ≤ f → f ≤ K → K - f ≤ K - 2) f1 K hf1_b.1 hf1_b.2.2)
    rw [← hw0_drop, ← hRW] at h1
    exact mul2_le_succ_of_mul_le (Nat.lt_of_lt_of_le (by decide) hK2) h1 h2k0
  have hw1_avg : K * w1 ≤ (K - f2) * (RW + 2) := by
    have h1 := hbg_avg (K - f2)
      ((by intros; omega : ∀ f K, 2 ≤ f → f ≤ K → K - f ≤ K - 2) f2 K hf2_b.1 hf2_b.2.2)
    rw [← hw1_drop, ← hRW] at h1; exact h1
  have hKf2_le : K - f2 ≤ K - 2 :=
    (by intros; omega : ∀ f K, 2 ≤ f → f ≤ K → K - f ≤ K - 2) f2 K hf2_b.1 hf2_b.2.2
  have hKpos : 0 < K := Nat.lt_of_lt_of_le (by decide) hK2
  have hw1_case : 2 * w1 ≤ RW ∨ (nf ∧ 2 * w1 ≤ RW + 1) ∨
      (nf ∧ K % 2 = 0 ∧ 2 * (K - f2) = K ∧ 2 * w1 = RW + 2 ∧ K - 2 ≤ RW) := by
    rcases h2k1_or with h2k1 | ⟨hnf, _, h2k1⟩ | ⟨hnf, hKeven, h2k1⟩
    · left
      by_cases hK2' : K = 2
      · rw [hw1_drop, List.drop_eq_nil_of_le (by rw [hwb_len, hK2']; exact Nat.zero_le _)]; simp [exL]
      · have h1 := hwb_avg2 (K - f2) hKf2_le
        rw [← hw1_drop, ← hRW] at h1
        have hK2pos : 0 < K - 2 := (by intros; omega : ∀ k, 2 ≤ k → k ≠ 2 → 0 < k - 2) K hK2 hK2'
        exact mul2_le_of_mul_le hK2pos h1 h2k1
    · exact Or.inr (Or.inl ⟨hnf, mul2_le_succ_of_mul_le hKpos hw1_avg h2k1⟩)
    · have h2w1_le : 2 * w1 ≤ RW + 2 := by
        have hmul : K * (2 * w1) ≤ K * (RW + 2) := by
          calc K * (2 * w1) = 2 * (K * w1) := by ring
            _ ≤ 2 * ((K - f2) * (RW + 2)) := Nat.mul_le_mul_left 2 hw1_avg
            _ = (2 * (K - f2)) * (RW + 2) := by ring
            _ = K * (RW + 2) := by rw [h2k1]
        exact Nat.le_of_mul_le_mul_left hmul hKpos
      by_cases h2w1_1 : 2 * w1 ≤ RW + 1
      · exact Or.inr (Or.inl ⟨hnf, h2w1_1⟩)
      · have h2w1_2 : 2 * w1 = RW + 2 := (by intros; omega : ∀ w r, 2 * w ≤ r + 2 → ¬ 2 * w ≤ r + 1 → 2 * w = r + 2) w1 RW h2w1_le h2w1_1
        have hwb1 := hwb_avg2 (K - f2) hKf2_le
        rw [← hw1_drop, ← hRW] at hwb1
        have hKRW : K - 2 ≤ RW := by
          have h1 : (K - 2) * (RW + 2) ≤ K * RW := by
            calc (K - 2) * (RW + 2) = (K - 2) * (2 * w1) := by rw [h2w1_2]
              _ = 2 * ((K - 2) * w1) := by ring
              _ ≤ 2 * ((K - f2) * RW) := Nat.mul_le_mul_left 2 hwb1
              _ = (2 * (K - f2)) * RW := by ring
              _ = K * RW := by rw [h2k1]
          have hK2' : K = (K - 2) + 2 := (Nat.sub_add_cancel hK2).symm
          rw [hK2'] at h1
          have h2 : (K - 2) * RW + 2 * (K - 2) ≤ (K - 2) * RW + 2 * RW := by
            calc (K - 2) * RW + 2 * (K - 2) = (K - 2) * (RW + 2) := by ring
              _ ≤ ((K - 2) + 2) * RW := h1
              _ = (K - 2) * RW + 2 * RW := by ring
          exact (by intros; omega : ∀ a b, a * b + 2 * a ≤ a * b + 2 * b → a ≤ b) (K - 2) RW h2
        exact Or.inr (Or.inr ⟨hnf, hKeven, h2k1, h2w1_2, hKRW⟩)
  by_cases hcrit : nf ∧ K % 2 = 0 ∧ 2 * (K - f2) = K ∧ 2 * w1 = RW + 2 ∧ K - 2 ≤ RW ∧
      (a2 - f2) = (a1 - f1) + (a3 - f3) + 1
  · rcases hcrit with ⟨hnf, hKeven, h2k1, h2w1_2, hKRW, h1e⟩
    rcases hnf_props hnf with ⟨hn1c1, hK3, he0, he1, ho2, hpair⟩
    rcases hpair hKeven h2k1 with ⟨hf12_eq, hf3_eq⟩
    by_cases h1lt2 : a1 < a2
    · have h0_sw : ((a2 - f1) + 1) / 2 + w0 ≤ n1b + n1c := by
        have : ∀ (s0 s1 s2 w0 nb nc rw : ℕ), rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s0 ≤ s1 + s2 → 2 * w0 ≤ rw + 1 → nc = 1 → (s0 + 1) / 2 + w0 ≤ rw := by intros; omega
        rw [← hRW]
        exact this (a2 - f1) (a1 - f2) (a3 - f3) w0 n1b n1c RW hRW (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega)
          (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega) hw0_bound hn1c1
      have h1_sw : ((a1 - f2) + 1) / 2 + w1 ≤ n1b + n1c := by
        have : ∀ (s0 s1 s2 w1 nb nc rw : ℕ), rw = nb + nc → s0 + s1 + s2 = 2 * nb + nc →
            s1 + 2 ≤ s0 + s2 → 2 * w1 = rw + 2 → nc = 1 → s1 % 2 = 0 → (s1 + 1) / 2 + w1 ≤ rw := by intros; omega
        rw [← hRW]
        exact this (a2 - f1) (a1 - f2) (a3 - f3) w1 n1b n1c RW hRW
          (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega)
          (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega)
          h2w1_2 hn1c1 (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega)
      have hw0_sw : w0 ≤ (a1 - f2) + (a3 - f3) := by
        clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega
      have hw1_sw : w1 ≤ (a2 - f1) + (a3 - f3) := by
        clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hodd; omega
      exact branch3b_thetaSame_exec (a1 := a2) (a2 := a1) (a3 := a3) (f1 := f1) (f2 := f2) (f3 := f3)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
        hb_eq hcsplit (by omega) hd_c hK2 hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot
        hf1_b.1 hf2_b.1 hf3_b.1 ⟨by omega, hf1_b.2.2⟩ ⟨by omega, hf2_b.2.2⟩ ⟨hf3_b.2.1, hf3_b.2.2⟩
        hf_sum (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual; omega) hz
        (by rw [← hw0_def]; exact h0_sw)
        (by rw [← hw1_def]; exact h1_sw)
        (by rw [← hw0_def]; exact hw0_sw)
        (by rw [← hw1_def]; exact hw1_sw)
    · have h1eq2 : a1 = a2 := by omega
      have ha3_eq : a3 = K + 1 := by omega
      have ha1_ne : a1 ≠ K + 1 := by
        intro h
        have h2e : a2 = K + 1 := by omega
        rw [h, h2e, ha3_eq] at hgcd_a; simp at hgcd_a; omega
      have hK4_all : K = 4 ∧ a1 = 4 ∧ a2 = 4 ∧ a3 = 5 ∧ RW = 2 := by
        clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hw0_def hw1_def hw0_drop hw1_drop hw1_avg hw1_case h2k1_or hs1_le hnf_props hspec1 hdual hgcd_a; omega
      rcases hK4_all with ⟨hK4, ha1_4, ha2_4, ha3_5, hRW_2⟩
      have hdrop1 : exL ((wb.drop (K - 4)).drop (K - 3)) ≤ 1 := by
        rw [hK4]; simp only [Nat.sub_self, List.drop_zero]
        have h1 := hwb_avg2 1 (by omega)
        rw [hK4, ← hRW, hRW_2] at h1; norm_num at h1 ⊢; omega
      have hpar4 : (a2 - 3) % 2 + (a3 - 3) % 2 + (a1 - 4) % 2 ≤ n1c := by rw [ha1_4, ha2_4, ha3_5]; omega
      have h0_4 : ((a2 - 3) + 1) / 2 + exL ((wb.drop (K - 4)).drop (K - 3)) ≤ n1b + n1c := by rw [ha2_4, ← hRW, hRW_2]; omega
      have h1_4 : ((a3 - 3) + 1) / 2 + exL ((wb.drop (K - 4)).drop (K - 3)) ≤ n1b + n1c := by rw [ha3_5, ← hRW, hRW_2]; omega
      have hw0_4 : exL ((wb.drop (K - 4)).drop (K - 3)) ≤ (a3 - 3) + (a1 - 4) := by rw [ha1_4, ha3_5]; omega
      have hw1_4 : exL ((wb.drop (K - 4)).drop (K - 3)) ≤ (a2 - 3) + (a1 - 4) := by rw [ha1_4, ha2_4]; omega
      exact branch3b_thetaSame_exec (a1 := a2) (a2 := a3) (a3 := a1) (f1 := 3) (f2 := 3) (f3 := 4)
        (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
        hb_eq hcsplit (by rw [← hsum]; omega) hd_c hK2 hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot
        (by decide) (by decide) (by decide) ⟨by rw [ha2_4]; decide, by rw [hK4]; decide⟩
        ⟨by rw [ha3_5]; decide, by rw [hK4]; decide⟩ ⟨by rw [ha1_4], by rw [hK4]⟩
        (by rw [hK4]) hpar4 (Or.inr ha1_4.symm) h0_4 h1_4 hw0_4 hw1_4
  · exact branch3b_caseB_main ha1 h12 h23 hsum ha_eq hb_eq hcsplit hd_c hK2 hn1c_pos hRW2
      hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot hf1_b hf2_b hf3_b hf_sum hodd hz
      hs0_le hs1_le hnf_props hRW hw0_def hw1_def hw0_bound hw1_case hcrit

private lemma branch3b_h2 {d a1 a2 a3 : ℕ} {a b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (ha1 : 2 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (hsum : a1 + a2 + a3 = d)
    (ha_eq : a = {a1, a2, a3}) (hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1)
    (hb : Branch d b) (hc : Branch d c) (hcard : b.card + c.card = d - 1)
    (h1bc : 1 ∈ b ∨ 1 ∈ c) (hk : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (hK2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hKle : (b.filter (2 ≤ ·)).card ≤ a1 + a2 - 2)
    (hc_le2 : ∀ y ∈ c, y ≤ 2)
    {W1 W2 : ℕ} {wb : List ℕ}
    (hW1 : 3 ≤ W1) (hW2 : 3 ≤ W2) (hW12 : W2 ≤ W1)
    (hwb_len : wb.length = (b.filter (2 ≤ ·)).card - 2) (hwb_pw : wb.Pairwise (· ≥ ·))
    (hwb_ge2 : ∀ x ∈ wb, 2 ≤ x) (hwb_le : ∀ x ∈ wb, x ≤ W2)
    (hb_eq : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate (b.count 1) 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf := branch_ge2_facts hb hc hcard h1bc hk
  set K := (b.filter (2 ≤ ·)).card
  set k2c := (c.filter (2 ≤ ·)).card
  set n1b := b.count 1
  set n1c := c.count 1
  rcases hf with ⟨hbcard, hccard, hn1, h2K, _, _⟩
  have hn1c_pos : 1 ≤ n1c := by
    have hne := exists_ne_of_gcd_one hc.2.2.2 (by intro h0; rw [h0] at hccard; simp at hccard; omega) (k := 2) le_rfl
    rcases hne with ⟨y, hyc, hyne⟩
    have := hc.1 y hyc; have := hc_le2 y hyc
    have : y = 1 := by omega
    subst this; exact Multiset.count_pos.mpr hyc
  have hc_ex0 : excess c = 0 := by
    simp only [excess, Multiset.sum_eq_zero_iff, Multiset.mem_map]
    rintro _ ⟨y, hy, rfl⟩; have := hc_le2 y hy; omega
  have hc_id := excess_identity c hc.1
  have hk2c_eq : k2c = K + n1b + 1 := by have := hc.2.1; omega
  have hcsplit : c = Multiset.replicate (K + n1b + 1) 2 + Multiset.replicate n1c 1 := by
    have h1 := multiset_filter_ge2_split c hc.1
    have h2 : c.filter (2 ≤ ·) = Multiset.replicate k2c 2 := by
      rw [Multiset.eq_replicate]
      refine ⟨rfl, fun y hy => ?_⟩
      have := (Multiset.mem_filter.mp hy).2; have := hc_le2 y (Multiset.mem_filter.mp hy).1; omega
    rw [h2, hk2c_eq] at h1; exact h1
  have hd_c : 2 * (K + n1b + 1) + n1c = d := by
    have := congrArg Multiset.sum hcsplit; rw [hc.2.1] at this; simp at this; omega
  have hex_tot : (W1 - 3) + (W2 - 3) + exL wb = n1b + n1c := by
    have hbs := congrArg Multiset.sum hb_eq
    rw [hb.2.1] at hbs; simp at hbs
    have hwb_s := exL_sum_add wb hwb_ge2; rw [hwb_len] at hwb_s; omega
  let RW := n1b + n1c
  have hbg_avg : ∀ (j : ℕ), j ≤ K - 2 → K * exL (wb.drop (K - 2 - j)) ≤ j * (RW + 2) := by
    intro j hj
    let bg_all := W1 :: W2 :: wb
    have hpw_all : bg_all.Pairwise (· ≥ ·) :=
      List.pairwise_cons.mpr ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxw
        · exact hW12
        · exact le_trans (hwb_le x hxw) hW12,
        List.pairwise_cons.mpr ⟨hwb_le, hwb_pw⟩⟩
    have hlen_all : bg_all.length = K := by simp [bg_all, hwb_len]; omega
    have hex_all : exL bg_all = RW + 2 := by
      change (W1 - 2) + ((W2 - 2) + exL wb) = RW + 2; omega
    have h1 := exL_drop_avg hpw_all (k := j) (by omega)
    have hdrop_eq : bg_all.drop (bg_all.length - j) = wb.drop (K - 2 - j) := by
      have : bg_all.length - j = (K - 2 - j) + 2 := by omega
      rw [this]; simp [bg_all, List.drop_succ_cons]
    rw [hdrop_eq, hlen_all, hex_all] at h1; exact h1
  by_cases hspec1 : K = 2 ∧ n1c = 1 ∧ a1 % 2 = 1 ∧ a2 % 2 = 1 ∧ a3 % 2 = 1
  · rcases hspec1 with ⟨hK_2, hn1c_1, ho1, ho2, ho3⟩
    have hwb_nil : wb = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hex_wb0 : exL wb = 0 := by rw [hwb_nil]; simp [exL]
    rw [hwb_nil] at hb_eq
    rw [hK_2, hn1c_1] at hcsplit hd_c
    exact branch3b_spec1 ha1 h12 h23 hsum ha_eq hgcd_a hW1 hW2 hW12
      (by simpa using hb_eq) hcsplit hd_c (by omega) ho1 ho2 ho3
  · by_cases hRW1 : RW = 1
    · have hn1b0 : n1b = 0 := by omega
      have hn1c1 : n1c = 1 := by omega
      have hK3 : 3 ≤ K := by omega
      by_cases ha3_gt : K < a3
      · have ha3_eq : a3 = K + 1 := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have h12_eq : a1 + a2 = K + 2 := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have hex_wb_le1 : exL wb ≤ 1 := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have hd_a2 : exL ((wb.drop (K - K)).drop (K - a2)) ≤ 1 := by
          rw [Nat.sub_self K, List.drop_zero]
          have h := exL_append (wb.take (K - a2)) (wb.drop (K - a2)); rw [List.take_append_drop] at h; omega
        have hd_a1 : exL ((wb.drop (K - K)).drop (K - a1)) ≤ 1 := by
          rw [Nat.sub_self K, List.drop_zero]
          have h := exL_append (wb.take (K - a1)) (wb.drop (K - a1)); rw [List.take_append_drop] at h; omega
        have h2a2 : 2 ≤ a2 := le_trans ha1 h12
        have h2K' : 2 ≤ K := hK2
        have ha1K : a1 ≤ K := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have ha2K : a2 ≤ K := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have hKa3 : K ≤ a3 := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have hpar_r1 : (a1 - a1) % 2 + (a2 - a2) % 2 + (a3 - K) % 2 ≤ n1c := by rw [ha3_eq, hn1c1]; simp
        exact branch3b_thetaSame_exec (f1 := a1) (f2 := a2) (f3 := K)
          ha_eq hb_eq hcsplit hsum hd_c hK2 hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot
          ha1 h2a2 h2K' ⟨le_rfl, ha1K⟩ ⟨le_rfl, ha2K⟩ ⟨hKa3, le_rfl⟩
          (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega) hpar_r1 (Or.inl rfl)
          (by rw [Nat.sub_self a1, hn1b0, hn1c1]; change 0 + _ ≤ 1; rw [Nat.zero_add]; exact hd_a2)
          (by rw [Nat.sub_self a2, hn1b0, hn1c1]; change 0 + _ ≤ 1; rw [Nat.zero_add]; exact hd_a1)
          (by rw [Nat.sub_self a2, ha3_eq]; simp only [zero_add, Nat.add_sub_cancel_left]; exact hd_a2)
          (by rw [Nat.sub_self a1, ha3_eq]; simp only [zero_add, Nat.add_sub_cancel_left]; exact hd_a1)
      · have ha3_4 : 4 ≤ a3 := by
          by_contra h3
          have : a1 = 3 ∧ a2 = 3 ∧ a3 = 3 := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
          rw [this.1, this.2.1, this.2.2] at hgcd_a; simp at hgcd_a
        have hex_wb_le1 : exL wb ≤ 1 := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
        have hdrop_zero : exL ((wb.drop (K - a1)).drop (K - a2)) = 0 := by
          rw [List.drop_drop]
          have hpos_m : 1 ≤ (K - a1) + (K - a2) := by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega
          by_contra hne
          have hge1 : 1 ≤ exL (wb.drop ((K - a1) + (K - a2))) := by omega
          have havg := exL_take_drop_avg hwb_pw ((K - a1) + (K - a2))
          have htake_l : (wb.take ((K - a1) + (K - a2))).length = (K - a1) + (K - a2) :=
            List.length_take_of_le (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a havg; omega)
          have hdrop_l : (wb.drop ((K - a1) + (K - a2))).length = K - 2 - ((K - a1) + (K - a2)) := by
            rw [List.length_drop, hwb_len]
          have htot : exL (wb.take ((K - a1) + (K - a2))) + exL (wb.drop ((K - a1) + (K - a2))) = exL wb := by
            rw [← exL_append, List.take_append_drop]
          have : 1 ≤ exL (wb.take ((K - a1) + (K - a2))) := by
            rw [htake_l, hdrop_l] at havg
            by_contra h0; push Not at h0
            have h0' : exL (wb.take ((K - a1) + (K - a2))) = 0 := by omega
            rw [h0'] at havg; simp at havg
            clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a htot; omega
          omega
        have hd_le1 : exL ((wb.drop (K - a1)).drop (K - (a3 - 1))) ≤ 1 := by
          have h := exL_append ((wb.drop (K - a1)).take (K - (a3 - 1))) ((wb.drop (K - a1)).drop (K - (a3 - 1)))
          rw [List.take_append_drop] at h
          have h2 := exL_append (wb.take (K - a1)) (wb.drop (K - a1))
          rw [List.take_append_drop] at h2; omega
        have ha3_sub1 : a3 - (a3 - 1) = 1 := by omega
        have hpar_r2 : (a3 - (a3 - 1)) % 2 + (a2 - a2) % 2 + (a1 - a1) % 2 ≤ n1c := by
          rw [ha3_sub1, Nat.sub_self a2, Nat.sub_self a1, hn1c1]
        exact branch3b_thetaSame_exec (a1 := a3) (a2 := a2) (a3 := a1) (f1 := a3 - 1) (f2 := a2) (f3 := a1)
          (by rw [ha_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
          hb_eq hcsplit (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega) hd_c hK2 hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot
          (by omega) (le_trans ha1 h12) ha1
          ⟨Nat.sub_le _ _, by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega⟩
          ⟨le_rfl, by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega⟩
          ⟨le_rfl, by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega⟩
          (by clear ha_eq hb_eq hcsplit hwb_pw hwb_ge2 hwb_le hbg_avg hb hc hgcd_a; omega) hpar_r2 (Or.inr rfl)
          (by rw [hdrop_zero, hn1b0, hn1c1, ha3_sub1])
          (by rw [Nat.sub_self a2, hn1b0, hn1c1]; change 0 + _ ≤ 1; rw [Nat.zero_add]; exact hd_le1)
          (by rw [hdrop_zero]; exact Nat.zero_le _)
          (by rw [Nat.sub_self a1, ha3_sub1, add_zero]; exact hd_le1)
    · have hRW2 : 2 ≤ RW := by omega
      have hwb_avg2 : ∀ (j : ℕ), j ≤ K - 2 → (K - 2) * exL (wb.drop (K - 2 - j)) ≤ j * RW := by
        intro j hj
        have h1 := exL_drop_avg hwb_pw (k := j) (by omega)
        rw [hwb_len] at h1
        have hle : exL wb ≤ RW := by omega
        exact h1.trans (Nat.mul_le_mul_left j hle)
      by_cases hbrA : 2 * a1 ≤ K + 2 ∨ (a1 < K ∧ a1 + a3 ≤ K + a2)
      · exact branch3b_caseA ha1 h12 h23 hsum ha_eq hb_eq hcsplit hd_c hK2 hKle hn1c_pos hRW2
          hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot hwb_avg2 hbrA
      · push Not at hbrA
        have hdual : K ≤ a1 ∨ K + a2 < a1 + a3 := by
          by_cases h1 : a1 < K
          · exact Or.inr (hbrA.2 h1)
          · exact Or.inl (Nat.le_of_not_lt h1)
        exact branch3b_caseB ha1 h12 h23 hsum ha_eq hgcd_a hb_eq hcsplit hd_c hK2 hKle hn1c_pos hRW2
          hW1 hW2 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hex_tot hbg_avg hwb_avg2 hspec1
          (by simpa [Nat.succ_eq_add_one, Nat.add_assoc] using Nat.succ_le_of_lt hbrA.1) hdual

private theorem h2_r1_h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d a1 a2 a3 hd8 ha1 h12 h23 hsum a b c ha hb hc ha_eq h1bc hb3 hc3 hcard hk hcase
  have hgcd_a : Nat.gcd a1 (Nat.gcd a2 a3) = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ha.2.2.2, Multiset.dvd_gcd]
    intro x hx
    rw [ha_eq] at hx; simp at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  by_cases hbr1 : a1 + a2 - 1 ≤ (b.filter (2 ≤ ·)).card
  · exact branch1_h2 hd8 ha1 h12 h23 hsum ha_eq hb hc hcard h1bc hk hbr1
  · by_cases hbr2 : (b.filter (2 ≤ ·)).card = 1
    · exact branch2_h2 hd8 ha1 h12 h23 hsum ha_eq hgcd_a hb hc hcard hc3 (by omega) h1bc hk hbr2
    · have hc_le2 : ∀ y ∈ c, y ≤ 2 := by rcases hcase with h | h | h; exact absurd h hbr1; exact absurd h hbr2; exact h
      have hf := branch_ge2_facts hb hc hcard h1bc hk
      set K := (b.filter (2 ≤ ·)).card
      set n1b := b.count 1
      rcases hf with ⟨hbcard, _, _, _, hK1, hMb_ex⟩
      have hK2 : 2 ≤ K := by omega
      have hKle : K ≤ a1 + a2 - 2 := by omega
      have hb_drop := toDesc_drop_eq_ones hb.1
      let bg := (toDesc b).take K
      have hbg_len : bg.length = K := List.length_take_of_le (by rw [toDesc_length]; omega)
      have hbg_pw : bg.Pairwise (· ≥ ·) := (toDesc_pairwise b).sublist (List.take_sublist _ _)
      have hbg_ge2 : ∀ x ∈ bg, 2 ≤ x := toDesc_take_ge2 le_rfl
      have hb_sp : b = (bg : Multiset ℕ) + Multiset.replicate n1b 1 := by
        have h1 : b = (bg : Multiset ℕ) + ((toDesc b).drop K : Multiset ℕ) := by
          rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
        rw [hb_drop.2] at h1; exact h1
      rcases List.exists_cons_of_ne_nil (l := bg) (by intro h; rw [h] at hbg_len; simp at hbg_len; omega) with ⟨W1, bg1, hbg_c1⟩
      rcases List.exists_cons_of_ne_nil (l := bg1) (by
        intro h; have := congrArg List.length hbg_c1; rw [hbg_len, h] at this; simp at this; omega) with ⟨W2, wb, hbg_c2⟩
      have hbg_full : bg = W1 :: W2 :: wb := by rw [hbg_c1, hbg_c2]
      have hW1_3 : 3 ≤ W1 := by
        rcases hMb_ex with ⟨x, hxb, hx3⟩
        have hx_in : x ∈ bg := by
          rw [hb_sp, Multiset.mem_add] at hxb
          rcases hxb with h | h
          · exact Multiset.mem_coe.mp h
          · exfalso; have := (Multiset.mem_replicate.mp h).2; omega
        have := list_head_ge_all (hbg_full ▸ hbg_pw) x (hbg_full ▸ hx_in)
        omega
      have hW2_ge2 : 2 ≤ W2 := hbg_ge2 W2 (by rw [hbg_full]; simp)
      have hW12 : W2 ≤ W1 := (List.pairwise_cons.mp (hbg_full ▸ hbg_pw)).1 W2 (by simp)
      have hwb_pw : wb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp (hbg_full ▸ hbg_pw)).2).2
      have hwb_le : ∀ x ∈ wb, x ≤ W2 := (List.pairwise_cons.mp (List.pairwise_cons.mp (hbg_full ▸ hbg_pw)).2).1
      have hwb_ge2 : ∀ x ∈ wb, 2 ≤ x := fun x hx => hbg_ge2 x (by rw [hbg_full]; simp [hx])
      have hwb_len : wb.length = K - 2 := by have := congrArg List.length hbg_full; rw [hbg_len] at this; simp at this; omega
      by_cases hW2_eq2 : W2 = 2
      · have hbg1_rep : W2 :: wb = List.replicate (K - 1) 2 := by
          rw [List.eq_replicate_iff]
          refine ⟨by simp [hwb_len]; omega, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxw
          · exact hW2_eq2
          · have := hwb_le x hxw; have := hwb_ge2 x hxw; omega
        have hb_eq3a : b = W1 ::ₘ Multiset.replicate (K - 1) 2 + Multiset.replicate n1b 1 := by
          rw [hb_sp, hbg_full, hbg1_rep]
          simp only [mcoe_cons, Multiset.coe_replicate]
        exact branch3a_h2 hd8 ha1 h12 h23 hsum ha_eq hgcd_a hb hc hcard h1bc hk hK2 hKle hc_le2 hb_eq3a
      · have hW2_3 : 3 ≤ W2 := by omega
        have hb_eq3b : b = W1 ::ₘ W2 ::ₘ ((wb : Multiset ℕ) + Multiset.replicate n1b 1) := by
          rw [hb_sp, hbg_full]
          simp only [mcoe_cons, mcons_eq_add]; abel
        exact branch3b_h2 hd8 ha1 h12 h23 hsum ha_eq hgcd_a hb hc hcard h1bc hk hK2 hKle hc_le2 hW1_3 hW2_3 hW12 hwb_len hwb_pw hwb_ge2 hwb_le hb_eq3b

end OMA.H2_aist_zieve_three_branch_points

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.H2_aist_zieve_three_branch_points.h2_r1_h1_main
