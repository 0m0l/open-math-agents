import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1

-- Proof of hypothesis H1 of reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H1.R1
-- Credit: @pokemonlover1234
--
-- Mathematical overview:
-- Proves H1 (d >= 8, a = {p, q, 1} with 2 <= p <= q and p + q = d - 1, 1 in b or 1 in c,
-- 3 <= b.card <= c.card, b.card + c.card = d - 1, c.card + 4 <= d) unconditionally for all d >= 8
-- (in fact without needing the non-Euclidean hypothesis) using three subdivided base cores
-- (Theta(1, 1, 2m-1), Figure-Eight F_{2m}, Dumbbell Even D(2, 2m, 2)), two face-preserving
-- forest constructors (grow_face for single-face outside forests and dual_grow for two-face
-- star-and-leaf forests), and an elementary greedy subset-sum lemma.

namespace OMA.H1_aist_zieve_three_branch_points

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

/-! ### Section 4: Two-Face Star-and-Leaf Constructor (`HasDualCore`, `dual_grow`) -/

private def HasDualCore (d p0 q0 : ℕ) (W_act B_act b_fixed c_fixed : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (fP fQ : Fin d) (wL bL : List (Fin d × Fin d)),
    x * y * z = 1 ∧ Transitive x y z ∧
    ¬ x.SameCycle fP fQ ∧ oL x fP = p0 ∧ oL x fQ = q0 ∧
    fullCycleType x = {p0, q0, 1} ∧
    wL.Pairwise (fun a b => ¬ y.SameCycle a.1 b.1) ∧
    (∀ p ∈ wL, y.SameCycle p.1 p.2 ∧ x.SameCycle fP (y p.1) ∧ x.SameCycle fQ (y p.2)) ∧
    (wL.map (fun p => oL y p.1) : Multiset ℕ) = W_act ∧
    fullCycleType y = W_act + b_fixed ∧
    bL.Pairwise (fun a b => ¬ z.SameCycle a.1 b.1) ∧
    (∀ p ∈ bL, z.SameCycle p.1 p.2 ∧ x.SameCycle fP (y p.1) ∧ x.SameCycle fQ (y p.2)) ∧
    (bL.map (fun p => oL z p.1) : Multiset ℕ) = B_act ∧
    fullCycleType z = B_act + c_fixed

private lemma dual_swap_PQ {d p0 q0 : ℕ} {W_act B_act b_fixed c_fixed : Multiset ℕ}
    (h : HasDualCore d p0 q0 W_act B_act b_fixed c_fixed) :
    HasDualCore d q0 p0 W_act B_act b_fixed c_fixed := by
  rcases h with ⟨x, y, z, fP, fQ, wL, bL, hxyz, htr, hne, hoP, hoQ, hfx,
    hwpw, hwf, hwmap, hfy, hbpw, hbf, hbmap, hfz⟩
  have hfx' : fullCycleType x = {q0, p0, 1} := by
    rw [hfx]; exact Multiset.cons_swap p0 q0 {1}
  refine ⟨x, y, z, fQ, fP, wL.map Prod.swap, bL.map Prod.swap, hxyz, htr,
    fun h => hne h.symm, hoQ, hoP, hfx',
    pairwise_map_swap hwpw (fun p hp => (hwf p hp).1), ?_, ?_, hfy,
    pairwise_map_swap hbpw (fun p hp => (hbf p hp).1), ?_, ?_, hfz⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwf a ha with ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have heq : List.map ((fun p => oL y p.1) ∘ Prod.swap) wL = wL.map (fun p => oL y p.1) := by
      apply List.map_congr_left
      intro a ha
      exact (oL_of_sameCycle (hwf a ha).1).symm
    rw [heq, hwmap]
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbf a ha with ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩
  · rw [List.map_map]
    have heq : List.map ((fun p => oL z p.1) ∘ Prod.swap) bL = bL.map (fun p => oL z p.1) := by
      apply List.map_congr_left
      intro a ha
      exact (oL_of_sameCycle (hbf a ha).1).symm
    rw [heq, hbmap]

private lemma dual_opB_P {d p0 q0 v : ℕ} {W_act B_rest b_fixed c_fixed : Multiset ℕ}
    (h : HasDualCore d p0 q0 W_act (v ::ₘ B_rest) b_fixed c_fixed) :
    HasDualCore (d + 1) (p0 + 1) q0 W_act ((v + 1) ::ₘ B_rest) (1 ::ₘ b_fixed) c_fixed := by
  rcases h with ⟨x, y, z, fP, fQ, wL, bL, hxyz, htr, hne, hoP, hoQ, hfx,
    hwpw, hwf, hwmap, hfy, hbpw, hbf, hbmap, hfz⟩
  have hbmem : v ∈ (bL.map (fun p => oL z p.1) : Multiset ℕ) := by rw [hbmap]; simp
  rw [Multiset.mem_coe, List.mem_map] at hbmem
  rcases hbmem with ⟨pr, hpr_mem, hpr_len⟩
  rcases lift_opB hxyz htr pr.1 with
    ⟨hmul, htr', hfx', hfy', hfz', _, _, hx_ij, hx_ne, hx_se, hface_e, _,
     hy_ij, hy_oL, _, hz_ij, hz_ne, hz_se⟩
  let x' := ext0 x * swap (y pr.1).succ (0 : Fin (d + 1))
  let y' := ext0 y
  let z' := swap pr.1.succ (0 : Fin (d + 1)) * ext0 z
  have huf : x.SameCycle fP (y pr.1) := (hbf pr hpr_mem).2.1
  have hofx : oL x (y pr.1) = p0 := by rw [← oL_of_sameCycle huf, hoP]
  have hoP' : oL x' fP.succ = p0 + 1 := by rw [hx_se fP huf.symm, hoP]
  have hoQ' : oL x' fQ.succ = q0 := by
    rw [hx_ne fQ (fun hsc => hne (huf.trans hsc)), hoQ]
  have hfx_eq : fullCycleType x' = {p0 + 1, q0, 1} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {p0} = ({p0 + 1, q0, 1} : Multiset ℕ) + {p0} := by
      calc fullCycleType x' + {p0} = {p0, q0, 1} + {p0 + 1} := hfx'
        _ = {p0 + 1, q0, 1} + {p0} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = W_act + (1 ::ₘ b_fixed) := by
    rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hfz_eq : fullCycleType z' = ((v + 1) ::ₘ B_rest) + c_fixed := by
    rw [hpr_len, hfz] at hfz'
    have h1 : fullCycleType z' + {v} = (((v + 1) ::ₘ B_rest) + c_fixed) + {v} := by
      calc fullCycleType z' + {v} = (v ::ₘ B_rest + c_fixed) + {v + 1} := hfz'
        _ = ((v + 1) ::ₘ B_rest + c_fixed) + {v} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hwmap' : ((wL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL y' p.1) : Multiset ℕ) =
      W_act := by
    rw [List.map_map]
    have : List.map ((fun p => oL y' p.1) ∘ fun p => (p.1.succ, p.2.succ)) wL =
        wL.map (fun p => oL y p.1) := by
      apply List.map_congr_left; intro p _; exact hy_oL p.1
    rw [this, hwmap]
  have hbmap' : ((bL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL z' p.1) : Multiset ℕ) =
      (v + 1) ::ₘ B_rest := by
    have hbpw1 : (bL.map Prod.fst).Pairwise (fun a b => ¬ z.SameCycle a b) :=
      List.Pairwise.map Prod.fst (fun _ _ h => h) hbpw
    have hmem1 : pr.1 ∈ bL.map Prod.fst := List.mem_map_of_mem hpr_mem
    have hupd := list_map_update_one hmem1 hbpw1 (f := oL z) (f' := fun e => oL z' e.succ)
      (hz_se pr.1 (SameCycle.refl z pr.1)) (fun e _ hne => hz_ne e hne)
    rw [List.map_map, List.map_map] at hupd
    have hmapL : ((bL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL z' p.1)) =
        bL.map ((fun e => oL z' e.succ) ∘ Prod.fst) := by simp [List.map_map, Function.comp_def]
    have hmapR : bL.map (oL z ∘ Prod.fst) = bL.map (fun p => oL z p.1) := rfl
    rw [hmapR, hbmap, hpr_len] at hupd
    rw [hmapL]
    have h1 : ((bL.map ((fun e => oL z' e.succ) ∘ Prod.fst)) : Multiset ℕ) + {v} =
        ((v + 1) ::ₘ B_rest) + {v} := by
      calc _ = v ::ₘ B_rest + {v + 1} := hupd
        _ = (v + 1) ::ₘ B_rest + {v} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  refine ⟨x', y', z', fP.succ, fQ.succ,
    wL.map (fun p => (p.1.succ, p.2.succ)), bL.map (fun p => (p.1.succ, p.2.succ)),
    hmul, htr', fun hsc => hne ((hx_ij fP fQ).mp hsc), hoP', hoQ', hfx_eq,
    ?_, ?_, hwmap', hfy_eq, ?_, ?_, hbmap', hfz_eq⟩
  · exact List.Pairwise.map _ (fun a b hab => by simpa [y', hy_ij] using hab) hwpw
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hwf a ha with ⟨h1, h2, h3⟩
    exact ⟨(hy_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩
  · exact List.Pairwise.map _ (fun a b hab => by simpa [z', hz_ij] using hab) hbpw
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    rcases hbf a ha with ⟨h1, h2, h3⟩
    exact ⟨(hz_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩

private lemma dual_opB_Q {d p0 q0 v : ℕ} {W_act B_rest b_fixed c_fixed : Multiset ℕ}
    (h : HasDualCore d p0 q0 W_act (v ::ₘ B_rest) b_fixed c_fixed) :
    HasDualCore (d + 1) p0 (q0 + 1) W_act ((v + 1) ::ₘ B_rest) (1 ::ₘ b_fixed) c_fixed :=
  dual_swap_PQ (dual_opB_P (dual_swap_PQ h))

private lemma dual_opB_fixed_P {d p0 q0 : ℕ} {W_act B_act b_fixed c_fixed : Multiset ℕ}
    (_h : HasDualCore d p0 q0 W_act B_act b_fixed c_fixed) :
    ∀ (x y z : Perm (Fin d)) (fP fQ e : Fin d) (wL bL : List (Fin d × Fin d)),
      x * y * z = 1 → Transitive x y z →
      ¬ x.SameCycle fP fQ → oL x fP = p0 → oL x fQ = q0 →
      fullCycleType x = {p0, q0, 1} →
      wL.Pairwise (fun a b => ¬ y.SameCycle a.1 b.1) →
      (∀ p ∈ wL, y.SameCycle p.1 p.2 ∧ x.SameCycle fP (y p.1) ∧ x.SameCycle fQ (y p.2)) →
      (wL.map (fun p => oL y p.1) : Multiset ℕ) = W_act →
      fullCycleType y = W_act + b_fixed →
      bL.Pairwise (fun a b => ¬ z.SameCycle a.1 b.1) →
      (∀ p ∈ bL, z.SameCycle p.1 p.2 ∧ x.SameCycle fP (y p.1) ∧ x.SameCycle fQ (y p.2)) →
      (bL.map (fun p => oL z p.1) : Multiset ℕ) = B_act →
      (∀ p ∈ bL, ¬ z.SameCycle e p.1) →
      x.SameCycle fP (y e) →
      ∀ (k : ℕ) (c_rest : Multiset ℕ),
        oL z e = k → fullCycleType z = B_act + (k ::ₘ c_rest) →
        ∀ r : ℕ,
          HasDualCore (d + r) (p0 + r) q0 W_act B_act
            (b_fixed + Multiset.replicate r 1) ((k + r) ::ₘ c_rest) := by
  intro x y z fP fQ e wL bL hxyz htr hne hoP hoQ hfx hwpw hwf hwmap hfy
    hbpw hbf hbmap hedisj hefP k c_rest hoe hfz r
  clear _h
  induction r generalizing d p0 b_fixed k x y z fP fQ e wL bL with
  | zero =>
    have h0 : HasDualCore d p0 q0 W_act B_act b_fixed (k ::ₘ c_rest) :=
      ⟨x, y, z, fP, fQ, wL, bL, hxyz, htr, hne, hoP, hoQ, hfx,
        hwpw, hwf, hwmap, hfy, hbpw, hbf, hbmap, hfz⟩
    simp only [Nat.add_zero, Multiset.replicate_zero, add_zero]
    exact h0
  | succ r ih =>
    rcases lift_opB hxyz htr e with
      ⟨hmul, htr', hfx', hfy', hfz', _, _, hx_ij, hx_ne, hx_se, hface_e, _,
       hy_ij, hy_oL, _, hz_ij, hz_ne, hz_se⟩
    let x' := ext0 x * swap (y e).succ (0 : Fin (d + 1))
    let y' := ext0 y
    let z' := swap e.succ (0 : Fin (d + 1)) * ext0 z
    have hofx : oL x (y e) = p0 := by rw [← oL_of_sameCycle hefP, hoP]
    have hoP' : oL x' fP.succ = p0 + 1 := by rw [hx_se fP hefP.symm, hoP]
    have hoQ' : oL x' fQ.succ = q0 := by rw [hx_ne fQ (fun hsc => hne (hefP.trans hsc)), hoQ]
    have hfx_eq : fullCycleType x' = {p0 + 1, q0, 1} := by
      rw [hofx, hfx] at hfx'
      have h1 : fullCycleType x' + {p0} = ({p0 + 1, q0, 1} : Multiset ℕ) + {p0} := by
        calc fullCycleType x' + {p0} = {p0, q0, 1} + {p0 + 1} := hfx'
          _ = {p0 + 1, q0, 1} + {p0} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      exact add_right_cancel h1
    have hfy_eq : fullCycleType y' = W_act + (1 ::ₘ b_fixed) := by
      rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    have hfz_eq : fullCycleType z' = B_act + ((k + 1) ::ₘ c_rest) := by
      rw [hoe, hfz] at hfz'
      have h1 : fullCycleType z' + {k} = (B_act + ((k + 1) ::ₘ c_rest)) + {k} := by
        calc fullCycleType z' + {k} = (B_act + (k ::ₘ c_rest)) + {k + 1} := hfz'
          _ = (B_act + ((k + 1) ::ₘ c_rest)) + {k} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      exact add_right_cancel h1
    have hwmap' : ((wL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL y' p.1) : Multiset ℕ) =
        W_act := by
      rw [List.map_map]
      have : List.map ((fun p => oL y' p.1) ∘ fun p => (p.1.succ, p.2.succ)) wL =
          wL.map (fun p => oL y p.1) := by
        apply List.map_congr_left; intro p _; exact hy_oL p.1
      rw [this, hwmap]
    have hbmap' : ((bL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL z' p.1) : Multiset ℕ) =
        B_act := by
      rw [List.map_map]
      have : List.map ((fun p => oL z' p.1) ∘ fun p => (p.1.succ, p.2.succ)) bL =
          bL.map (fun p => oL z p.1) := by
        apply List.map_congr_left; intro p hp; exact hz_ne p.1 (hedisj p hp)
      rw [this, hbmap]
    have hrec := ih (d := d + 1) (p0 := p0 + 1) (b_fixed := 1 ::ₘ b_fixed) (k := k + 1)
      x' y' z' fP.succ fQ.succ e.succ
      (wL.map (fun p => (p.1.succ, p.2.succ))) (bL.map (fun p => (p.1.succ, p.2.succ)))
      hmul htr' (fun hsc => hne ((hx_ij fP fQ).mp hsc)) hoP' hoQ' hfx_eq
      (List.Pairwise.map _ (fun a b hab => by simpa [y', hy_ij] using hab) hwpw)
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
        rcases hwf a ha with ⟨h1, h2, h3⟩
        exact ⟨(hy_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩)
      hwmap' hfy_eq
      (List.Pairwise.map _ (fun a b hab => by simpa [z', hz_ij] using hab) hbpw)
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
        rcases hbf a ha with ⟨h1, h2, h3⟩
        exact ⟨(hz_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩)
      hbmap'
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
        exact fun hsc => hedisj a ha ((hz_ij e a.1).mp hsc))
      ((hface_e fP e).mpr hefP)
      (by rw [hz_se e (SameCycle.refl z e), hoe]) hfz_eq
    have hbf_eq : (1 ::ₘ b_fixed) + Multiset.replicate r 1 =
        b_fixed + Multiset.replicate (r + 1) 1 := by
      rw [Multiset.replicate_succ]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    have hdim : d + 1 + r = d + (r + 1) := by omega
    have hpdim : p0 + 1 + r = p0 + (r + 1) := by omega
    have hkdim : k + 1 + r = k + (r + 1) := by omega
    rw [hbf_eq, hdim, hpdim, hkdim] at hrec
    exact hrec

private lemma dual_starW_P {d p0 q0 w k : ℕ} {W_rest B_act b_fixed c_fixed : Multiset ℕ}
    (hk : 1 ≤ k)
    (h : HasDualCore d p0 q0 (w ::ₘ W_rest) B_act b_fixed c_fixed) :
    HasDualCore (d + k) (p0 + k) q0 ((w + 1) ::ₘ W_rest) B_act
      (b_fixed + Multiset.replicate (k - 1) 1) (k ::ₘ c_fixed) := by
  rcases h with ⟨x, y, z, fP, fQ, wL, bL, hxyz, htr, hne, hoP, hoQ, hfx,
    hwpw, hwf, hwmap, hfy, hbpw, hbf, hbmap, hfz⟩
  have hwmem : w ∈ (wL.map (fun p => oL y p.1) : Multiset ℕ) := by rw [hwmap]; simp
  rw [Multiset.mem_coe, List.mem_map] at hwmem
  rcases hwmem with ⟨pr, hpr_mem, hpr_len⟩
  rcases lift_opW hxyz htr pr.1 with
    ⟨hmul, htr', hfx', hfy', hfz', _, hoz0, hx_ij, hx_ne, hx_se, hface_e, hface_0,
     hy_ij, hy_ne, hy_se, hz_ij, hz_oL, hz_not0⟩
  let x' := ext0 x * swap (y pr.1).succ (0 : Fin (d + 1))
  let y' := ext0 y * swap pr.1.succ (0 : Fin (d + 1))
  let z' := ext0 z
  have huf : x.SameCycle fP (y pr.1) := (hwf pr hpr_mem).2.1
  have hofx : oL x (y pr.1) = p0 := by rw [← oL_of_sameCycle huf, hoP]
  have hoP' : oL x' fP.succ = p0 + 1 := by rw [hx_se fP huf.symm, hoP]
  have hoQ' : oL x' fQ.succ = q0 := by rw [hx_ne fQ (fun hsc => hne (huf.trans hsc)), hoQ]
  have hfx_eq : fullCycleType x' = {p0 + 1, q0, 1} := by
    rw [hofx, hfx] at hfx'
    have h1 : fullCycleType x' + {p0} = ({p0 + 1, q0, 1} : Multiset ℕ) + {p0} := by
      calc fullCycleType x' + {p0} = {p0, q0, 1} + {p0 + 1} := hfx'
        _ = {p0 + 1, q0, 1} + {p0} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfy_eq : fullCycleType y' = ((w + 1) ::ₘ W_rest) + b_fixed := by
    rw [hpr_len, hfy] at hfy'
    have h1 : fullCycleType y' + {w} = (((w + 1) ::ₘ W_rest) + b_fixed) + {w} := by
      calc fullCycleType y' + {w} = (w ::ₘ W_rest + b_fixed) + {w + 1} := hfy'
        _ = ((w + 1) ::ₘ W_rest + b_fixed) + {w} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hfz_eq : fullCycleType z' = B_act + (1 ::ₘ c_fixed) := by
    rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hwmap' : ((wL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL y' p.1) : Multiset ℕ) =
      (w + 1) ::ₘ W_rest := by
    have hwpw1 : (wL.map Prod.fst).Pairwise (fun a b => ¬ y.SameCycle a b) :=
      List.Pairwise.map Prod.fst (fun _ _ h => h) hwpw
    have hmem1 : pr.1 ∈ wL.map Prod.fst := List.mem_map_of_mem hpr_mem
    have hupd := list_map_update_one hmem1 hwpw1 (f := oL y) (f' := fun e => oL y' e.succ)
      (hy_se pr.1 (SameCycle.refl y pr.1)) (fun e _ hne => hy_ne e hne)
    rw [List.map_map, List.map_map] at hupd
    have hmapL : ((wL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL y' p.1)) =
        wL.map ((fun e => oL y' e.succ) ∘ Prod.fst) := by simp [List.map_map, Function.comp_def]
    have hmapR : wL.map (oL y ∘ Prod.fst) = wL.map (fun p => oL y p.1) := rfl
    rw [hmapR, hwmap, hpr_len] at hupd
    rw [hmapL]
    have h1 : ((wL.map ((fun e => oL y' e.succ) ∘ Prod.fst)) : Multiset ℕ) + {w} =
        ((w + 1) ::ₘ W_rest) + {w} := by
      calc _ = w ::ₘ W_rest + {w + 1} := hupd
        _ = (w + 1) ::ₘ W_rest + {w} := by simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel h1
  have hbmap' : ((bL.map (fun p => (p.1.succ, p.2.succ))).map (fun p => oL z' p.1) : Multiset ℕ) =
      B_act := by
    rw [List.map_map]
    have : List.map ((fun p => oL z' p.1) ∘ fun p => (p.1.succ, p.2.succ)) bL =
        bL.map (fun p => oL z p.1) := by
      apply List.map_congr_left; intro p _; exact hz_oL p.1
    rw [this, hbmap]
  have h1 : HasDualCore (d + 1) (p0 + 1) q0 ((w + 1) ::ₘ W_rest) B_act b_fixed (1 ::ₘ c_fixed) :=
    ⟨x', y', z', fP.succ, fQ.succ,
      wL.map (fun p => (p.1.succ, p.2.succ)), bL.map (fun p => (p.1.succ, p.2.succ)),
      hmul, htr', fun hsc => hne ((hx_ij fP fQ).mp hsc), hoP', hoQ', hfx_eq,
      List.Pairwise.map _ (fun a b hab => by simpa [y', hy_ij] using hab) hwpw,
      fun p hp => by
        rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
        rcases hwf a ha with ⟨h1, h2, h3⟩
        exact ⟨(hy_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩,
      hwmap', hfy_eq,
      List.Pairwise.map _ (fun a b hab => by simpa [z', hz_ij] using hab) hbpw,
      fun p hp => by
        rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
        rcases hbf a ha with ⟨h1, h2, h3⟩
        exact ⟨(hz_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩,
      hbmap', hfz_eq⟩
  have hres := dual_opB_fixed_P h1 x' y' z' fP.succ fQ.succ 0
    (wL.map (fun p => (p.1.succ, p.2.succ))) (bL.map (fun p => (p.1.succ, p.2.succ)))
    hmul htr' (fun hsc => hne ((hx_ij fP fQ).mp hsc)) hoP' hoQ' hfx_eq
    (List.Pairwise.map _ (fun a b hab => by simpa [y', hy_ij] using hab) hwpw)
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
      rcases hwf a ha with ⟨h1, h2, h3⟩
      exact ⟨(hy_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩)
    hwmap' hfy_eq
    (List.Pairwise.map _ (fun a b hab => by simpa [z', hz_ij] using hab) hbpw)
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
      rcases hbf a ha with ⟨h1, h2, h3⟩
      exact ⟨(hz_ij a.1 a.2).mpr h1, (hface_e fP a.1).mpr h2, (hface_e fQ a.2).mpr h3⟩)
    hbmap'
    (fun p hp => by rcases List.mem_map.mp hp with ⟨a, _, rfl⟩; exact hz_not0 a.1)
    ((hface_0 fP).mpr huf) 1 c_fixed hoz0 hfz_eq (k - 1)
  have hd_eq : d + 1 + (k - 1) = d + k := by omega
  have hp_eq : p0 + 1 + (k - 1) = p0 + k := by omega
  have hk_eq : 1 + (k - 1) = k := by omega
  rw [hd_eq, hp_eq, hk_eq] at hres
  exact hres

private lemma dual_starW_Q {d p0 q0 w k : ℕ} {W_rest B_act b_fixed c_fixed : Multiset ℕ}
    (hk : 1 ≤ k)
    (h : HasDualCore d p0 q0 (w ::ₘ W_rest) B_act b_fixed c_fixed) :
    HasDualCore (d + k) p0 (q0 + k) ((w + 1) ::ₘ W_rest) B_act
      (b_fixed + Multiset.replicate (k - 1) 1) (k ::ₘ c_fixed) :=
  dual_swap_PQ (dual_starW_P hk (dual_swap_PQ h))

private lemma dual_grow_stars {B_act : Multiset ℕ} :
    ∀ (n : ℕ) {d p0 q0 : ℕ} {b_fixed c_fixed : Multiset ℕ}
      (w0 wg : List ℕ) (SP SQ : Multiset ℕ),
      HasDualCore d p0 q0 (w0 : Multiset ℕ) B_act b_fixed c_fixed →
      List.Forall₂ (· ≤ ·) w0 wg →
      (∀ k ∈ SP, 1 ≤ k) → (∀ k ∈ SQ, 1 ≤ k) →
      SP.card + SQ.card = n → wg.sum - w0.sum = n →
      HasDualCore (d + SP.sum + SQ.sum) (p0 + SP.sum) (q0 + SQ.sum)
        (wg : Multiset ℕ) B_act
        (b_fixed + Multiset.replicate (SP.sum + SQ.sum - n) 1) (SP + SQ + c_fixed) := by
  intro n
  induction n with
  | zero =>
    intro d p0 q0 b_fixed c_fixed w0 wg SP SQ hbase hwf _ _ hcard hsum
    have hsp0 : SP = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsq0 : SQ = 0 := Multiset.card_eq_zero.mp (by omega)
    have hwl := list_forall2_le_sum hwf
    have hwg : w0 = wg := list_forall2_eq_of_sum_eq hwf (by omega)
    subst hsp0; subst hsq0; subst hwg
    simpa using hbase
  | succ n ih =>
    intro d p0 q0 b_fixed c_fixed w0 wg SP SQ hbase hwf hsp hsq hcard hsum
    have hwl := list_forall2_le_sum hwf
    rcases list_forall2_inc hwf (by omega) with ⟨w1, w, R, hwf1, hsum1, hw0, hw1⟩
    by_cases hSP_ne : SP ≠ 0
    · obtain ⟨k, hk_mem⟩ := Multiset.exists_mem_of_ne_zero hSP_ne
      obtain ⟨SP', hSP_eq⟩ := Multiset.exists_cons_of_mem hk_mem
      have hk1 : 1 ≤ k := hsp k hk_mem
      have hstep : HasDualCore (d + k) (p0 + k) q0 (w1 : Multiset ℕ) B_act
          (b_fixed + Multiset.replicate (k - 1) 1) (k ::ₘ c_fixed) := by
        rw [hw1]
        exact dual_starW_P hk1 (by rw [← hw0]; exact hbase)
      have hrec := ih w1 wg SP' SQ hstep hwf1
        (fun x hx => hsp x (hSP_eq ▸ Multiset.mem_cons_of_mem hx)) hsq
        (by rw [hSP_eq] at hcard; simp at hcard; omega) (by omega)
      have hsp_le : SP'.card ≤ SP'.sum := multiset_sum_ge_card
        (fun x hx => hsp x (hSP_eq ▸ Multiset.mem_cons_of_mem hx))
      have hsq_le : SQ.card ≤ SQ.sum := multiset_sum_ge_card hsq
      have hcard' : SP'.card + SQ.card = n := by rw [hSP_eq] at hcard; simp at hcard; omega
      have hdim : d + k + SP'.sum + SQ.sum = d + SP.sum + SQ.sum := by
        rw [hSP_eq]; simp; omega
      have hpdim : p0 + k + SP'.sum = p0 + SP.sum := by rw [hSP_eq]; simp; omega
      have hrep : b_fixed + Multiset.replicate (k - 1) 1 +
          Multiset.replicate (SP'.sum + SQ.sum - n) 1 =
          b_fixed + Multiset.replicate (SP.sum + SQ.sum - (n + 1)) 1 := by
        rw [add_assoc, ← Multiset.replicate_add]
        congr 2; rw [hSP_eq]; simp; omega
      have hc_eq : SP' + SQ + (k ::ₘ c_fixed) = SP + SQ + c_fixed := by
        rw [hSP_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      rw [hdim, hpdim, hrep, hc_eq] at hrec
      exact hrec
    · push Not at hSP_ne
      have hSQ_ne : SQ ≠ 0 := by intro h0; rw [hSP_ne, h0] at hcard; simp at hcard
      obtain ⟨k, hk_mem⟩ := Multiset.exists_mem_of_ne_zero hSQ_ne
      obtain ⟨SQ', hSQ_eq⟩ := Multiset.exists_cons_of_mem hk_mem
      have hk1 : 1 ≤ k := hsq k hk_mem
      have hstep : HasDualCore (d + k) p0 (q0 + k) (w1 : Multiset ℕ) B_act
          (b_fixed + Multiset.replicate (k - 1) 1) (k ::ₘ c_fixed) := by
        rw [hw1]
        exact dual_starW_Q hk1 (by rw [← hw0]; exact hbase)
      have hrec := ih w1 wg SP SQ' hstep hwf1 hsp
        (fun x hx => hsq x (hSQ_eq ▸ Multiset.mem_cons_of_mem hx))
        (by rw [hSQ_eq] at hcard; simp at hcard; omega) (by omega)
      have hsp_le : SP.card ≤ SP.sum := multiset_sum_ge_card hsp
      have hsq_le : SQ'.card ≤ SQ'.sum := multiset_sum_ge_card
        (fun x hx => hsq x (hSQ_eq ▸ Multiset.mem_cons_of_mem hx))
      have hcard' : SP.card + SQ'.card = n := by rw [hSQ_eq] at hcard; simp at hcard; omega
      have hdim : d + k + SP.sum + SQ'.sum = d + SP.sum + SQ.sum := by
        rw [hSQ_eq]; simp; omega
      have hqdim : q0 + k + SQ'.sum = q0 + SQ.sum := by rw [hSQ_eq]; simp; omega
      have hrep : b_fixed + Multiset.replicate (k - 1) 1 +
          Multiset.replicate (SP.sum + SQ'.sum - n) 1 =
          b_fixed + Multiset.replicate (SP.sum + SQ.sum - (n + 1)) 1 := by
        rw [add_assoc, ← Multiset.replicate_add]
        congr 2; rw [hSQ_eq]; simp; omega
      have hc_eq : SP + SQ' + (k ::ₘ c_fixed) = SP + SQ + c_fixed := by
        rw [hSQ_eq]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      rw [hdim, hqdim, hrep, hc_eq] at hrec
      exact hrec

private lemma dual_grow_leaves {W_act c_fixed : Multiset ℕ} :
    ∀ (n : ℕ) {d p0 q0 : ℕ} {b_fixed : Multiset ℕ}
      (b0 bg : List ℕ) (kP kQ : ℕ),
      HasDualCore d p0 q0 W_act (b0 : Multiset ℕ) b_fixed c_fixed →
      List.Forall₂ (· ≤ ·) b0 bg →
      kP + kQ = n → bg.sum - b0.sum = n →
      HasDualCore (d + kP + kQ) (p0 + kP) (q0 + kQ) W_act (bg : Multiset ℕ)
        (b_fixed + Multiset.replicate n 1) c_fixed := by
  intro n
  induction n with
  | zero =>
    intro d p0 q0 b_fixed b0 bg kP kQ hbase hbf hk hsum
    have hkP : kP = 0 := by omega
    have hkQ : kQ = 0 := by omega
    have hbl := list_forall2_le_sum hbf
    have hbg : b0 = bg := list_forall2_eq_of_sum_eq hbf (by omega)
    subst hkP; subst hkQ; subst hbg
    simpa using hbase
  | succ n ih =>
    intro d p0 q0 b_fixed b0 bg kP kQ hbase hbf hk hsum
    have hbl := list_forall2_le_sum hbf
    rcases list_forall2_inc hbf (by omega) with ⟨b1, v, R, hbf1, hsum1, hb0, hb1⟩
    by_cases hkP_pos : 0 < kP
    · have hstep : HasDualCore (d + 1) (p0 + 1) q0 W_act (b1 : Multiset ℕ)
          (1 ::ₘ b_fixed) c_fixed := by
        rw [hb1]
        exact dual_opB_P (by rw [← hb0]; exact hbase)
      have hrec := ih b1 bg (kP - 1) kQ hstep hbf1 (by omega) (by omega)
      have hdim : d + 1 + (kP - 1) + kQ = d + kP + kQ := by omega
      have hpdim : p0 + 1 + (kP - 1) = p0 + kP := by omega
      have hrep : (1 ::ₘ b_fixed) + Multiset.replicate n 1 =
          b_fixed + Multiset.replicate (n + 1) 1 := by
        rw [Multiset.replicate_succ]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      rw [hdim, hpdim, hrep] at hrec
      exact hrec
    · have hkQ_pos : 0 < kQ := by omega
      have hstep : HasDualCore (d + 1) p0 (q0 + 1) W_act (b1 : Multiset ℕ)
          (1 ::ₘ b_fixed) c_fixed := by
        rw [hb1]
        exact dual_opB_Q (by rw [← hb0]; exact hbase)
      have hrec := ih b1 bg kP (kQ - 1) hstep hbf1 (by omega) (by omega)
      have hdim : d + 1 + kP + (kQ - 1) = d + kP + kQ := by omega
      have hqdim : q0 + 1 + (kQ - 1) = q0 + kQ := by omega
      have hrep : (1 ::ₘ b_fixed) + Multiset.replicate n 1 =
          b_fixed + Multiset.replicate (n + 1) 1 := by
        rw [Multiset.replicate_succ]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      rw [hdim, hqdim, hrep] at hrec
      exact hrec

private lemma dual_to_realizable {d p q : ℕ} {W B bf cf : Multiset ℕ}
    (h : HasDualCore d p q W B bf cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = W + bf ∧
      fullCycleType z = B + cf ∧ x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, _, hxyz, htr, _, _, _, hfx, _, _, _, hfy, _, _, _, hfz⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma face_to_realizable {d f0 : ℕ} {a_other W B bf cf : Multiset ℕ}
    (h : HasFaceCore d f0 a_other W B bf cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f0 ::ₘ a_other ∧ fullCycleType y = W + bf ∧
      fullCycleType z = B + cf ∧ x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, _, hfx, _, _, _, hfy, _, _, _, hfz⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

/-! ### Section 5: Subdividable Cores (`Theta`, `Fig8`, `DumbEven1`) -/

private def HasSubdivCore (d p0 q0 : ℕ) (W_act B_act b_fixed c_fixed wQ_degs bQ_degs : Multiset ℕ) :
    Prop :=
  ∃ (x y z : Perm (Fin d)) (fP fQ u : Fin d)
    (wBoth bTail : List (Fin d × Fin d)) (wQ bQ : List (Fin d)),
    let bBoth := (u, z u) :: bTail
    x * y * z = 1 ∧ Transitive x y z ∧
    ¬ x.SameCycle fP fQ ∧ oL x fP = p0 ∧ oL x fQ = q0 ∧
    fullCycleType x = {p0, q0, 1} ∧
    x.SameCycle fP (y u) ∧ x.SameCycle fQ (y (z u)) ∧ z u ≠ u ∧
    wBoth.Pairwise (fun a b => ¬ y.SameCycle a.1 b.1) ∧
    (∀ p ∈ wBoth, y.SameCycle p.1 p.2 ∧ x.SameCycle fP (y p.1) ∧ x.SameCycle fQ (y p.2)) ∧
    (wBoth.map (fun p => oL y p.1) : Multiset ℕ) = W_act ∧
    bBoth.Pairwise (fun a b => ¬ z.SameCycle a.1 b.1) ∧
    (∀ p ∈ bBoth, z.SameCycle p.1 p.2 ∧ x.SameCycle fP (y p.1) ∧ x.SameCycle fQ (y p.2)) ∧
    (bBoth.map (fun p => oL z p.1) : Multiset ℕ) = B_act ∧
    (wBoth.map Prod.snd ++ wQ).Pairwise (fun a b => ¬ y.SameCycle a b) ∧
    (∀ v ∈ wQ, x.SameCycle fQ (y v)) ∧
    (wQ.map (oL y) : Multiset ℕ) = wQ_degs ∧
    fullCycleType y = W_act + wQ_degs + b_fixed ∧
    (bBoth.map Prod.snd ++ bQ).Pairwise (fun a b => ¬ z.SameCycle a b) ∧
    (∀ v ∈ bQ, x.SameCycle fQ (y v)) ∧
    (bQ.map (oL z) : Multiset ℕ) = bQ_degs ∧
    fullCycleType z = B_act + bQ_degs + c_fixed

private lemma sameCycle_conj_iff {α : Type*} (p g : Perm α) (a b : α) :
    (g * p * g⁻¹).SameCycle a b ↔ p.SameCycle (g⁻¹ a) (g⁻¹ b) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg (fun t => g⁻¹ t) hk
    rw [conj_zpow] at this
    simpa using this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [conj_zpow]
    change g ((p ^ k) (g⁻¹ a)) = b
    rw [hk, perm_apply_inv g]

private lemma oL_conj {α : Type*} [Fintype α] [DecidableEq α] (p g : Perm α) (a : α) :
    oL (g * p * g⁻¹) a = oL p (g⁻¹ a) := by
  have hbij : orbSet (g * p * g⁻¹) a = (orbSet p (g⁻¹ a)).image g := by
    ext x
    simp only [mem_orbSet, Finset.mem_image, sameCycle_conj_iff]
    constructor
    · intro h; exact ⟨g⁻¹ x, h, perm_apply_inv g x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  simp only [oL, hbij, Finset.card_image_of_injective _ g.injective]

private lemma subdiv_step {d p0 q0 : ℕ} {W_act B_act b_fixed c_fixed wQ_degs bQ_degs : Multiset ℕ}
    (h : HasSubdivCore d p0 q0 W_act B_act b_fixed c_fixed wQ_degs bQ_degs) :
    HasSubdivCore (d + 2) (p0 + 1) (q0 + 1) (2 ::ₘ W_act) (2 ::ₘ B_act)
      b_fixed c_fixed wQ_degs bQ_degs := by
  rcases h with ⟨x, y, z, fP, fQ, u, wBoth, bTail, wQ, bQ,
    hxyz, htr, hne, hoP, hoQ, hfx, huP, huQ, hzu,
    hwpw, hwf, hwmap, hbpw, hbf, hbmap, hwQpw, hwQf, hwQmap, hfy, hbQpw, hbQf, hbQmap, hfz⟩
  rcases lift_subdiv_core hxyz htr u with ⟨hmul, htr', hfy', hfz', hw'_eq⟩
  let u' : Fin (d + 2) := u.succ.succ
  let y' := ext2 y * swap (0 : Fin (d + 2)) 1
  let z' := swap u' 0 * (swap u' 1 * ext2 z * swap u' 1)
  let x' := (y' * z')⁻¹
  let w := y * z
  let w' := y' * z'
  have hu0 : u' ≠ 0 := Fin.succ_ne_zero u.succ
  have hu1 : u' ≠ 1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := (Fin.succ_ne_zero 0).symm
  have hx_inv : x = w⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [w, mul_assoc] using hxyz)
  have hsc_xw : ∀ a b : Fin d, x.SameCycle a b ↔ w.SameCycle a b := fun a b => by
    rw [hx_inv, sameCycle_inv_iff]
  have hsc_x'w' : ∀ a b : Fin (d + 2), x'.SameCycle a b ↔ w'.SameCycle a b := fun a b =>
    sameCycle_inv_iff w' a b
  have hoL_xw : ∀ a : Fin d, oL x a = oL w a := fun a => by rw [hx_inv, oL_inv]
  have hoL_x'w' : ∀ a : Fin (d + 2), oL x' a = oL w' a := fun a => oL_inv w' a
  -- Relate w-cycles of (z⁻¹ u) and u to fP and fQ:
  have hwyu : w (z⁻¹ u) = y u := by change y (z (z⁻¹ u)) = y u; rw [perm_apply_inv z]
  have hwu : w u = y (z u) := rfl
  have hwfP : w.SameCycle fP (z⁻¹ u) :=
    ((hsc_xw fP (y u)).mp huP).trans (by rw [← hwyu]; exact (sameCycle_apply_right.mpr (SameCycle.refl w (z⁻¹ u))).symm)
  have hwfQ : w.SameCycle fQ u :=
    ((hsc_xw fQ (y (z u))).mp huQ).trans (by rw [← hwu]; exact (sameCycle_apply_right.mpr (SameCycle.refl w u)).symm)
  have hne_w : ¬ w.SameCycle fP fQ := fun h => hne ((hsc_xw fP fQ).mpr h)
  have hne_uz : ¬ w.SameCycle u (z⁻¹ u) := fun h => hne_w (hwfP.trans (h.symm.trans hwfQ.symm))
  -- Analyze w' = w1 * swap u' 1 where w1 = ext2 w * swap v0 0, v0 = (z⁻¹ u).succ.succ
  let v0 : Fin (d + 2) := (z⁻¹ u).succ.succ
  let w1 := ext2 w * swap v0 0
  change w' = w1 * swap u' 1 at hw'_eq
  have hnw0 : ¬ (ext2 w).SameCycle v0 0 := ext2_not_sameCycle_zero w (z⁻¹ u)
  have hw1_fix1 : w1 1 = 1 := by
    have hv01 : (1 : Fin (d + 2)) ≠ v0 := fun h => Fin.succ_ne_zero (z⁻¹ u) (Fin.succ_injective _ h.symm)
    change ext2 w (swap v0 0 1) = 1
    rw [swap_apply_of_ne_of_ne hv01 h01.symm, ext2_one_pt]
  have hnw1 : ¬ w1.SameCycle u' 1 := fun h => hu1 (h.symm.eq_of_left hw1_fix1).symm
  have hw1_sc0 : w1.SameCycle v0 0 :=
    (sameCycle_mul_swap (ext2 w) hnw0 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hw1_sc_ij : ∀ i j : Fin d, w1.SameCycle i.succ.succ j.succ.succ ↔ w.SameCycle i j := by
    intro i j
    by_cases hi : w.SameCycle (z⁻¹ u) i
    · have h1 : w1.SameCycle v0 i.succ.succ :=
        (sameCycle_mul_swap (ext2 w) hnw0 i.succ.succ).mpr
          (Or.inl ((ext2_sameCycle_succ2 w _ _).mpr hi))
      constructor
      · intro hij
        rcases (sameCycle_mul_swap (ext2 w) hnw0 j.succ.succ).mp (h1.trans hij) with ha | hb
        · exact hi.symm.trans ((ext2_sameCycle_succ2 w _ _).mp ha)
        · exact (ext2_not_sameCycle_zero w j hb.symm).elim
      · intro hij
        have h2 : w1.SameCycle v0 j.succ.succ :=
          (sameCycle_mul_swap (ext2 w) hnw0 j.succ.succ).mpr
            (Or.inl ((ext2_sameCycle_succ2 w _ _).mpr (hi.trans hij)))
        exact h1.symm.trans h2
    · have h1 : ¬ (ext2 w).SameCycle v0 i.succ.succ := fun h =>
        hi ((ext2_sameCycle_succ2 w _ _).mp h)
      have h2 : ¬ (ext2 w).SameCycle (0 : Fin (d + 2)) i.succ.succ := fun h =>
        ext2_not_sameCycle_zero w i h.symm
      rw [sameCycle_mul_swap_other (ext2 w) h1 h2, ext2_sameCycle_succ2]
  have hw1_not1 : ∀ i : Fin d, ¬ w1.SameCycle i.succ.succ 1 := fun i h =>
    Fin.succ_ne_zero i (Fin.succ_injective _ (h.symm.eq_of_left hw1_fix1).symm)
  have hw1_not01 : ¬ w1.SameCycle (0 : Fin (d + 2)) 1 := fun h =>
    h01 (h.symm.eq_of_left hw1_fix1).symm
  have hw'_sc_ij : ∀ i j : Fin d, w'.SameCycle i.succ.succ j.succ.succ ↔ w.SameCycle i j := by
    intro i j
    rw [hw'_eq]
    by_cases hi : w.SameCycle u i
    · have h1 : w'.SameCycle u' i.succ.succ := by
        rw [hw'_eq]
        exact (sameCycle_mul_swap w1 hnw1 i.succ.succ).mpr (Or.inl ((hw1_sc_ij u i).mpr hi))
      rw [hw'_eq] at h1
      constructor
      · intro hij
        rcases (sameCycle_mul_swap w1 hnw1 j.succ.succ).mp (h1.trans hij) with ha | hb
        · exact hi.symm.trans ((hw1_sc_ij u j).mp ha)
        · exact (hw1_not1 j hb.symm).elim
      · intro hij
        have h2 : (w1 * swap u' 1).SameCycle u' j.succ.succ :=
          (sameCycle_mul_swap w1 hnw1 j.succ.succ).mpr (Or.inl ((hw1_sc_ij u j).mpr (hi.trans hij)))
        exact h1.symm.trans h2
    · have h1 : ¬ w1.SameCycle u' i.succ.succ := fun h => hi ((hw1_sc_ij u i).mp h)
      have h2 : ¬ w1.SameCycle (1 : Fin (d + 2)) i.succ.succ := fun h => hw1_not1 i h.symm
      rw [sameCycle_mul_swap_other w1 h1 h2, hw1_sc_ij]
  have hw'_fP0 : w'.SameCycle fP.succ.succ 0 := by
    have h1 : w1.SameCycle fP.succ.succ 0 := ((hw1_sc_ij fP (z⁻¹ u)).mpr hwfP).trans hw1_sc0
    have hnu : ¬ w1.SameCycle u' fP.succ.succ := fun h =>
      hne_w (hwfQ.trans ((hw1_sc_ij u fP).mp h)).symm
    have hn1 : ¬ w1.SameCycle (1 : Fin (d + 2)) fP.succ.succ := fun h => hw1_not1 fP h.symm
    rw [hw'_eq, sameCycle_mul_swap_other w1 hnu hn1]
    exact h1
  have hw'_fQ1 : w'.SameCycle fQ.succ.succ 1 := by
    rw [hw'_eq]
    have h1 : (w1 * swap u' 1).SameCycle u' 1 :=
      (sameCycle_mul_swap w1 hnw1 1).mpr (Or.inr (SameCycle.refl _ 1))
    have h2 : (w1 * swap u' 1).SameCycle fQ.succ.succ u' := by
      rw [← hw'_eq]; exact (hw'_sc_ij fQ u).mpr hwfQ
    exact h2.trans h1
  have hoL_w1_v0 : oL w1 v0 = p0 + 1 := by
    rw [oL_mul_swap_left (ext2 w) hnw0, ext2_oL_succ2, ext2_oL_zero,
      ← oL_of_sameCycle hwfP, ← hoL_xw fP, hoP]
  have hoL_w1_u' : oL w1 u' = q0 := by
    have h1 : ¬ (ext2 w).SameCycle v0 u' := fun h =>
      hne_uz ((ext2_sameCycle_succ2 w _ _).mp h).symm
    have h2 : ¬ (ext2 w).SameCycle (0 : Fin (d + 2)) u' := fun h => ext2_not_sameCycle_zero w u h.symm
    rw [oL_mul_swap_other (ext2 w) h1 h2, ext2_oL_succ2, ← oL_of_sameCycle hwfQ, ← hoL_xw fQ, hoQ]
  have hoP' : oL x' fP.succ.succ = p0 + 1 := by
    rw [hoL_x'w', oL_of_sameCycle ((hw'_sc_ij fP (z⁻¹ u)).mpr hwfP), hw'_eq]
    have h1 : ¬ w1.SameCycle u' v0 := fun h => hne_uz ((hw1_sc_ij u (z⁻¹ u)).mp h)
    have h2 : ¬ w1.SameCycle (1 : Fin (d + 2)) v0 := fun h => hw1_not1 (z⁻¹ u) h.symm
    rw [oL_mul_swap_other w1 h1 h2, hoL_w1_v0]
  have hoQ' : oL x' fQ.succ.succ = q0 + 1 := by
    rw [hoL_x'w', oL_of_sameCycle ((hw'_sc_ij fQ u).mpr hwfQ), hw'_eq,
      oL_mul_swap_left w1 hnw1, hoL_w1_u', (oL_eq_one_iff w1 1).mpr hw1_fix1]
  have hfx' : fullCycleType x' = {p0 + 1, q0 + 1, 1} := by
    have hfw1 := fullCycleType_mul_swap (ext2 w) hnw0
    rw [ext2_fullCycleType, ext2_oL_succ2, ext2_oL_zero,
      ← oL_of_sameCycle hwfP, ← hoL_xw fP, hoP] at hfw1
    have hfw2 := fullCycleType_mul_swap w1 hnw1
    rw [hoL_w1_u', (oL_eq_one_iff w1 1).mpr hw1_fix1, ← hw'_eq] at hfw2
    have hfx_w : fullCycleType w = {p0, q0, 1} := by rw [← fullCycleType_inv, ← hx_inv, hfx]
    have hfx'_w : fullCycleType x' = fullCycleType w' := fullCycleType_inv w'
    rw [hfx_w] at hfw1
    rw [hfx'_w]
    have hsum : fullCycleType w' + {q0, 1} + {p0, 1} =
        ({p0 + 1, q0 + 1, 1} : Multiset ℕ) + {q0, 1} + {p0, 1} := by
      have hp1 : ({q0, 1} : Multiset ℕ) = {q0} + {1} := rfl
      have hp2 : ({p0, 1} : Multiset ℕ) = {p0} + {1} := rfl
      calc fullCycleType w' + {q0, 1} + {p0, 1}
        = (fullCycleType w1 + {q0 + 1}) + {p0, 1} := by rw [hfw2]
        _ = (fullCycleType w1 + {p0, 1}) + {q0 + 1} := by abel
        _ = (({p0, q0, 1} : Multiset ℕ) + {1, 1} + {p0 + 1}) + {q0 + 1} := by rw [hfw1]
        _ = ({p0 + 1, q0 + 1, 1} : Multiset ℕ) + {q0, 1} + {p0, 1} := by
          simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    exact add_right_cancel (add_right_cancel hsum)
  -- Analyze y' = ext2 y * swap 0 1
  have hy'0 : y' 0 = 1 := by change ext2 y (swap 0 1 0) = 1; rw [swap_apply_left, ext2_one_pt]
  have hy'1 : y' 1 = 0 := by change ext2 y (swap 0 1 1) = 0; rw [swap_apply_right, ext2_zero]
  have hy'_succ2 : ∀ i : Fin d, y' i.succ.succ = (y i).succ.succ := fun i => by
    have hi1 : i.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
    change ext2 y (swap 0 1 i.succ.succ) = (y i).succ.succ
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.succ) hi1, ext2_succ2]
  have hy'_sc01 : y'.SameCycle 1 0 :=
    ((sameCycle_mul_swap (ext2 y) (ext2_not_sameCycle_zero_one y) 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
  have hy'_oL1 : oL y' 1 = 2 := by
    rw [oL_of_sameCycle hy'_sc01, oL_mul_swap_left (ext2 y) (ext2_not_sameCycle_zero_one y),
      ext2_oL_zero, ext2_oL_one]
  have hy'_sc_ij : ∀ i j : Fin d, y'.SameCycle i.succ.succ j.succ.succ ↔ y.SameCycle i j := fun i j => by
    rw [sameCycle_mul_swap_other (ext2 y) (fun h => ext2_not_sameCycle_zero y i h.symm)
      (fun h => ext2_not_sameCycle_one y i h.symm), ext2_sameCycle_succ2]
  have hy'_oL_i : ∀ i : Fin d, oL y' i.succ.succ = oL y i := fun i => by
    rw [oL_mul_swap_other (ext2 y) (fun h => ext2_not_sameCycle_zero y i h.symm)
      (fun h => ext2_not_sameCycle_one y i h.symm), ext2_oL_succ2]
  have hy'_not1 : ∀ i : Fin d, ¬ y'.SameCycle 1 i.succ.succ := fun i h => by
    have h0 := hy'_sc01.symm.trans h
    rcases (sameCycle_mul_swap (ext2 y) (ext2_not_sameCycle_zero_one y) i.succ.succ).mp h0 with ha | hb
    · exact ext2_not_sameCycle_zero y i ha.symm
    · exact ext2_not_sameCycle_one y i hb.symm
  -- Analyze z' = swap u' 0 * z1 where z1 = swap u' 1 * ext2 z * swap u' 1
  let z1 := swap u' 1 * ext2 z * swap u' 1
  have hz1_eq : z1 = swap u' 1 * ext2 z * (swap u' 1)⁻¹ := by simp [z1]
  have hz1_u : z1 u' = u' := by
    change swap u' 1 (ext2 z (swap u' 1 u')) = u'
    rw [swap_apply_left, ext2_one_pt, swap_apply_right]
  have hz1_0 : z1 0 = 0 := by
    change swap u' 1 (ext2 z (swap u' 1 0)) = 0
    rw [swap_apply_of_ne_of_ne hu0.symm h01, ext2_zero, swap_apply_of_ne_of_ne hu0.symm h01]
  have hnz1 : ¬ z1.SameCycle u' 0 := fun h => hu0 (h.eq_of_left hz1_u)
  have hz'u0 : z' u' = 0 := by change swap u' 0 (z1 u') = 0; rw [hz1_u, swap_apply_left]
  have hz'_scu0 : z'.SameCycle u' 0 :=
    (sameCycle_swap_mul z1 hnz1 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hz'_oLu : oL z' u' = 2 := by
    rw [oL_swap_mul_left z1 hnz1, (oL_eq_one_iff z1 u').mpr hz1_u, (oL_eq_one_iff z1 0).mpr hz1_0]
  have hz'_not_u : ∀ v : Fin (d + 2), v ≠ u' → v ≠ 0 → ¬ z'.SameCycle u' v := fun v hvu hv0 h => by
    rcases (sameCycle_swap_mul z1 hnz1 v).mp h with ha | hb
    · exact hvu (ha.eq_of_left hz1_u).symm
    · exact hv0 (hb.eq_of_left hz1_0).symm
  have hz'_sc_other : ∀ a b : Fin (d + 2), a ≠ u' → a ≠ 0 →
      (z'.SameCycle a b ↔ (ext2 z).SameCycle (swap u' 1 a) (swap u' 1 b)) := by
    intro a b hau ha0
    have hna : ¬ z1.SameCycle u' a := fun h => hau (h.eq_of_left hz1_u).symm
    have hnb : ¬ z1.SameCycle (0 : Fin (d + 2)) a := fun h => ha0 (h.eq_of_left hz1_0).symm
    rw [sameCycle_swap_mul_other z1 hna hnb, hz1_eq, sameCycle_conj_iff]
    simp
  have hz'_oL_other : ∀ a : Fin (d + 2), a ≠ u' → a ≠ 0 →
      oL z' a = oL (ext2 z) (swap u' 1 a) := by
    intro a hau ha0
    have hna : ¬ z1.SameCycle u' a := fun h => hau (h.eq_of_left hz1_u).symm
    have hnb : ¬ z1.SameCycle (0 : Fin (d + 2)) a := fun h => ha0 (h.eq_of_left hz1_0).symm
    rw [oL_swap_mul_other z1 hna hnb, hz1_eq, oL_conj]
    simp
  have hzu' : (z u).succ.succ ≠ u' := fun h => hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hne1 : ∀ i : Fin d, i.succ.succ ≠ (1 : Fin (d + 2)) :=
    fun i h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
  have hz'_oL1 : oL z' 1 = oL z u := by
    rw [hz'_oL_other 1 hu1.symm h01.symm, swap_apply_right, ext2_oL_succ2]
  have hz'_sc1zu : z'.SameCycle 1 (z u).succ.succ := by
    rw [hz'_sc_other 1 (z u).succ.succ hu1.symm h01.symm, swap_apply_right,
      swap_apply_of_ne_of_ne hzu' (hne1 (z u)),
      ext2_sameCycle_succ2]
    exact sameCycle_apply_right.mpr (SameCycle.refl z u)
  -- Build the lifted lists
  let wBoth' : List (Fin (d + 2) × Fin (d + 2)) :=
    (1, 0) :: wBoth.map (fun p => (p.1.succ.succ, p.2.succ.succ))
  let bTail' : List (Fin (d + 2) × Fin (d + 2)) :=
    (1, (z u).succ.succ) :: bTail.map (fun p => (p.1.succ.succ, p.2.succ.succ))
  let wQ' : List (Fin (d + 2)) := wQ.map (fun v => v.succ.succ)
  let bQ' : List (Fin (d + 2)) := bQ.map (fun v => v.succ.succ)
  have hbpw_cons : (∀ p ∈ bTail, ¬ z.SameCycle u p.1) ∧
      bTail.Pairwise (fun a b => ¬ z.SameCycle a.1 b.1) := by
    simpa [List.pairwise_cons] using hbpw
  have hbQpw_cons : (∀ v ∈ (bTail.map Prod.snd ++ bQ), ¬ z.SameCycle (z u) v) ∧
      (bTail.map Prod.snd ++ bQ).Pairwise (fun a b => ¬ z.SameCycle a b) := by
    simpa [List.pairwise_cons] using hbQpw
  have hnotu_tail1 : ∀ p ∈ bTail, p.1.succ.succ ≠ u' := fun p hp h =>
    hbpw_cons.1 p hp (by rw [Fin.succ_injective _ (Fin.succ_injective _ h)])
  have hnotu_tail2 : ∀ p ∈ bTail, p.2.succ.succ ≠ u' := fun p hp h =>
    hbQpw_cons.1 p.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
      (by rw [Fin.succ_injective _ (Fin.succ_injective _ h)]; exact (sameCycle_apply_right.mpr (SameCycle.refl z u)).symm)
  have hnotu_bQ : ∀ v ∈ bQ, v.succ.succ ≠ u' := fun v hv h =>
    hbQpw_cons.1 v (List.mem_append_right _ hv)
      (by rw [Fin.succ_injective _ (Fin.succ_injective _ h)]; exact (sameCycle_apply_right.mpr (SameCycle.refl z u)).symm)
  have hz'_sc_nonu : ∀ a b : Fin d, a.succ.succ ≠ u' → b.succ.succ ≠ u' →
      (z'.SameCycle a.succ.succ b.succ.succ ↔ z.SameCycle a b) := fun a b ha hb => by
    rw [hz'_sc_other a.succ.succ b.succ.succ ha (Fin.succ_ne_zero a.succ),
      swap_apply_of_ne_of_ne ha (hne1 a),
      swap_apply_of_ne_of_ne hb (hne1 b),
      ext2_sameCycle_succ2]
  have hz'_oL_nonu : ∀ a : Fin d, a.succ.succ ≠ u' → oL z' a.succ.succ = oL z a := fun a ha => by
    rw [hz'_oL_other a.succ.succ ha (Fin.succ_ne_zero a.succ),
      swap_apply_of_ne_of_ne ha (hne1 a),
      ext2_oL_succ2]
  have hface_old : ∀ g e : Fin d, x'.SameCycle g.succ.succ (y' e.succ.succ) ↔ x.SameCycle g (y e) := by
    intro g e
    rw [hy'_succ2, hsc_x'w', hw'_sc_ij, ← hsc_xw]
  refine ⟨x', y', z', fP.succ.succ, fQ.succ.succ, u', wBoth', bTail', wQ', bQ',
    hmul, htr', fun h => hne ((hsc_xw fP fQ).mpr ((hw'_sc_ij fP fQ).mp ((hsc_x'w' _ _).mp h))),
    hoP', hoQ', hfx',
    (hface_old fP u).mpr huP,
    by rw [hz'u0, hy'0, hsc_x'w']; exact hw'_fQ1,
    by rw [hz'u0]; exact hu0.symm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- wBoth' Pairwise
    rw [List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b hab => by simpa [hy'_sc_ij] using hab) hwpw⟩
    intro p hp; rcases List.mem_map.mp hp with ⟨a, _, rfl⟩; exact hy'_not1 a.1
  · -- wBoth' incidences
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hy'_sc01, by rw [hy'1, hsc_x'w']; exact hw'_fP0, by rw [hy'0, hsc_x'w']; exact hw'_fQ1⟩
    · rcases List.mem_map.mp hp' with ⟨a, ha, rfl⟩
      rcases hwf a ha with ⟨h1, h2, h3⟩
      exact ⟨(hy'_sc_ij a.1 a.2).mpr h1, (hface_old fP a.1).mpr h2, (hface_old fQ a.2).mpr h3⟩
  · -- wBoth' degrees
    simp only [wBoth', List.map_cons, List.map_map, mcoe_cons, hy'_oL1]
    congr 1
    have : List.map ((fun p : Fin (d + 2) × Fin (d + 2) => oL y' p.1) ∘
        fun p : Fin d × Fin d => (p.1.succ.succ, p.2.succ.succ)) wBoth =
        wBoth.map (fun p => oL y p.1) := by
      apply List.map_congr_left; intro a _; exact hy'_oL_i a.1
    rw [this, hwmap]
  · -- bBoth' Pairwise
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hz'_not_u 1 hu1.symm h01.symm
      · rcases List.mem_map.mp hp' with ⟨a, ha, rfl⟩
        exact hz'_not_u a.1.succ.succ (hnotu_tail1 a ha) (Fin.succ_ne_zero a.1.succ)
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
        rw [hz'_sc_other 1 a.1.succ.succ hu1.symm h01.symm, swap_apply_right,
          swap_apply_of_ne_of_ne (hnotu_tail1 a ha) (hne1 a.1),
          ext2_sameCycle_succ2]
        exact hbpw_cons.1 a ha
      · rw [List.pairwise_map]
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab hsc =>
          hab ((hz'_sc_nonu a.1 b.1 (hnotu_tail1 a ha) (hnotu_tail1 b hb)).mp hsc)) hbpw_cons.2
  · -- bBoth' incidences
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact ⟨by dsimp; rw [hz'u0]; exact hz'_scu0, (hface_old fP u).mpr huP, by rw [hz'u0, hy'0, hsc_x'w']; exact hw'_fQ1⟩
    · rcases List.mem_cons.mp hp1 with rfl | hp2
      · exact ⟨hz'_sc1zu, by rw [hy'1, hsc_x'w']; exact hw'_fP0, (hface_old fQ (z u)).mpr huQ⟩
      · rcases List.mem_map.mp hp2 with ⟨a, ha, rfl⟩
        rcases hbf a (List.mem_cons_of_mem _ ha) with ⟨h1, h2, h3⟩
        exact ⟨(hz'_sc_nonu a.1 a.2 (hnotu_tail1 a ha) (hnotu_tail2 a ha)).mpr h1,
          (hface_old fP a.1).mpr h2, (hface_old fQ a.2).mpr h3⟩
  · -- bBoth' degrees
    simp only [bTail', List.map_cons, List.map_map, mcoe_cons, hz'_oLu, hz'_oL1]
    have hrest : List.map ((fun p : Fin (d + 2) × Fin (d + 2) => oL z' p.1) ∘
        fun p : Fin d × Fin d => (p.1.succ.succ, p.2.succ.succ)) bTail =
        bTail.map (fun p => oL z p.1) := by
      apply List.map_congr_left
      intro a ha
      exact hz'_oL_nonu a.1 (hnotu_tail1 a ha)
    rw [hrest]
    simpa only [List.map_cons, mcoe_cons] using congrArg (2 ::ₘ ·) hbmap
  · -- (wBoth'.map Prod.snd ++ wQ') Pairwise
    have hmap : wBoth'.map Prod.snd ++ wQ' =
        0 :: (wBoth.map Prod.snd ++ wQ).map (fun v => v.succ.succ) := by
      simp [wBoth', wQ', List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b hab => by simpa [hy'_sc_ij] using hab) hwQpw⟩
    intro v hv
    rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
    exact fun h => hy'_not1 a (hy'_sc01.trans h)
  · -- wQ' incidences
    intro v hv
    rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
    exact (hface_old fQ a).mpr (hwQf a ha)
  · -- wQ' degrees
    rw [List.map_map]
    have : List.map (oL y' ∘ fun v : Fin d => v.succ.succ) wQ = wQ.map (oL y) := by
      apply List.map_congr_left; intro a _; exact hy'_oL_i a
    rw [this, hwQmap]
  · -- fullCycleType y'
    dsimp only [y']; rw [hfy', hfy]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  · -- (bBoth'.map Prod.snd ++ bQ') Pairwise
    have hmap : ((u', z' u') :: bTail').map Prod.snd ++ bQ' =
        0 :: (z u).succ.succ :: (bTail.map Prod.snd ++ bQ).map (fun v => v.succ.succ) := by
      simp [bTail', bQ', hz'u0, List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact fun h => hz'_not_u (z u).succ.succ hzu' (Fin.succ_ne_zero (z u).succ) (hz'_scu0.trans h)
      · rcases List.mem_map.mp hv' with ⟨a, ha, rfl⟩
        have hna : a.succ.succ ≠ u' := by
          rcases List.mem_append.mp ha with ha1 | ha2
          · rcases List.mem_map.mp ha1 with ⟨p, hp, rfl⟩; exact hnotu_tail2 p hp
          · exact hnotu_bQ a ha2
        exact fun h => hz'_not_u a.succ.succ hna (Fin.succ_ne_zero a.succ) (hz'_scu0.trans h)
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
        have hna : a.succ.succ ≠ u' := by
          rcases List.mem_append.mp ha with ha1 | ha2
          · rcases List.mem_map.mp ha1 with ⟨p, hp, rfl⟩; exact hnotu_tail2 p hp
          · exact hnotu_bQ a ha2
        rw [hz'_sc_nonu (z u) a hzu' hna]
        exact hbQpw_cons.1 a ha
      · rw [List.pairwise_map]
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab hsc => by
          have hna : a.succ.succ ≠ u' := by
            rcases List.mem_append.mp ha with ha1 | ha2
            · rcases List.mem_map.mp ha1 with ⟨p, hp, rfl⟩; exact hnotu_tail2 p hp
            · exact hnotu_bQ a ha2
          have hnb : b.succ.succ ≠ u' := by
            rcases List.mem_append.mp hb with hb1 | hb2
            · rcases List.mem_map.mp hb1 with ⟨p, hp, rfl⟩; exact hnotu_tail2 p hp
            · exact hnotu_bQ b hb2
          exact hab ((hz'_sc_nonu a b hna hnb).mp hsc)) hbQpw_cons.2
  · -- bQ' incidences
    intro v hv
    rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
    exact (hface_old fQ a).mpr (hbQf a ha)
  · -- bQ' degrees
    rw [List.map_map]
    have : List.map (oL z' ∘ fun v : Fin d => v.succ.succ) bQ = bQ.map (oL z) := by
      apply List.map_congr_left; intro a ha; exact hz'_oL_nonu a (hnotu_bQ a ha)
    rw [this, hbQmap]
  · -- fullCycleType z'
    dsimp only [z']; rw [hfz', hfz]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel

private lemma subdiv_iter {d p0 q0 : ℕ} {W_act B_act b_fixed c_fixed wQ_degs bQ_degs : Multiset ℕ}
    (hbase : HasSubdivCore d p0 q0 W_act B_act b_fixed c_fixed wQ_degs bQ_degs) (k : ℕ) :
    HasSubdivCore (d + 2 * k) (p0 + k) (q0 + k)
      (W_act + Multiset.replicate k 2) (B_act + Multiset.replicate k 2)
      b_fixed c_fixed wQ_degs bQ_degs := by
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hstep := subdiv_step ih
    have hd : d + 2 * k + 2 = d + 2 * (k + 1) := by omega
    have hp : p0 + k + 1 = p0 + (k + 1) := by omega
    have hq : q0 + k + 1 = q0 + (k + 1) := by omega
    have hW : 2 ::ₘ (W_act + Multiset.replicate k 2) = W_act + Multiset.replicate (k + 1) 2 := by
      rw [Multiset.replicate_succ]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    have hB : 2 ::ₘ (B_act + Multiset.replicate k 2) = B_act + Multiset.replicate (k + 1) 2 := by
      rw [Multiset.replicate_succ]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    rw [hd, hp, hq, hW, hB] at hstep
    exact hstep

private lemma subdiv_to_dual {d p0 q0 : ℕ} {W B bf cf wQ bQ : Multiset ℕ}
    (h : HasSubdivCore d p0 q0 W B bf cf wQ bQ) :
    HasDualCore d p0 q0 W B (wQ + bf) (bQ + cf) := by
  rcases h with ⟨x, y, z, fP, fQ, u, wBoth, bTail, _, _,
    hxyz, htr, hne, hoP, hoQ, hfx, _, _, _, hwpw, hwf, hwmap, hbpw, hbf, hbmap,
    _, _, _, hfy, _, _, _, hfz⟩
  refine ⟨x, y, z, fP, fQ, wBoth, (u, z u) :: bTail, hxyz, htr, hne, hoP, hoQ, hfx,
    hwpw, hwf, hwmap, by rw [hfy]; abel, hbpw, hbf, hbmap, by rw [hfz]; abel⟩

private lemma subdiv_to_faceP {d p0 q0 : ℕ} {W B bf cf wQ bQ : Multiset ℕ}
    (h : HasSubdivCore d p0 q0 W B bf cf wQ bQ) :
    HasFaceCore d p0 {q0, 1} W B (wQ + bf) (bQ + cf) := by
  rcases h with ⟨x, y, z, fP, fQ, u, wBoth, bTail, _, _,
    hxyz, htr, _, hoP, _, hfx, _, _, _, hwpw, hwf, hwmap, hbpw, hbf, hbmap,
    _, _, _, hfy, _, _, _, hfz⟩
  refine ⟨x, y, z, fP, wBoth.map Prod.fst, ((u, z u) :: bTail).map Prod.fst,
    hxyz, htr, hoP, hfx,
    List.Pairwise.map Prod.fst (fun _ _ h => h) hwpw,
    fun v hv => by rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩; exact (hwf a ha).2.1,
    by rw [List.map_map]; exact hwmap,
    by rw [hfy]; abel,
    List.Pairwise.map Prod.fst (fun _ _ h => h) hbpw,
    fun v hv => by rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩; exact (hbf a ha).2.1,
    by rw [List.map_map]; exact hbmap,
    by rw [hfz]; abel⟩

private lemma subdiv_to_faceQ {d p0 q0 : ℕ} {W B bf cf wQ bQ : Multiset ℕ}
    (h : HasSubdivCore d p0 q0 W B bf cf wQ bQ) :
    HasFaceCore d q0 {p0, 1} (W + wQ) (B + bQ) bf cf := by
  rcases h with ⟨x, y, z, fP, fQ, u, wBoth, bTail, wQ_L, bQ_L,
    hxyz, htr, _, _, hoQ, hfx, _, _, _, _, hwf, hwmap, _, hbf, hbmap,
    hwQpw, hwQf, hwQmap, hfy, hbQpw, hbQf, hbQmap, hfz⟩
  have hfx' : fullCycleType x = q0 ::ₘ {p0, 1} := by rw [hfx]; exact Multiset.cons_swap p0 q0 {1}
  have hw2 : ((wBoth.map Prod.snd ++ wQ_L).map (oL y) : Multiset ℕ) = W + wQ := by
    rw [List.map_append, ← Multiset.coe_add, hwQmap, List.map_map]
    have : List.map (oL y ∘ Prod.snd) wBoth = wBoth.map (fun p => oL y p.1) := by
      apply List.map_congr_left; intro a ha; exact (oL_of_sameCycle (hwf a ha).1).symm
    rw [this, hwmap]
  have hb2 : ((((u, z u) :: bTail).map Prod.snd ++ bQ_L).map (oL z) : Multiset ℕ) = B + bQ := by
    rw [List.map_append, ← Multiset.coe_add, hbQmap, List.map_map]
    have : List.map (oL z ∘ Prod.snd) ((u, z u) :: bTail) =
        ((u, z u) :: bTail).map (fun p => oL z p.1) := by
      apply List.map_congr_left; intro a ha; exact (oL_of_sameCycle (hbf a ha).1).symm
    rw [this, hbmap]
  refine ⟨x, y, z, fQ, wBoth.map Prod.snd ++ wQ_L, ((u, z u) :: bTail).map Prod.snd ++ bQ_L,
    hxyz, htr, hoQ, hfx', hwQpw, ?_, hw2, hfy, hbQpw, ?_, hb2, hfz⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · rcases List.mem_map.mp hv1 with ⟨a, ha, rfl⟩; exact (hwf a ha).2.2
    · exact hwQf v hv2
  · intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · rcases List.mem_map.mp hv1 with ⟨a, ha, rfl⟩; exact (hbf a ha).2.2
    · exact hbQf v hv2

/-! ### Three Concrete Base Maps (`d = 3, 4, 6`) -/

private lemma base_theta :
    HasSubdivCore 3 1 1 {3} {3} 0 0 0 0 := by
  let y : Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  let z : Perm (Fin 3) := y⁻¹
  let x : Perm (Fin 3) := 1
  have hxyz : x * y * z = 1 := by simp [x, z]
  have hy_val : y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 0 := by decide
  have hz_val : z 0 = 2 ∧ z 1 = 0 ∧ z 2 = 1 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 3)))
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have h0 : ∀ i : Fin 3, ∃ g ∈ G, g 0 = i := fun i => by
      fin_cases i
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩
    rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hx_sc : ∀ a b : Fin 3, x.SameCycle a b ↔ a = b := fun a b => by
    simp [x, Equiv.Perm.SameCycle]
  have hoL_x : ∀ a : Fin 3, oL x a = 1 := fun a => (oL_eq_one_iff x a).mpr rfl
  have hfx : fullCycleType x = {1, 1, 1} := by
    simp [fullCycleType, x]
  have hy_sc_all : ∀ a b : Fin 3, y.SameCycle a b := by
    have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
    have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
    have h0a : ∀ t : Fin 3, y.SameCycle 0 t := fun t => by
      fin_cases t
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
    intro a b
    exact (h0a a).symm.trans (h0a b)
  have hz_sc_all : ∀ a b : Fin 3, z.SameCycle a b := fun a b =>
    (sameCycle_inv_iff y a b).mpr (hy_sc_all a b)
  have hoL_y : ∀ a : Fin 3, oL y a = 3 := fun a => by
    have horb : orbSet y a = Finset.univ := by ext b; simp [mem_orbSet, hy_sc_all]
    simp [oL, horb]
  have hoL_z : ∀ a : Fin 3, oL z a = 3 := fun a => by rw [oL_inv, hoL_y]
  have hy_cyc : y.IsCycle := by
    refine ⟨0, by simp [hy_val.1], fun b _ => hy_sc_all 0 b⟩
  have hy_supp : y.support = Finset.univ := by
    ext b; simp only [mem_support, Finset.mem_univ, iff_true]
    fin_cases b <;> simp [hy_val.1, hy_val.2.1, hy_val.2.2]
  have hfy : fullCycleType y = {3} := by
    simp [fullCycleType, hy_cyc.cycleType, hy_supp]
  have hfz : fullCycleType z = {3} := by rw [fullCycleType_inv, hfy]
  refine ⟨x, y, z, 2, 1, 1, [(1, 0)], [], [], [],
    hxyz, htr, by rw [hx_sc]; decide, hoL_x 2, hoL_x 1, hfx,
    by rw [hx_sc, hy_val.2.1], by rw [hx_sc, hz_val.2.1, hy_val.1], by rw [hz_val.2.1]; decide,
    by simp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hy_sc_all 1 0, by rw [hx_sc, hy_val.2.1], by rw [hx_sc, hy_val.1]⟩,
    by simp [hoL_y],
    by simp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hz_sc_all 1 (z 1), by rw [hx_sc, hy_val.2.1], by rw [hx_sc, hz_val.2.1, hy_val.1]⟩,
    by simp [hoL_z],
    by simp, by simp, by simp, by simpa using hfy,
    by simp, by simp, by simp, by simpa using hfz⟩

private lemma base_fig8 :
    HasSubdivCore 4 1 2 {4} {2} 0 0 0 {2} := by
  let y : Perm (Fin 4) :=
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3
  let z : Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
  let x : Perm (Fin 4) := (y * z)⁻¹
  have hxyz : x * y * z = 1 := by simp [x, mul_assoc]
  have hy_val : y 0 = 1 ∧ y 1 = 2 ∧ y 2 = 3 ∧ y 3 = 0 := by decide
  have hz_val : z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 3 ∧ z 3 = 2 := by decide
  have hx_val : x 0 = 2 ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 3 := by decide
  have htr : Transitive x y z := by
    rw [transitive_iff_yz hxyz]
    let G := Subgroup.closure ({y, z} : Set (Perm (Fin 4)))
    have hyG : y ∈ G := Subgroup.subset_closure (by simp)
    have h0 : ∀ i : Fin 4, ∃ g ∈ G, g 0 = i := fun i => by
      fin_cases i
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
      · exact ⟨y * (y * y), G.mul_mem hyG (G.mul_mem hyG hyG), by simp [hy_val.1, hy_val.2.1, hy_val.2.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩
    rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hx_eq : x = Equiv.swap (0 : Fin 4) 2 := by
    apply Equiv.ext; intro i; fin_cases i <;> decide
  have hfx : fullCycleType x = {1, 2, 1} := by
    have hct : x.cycleType = {2} := by rw [hx_eq]; exact cycleType_swap_eq (by decide)
    simp [fullCycleType, hct]
  have hfy : fullCycleType y = {4} := by
    have hsc : ∀ a b : Fin 4, y.SameCycle a b := by
      have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
      have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
      have h23 : y.SameCycle 2 3 := ⟨1, by simpa using hy_val.2.2.1⟩
      intro a b
      have h0a : ∀ t : Fin 4, y.SameCycle 0 t := fun t => by
        fin_cases t
        · exact SameCycle.refl _ _
        · exact h01
        · exact h01.trans h12
        · exact (h01.trans h12).trans h23
      exact (h0a a).symm.trans (h0a b)
    have hcyc : y.IsCycle := ⟨0, by simp [hy_val.1], fun b _ => hsc 0 b⟩
    have hsupp : y.support = Finset.univ := by
      ext b; simp only [mem_support, Finset.mem_univ, iff_true]
      fin_cases b <;> simp [hy_val.1, hy_val.2.1, hy_val.2.2.1, hy_val.2.2.2]
    simp [fullCycleType, hcyc.cycleType, hsupp]
  have hfz : fullCycleType z = {2, 2} := by
    have hdisj : (Equiv.swap (0 : Fin 4) 1).Disjoint (Equiv.swap (2 : Fin 4) 3) := by
      intro i; fin_cases i <;> decide
    have hct : z.cycleType = {2, 2} := by
      rw [show z = Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 from rfl,
        hdisj.cycleType_mul, cycleType_swap_eq (by decide),
        cycleType_swap_eq (by decide)]
      rfl
    simp [fullCycleType, hct]
  have hoL_x3 : oL x 3 = 1 := (oL_eq_one_iff x 3).mpr hx_val.2.2.2
  have hx02 : x.SameCycle 0 2 := ⟨1, by simpa using hx_val.1⟩
  have hoL_x0 : oL x 0 = 2 := by
    have horb : orbSet x 0 = {0, 2} := by
      ext b; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      fin_cases b
      · simp [SameCycle.refl]
      · simp; intro h; exact (by decide : (1 : Fin 4) ≠ 0) (h.symm.eq_of_left hx_val.2.1)
      · simp [hx02]
      · simp; intro h; exact (by decide : (3 : Fin 4) ≠ 0) (h.symm.eq_of_left hx_val.2.2.2)
    simp [oL, horb]
  have hne_x : ¬ x.SameCycle 3 0 := fun h => by
    have := h.eq_of_left hx_val.2.2.2; exact (by decide : (3 : Fin 4) ≠ 0) this
  have hy_sc23 : y.SameCycle 2 3 := ⟨1, by simpa using hy_val.2.2.1⟩
  have hoL_y2 : oL y 2 = 4 := by
    have h0a : ∀ t : Fin 4, y.SameCycle 0 t := fun t => by
      have h01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
      have h12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
      have h23 : y.SameCycle 2 3 := ⟨1, by simpa using hy_val.2.2.1⟩
      fin_cases t
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
    have horb : orbSet y 2 = Finset.univ := by
      ext b; simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact (h0a 2).symm.trans (h0a b)
    simp [oL, horb]
  have hz_sc23 : z.SameCycle 2 3 := ⟨1, by simpa using hz_val.2.2.1⟩
  have hz_sc01 : z.SameCycle 0 1 := ⟨1, by simpa using hz_val.1⟩
  have hz_not31 : ¬ z.SameCycle 3 1 := by
    intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hinv : ∀ n : ℕ, (z ^ n) 3 = 3 ∨ (z ^ n) 3 = 2 := by
      intro n; induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h3 | h2
        · right; rw [h3, hz_val.2.2.2]
        · left; rw [h2, hz_val.2.2.1]
    rcases hinv k with h3 | h2 <;> (rw [hk] at *; exact absurd ‹_› (by decide))
  have hoL_z2 : oL z 2 = 2 := by
    have horb : orbSet z 2 = {2, 3} := by
      ext b; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      fin_cases b
      · simp; intro h; exact hz_not31 (hz_sc23.symm.trans (h.trans hz_sc01))
      · simp; intro h; exact hz_not31 (hz_sc23.symm.trans h)
      · simp [SameCycle.refl]
      · simp [hz_sc23]
    simp [oL, horb]
  have hoL_z1 : oL z 1 = 2 := by
    have horb : orbSet z 1 = {0, 1} := by
      ext b; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      fin_cases b
      · simp [hz_sc01.symm]
      · simp [SameCycle.refl]
      · simp; intro h; exact hz_not31 (hz_sc23.symm.trans h.symm)
      · simp; intro h; exact hz_not31 h.symm
    simp [oL, horb]
  refine ⟨x, y, z, 3, 0, 2, [(2, 3)], [], [], [1],
    hxyz, htr, hne_x, hoL_x3, hoL_x0, hfx,
    by rw [hy_val.2.2.1], by rw [hz_val.2.2.1, hy_val.2.2.2], by rw [hz_val.2.2.1]; decide,
    by simp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hy_sc23, by rw [hy_val.2.2.1], by rw [hy_val.2.2.2]⟩,
    by simp [hoL_y2],
    by simp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hz_sc23, by rw [hy_val.2.2.1], by rw [hz_val.2.2.1, hy_val.2.2.2]⟩,
    by simp [hoL_z2],
    by simp, by simp, by simp, by simpa using hfy,
    by simp [hz_val.2.2.1, hz_not31],
    fun v hv => by simp only [List.mem_singleton] at hv; subst hv; rw [hy_val.2.1]; exact hx02,
    by simp [hoL_z1],
    by simpa using hfz⟩

private lemma base_dumbEven1 :
    HasSubdivCore 6 1 4 {3} {2} 0 0 {3} {2, 2} := by
  let y : Perm (Fin 6) :=
    (Equiv.swap (0 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 2) *
    (Equiv.swap (3 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 5)
  let z : Perm (Fin 6) :=
    Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5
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
    have h0 : ∀ i : Fin 6, ∃ g ∈ G, g 0 = i := fun i => by
      fin_cases i
      · exact ⟨1, G.one_mem, rfl⟩
      · exact ⟨y, hyG, hy_val.1⟩
      · exact ⟨y * y, G.mul_mem hyG hyG, by simp [hy_val.1, hy_val.2.1]⟩
      · exact ⟨z * (y * y), G.mul_mem hzG (G.mul_mem hyG hyG), by simp [hy_val.1, hy_val.2.1, hz_val.2.2.1]⟩
      · exact ⟨y * (z * (y * y)), G.mul_mem hyG (G.mul_mem hzG (G.mul_mem hyG hyG)),
          by simp [hy_val.1, hy_val.2.1, hz_val.2.2.1, hy_val.2.2.2.1]⟩
      · exact ⟨z * (y * (z * (y * y))), G.mul_mem hzG (G.mul_mem hyG (G.mul_mem hzG (G.mul_mem hyG hyG))),
          by simp [hy_val.1, hy_val.2.1, hz_val.2.2.1, hy_val.2.2.2.1, hz_val.2.2.2.2.1]⟩
    intro i j
    rcases h0 i with ⟨gi, hgi, hi⟩
    rcases h0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  -- x-cycles: (0 3 4 2), (1), (5)
  have hx03 : x.SameCycle 0 3 := ⟨1, by simpa using hx_val.1⟩
  have hx34 : x.SameCycle 3 4 := ⟨1, by simpa using hx_val.2.2.2.1⟩
  have hx42 : x.SameCycle 4 2 := ⟨1, by simpa using hx_val.2.2.2.2.1⟩
  have hx_orb0 : orbSet x 0 = {0, 2, 3, 4} := by
    ext b; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b
    · simp [SameCycle.refl]
    · simp; intro h; exact (by decide : (1 : Fin 6) ≠ 0) (h.symm.eq_of_left hx_val.2.1)
    · simp [hx03.trans (hx34.trans hx42)]
    · simp [hx03]
    · simp [hx03.trans hx34]
    · simp; intro h; exact (by decide : (5 : Fin 6) ≠ 0) (h.symm.eq_of_left hx_val.2.2.2.2.2)
  have hoL_x0 : oL x 0 = 4 := by simp [oL, hx_orb0]
  have hoL_x5 : oL x 5 = 1 := (oL_eq_one_iff x 5).mpr hx_val.2.2.2.2.2
  have hne_x : ¬ x.SameCycle 5 0 := fun h =>
    (by decide : (5 : Fin 6) ≠ 0) (h.eq_of_left hx_val.2.2.2.2.2)
  have hfx : fullCycleType x = {1, 4, 1} := by
    have hsupp : x.support = {0, 2, 3, 4} := by
      ext b; simp only [mem_support, Finset.mem_insert, Finset.mem_singleton]
      fin_cases b <;> decide
    have hcyc : x.IsCycle := by
      refine ⟨0, by simp [hx_val.1], fun b hb => ?_⟩
      have hb' : b ∈ x.support := mem_support.mpr hb
      rw [hsupp] at hb'
      exact mem_orbSet.mp (hx_orb0 ▸ hb')
    have hct : x.cycleType = {4} := by rw [hcyc.cycleType, hsupp]; decide
    simp [fullCycleType, hct]
  -- y-cycles: (0 1 2) and (3 4 5)
  have hy_sc01 : y.SameCycle 0 1 := ⟨1, by simpa using hy_val.1⟩
  have hy_sc12 : y.SameCycle 1 2 := ⟨1, by simpa using hy_val.2.1⟩
  have hy_sc34 : y.SameCycle 3 4 := ⟨1, by simpa using hy_val.2.2.2.1⟩
  have hy_sc45 : y.SameCycle 4 5 := ⟨1, by simpa using hy_val.2.2.2.2.1⟩
  have hy_not31 : ¬ y.SameCycle 3 1 := by
    intro h; obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hinv : ∀ n : ℕ, (y ^ n) 3 = 3 ∨ (y ^ n) 3 = 4 ∨ (y ^ n) 3 = 5 := by
      intro n; induction n with
      | zero => left; rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h3 | h4 | h5
        · right; left; rw [h3, hy_val.2.2.2.1]
        · right; right; rw [h4, hy_val.2.2.2.2.1]
        · left; rw [h5, hy_val.2.2.2.2.2]
    rcases hinv k with h3 | h4 | h5 <;> (rw [hk] at *; exact absurd ‹_› (by decide))
  have hoL_y4 : oL y 4 = 3 := by
    have horb : orbSet y 4 = {3, 4, 5} := by
      ext b; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      fin_cases b
      · simp; intro h; exact hy_not31 (hy_sc34.trans (h.trans hy_sc01))
      · simp; intro h; exact hy_not31 (hy_sc34.trans h)
      · simp; intro h; exact hy_not31 (hy_sc34.trans (h.trans hy_sc12.symm))
      · simp [hy_sc34.symm]
      · simp [SameCycle.refl]
      · simp [hy_sc45]
    simp [oL, horb]
  have hoL_y1 : oL y 1 = 3 := by
    have horb : orbSet y 1 = {0, 1, 2} := by
      ext b; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      fin_cases b
      · simp [hy_sc01.symm]
      · simp [SameCycle.refl]
      · simp [hy_sc12]
      · simp; intro h; exact hy_not31 h.symm
      · simp; intro h; exact hy_not31 (hy_sc34.trans h.symm)
      · simp; intro h; exact hy_not31 ((hy_sc34.trans hy_sc45).trans h.symm)
    simp [oL, horb]
  have hfy : fullCycleType y = {3, 3} := by
    let c1 : Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 2
    let c2 : Perm (Fin 6) := Equiv.swap (3 : Fin 6) 4 * Equiv.swap (4 : Fin 6) 5
    have hdisj : c1.Disjoint c2 := by intro i; fin_cases i <;> decide
    have hc1_supp : c1.support = {0, 1, 2} := by ext i; fin_cases i <;> decide
    have hc2_supp : c2.support = {3, 4, 5} := by ext i; fin_cases i <;> decide
    have hc1_cyc : c1.IsCycle := by
      refine ⟨0, by decide, fun b hb => ?_⟩
      have hb' : b ∈ c1.support := mem_support.mpr hb
      rw [hc1_supp] at hb'
      have h01 : c1.SameCycle 0 1 := ⟨1, by decide⟩
      have h12 : c1.SameCycle 1 2 := ⟨1, by decide⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact h01
      · exact h01.trans h12
    have hc2_cyc : c2.IsCycle := by
      refine ⟨3, by decide, fun b hb => ?_⟩
      have hb' : b ∈ c2.support := mem_support.mpr hb
      rw [hc2_supp] at hb'
      have h34 : c2.SameCycle 3 4 := ⟨1, by decide⟩
      have h45 : c2.SameCycle 4 5 := ⟨1, by decide⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with rfl | rfl | rfl
      · exact SameCycle.refl _ _
      · exact h34
      · exact h34.trans h45
    have hct : y.cycleType = {3, 3} := by
      rw [show y = c1 * c2 from rfl, hdisj.cycleType_mul, hc1_cyc.cycleType, hc2_cyc.cycleType,
        hc1_supp, hc2_supp]
      decide
    simp [fullCycleType, hct]
  -- z-cycles: (0 1), (2 3), (4 5)
  have hz_sc01 : z.SameCycle 0 1 := ⟨1, by simpa using hz_val.1⟩
  have hz_sc23 : z.SameCycle 2 3 := ⟨1, by simpa using hz_val.2.2.1⟩
  have hz_sc45 : z.SameCycle 4 5 := ⟨1, by simpa using hz_val.2.2.2.2.1⟩
  have hz_pair_inv : ∀ a b : Fin 6, z a = b → z b = a → ∀ n : ℕ, (z ^ n) a = a ∨ (z ^ n) a = b := by
    intro a b hab hba n
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with ha | hb
      · right; rw [ha, hab]
      · left; rw [hb, hba]
  have hz_not : ∀ a b c : Fin 6, z a = b → z b = a → c ≠ a → c ≠ b → ¬ z.SameCycle a c := by
    intro a b c hab hba hca hcb h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rcases hz_pair_inv a b hab hba k with h1 | h2
    · exact hca (hk.symm.trans h1)
    · exact hcb (hk.symm.trans h2)
  have hoL_z_pair : ∀ a b : Fin 6, z a = b → z b = a → a ≠ b → oL z a = 2 := by
    intro a b hab hba hne
    have horb : orbSet z a = {a, b} := by
      ext c; simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hsc
        by_contra hc; push Not at hc
        exact hz_not a b c hab hba hc.1 hc.2 hsc
      · rintro (rfl | rfl)
        · exact SameCycle.refl z _
        · exact ⟨1, by simpa using hab⟩
    simp [oL, horb, Finset.card_pair hne]
  have hfz : fullCycleType z = {2, 2, 2} := by
    have hd1 : (Equiv.swap (0 : Fin 6) 1).Disjoint (Equiv.swap (2 : Fin 6) 3) := by
      intro i; fin_cases i <;> decide
    have hd2 : (Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 3).Disjoint
        (Equiv.swap (4 : Fin 6) 5) := by intro i; fin_cases i <;> decide
    have hct : z.cycleType = {2, 2, 2} := by
      rw [show z = (Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 3) * Equiv.swap (4 : Fin 6) 5
            from rfl,
        hd2.cycleType_mul, hd1.cycleType_mul,
        cycleType_swap_eq (by decide), cycleType_swap_eq (by decide),
        cycleType_swap_eq (by decide)]
      decide
    simp [fullCycleType, hct]
  refine ⟨x, y, z, 5, 0, 4, [(4, 3)], [], [1], [1, 2],
    hxyz, htr, hne_x, hoL_x5, hoL_x0, hfx,
    by rw [hy_val.2.2.2.2.1], by rw [hz_val.2.2.2.2.1, hy_val.2.2.2.2.2]; exact hx03,
    by rw [hz_val.2.2.2.2.1]; decide,
    by simp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hy_sc34.symm, by rw [hy_val.2.2.2.2.1], by rw [hy_val.2.2.2.1]; exact hx03.trans hx34⟩,
    by simp [hoL_y4],
    by simp, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨hz_sc45, by rw [hy_val.2.2.2.2.1], by rw [hz_val.2.2.2.2.1, hy_val.2.2.2.2.2]; exact hx03⟩,
    by simp [hoL_z_pair 4 5 hz_val.2.2.2.2.1 hz_val.2.2.2.2.2 (by decide)],
    by simp [hy_not31],
    fun v hv => by simp only [List.mem_singleton] at hv; subst hv; rw [hy_val.2.1]; exact hx03.trans (hx34.trans hx42),
    by simp [hoL_y1],
    by simpa using hfy,
    by
      simp only [hz_val.2.2.2.2.1, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff]
      refine ⟨⟨hz_not 5 4 1 hz_val.2.2.2.2.2 hz_val.2.2.2.2.1 (by decide) (by decide),
               hz_not 5 4 2 hz_val.2.2.2.2.2 hz_val.2.2.2.2.1 (by decide) (by decide)⟩,
              hz_not 1 0 2 hz_val.2.1 hz_val.1 (by decide) (by decide), fun _ => trivial⟩,
    fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [hy_val.2.1]; exact hx03.trans (hx34.trans hx42)
      · rw [hy_val.2.2.1],
    by simp [hoL_z_pair 1 0 hz_val.2.1 hz_val.1 (by decide),
             hoL_z_pair 2 3 hz_val.2.2.1 hz_val.2.2.2.1 (by decide), mcoe_cons],
    by simpa using hfz⟩

private lemma core_theta (m : ℕ) (hm : 1 ≤ m) :
    HasSubdivCore (2 * m + 1) m m
      (3 ::ₘ Multiset.replicate (m - 1) 2) (3 ::ₘ Multiset.replicate (m - 1) 2) 0 0 0 0 := by
  have h := subdiv_iter base_theta (m - 1)
  have hd : 3 + 2 * (m - 1) = 2 * m + 1 := by omega
  have hp : 1 + (m - 1) = m := by omega
  have hW : ({3} : Multiset ℕ) + Multiset.replicate (m - 1) 2 = 3 ::ₘ Multiset.replicate (m - 1) 2 :=
    Multiset.singleton_add 3 _
  rw [hd, hp, hW] at h
  exact h

private lemma core_fig8 (m : ℕ) (hm : 1 ≤ m) :
    HasSubdivCore (2 * m + 2) m (m + 1)
      (4 ::ₘ Multiset.replicate (m - 1) 2) (Multiset.replicate m 2) 0 0 0 {2} := by
  have h := subdiv_iter base_fig8 (m - 1)
  have hd : 4 + 2 * (m - 1) = 2 * m + 2 := by omega
  have hp : 1 + (m - 1) = m := by omega
  have hq : 2 + (m - 1) = m + 1 := by omega
  have hW : ({4} : Multiset ℕ) + Multiset.replicate (m - 1) 2 = 4 ::ₘ Multiset.replicate (m - 1) 2 :=
    Multiset.singleton_add 4 _
  have hB : ({2} : Multiset ℕ) + Multiset.replicate (m - 1) 2 = Multiset.replicate m 2 := by
    rw [show m = (m - 1) + 1 by omega, Multiset.replicate_succ]; exact Multiset.singleton_add 2 _
  rw [hd, hp, hq, hW, hB] at h
  exact h

private lemma core_fig8_digon_leaves (r : ℕ) :
    HasDualCore (4 + r) 1 (2 + r) {4} {2} (Multiset.replicate r 1) {2 + r} := by
  rcases base_fig8 with ⟨x, y, z, fP, fQ, u, wBoth, bTail, wQ, bQ,
    hxyz, htr, hne, hoP, hoQ, hfx, _, _, _, hwpw, hwf, hwmap, hbpw, hbf, hbmap,
    _, _, hwQmap, hfy, hbQpw, hbQf, hbQmap, hfz⟩
  have hbQ1 : ∃ e : Fin 4, bQ = [e] ∧ oL z e = 2 := by
    cases bQ with
    | nil => simp at hbQmap
    | cons e t =>
      simp only [List.map_cons, mcoe_cons] at hbQmap
      have ht : t = [] := by
        have hcard := congrArg Multiset.card hbQmap
        simp at hcard
        exact hcard
      subst ht
      simp only [List.map_nil, Multiset.coe_nil, Multiset.cons_zero] at hbQmap
      exact ⟨e, rfl, Multiset.singleton_inj.mp hbQmap⟩
  rcases hbQ1 with ⟨e, rfl, hoe⟩
  have hbase : HasDualCore 4 2 1 {4} {2} 0 {2} :=
    dual_swap_PQ (subdiv_to_dual base_fig8)
  -- Apply dual_opB_fixed_P on swapped (fQ, fP) with e in bQ!
  have hsw := dual_swap_PQ (subdiv_to_dual base_fig8)
  -- Extract e disjointness from hbQpw
  have hedisj : ∀ p ∈ ((u, z u) :: bTail).map Prod.swap, ¬ z.SameCycle e p.1 := by
    intro p hp hsc
    rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩
    have hmem : a.2 ∈ ((u, z u) :: bTail).map Prod.snd := List.mem_map_of_mem ha
    have hpw_app := List.pairwise_append.mp hbQpw
    exact hpw_app.2.2 a.2 hmem e List.mem_cons_self hsc.symm
  have hfx' : fullCycleType x = {2, 1, 1} := by
    rw [hfx]; exact Multiset.cons_swap 1 2 {1}
  have hwpw' : (wBoth.map Prod.swap).Pairwise (fun a b => ¬ y.SameCycle a.1 b.1) :=
    pairwise_map_swap hwpw (fun p hp => (hwf p hp).1)
  have hbpw' : (((u, z u) :: bTail).map Prod.swap).Pairwise (fun a b => ¬ z.SameCycle a.1 b.1) :=
    pairwise_map_swap hbpw (fun p hp => (hbf p hp).1)
  have hres := dual_opB_fixed_P hsw x y z fQ fP e (wBoth.map Prod.swap) (((u, z u) :: bTail).map Prod.swap)
    hxyz htr (fun h => hne h.symm) hoQ hoP hfx' hwpw'
    (fun p hp => by rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩; rcases hwf a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩)
    (by
      rw [List.map_map]
      have : List.map ((fun p => oL y p.1) ∘ Prod.swap) wBoth = wBoth.map (fun p => oL y p.1) := by
        apply List.map_congr_left; intro a ha; exact (oL_of_sameCycle (hwf a ha).1).symm
      rw [this, hwmap])
    (by simpa using hfy)
    hbpw'
    (fun p hp => by rcases List.mem_map.mp hp with ⟨a, ha, rfl⟩; rcases hbf a ha with ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3, h2⟩)
    (by
      rw [List.map_map]
      have : List.map ((fun p => oL z p.1) ∘ Prod.swap) ((u, z u) :: bTail) =
          ((u, z u) :: bTail).map (fun p => oL z p.1) := by
        apply List.map_congr_left; intro a ha; exact (oL_of_sameCycle (hbf a ha).1).symm
      rw [this, hbmap])
    hedisj (hbQf e List.mem_cons_self) 2 0 hoe (by simpa using hfz) r
  have hres' := dual_swap_PQ hres
  simpa using hres'

private lemma core_dumbEven1 (m : ℕ) (hm : 1 ≤ m) :
    HasSubdivCore (2 * m + 4) m (m + 3)
      (3 ::ₘ Multiset.replicate (m - 1) 2) (Multiset.replicate m 2) 0 0 {3} {2, 2} := by
  have h := subdiv_iter base_dumbEven1 (m - 1)
  have hd : 6 + 2 * (m - 1) = 2 * m + 4 := by omega
  have hp : 1 + (m - 1) = m := by omega
  have hq : 4 + (m - 1) = m + 3 := by omega
  have hW : ({3} : Multiset ℕ) + Multiset.replicate (m - 1) 2 = 3 ::ₘ Multiset.replicate (m - 1) 2 :=
    Multiset.singleton_add 3 _
  have hB : ({2} : Multiset ℕ) + Multiset.replicate (m - 1) 2 = Multiset.replicate m 2 := by
    rw [show m = (m - 1) + 1 by omega, Multiset.replicate_succ]; exact Multiset.singleton_add 2 _
  rw [hd, hp, hq, hW, hB] at h
  exact h


/-! ### Section 6: Greedy Subset-Sum, Sorted-List Splits, and Excess-Leaf Helpers -/

private lemma greedy_basic {M k : ℕ} (hk : M ≤ k + 1) :
    ∀ (L : Multiset ℕ), (∀ x ∈ L, x ≤ M) → ∀ T : ℕ, T ≤ L.sum + k →
      ∃ (SP SQ : Multiset ℕ) (j : ℕ), SP + SQ = L ∧ j ≤ k ∧ SP.sum + j = T := by
  intro L
  induction L using Multiset.induction_on with
  | empty =>
    intro _ T hT
    exact ⟨0, 0, T, by simp, by simpa using hT, by simp⟩
  | cons x R ih =>
    intro hle T hT
    have hxM : x ≤ M := hle x (by simp)
    have hR : ∀ y ∈ R, y ≤ M := fun y hy => hle y (Multiset.mem_cons_of_mem hy)
    by_cases hleR : T ≤ R.sum + k
    · rcases ih hR T hleR with ⟨SP, SQ, j, hadd, hjk, hsum⟩
      exact ⟨SP, x ::ₘ SQ, j, by rw [← hadd]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel, hjk, hsum⟩
    · have hxT : x ≤ T := by omega
      have hT' : T - x ≤ R.sum + k := by simp at hT; omega
      rcases ih hR (T - x) hT' with ⟨SP, SQ, j, hadd, hjk, hsum⟩
      exact ⟨x ::ₘ SP, SQ, j, by rw [← hadd]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
        hjk, by simp; omega⟩

private lemma greedy_helper {M k : ℕ} (hk : M ≤ k + 2) {L : Multiset ℕ}
    (hle : ∀ x ∈ L, x ≤ M) (hhelp : ∃ s ∈ L, 1 ≤ s ∧ s < M)
    {T : ℕ} (hT : T ≤ L.sum + k) :
    ∃ (SP SQ : Multiset ℕ) (j : ℕ), SP + SQ = L ∧ j ≤ k ∧ SP.sum + j = T := by
  rcases hhelp with ⟨s, hs_mem, hs1, hsM⟩
  obtain ⟨R, hL_eq⟩ := Multiset.exists_cons_of_mem hs_mem
  have hR : ∀ x ∈ R, x ≤ M := fun x hx => hle x (hL_eq ▸ Multiset.mem_cons_of_mem hx)
  have hT' : T ≤ R.sum + (s + k) := by rw [hL_eq] at hT; simp at hT; omega
  rcases greedy_basic (M := M) (k := s + k) (by omega) R hR T hT' with ⟨SP, SQ, r, hadd, hr, hsum⟩
  by_cases hrk : r ≤ k
  · exact ⟨SP, s ::ₘ SQ, r, by rw [hL_eq, ← hadd]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel, hrk, hsum⟩
  · have hsr : s ≤ r := by omega
    exact ⟨s ::ₘ SP, SQ, r - s, by rw [hL_eq, ← hadd]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
      by omega, by simp; omega⟩

private lemma greedy_twos :
    ∀ (L : Multiset ℕ), (∀ x ∈ L, x = 2) → ∀ T : ℕ, T % 2 = 0 → T ≤ L.sum →
      ∃ (SP SQ : Multiset ℕ), SP + SQ = L ∧ SP.sum = T := by
  intro L
  induction L using Multiset.induction_on with
  | empty =>
    intro _ T _ hT
    exact ⟨0, 0, by simp, by simp at hT ⊢; omega⟩
  | cons x R ih =>
    intro h2 T hev hT
    have hx : x = 2 := h2 x (by simp)
    have hR : ∀ y ∈ R, y = 2 := fun y hy => h2 y (Multiset.mem_cons_of_mem hy)
    by_cases hT0 : T = 0
    · exact ⟨0, x ::ₘ R, by simp, by simp [hT0]⟩
    · have h2T : 2 ≤ T := by omega
      rcases ih hR (T - 2) (by omega) (by simp [hx] at hT; omega) with ⟨SP, SQ, hadd, hsum⟩
      exact ⟨x ::ₘ SP, SQ, by rw [← hadd]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel,
        by simp [hx]; omega⟩

private lemma split_ones_pair {n1 R_B j : ℕ} (hj : j ≤ n1 + R_B) :
    ∃ s1P s1Q kP kQ : ℕ, s1P + s1Q = n1 ∧ kP + kQ = R_B ∧ s1P + kP = j :=
  ⟨min n1 j, n1 - min n1 j, j - min n1 j, R_B - (j - min n1 j),
    by omega, by omega, by omega⟩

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
      simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
    · have ha2 : 2 ≤ a := by omega
      rw [Multiset.filter_cons_of_pos s ha2, Multiset.count_cons_of_ne (by omega : 1 ≠ a)]
      conv_lhs => rw [hs]
      simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel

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

private lemma forall2_two_cons_replicate_two {c0 c1 m : ℕ} {L : List ℕ}
    (hlen : L.length = m + 1) (hm : 1 ≤ m) (hge : ∀ x ∈ L, 2 ≤ x)
    (hhead : ∀ a b t, L = a :: b :: t → c0 ≤ a ∧ c1 ≤ b) :
    List.Forall₂ (· ≤ ·) (c0 :: c1 :: List.replicate (m - 1) 2) L := by
  cases L with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen; omega
    | cons b t =>
      have hh := hhead a b t rfl
      exact List.Forall₂.cons hh.1 (List.Forall₂.cons hh.2
        (forall2_replicate_two (by simp at hlen; omega)
          (fun x hx => hge x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))))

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

private lemma toDesc_take_head_ge {M : Multiset ℕ} {k c a : ℕ} {t : List ℕ}
    (hk : 1 ≤ k) (hex : ∃ x ∈ M, c ≤ x) (ht : (toDesc M).take k = a :: t) : c ≤ a := by
  cases hdb : toDesc M with
  | nil => rw [hdb] at ht; simp at ht
  | cons h tl =>
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hdb, hk1] at ht; simp at ht
    exact toDesc_head_ge_of_exists hex (ht.1 ▸ hdb)

private lemma realize_dual_star_bundle {d0 p0 q0 d : ℕ} {a b c bf cf : Multiset ℕ}
    {w0 wg b0 bg : List ℕ} {SP SQ : Multiset ℕ} {kP kQ : ℕ}
    (hbase : HasDualCore d0 p0 q0 (w0 : Multiset ℕ) (b0 : Multiset ℕ) bf cf)
    (hwf : List.Forall₂ (· ≤ ·) w0 wg) (hbf : List.Forall₂ (· ≤ ·) b0 bg)
    (hsp : ∀ x ∈ SP, 1 ≤ x) (hsq : ∀ x ∈ SQ, 1 ≤ x)
    (hRW : SP.card + SQ.card = wg.sum - w0.sum)
    (hRB : kP + kQ = bg.sum - b0.sum)
    (hd : d0 + SP.sum + SQ.sum + kP + kQ = d)
    (ha : a = {p0 + SP.sum + kP, q0 + SQ.sum + kQ, 1})
    (hb : b = (wg : Multiset ℕ) + (bf + Multiset.replicate (SP.sum + SQ.sum - (wg.sum - w0.sum)) 1 +
      Multiset.replicate (bg.sum - b0.sum) 1))
    (hc : c = (bg : Multiset ℕ) + (SP + SQ + cf)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := dual_grow_stars (wg.sum - w0.sum) w0 wg SP SQ hbase hwf hsp hsq hRW rfl
  have h2 := dual_grow_leaves (bg.sum - b0.sum) b0 bg kP kQ h1 hbf hRB rfl
  have h3 := dual_to_realizable h2
  rw [← ha, ← hb, ← hc] at h3
  exact realizable_cast hd h3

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

/-! ### Section 7: The 12-Branch Complete Proof of `H1` -/

private lemma branch1B_l1 {d p q : ℕ} {b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hl1 : (b.filter (2 ≤ ·)).card = 1) (hb2_ge2 : 2 ≤ (c.filter (2 ≤ ·)).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b, 1 ≤ x := fun x hx => hb.1 x hx
  have hcpos : ∀ y ∈ c, 1 ≤ y := fun y hy => hc.1 y hy
  set l := (b.filter (2 ≤ ·)).card
  have hbd_len : (toDesc b).length = b.card := toDesc_length b
  have hcd_len : (toDesc c).length = c.card := toDesc_length c
  have hw2_le_b : l ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hb_sp := toDesc_drop_eq_ones hbpos
  set wg := (toDesc b).take l
  have hwg_len : wg.length = l := List.length_take_of_le (by rw [hbd_len]; omega)
  have hb_eq : (wg : Multiset ℕ) + Multiset.replicate (b.count 1) 1 = b := by
    dsimp only [wg, l]; rw [← hb_sp.2, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hb1_card : b.count 1 = b.card - l := by
    have := congrArg Multiset.card hb_eq; simp [hwg_len] at this; omega
  have hwg1 : ∃ b0, wg = [b0] ∧ 4 ≤ b0 := by
    cases hwg_eq : wg with
    | nil => simp [hwg_eq] at hwg_len; omega
    | cons b0 t =>
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by simp [hwg_eq] at hwg_len; omega)
      subst ht
      have hb0_sum : b0 + b.count 1 = d := by
        have := congrArg Multiset.sum hb_eq; simp [hwg_eq, hb.2.1] at this; exact this
      have : 4 ≤ b0 := by omega
      exact ⟨b0, rfl, this⟩
  rcases hwg1 with ⟨b0, hwg1_eq, hb0_ge4⟩
  have hcd_ge2 : 2 ≤ (toDesc c).length := by rw [hcd_len]; omega
  cases hdc : toDesc c with
  | nil => simp [hdc] at hcd_ge2
  | cons c0 rest =>
    cases rest with
    | nil => simp [hdc] at hcd_ge2
    | cons c1 rest2 =>
      have hc0_ge2 : 2 ≤ c0 := by
        have h := toDesc_take_ge2 (M := c) (k := 2) hb2_ge2
        exact h c0 (by rw [hdc]; simp)
      have hc1_ge2 : 2 ≤ c1 := by
        have h := toDesc_take_ge2 (M := c) (k := 2) hb2_ge2
        exact h c1 (by rw [hdc]; simp)
      have hc1_le_c0 : c1 ≤ c0 := (List.pairwise_cons.mp (hdc ▸ toDesc_pairwise c)).1 c1 List.mem_cons_self
      have hc_rest_le : ∀ y ∈ rest2, y ≤ c1 := fun y hy =>
        (List.pairwise_cons.mp (List.pairwise_cons.mp (hdc ▸ toDesc_pairwise c)).2).1 y hy
      have hc_sum_eq : c0 + c1 + rest2.sum = d := by
        have := toDesc_sum c; rw [hdc, hc.2.1] at this; simpa [add_assoc] using this
      have hc1_le_q : c1 ≤ q := by omega
      set r_dig := c1 - 2
      set c_rem2 : Multiset ℕ := (rest2 : Multiset ℕ)
      have hc_eq2 : ({c0} : Multiset ℕ) + ({c1} : Multiset ℕ) + c_rem2 = c := by
        have hcoe := toDesc_coe c; rw [hdc] at hcoe
        simp only [c_rem2, mcoe_cons, Multiset.insert_eq_cons, mcons_eq_add, add_assoc] at hcoe ⊢
        exact hcoe
      have hcr2_pos : ∀ y ∈ c_rem2, 1 ≤ y := fun y hy =>
        hcpos y (hc_eq2 ▸ Multiset.mem_add.mpr (Or.inr hy))
      have hcr2_sp := multiset_filter_ge2_split c_rem2 hcr2_pos
      set L2 := c_rem2.filter (2 ≤ ·)
      set n1c2 := c_rem2.count 1
      set R_B2 := c0 - 2
      have hc_rem2_sum : c_rem2.sum = rest2.sum := Multiset.sum_coe rest2
      have hL2_sum : L2.sum + n1c2 + R_B2 = d - 4 - r_dig := by
        have h1 : c_rem2.sum = L2.sum + n1c2 := by
          simpa using congrArg Multiset.sum hcr2_sp
        omega
      have hsplit2 : ∃ (SP SQ : Multiset ℕ) (j : ℕ),
          SP + SQ = L2 ∧ j ≤ n1c2 + R_B2 ∧ SP.sum + j = p - 1 := by
        by_cases hL20 : L2 = 0
        · exact ⟨0, 0, p - 1, by simp [hL20], by rw [hL20] at hL2_sum; simp at hL2_sum; omega, by simp⟩
        · have hL2_ne : toDesc L2 ≠ [] := fun h => hL20 (by rw [← toDesc_coe L2, h]; rfl)
          cases hdL2 : toDesc L2 with
          | nil => exact absurd hdL2 hL2_ne
          | cons M2 tL2 =>
            have hM2_mem : M2 ∈ L2 := mem_toDesc.mp (hdL2 ▸ List.mem_cons_self)
            have hM2_ge2 : 2 ≤ M2 := (Multiset.mem_filter.mp hM2_mem).2
            have hM2_le_c1 : M2 ≤ c1 := hc_rest_le M2 (Multiset.mem_coe.mp (Multiset.mem_filter.mp hM2_mem).1)
            have hL2_leM2 : ∀ x ∈ L2, x ≤ M2 := fun x hx =>
              list_head_ge_all (hdL2 ▸ toDesc_pairwise L2) x (hdL2 ▸ mem_toDesc.mpr hx)
            by_cases hgr2 : M2 ≤ n1c2 + R_B2 + 1
            · exact greedy_basic hgr2 L2 hL2_leM2 (p - 1) (by omega)
            · -- Forces c0 = c1 = M2 and n1c2 = 0 => by gcd(c) = 1, exists s in L2 with 2 <= s < M2!
              have hc0_eq : c0 = M2 := by omega
              have hc1_eq : c1 = M2 := by omega
              have hn1c2_0 : n1c2 = 0 := by omega
              have hc_ne0 : c ≠ 0 := multiset_ne_zero_of_mem (a := c0) (by rw [← hc_eq2]; simp)
              rcases exists_ne_of_gcd_one hc.2.2.2 hc_ne0 hM2_ge2 with ⟨s, hs_mem, hs_ne⟩
              have hs_in_rem : s ∈ c_rem2 := by
                rw [← hc_eq2] at hs_mem
                simp only [Multiset.mem_add, Multiset.mem_singleton] at hs_mem
                rcases hs_mem with (rfl | rfl) | hs'
                · exact absurd hc0_eq hs_ne
                · exact absurd hc1_eq hs_ne
                · exact hs'
              have hs2 : 2 ≤ s := by
                have hs1 : 1 ≤ s := hcpos s hs_mem
                by_contra hlt
                have hs_eq1 : s = 1 := by omega
                subst hs_eq1
                have : 0 < c_rem2.count 1 := Multiset.count_pos.mpr hs_in_rem
                omega
              have hs_L2 : s ∈ L2 := Multiset.mem_filter.mpr ⟨hs_in_rem, hs2⟩
              have hs_lt : s < M2 := lt_of_le_of_ne (hL2_leM2 s hs_L2) hs_ne
              exact greedy_helper (by omega) hL2_leM2 ⟨s, hs_L2, by omega, hs_lt⟩ (by omega)
      rcases hsplit2 with ⟨SP, SQ, j, hadd, hj, hsum⟩
      rcases split_ones_pair hj with ⟨s1P, s1Q, kP, kQ, hs1, hk, hsk⟩
      have hbase_f8 := core_fig8_digon_leaves r_dig
      have hbase_f8' : HasDualCore (4 + r_dig) 1 (2 + r_dig)
          (([4] : List ℕ) : Multiset ℕ) (([2] : List ℕ) : Multiset ℕ)
          (Multiset.replicate r_dig 1) {2 + r_dig} := by simpa using hbase_f8
      have hwf2 : List.Forall₂ (· ≤ ·) [4] [b0] := List.Forall₂.cons hb0_ge4 List.Forall₂.nil
      have hbf2 : List.Forall₂ (· ≤ ·) [2] [c0] := List.Forall₂.cons hc0_ge2 List.Forall₂.nil
      set SP' := SP + Multiset.replicate s1P 1
      set SQ' := SQ + Multiset.replicate s1Q 1
      have hsp_pos : ∀ x ∈ SP', 1 ≤ x := fun x hx => by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · have := (Multiset.mem_filter.mp (hadd ▸ Multiset.mem_add.mpr (Or.inl h1))).2; omega
        · have := (Multiset.mem_replicate.mp h2).2; omega
      have hsq_pos : ∀ x ∈ SQ', 1 ≤ x := fun x hx => by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · have := (Multiset.mem_filter.mp (hadd ▸ Multiset.mem_add.mpr (Or.inr h1))).2; omega
        · have := (Multiset.mem_replicate.mp h2).2; omega
      have hSPQ_eq : SP' + SQ' = c_rem2 := by
        calc SP' + SQ' = (SP + SQ) + (Multiset.replicate s1P 1 + Multiset.replicate s1Q 1) := by dsimp only [SP', SQ']; abel
          _ = L2 + Multiset.replicate n1c2 1 := by rw [hadd, ← Multiset.replicate_add, hs1]
          _ = c_rem2 := hcr2_sp.symm
      have hb0_eq_c : b0 - 4 = c_rem2.card := by
        have h1 : b0 + b.count 1 = d := by
          have := congrArg Multiset.sum hb_eq; simp [hwg1_eq, hb.2.1] at this; exact this
        have h2 : c_rem2.card + 2 = c.card := by
          have := congrArg Multiset.card hc_eq2; simp at this; omega
        omega
      have hRW2 : SP'.card + SQ'.card = [b0].sum - [4].sum := by
        have := congrArg Multiset.card hSPQ_eq; rw [Multiset.card_add] at this; simp; omega
      have hRB2 : kP + kQ = [c0].sum - [2].sum := by simp; omega
      have hSPQ_sum : SP'.sum + SQ'.sum = c_rem2.sum := by
        have := congrArg Multiset.sum hSPQ_eq; rwa [Multiset.sum_add] at this
      have hcr2_sum : c_rem2.sum = d - c0 - c1 := by omega
      have hb_rep_eq : Multiset.replicate r_dig 1 +
          Multiset.replicate (SP'.sum + SQ'.sum - ([b0].sum - [4].sum)) 1 +
          Multiset.replicate ([c0].sum - [2].sum) 1 =
          Multiset.replicate (b.count 1) 1 := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add]
        congr 1
        have h1 : b0 + b.count 1 = d := by
          have := congrArg Multiset.sum hb_eq; simp [hwg1_eq, hb.2.1] at this; exact this
        have hsp_ge := multiset_sum_ge_card hsp_pos
        have hsq_ge := multiset_sum_ge_card hsq_pos
        simp at hRW2 ⊢; omega
      exact realize_dual_star_bundle hbase_f8' hwf2 hbf2 hsp_pos hsq_pos hRW2 hRB2
        (by omega)
        (by
          have hsp'_sum : SP'.sum = SP.sum + s1P := by
            simp only [SP', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hp_eq : 1 + SP'.sum + kP = p := by omega
          have hq_eq : 2 + r_dig + SQ'.sum + kQ = q := by omega
          rw [hp_eq, hq_eq])
        (by rw [hb_rep_eq, ← hwg1_eq, hb_eq])
        (by
          have hc1_eq' : 2 + r_dig = c1 := by omega
          rw [hc1_eq', hSPQ_eq]
          rw [← hc_eq2]; simp only [mcoe_cons, Multiset.coe_nil, Multiset.cons_zero]; abel)

private lemma branch1B_M2_de_star {d p q : ℕ} {b c b_pool : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hl2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hpw2 : (b.filter (2 ≤ ·)).card < p)
    (heven : ¬ (p - (b.filter (2 ≤ ·)).card) % 2 = 0)
    (hc_form : c = 3 ::ₘ Multiset.replicate (c.card - 1) 2)
    (hd_odd : d = 2 * c.card + 1) (hbc_eq : b.card = c.card)
    (ht_pos : 1 ≤ b.count 1) (hb1_card : b.count 1 = b.card - (b.filter (2 ≤ ·)).card)
    (hb_pool : b = 3 ::ₘ b_pool)
    (hbp_pos : ∀ x ∈ b_pool, 1 ≤ x) (hbp_max3 : ∃ x ∈ b_pool, 3 ≤ x)
    (hbp_w2 : (b_pool.filter (2 ≤ ·)).card = (b.filter (2 ≤ ·)).card - 1)
    (hbp_cnt1 : b_pool.count 1 = b.count 1)
    (hql1 : q ≠ (b.filter (2 ≤ ·)).card + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set l := (b.filter (2 ≤ ·)).card
  have hq_ge : l + 3 ≤ q := by omega
  have ht_ge2 : 2 ≤ b.count 1 := by omega
  set m := l - 1
  have hm1 : 1 ≤ m := by omega
  have hbase_de := subdiv_to_dual (core_dumbEven1 m hm1)
  have hbase_de' : HasDualCore (2 * m + 4) m (m + 3)
      ((3 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
      ((List.replicate m 2 : List ℕ) : Multiset ℕ) {3} {2, 2} := by
    simpa [mcoe_cons, Multiset.coe_replicate] using hbase_de
  have hbp_sp := toDesc_drop_eq_ones hbp_pos
  set wg2 := (toDesc b_pool).take m
  have hwg2_len : wg2.length = m := List.length_take_of_le (by
    rw [toDesc_length]
    have := Multiset.card_le_card (Multiset.filter_le (2 ≤ ·) b_pool); omega)
  have hwg2_ge2 : ∀ x ∈ wg2, 2 ≤ x := toDesc_take_ge2 (by omega)
  have hwf2 : List.Forall₂ (· ≤ ·) (3 :: List.replicate (m - 1) 2) wg2 :=
    forall2_cons_replicate_two hwg2_len hm1 hwg2_ge2 (fun _ _ ht =>
      toDesc_take_head_ge hm1 hbp_max3 ht)
  set bg2 : List ℕ := 3 :: List.replicate (m - 1) 2
  have hbf2 : List.Forall₂ (· ≤ ·) (List.replicate m 2) bg2 :=
    forall2_replicate_two (by simp [bg2]; omega) (fun y hy => by
      simp [bg2] at hy; rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
  have hbp_eq : (wg2 : Multiset ℕ) + Multiset.replicate (b.count 1) 1 = b_pool := by
    rw [← hbp_cnt1]
    have h2 := hbp_sp.2
    rw [hbp_w2] at h2
    dsimp only [wg2, m]
    rw [← h2, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hpm_even : (p - m) % 2 = 0 := by omega
  set cnt := (p - m) / 2
  have hcnt_le : cnt ≤ b.count 1 - 1 := by omega
  set SP := Multiset.replicate cnt 2
  set SQ := Multiset.replicate (b.count 1 - 1 - cnt) 2
  have hsp_pos : ∀ x ∈ SP, 1 ≤ x := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega
  have hsq_pos : ∀ x ∈ SQ, 1 ≤ x := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega
  have hwg2_sum : wg2.sum + b.count 1 = d - 3 := by
    have h1 := congrArg Multiset.sum hbp_eq
    have h2 := congrArg Multiset.sum hb_pool
    rw [hb.2.1] at h2; simp at h1 h2; omega
  have hRW2 : SP.card + SQ.card = wg2.sum - (3 :: List.replicate (m - 1) 2).sum := by
    simp [SP, SQ]; omega
  have hRB2 : 0 + 1 = bg2.sum - (List.replicate m 2).sum := by simp [bg2]; omega
  have hb_eq_de : b = (wg2 : Multiset ℕ) +
      (({3} : Multiset ℕ) + Multiset.replicate (SP.sum + SQ.sum - (wg2.sum - (3 :: List.replicate (m - 1) 2).sum)) 1 +
        Multiset.replicate (bg2.sum - (List.replicate m 2).sum) 1) := by
    have hrep_de : Multiset.replicate (SP.sum + SQ.sum - (wg2.sum - (3 :: List.replicate (m - 1) 2).sum)) 1 +
        Multiset.replicate (bg2.sum - (List.replicate m 2).sum) 1 =
        Multiset.replicate (b.count 1) 1 := by
      have hwl2 := list_forall2_le_sum hwf2
      rw [← Multiset.replicate_add]; congr 1; simp [SP, SQ, bg2] at hwl2 ⊢; omega
    rw [hb_pool, ← hbp_eq]
    calc 3 ::ₘ ((wg2 : Multiset ℕ) + Multiset.replicate (b.count 1) 1)
      = (wg2 : Multiset ℕ) + ({3} + Multiset.replicate (b.count 1) 1) := by rw [mcons_eq_add]; abel
      _ = _ := by rw [← hrep_de]; abel
  have hc_eq_de : c = (bg2 : Multiset ℕ) + (SP + SQ + {2, 2}) := by
    rw [hc_form]
    simp only [bg2, SP, SQ, mcoe_cons, Multiset.coe_replicate, Multiset.insert_eq_cons, mcons_eq_add, add_assoc]
    have h22 : ({2} : Multiset ℕ) + {2} = Multiset.replicate 2 2 := by
      rw [Multiset.replicate_succ, Multiset.replicate_one]; rfl
    rw [h22, ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 2; omega
  exact realize_dual_star_bundle (kP := 0) (kQ := 1) hbase_de' hwf2 hbf2 hsp_pos hsq_pos hRW2 hRB2
    (by simp [SP, SQ]; omega)
    (by
      have hp_eq : m + SP.sum + 0 = p := by simp [SP, cnt]; omega
      have hq_eq : m + 3 + SQ.sum + 1 = q := by simp [SQ, cnt]; omega
      rw [hp_eq, hq_eq])
    hb_eq_de hc_eq_de

private lemma branch1B_M2_odd {d p q : ℕ} {b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hleaf : 1 ∈ b ∨ 1 ∈ c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hl2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hpw2 : (b.filter (2 ≤ ·)).card < p)
    (heven : ¬ (p - (b.filter (2 ≤ ·)).card) % 2 = 0)
    (hc_form : c = 3 ::ₘ Multiset.replicate (c.card - 1) 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b, 1 ≤ x := fun x hx => hb.1 x hx
  have hcpos : ∀ y ∈ c, 1 ≤ y := fun y hy => hc.1 y hy
  set l := (b.filter (2 ≤ ·)).card
  have hw2_pos : 1 ≤ l := by omega
  have hbd_len : (toDesc b).length = b.card := toDesc_length b
  have hw2_le_b : l ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hb_sp := toDesc_drop_eq_ones hbpos
  set wg := (toDesc b).take l
  have hwg_len : wg.length = l := List.length_take_of_le (by rw [hbd_len]; omega)
  have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 le_rfl
  have hb_eq : (wg : Multiset ℕ) + Multiset.replicate (b.count 1) 1 = b := by
    dsimp only [wg, l]; rw [← hb_sp.2, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hb1_card : b.count 1 = b.card - l := by
    have := congrArg Multiset.card hb_eq; simp [hwg_len] at this; omega
  set bg : List ℕ := 3 :: List.replicate (l - 1) 2
  have hbg_eq : bg = 3 :: List.replicate (l - 1) 2 := rfl
  have hbg_len : bg.length = l := by simp [bg]; omega
  have hbg_ge2 : ∀ y ∈ bg, 2 ≤ y := fun y hy => by
    simp [bg] at hy; rcases hy with rfl | ⟨_, rfl⟩ <;> omega
  have hn1c0 : c.count 1 = 0 := by
    rw [hc_form, Multiset.count_cons_of_ne (by omega : 1 ≠ 3), Multiset.count_replicate]; simp
  have h1in_b : 1 ∈ b := by
    rcases hleaf with h1b | h1c
    · exact h1b
    · exfalso; rw [hc_form, Multiset.mem_cons, Multiset.mem_replicate] at h1c; omega
  have hd_odd : d = 2 * c.card + 1 := by
    have := congrArg Multiset.sum hc_form
    rw [hc.2.1] at this; simp at this; omega
  have hbc_eq : b.card = c.card := by omega
  have ht_pos : 1 ≤ b.count 1 := Multiset.count_pos.mpr h1in_b
  have hex_b : excess b = b.count 1 + 1 := by
    have h1 := excess_identity b hbpos
    have h2 := excess_identity c hcpos
    rw [hb.2.1] at h1; rw [hc.2.1] at h2
    have h2c : excess c = 1 := by
      rw [hc_form]; simp [excess]
    have hc1_0 : c.count 1 = 0 := by omega
    omega
  by_cases hbmax4 : ∃ x ∈ b, 4 ≤ x
  · -- Branch 1B_M2_Fig8_star (m = l)!
    have hbase_f8 := subdiv_to_dual (core_fig8 l hw2_pos)
    have hbase_f8' : HasDualCore (2 * l + 2) l (l + 1)
        ((4 :: List.replicate (l - 1) 2 : List ℕ) : Multiset ℕ)
        ((List.replicate l 2 : List ℕ) : Multiset ℕ) 0 {2} := by
      simpa [mcoe_cons, Multiset.coe_replicate] using hbase_f8
    have hwf_f8 : List.Forall₂ (· ≤ ·) (4 :: List.replicate (l - 1) 2) wg :=
      forall2_cons_replicate_two hwg_len hw2_pos hwg_ge2 (fun _ _ ht =>
        toDesc_take_head_ge hw2_pos hbmax4 ht)
    have hbf_f8 : List.Forall₂ (· ≤ ·) (List.replicate l 2) bg :=
      forall2_replicate_two hbg_len hbg_ge2
    set L_f8 := Multiset.replicate (b.count 1 - 1) 2
    have hL_f8_le : ∀ x ∈ L_f8, x ≤ 2 := fun x hx => by
      rw [(Multiset.mem_replicate.mp hx).2]
    have hL_f8_sum : L_f8.sum + 1 = d - (2 * l + 2) := by
      simp [L_f8]; omega
    rcases greedy_basic (M := 2) (k := 1) (by omega) L_f8 hL_f8_le (p - l) (by omega) with
      ⟨SP, SQ, kP, hadd, hkP, hsum⟩
    have hsp_pos : ∀ x ∈ SP, 1 ≤ x := fun x hx => by
      have hxL : x ∈ L_f8 := hadd ▸ Multiset.mem_add.mpr (Or.inl hx)
      have := (Multiset.mem_replicate.mp hxL).2; omega
    have hsq_pos : ∀ x ∈ SQ, 1 ≤ x := fun x hx => by
      have hxL : x ∈ L_f8 := hadd ▸ Multiset.mem_add.mpr (Or.inr hx)
      have := (Multiset.mem_replicate.mp hxL).2; omega
    have hRW_f8 : SP.card + SQ.card = wg.sum - (4 :: List.replicate (l - 1) 2).sum := by
      have h1 := congrArg Multiset.card hadd; rw [Multiset.card_add] at h1
      have h2 : wg.sum + b.count 1 = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_eq
      simp [L_f8] at h1 ⊢; omega
    have hRB_f8 : kP + (1 - kP) = bg.sum - (List.replicate l 2).sum := by
      rw [hbg_eq]; simp; omega
    have hSPQ_sum : SP.sum + SQ.sum = 2 * (b.count 1 - 1) := by
      have := congrArg Multiset.sum hadd; rw [Multiset.sum_add] at this
      simpa [L_f8, mul_comm] using this
    have hb_rep_eq : (0 : Multiset ℕ) +
        Multiset.replicate (SP.sum + SQ.sum - (wg.sum - (4 :: List.replicate (l - 1) 2).sum)) 1 +
        Multiset.replicate (bg.sum - (List.replicate l 2).sum) 1 =
        Multiset.replicate (b.count 1) 1 := by
      rw [zero_add, ← Multiset.replicate_add]
      congr 1
      have hwl_f8 := list_forall2_le_sum hwf_f8
      have h2 : wg.sum + b.count 1 = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_eq
      rw [hbg_eq]; simp at hwl_f8 ⊢; omega
    have hc_f8_eq : (bg : Multiset ℕ) + (SP + SQ + {2}) = c := by
      rw [hadd, hbg_eq, hc_form]
      simp only [L_f8, mcoe_cons, Multiset.coe_replicate, Multiset.insert_eq_cons, mcons_eq_add, add_assoc]
      have : Multiset.replicate (l - 1) 2 + (Multiset.replicate (b.count 1 - 1) 2 + {2}) =
          Multiset.replicate (c.card - 1) 2 := by
        have h1 : Multiset.replicate (b.count 1 - 1) 2 + {2} = Multiset.replicate (b.count 1) 2 := by
          conv_rhs => rw [show b.count 1 = (b.count 1 - 1) + 1 by omega]
          rw [Multiset.replicate_succ]; rw [mcons_eq_add]; exact add_comm _ _
        rw [h1, ← Multiset.replicate_add]; congr 1; omega
      rw [this]
    exact realize_dual_star_bundle hbase_f8' hwf_f8 hbf_f8 hsp_pos hsq_pos hRW_f8 hRB_f8
      (by omega)
      (by
        have hp_eq : l + SP.sum + kP = p := by omega
        have hq_eq : l + 1 + SQ.sum + (1 - kP) = q := by omega
        rw [hp_eq, hq_eq])
      (by rw [hb_rep_eq, hb_eq]) hc_f8_eq.symm
  · -- Now max(b) = 3, excess b = b.count 3 = b.count 1 + 1 >= 2!
    push Not at hbmax4
    have hble3 : ∀ x ∈ b, x ≤ 3 := fun x hx => by have := hbmax4 x hx; omega
    have hcnt3 : b.count 3 = b.count 1 + 1 := by
      rw [← excess_eq_count3_of_le3 b hble3, hex_b]
    have h3_in_b : 3 ∈ b := Multiset.count_pos.mp (by omega)
    obtain ⟨b_pool, hb_pool⟩ := Multiset.exists_cons_of_mem h3_in_b
    have hbp_pos : ∀ x ∈ b_pool, 1 ≤ x := fun x hx => hbpos x (hb_pool ▸ Multiset.mem_cons_of_mem hx)
    have hbp_cnt3 : b_pool.count 3 = b.count 1 := by
      have := congrArg (Multiset.count 3) hb_pool; simp at this; omega
    have hbp_max3 : ∃ x ∈ b_pool, 3 ≤ x := ⟨3, Multiset.count_pos.mp (by omega), le_rfl⟩
    have hbp_w2 : (b_pool.filter (2 ≤ ·)).card = l - 1 := by
      have := congrArg (fun M : Multiset ℕ => (M.filter (2 ≤ ·)).card) hb_pool
      rw [Multiset.filter_cons_of_pos b_pool (by omega)] at this; simp at this; omega
    have hbp_cnt1 : b_pool.count 1 = b.count 1 := by
      have := congrArg (Multiset.count 1) hb_pool
      rw [Multiset.count_cons_of_ne (by omega : 1 ≠ 3)] at this; exact this.symm
    by_cases hql1 : q = l + 1
    · -- Branch 1B_M2_DumbEven1_outside_p (m = l - 2, p = q = l + 1, l >= 3)!
      have hpeq : p = l + 1 := by omega
      have hl3 : 3 ≤ l := by omega
      set m := l - 2
      have hm1 : 1 ≤ m := by omega
      have hcore := subdiv_to_faceP (core_dumbEven1 m hm1)
      have hbase' : HasFaceCore (2 * m + 4) m {m + 3, 1}
          ((3 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
          ((List.replicate m 2 : List ℕ) : Multiset ℕ) {3} {2, 2} := by
        simpa [mcoe_cons, Multiset.coe_replicate] using hcore
      set wg2 := (toDesc b_pool).take m
      set b_rem2 : Multiset ℕ := ((toDesc b_pool).drop m : Multiset ℕ)
      have hwg2_len : wg2.length = m := List.length_take_of_le (by
        rw [toDesc_length]
        have := Multiset.card_le_card (Multiset.filter_le (2 ≤ ·) b_pool); omega)
      have hwg2_ge2 : ∀ x ∈ wg2, 2 ≤ x := toDesc_take_ge2 (by omega)
      have hwf2 : List.Forall₂ (· ≤ ·) (3 :: List.replicate (m - 1) 2) wg2 :=
        forall2_cons_replicate_two hwg2_len hm1 hwg2_ge2 (fun _ _ ht =>
          toDesc_take_head_ge hm1 hbp_max3 ht)
      set bg2 : List ℕ := 3 :: List.replicate (m - 1) 2
      have hbf2 : List.Forall₂ (· ≤ ·) (List.replicate m 2) bg2 :=
        forall2_replicate_two (by simp [bg2]; omega) (fun y hy => by
          simp [bg2] at hy; rcases hy with rfl | ⟨_, rfl⟩ <;> omega)
      set c_rem2 : Multiset ℕ := Multiset.replicate 1 2
      have hbp_sp : (wg2 : Multiset ℕ) + b_rem2 = b_pool := by
        dsimp only [wg2, b_rem2]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
      have hc_sp2 : ((bg2 : Multiset ℕ) + c_rem2) + {2, 2} = c := by
        rw [hc_form]
        simp only [bg2, c_rem2, mcoe_cons, Multiset.coe_replicate, Multiset.insert_eq_cons, mcons_eq_add, add_assoc]
        have : Multiset.replicate (m - 1) 2 + (Multiset.replicate 1 2 + ({2} + {2})) =
            Multiset.replicate (c.card - 1) 2 := by
          have h22 : ({2} : Multiset ℕ) + {2} = Multiset.replicate 2 2 := by
            rw [Multiset.replicate_succ, Multiset.replicate_one]; rfl
          rw [h22, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
        rw [this]
      have hwl2 := list_forall2_le_sum hwf2
      have hbl2 := list_forall2_le_sum hbf2
      have hS_eq : p - m = 3 := by omega
      exact realize_face_bundle (b_rem := b_rem2) (c_rem := c_rem2) (S := p - m) hbase' hwf2 hbf2
        (fun x hx => hbp_pos x (hbp_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
        (fun y hy => by have := (Multiset.mem_replicate.mp hy).2; omega)
        (by
          have h1 : wg2.sum + b_rem2.sum = d - 3 := by
            have hs := congrArg Multiset.sum hbp_sp
            have hbp_s := congrArg Multiset.sum hb_pool
            rw [hb.2.1] at hbp_s; simp at hs hbp_s; omega
          have hbase_s : (3 :: List.replicate (m - 1) 2).sum = 2 * m + 1 := by
            simp only [List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
          rw [hbase_s] at hwl2 ⊢; omega)
        (by simp [bg2, c_rem2]; omega)
        (by
          have h1 : wg2.length + b_rem2.card = b.card - 1 := by
            have hc1 := congrArg Multiset.card hbp_sp
            have hc2 := congrArg Multiset.card hb_pool
            simp at hc1 hc2; omega
          simp [c_rem2]; omega)
        (Or.inr (by simp [bg2]; omega))
        (by omega)
        (by rw [show m + 3 = q by omega, show m + (p - m) = p by omega]; rfl)
        (by rw [hbp_sp, hb_pool]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
        hc_sp2.symm
    · exact branch1B_M2_de_star hd8 hp2 hpq hpqd hb hc hb3 hc3 hbc hl2 hpw2 heven hc_form hd_odd hbc_eq ht_pos hb1_card hb_pool hbp_pos hbp_max3 hbp_w2 hbp_cnt1 hql1

private lemma branch1_both_ge3 {d p q : ℕ} {b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hleaf : 1 ∈ b ∨ 1 ∈ c)
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hbmax : ∃ x ∈ b, 3 ≤ x) (hcmax : ∃ y ∈ c, 3 ≤ y)
    (hwle : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b, 1 ≤ x := fun x hx => hb.1 x hx
  have hcpos : ∀ y ∈ c, 1 ≤ y := fun y hy => hc.1 y hy
  set w2 := (b.filter (2 ≤ ·)).card
  set b2 := (c.filter (2 ≤ ·)).card
  have hw2_pos : 1 ≤ w2 := by
    rcases hbmax with ⟨x, hx, hx3⟩
    have : x ∈ b.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, by omega⟩
    exact Multiset.card_pos.mpr (multiset_ne_zero_of_mem this)
  have hbd_len : (toDesc b).length = b.card := toDesc_length b
  have hcd_len : (toDesc c).length = c.card := toDesc_length c
  have hw2_le_b : w2 ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hb2_le_c : b2 ≤ c.card := Multiset.card_le_card (Multiset.filter_le _ _)
  by_cases hpw2 : p ≤ w2
  · -- Branch 1A: Theta_outside (m = p)
    have hpb2 : p ≤ b2 := hpw2.trans hwle
    have hcore := subdiv_to_faceQ (core_theta p (by omega))
    set wg := (toDesc b).take p
    set bg := (toDesc c).take p
    set b_rem : Multiset ℕ := ((toDesc b).drop p : Multiset ℕ)
    set c_rem : Multiset ℕ := ((toDesc c).drop p : Multiset ℕ)
    have hwg_len : wg.length = p := List.length_take_of_le (by rw [hbd_len]; omega)
    have hbg_len : bg.length = p := List.length_take_of_le (by rw [hcd_len]; omega)
    have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 hpw2
    have hbg_ge2 : ∀ y ∈ bg, 2 ≤ y := toDesc_take_ge2 hpb2
    have hwf : List.Forall₂ (· ≤ ·) (3 :: List.replicate (p - 1) 2) wg :=
      forall2_cons_replicate_two hwg_len (by omega) hwg_ge2 (fun _ _ ht =>
        toDesc_take_head_ge (by omega) hbmax ht)
    have hbf : List.Forall₂ (· ≤ ·) (3 :: List.replicate (p - 1) 2) bg :=
      forall2_cons_replicate_two hbg_len (by omega) hbg_ge2 (fun _ _ ht =>
        toDesc_take_head_ge (by omega) hcmax ht)
    have hb_sp : (wg : Multiset ℕ) + b_rem = b := by
      dsimp only [wg, b_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have hc_sp : (bg : Multiset ℕ) + c_rem = c := by
      dsimp only [bg, c_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have hbase_wsum : (3 :: List.replicate (p - 1) 2).sum = 2 * p + 1 := by simp; omega
    have hwl := list_forall2_le_sum hwf
    have hbl := list_forall2_le_sum hbf
    have hws : (wg.sum - (3 :: List.replicate (p - 1) 2).sum) + b_rem.sum = q - p := by
      have : wg.sum + b_rem.sum = d := by
        simpa [hb.2.1] using congrArg Multiset.sum hb_sp
      omega
    have hbs : (bg.sum - (3 :: List.replicate (p - 1) 2).sum) + c_rem.sum = q - p := by
      have : bg.sum + c_rem.sum = d := by
        simpa [hc.2.1] using congrArg Multiset.sum hc_sp
      omega
    have hcard : b_rem.card + c_rem.card = q - p := by
      have h1 : wg.length + b_rem.card = b.card := by
        simpa using congrArg Multiset.card hb_sp
      have h2 : bg.length + c_rem.card = c.card := by
        simpa using congrArg Multiset.card hc_sp
      omega
    have hconn : q - p = 0 ∨ 1 ≤ (wg.sum - (3 :: List.replicate (p - 1) 2).sum) +
        (bg.sum - (3 :: List.replicate (p - 1) 2).sum) := by
      by_cases hqp : q - p = 0
      · exact Or.inl hqp
      · right
        by_contra h0
        have hw0 : wg.sum = 2 * p + 1 := by omega
        have hb0 : bg.sum = 2 * p + 1 := by omega
        have hwg_eq : wg = 3 :: List.replicate (p - 1) 2 :=
          (list_forall2_eq_of_sum_eq hwf (by omega)).symm
        have hbg_eq : bg = 3 :: List.replicate (p - 1) 2 :=
          (list_forall2_eq_of_sum_eq hbf (by omega)).symm
        have h2in_wg : 2 ∈ wg := by rw [hwg_eq]; simp; exact by omega
        have h2in_bg : 2 ∈ bg := by rw [hbg_eq]; simp; exact by omega
        have hb_rem_le2 : ∀ x ∈ b_rem, x ≤ 2 := fun x hx =>
          list_take_drop_ge (toDesc_pairwise b) p 2 h2in_wg x (Multiset.mem_coe.mp hx)
        have hc_rem_le2 : ∀ y ∈ c_rem, y ≤ 2 := fun y hy =>
          list_take_drop_ge (toDesc_pairwise c) p 2 h2in_bg y (Multiset.mem_coe.mp hy)
        have hbr_sum : b_rem.sum = q - p := by omega
        have hcr_sum : c_rem.sum = q - p := by omega
        have hno1_b : 1 ∉ b := by
          intro h1
          rw [← hb_sp, Multiset.mem_add] at h1
          rcases h1 with h1 | h1
          · have := hwg_ge2 1 (Multiset.mem_coe.mp h1); omega
          · obtain ⟨b', hb'⟩ := Multiset.exists_cons_of_mem h1
            have hle_b' : b'.sum ≤ 2 * b'.card :=
              multiset_sum_le_two_card (fun x hx => hb_rem_le2 x (hb' ▸ Multiset.mem_cons_of_mem hx))
            have hle_c : c_rem.sum ≤ 2 * c_rem.card :=
              multiset_sum_le_two_card hc_rem_le2
            rw [hb'] at hbr_sum hcard; simp at hbr_sum hcard; omega
        have hno1_c : 1 ∉ c := by
          intro h1
          rw [← hc_sp, Multiset.mem_add] at h1
          rcases h1 with h1 | h1
          · have := hbg_ge2 1 (Multiset.mem_coe.mp h1); omega
          · obtain ⟨c', hc'⟩ := Multiset.exists_cons_of_mem h1
            have hle_c' : c'.sum ≤ 2 * c'.card :=
              multiset_sum_le_two_card (fun x hx => hc_rem_le2 x (hc' ▸ Multiset.mem_cons_of_mem hx))
            have hle_b : b_rem.sum ≤ 2 * b_rem.card :=
              multiset_sum_le_two_card hb_rem_le2
            rw [hc'] at hcr_sum hcard; simp at hcr_sum hcard; omega
        exact hleaf.elim hno1_b hno1_c
    have hbase' : HasFaceCore (2 * p + 1) p {p, 1}
        ((3 :: List.replicate (p - 1) 2 : List ℕ) : Multiset ℕ)
        ((3 :: List.replicate (p - 1) 2 : List ℕ) : Multiset ℕ) 0 0 := by
      simpa [mcoe_cons, Multiset.coe_replicate] using hcore
    exact realize_face_bundle hbase' hwf hbf
      (fun x hx => hbpos x (hb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
      (fun y hy => hcpos y (hc_sp ▸ Multiset.mem_add.mpr (Or.inr hy)))
      hws hbs hcard hconn (by omega)
      (by rw [show p + (q - p) = q by omega]; exact Multiset.cons_swap p q {1})
      (by simpa using hb_sp.symm) (by simpa using hc_sp.symm)
  · -- Branch 1B: w2 < p and w2 <= b2
    push Not at hpw2
    set l := w2
    have hlb2 : l ≤ b2 := hwle
    have hb_sp := toDesc_drop_eq_ones hbpos
    set wg := (toDesc b).take l
    set bg := (toDesc c).take l
    set c_rem : Multiset ℕ := ((toDesc c).drop l : Multiset ℕ)
    have hwg_len : wg.length = l := List.length_take_of_le (by rw [hbd_len]; omega)
    have hbg_len : bg.length = l := List.length_take_of_le (by rw [hcd_len]; omega)
    have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 le_rfl
    have hbg_ge2 : ∀ y ∈ bg, 2 ≤ y := toDesc_take_ge2 hlb2
    have hwf : List.Forall₂ (· ≤ ·) (3 :: List.replicate (l - 1) 2) wg :=
      forall2_cons_replicate_two hwg_len hw2_pos hwg_ge2 (fun _ _ ht =>
        toDesc_take_head_ge hw2_pos hbmax ht)
    have hbf : List.Forall₂ (· ≤ ·) (3 :: List.replicate (l - 1) 2) bg :=
      forall2_cons_replicate_two hbg_len hw2_pos hbg_ge2 (fun _ _ ht =>
        toDesc_take_head_ge hw2_pos hcmax ht)
    have hb_eq : (wg : Multiset ℕ) + Multiset.replicate (b.count 1) 1 = b := by
      dsimp only [wg, l]; rw [← hb_sp.2, Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have hc_eq : (bg : Multiset ℕ) + c_rem = c := by
      dsimp only [bg, c_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have hc_rem_pos : ∀ y ∈ c_rem, 1 ≤ y := fun y hy => hcpos y (hc_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
    have hc_rem_split := multiset_filter_ge2_split c_rem hc_rem_pos
    set L := c_rem.filter (2 ≤ ·)
    set n1c := c_rem.count 1
    have hn1c_eq : n1c = c.count 1 := by
      have hno1 : ((bg : Multiset ℕ)).count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := hbg_ge2 1 (Multiset.mem_coe.mp h1); omega)
      have := congrArg (Multiset.count 1) hc_eq
      rw [Multiset.count_add, hno1, zero_add] at this
      exact this
    have hbase_sum : (3 :: List.replicate (l - 1) 2).sum = 2 * l + 1 := by simp; omega
    have hwl := list_forall2_le_sum hwf
    have hbl := list_forall2_le_sum hbf
    set R_W := wg.sum - (2 * l + 1)
    set R_B := bg.sum - (2 * l + 1)
    have hb1_card : b.count 1 = b.card - l := by
      have := congrArg Multiset.card hb_eq; simp [hwg_len] at this; omega
    have hcr_card : c_rem.card = c.card - l := by
      have := congrArg Multiset.card hc_eq; simp [hbg_len] at this; omega
    have hRW_eq : R_W = c_rem.card := by
      have h1 : wg.sum + b.count 1 = d := by
        simpa [hb.2.1] using congrArg Multiset.sum hb_eq
      omega
    have hLsum : L.sum + n1c + R_B = d - (2 * l + 1) := by
      have h1 : bg.sum + c_rem.sum = d := by
        simpa [hc.2.1] using congrArg Multiset.sum hc_eq
      have h2 : c_rem.sum = L.sum + n1c := by
        simpa using congrArg Multiset.sum hc_rem_split
      omega
    -- Helper to finish via Theta_star given a split of L + n1c + R_B hitting p - l:
    have h_theta_star :
        (∃ (SP SQ : Multiset ℕ) (j : ℕ), SP + SQ = L ∧ j ≤ n1c + R_B ∧ SP.sum + j = p - l) →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
          x * y * z = 1 ∧ Transitive x y z := by
      rintro ⟨SP, SQ, j, hadd, hj, hsum⟩
      rcases split_ones_pair hj with ⟨s1P, s1Q, kP, kQ, hs1, hk, hsk⟩
      have hbase := subdiv_to_dual (core_theta l hw2_pos)
      have hbase' : HasDualCore (2 * l + 1) l l
          ((3 :: List.replicate (l - 1) 2 : List ℕ) : Multiset ℕ)
          ((3 :: List.replicate (l - 1) 2 : List ℕ) : Multiset ℕ) 0 0 := by
        simpa [mcoe_cons, Multiset.coe_replicate] using hbase
      set SP' := SP + Multiset.replicate s1P 1
      set SQ' := SQ + Multiset.replicate s1Q 1
      have hsp_pos : ∀ x ∈ SP', 1 ≤ x := fun x hx => by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · have := (Multiset.mem_filter.mp (hadd ▸ Multiset.mem_add.mpr (Or.inl h1))).2; omega
        · have := (Multiset.mem_replicate.mp h2).2; omega
      have hsq_pos : ∀ x ∈ SQ', 1 ≤ x := fun x hx => by
        rcases Multiset.mem_add.mp hx with h1 | h2
        · have := (Multiset.mem_filter.mp (hadd ▸ Multiset.mem_add.mpr (Or.inr h1))).2; omega
        · have := (Multiset.mem_replicate.mp h2).2; omega
      have hSPQ_eq : SP' + SQ' = c_rem := by
        calc SP' + SQ' = (SP + SQ) + (Multiset.replicate s1P 1 + Multiset.replicate s1Q 1) := by dsimp only [SP', SQ']; abel
          _ = L + Multiset.replicate n1c 1 := by rw [hadd, ← Multiset.replicate_add, hs1]
          _ = c_rem := hc_rem_split.symm
      have hRW' : SP'.card + SQ'.card = wg.sum - (3 :: List.replicate (l - 1) 2).sum := by
        have := congrArg Multiset.card hSPQ_eq
        rw [Multiset.card_add] at this
        omega
      have hRB' : kP + kQ = bg.sum - (3 :: List.replicate (l - 1) 2).sum := by omega
      have htot_sum : SP'.sum + SQ'.sum + kP + kQ = d - (2 * l + 1) := by
        have := congrArg Multiset.sum hSPQ_eq
        rw [Multiset.sum_add] at this
        have h1 : bg.sum + c_rem.sum = d := by simpa [hc.2.1] using congrArg Multiset.sum hc_eq
        omega
      have hb_rep_eq : (0 : Multiset ℕ) +
          Multiset.replicate (SP'.sum + SQ'.sum - (wg.sum - (3 :: List.replicate (l - 1) 2).sum)) 1 +
          Multiset.replicate (bg.sum - (3 :: List.replicate (l - 1) 2).sum) 1 =
          Multiset.replicate (b.count 1) 1 := by
        rw [zero_add, ← Multiset.replicate_add]
        congr 1
        have h1 : wg.sum + b.count 1 = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_eq
        have hsp_ge := multiset_sum_ge_card hsp_pos
        have hsq_ge := multiset_sum_ge_card hsq_pos
        rw [hbase_sum] at hwl hbl hRW' hRB' ⊢
        omega
      exact realize_dual_star_bundle hbase' hwf hbf hsp_pos hsq_pos hRW' hRB'
        (by omega)
        (by
          have hp_eq : l + SP'.sum + kP = p := by simp [SP']; omega
          have hq_eq : l + SQ'.sum + kQ = q := by omega
          rw [hp_eq, hq_eq])
        (by rw [hb_rep_eq, hb_eq])
        (by rw [add_zero, hSPQ_eq, hc_eq])
    -- Check if L is empty or greedy_basic/greedy_helper/greedy_twos hits p - l!
    by_cases hL0 : L = 0
    · exact h_theta_star ⟨0, 0, p - l, by simp [hL0], by rw [hL0] at hLsum; simp at hLsum; omega, by simp⟩
    · -- L is nonempty; let M = max element of L (= head of toDesc L)
      have hL_ne : toDesc L ≠ [] := fun h => hL0 (by rw [← toDesc_coe L, h]; rfl)
      cases hdL : toDesc L with
      | nil => exact absurd hdL hL_ne
      | cons M tL =>
        have hM_mem : M ∈ L := mem_toDesc.mp (hdL ▸ List.mem_cons_self)
        have hM2 : 2 ≤ M := (Multiset.mem_filter.mp hM_mem).2
        have hL_leM : ∀ x ∈ L, x ≤ M := fun x hx =>
          list_head_ge_all (hdL ▸ toDesc_pairwise L) x (hdL ▸ mem_toDesc.mpr hx)
        have hbg_geM : ∀ y ∈ bg, M ≤ y := fun y hy =>
          list_take_drop_ge (toDesc_pairwise c) l y hy M
            (Multiset.mem_coe.mp (Multiset.mem_filter.mp hM_mem).1)
        have hbg_sum_ge : l * M ≤ bg.sum := by
          have : ∀ (xs : List ℕ), (∀ y ∈ xs, M ≤ y) → xs.length * M ≤ xs.sum := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons u us ih =>
              intro h; simp only [List.length_cons, List.sum_cons]
              have h1 := h u List.mem_cons_self
              have h2 := ih (fun z hz => h z (List.mem_cons_of_mem u hz))
              rw [Nat.succ_mul]; omega
          have := this bg hbg_geM
          rwa [hbg_len] at this
        by_cases hgr1 : M ≤ n1c + R_B + 1
        · exact h_theta_star (greedy_basic hgr1 L hL_leM (p - l) (by omega))
        · -- Now n1c + R_B + 2 <= M, and R_B >= l * M - (2 * l + 1)!
          have hprod : (l - 1) * (M - 2) ≤ 1 := by
            have h1 : l * M ≤ 2 * l + M - 1 := by omega
            have h2 : (l - 1) * (M - 2) + 2 * l + M = l * M + 2 := by zify [hw2_pos, hM2]; ring
            omega
          by_cases hl1 : l = 1
          · -- Branch 1B_l1_Fig8_star!
            -- b has w2 = 1 => b = {b0, 1^{b.card - 1}} with b0 = c.card + 2 >= 5 >= 4!
            have hb2_ge2 : 2 ≤ b2 := by
              have hsub : ((bg : Multiset ℕ) + L) ≤ c.filter (2 ≤ ·) := by
                have hf_bg : ((bg : Multiset ℕ)).filter (2 ≤ ·) = (bg : Multiset ℕ) :=
                  Multiset.filter_eq_self.mpr (fun y hy => hbg_ge2 y (Multiset.mem_coe.mp hy))
                rw [← hc_eq, Multiset.filter_add, hf_bg]
              have hc1 := Multiset.card_le_card hsub
              have hLpos : 1 ≤ L.card := Multiset.card_pos.mpr hL0
              simp [hbg_len] at hc1; omega
            exact branch1B_l1 hd8 hp2 hpq hpqd hb hc hb3 hc3 hbc hl1 hb2_ge2
          · -- Now l >= 2! Since (l - 1) * (M - 2) <= 1, either (l = 2 ∧ M = 3) or M = 2!
            have hl2 : 2 ≤ l := by omega
            by_cases hM3 : M = 3
            · -- Subcase l = 2, M = 3, R_B = 1, n1c = 0 => c has a 2 (by gcd(c) = 1), use greedy_helper!
              have hl_eq2 : l = 2 := by rw [hM3] at hprod; simp at hprod; omega
              have hRB_eq1 : R_B = 1 := by rw [hl_eq2, hM3] at hbg_sum_ge; omega
              have hn1c_0 : n1c = 0 := by omega
              have hc_ne0 : c ≠ 0 := multiset_ne_zero_of_mem (hc_eq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_filter.mp hM_mem).1))
              rcases exists_ne_of_gcd_one hc.2.2.2 hc_ne0 (k := 3) (by omega) with ⟨s, hs_mem, hs_ne⟩
              have hbg_eq33 : bg = [3, 3] := by
                have hlen2 : bg.length = 2 := by omega
                have hsum6 : bg.sum = 6 := by omega
                have hbg_ge3 : ∀ y ∈ bg, 3 ≤ y := hM3 ▸ hbg_geM
                cases hbg_c : bg with
                | nil => rw [hbg_c] at hlen2; simp at hlen2
                | cons u t =>
                  cases t with
                  | nil => rw [hbg_c] at hlen2; simp at hlen2
                  | cons v t2 =>
                    cases t2 with
                    | cons _ _ => rw [hbg_c] at hlen2; simp at hlen2
                    | nil =>
                      rw [hbg_c] at hsum6 hbg_ge3
                      have hu3 : 3 ≤ u := hbg_ge3 u List.mem_cons_self
                      have hv3 : 3 ≤ v := hbg_ge3 v (List.mem_cons_of_mem u List.mem_cons_self)
                      simp at hsum6
                      have : u = 3 := by omega
                      have : v = 3 := by omega
                      simp [*]
              have hs_in_rem : s ∈ c_rem := by
                rw [← hc_eq, Multiset.mem_add] at hs_mem
                rcases hs_mem with hs_bg | hs_r
                · rw [hbg_eq33] at hs_bg; simp at hs_bg; rcases hs_bg with rfl | rfl <;> exact absurd rfl hs_ne
                · exact hs_r
              have hs2 : 2 ≤ s := by
                have hs1 : 1 ≤ s := hcpos s hs_mem
                by_contra hlt
                have : s = 1 := by omega
                subst this
                have : 0 < c_rem.count 1 := Multiset.count_pos.mpr hs_in_rem
                omega
              have hs_L : s ∈ L := Multiset.mem_filter.mpr ⟨hs_in_rem, hs2⟩
              have hs_lt : s < 3 := lt_of_le_of_ne (hM3 ▸ hL_leM s hs_L) hs_ne
              exact h_theta_star (greedy_helper (M := 3) (by omega) (hM3 ▸ hL_leM)
                ⟨s, hs_L, by omega, hs_lt⟩ (by omega))
            · -- Subcase M = 2, R_B = 0, n1c = 0 => c = {3, 2^{c.card - 1}}!
              have hM2_eq : M = 2 := by
                by_contra hne
                have : 1 * 2 ≤ (l - 1) * (M - 2) := Nat.mul_le_mul (by omega) (by omega)
                omega
              have hRB0 : R_B = 0 := by omega
              have hn1c0 : n1c = 0 := by omega
              have hL_all2 : ∀ x ∈ L, x = 2 := fun x hx => by
                have h1 := (Multiset.mem_filter.mp hx).2
                have h2 := hL_leM x hx; omega
              by_cases heven : (p - l) % 2 = 0
              · -- Theta_star with greedy_twos!
                rcases greedy_twos L hL_all2 (p - l) heven (by omega) with ⟨SP, SQ, hadd, hsum⟩
                exact h_theta_star ⟨SP, SQ, 0, hadd, by omega, by omega⟩
              · -- (p - l) is ODD! And c = 3 :: replicate (c.card - 1) 2!
                have hL_eq_cr : c_rem = L := by rw [hc_rem_split, hn1c0]; simp
                have hbg_eq : bg = 3 :: List.replicate (l - 1) 2 :=
                  (list_forall2_eq_of_sum_eq hbf (by omega)).symm
                have hc_form : c = 3 ::ₘ Multiset.replicate (c.card - 1) 2 := by
                  have hL_rep : L = Multiset.replicate L.card 2 := Multiset.eq_replicate.mpr ⟨rfl, hL_all2⟩
                  conv_lhs => rw [← hc_eq, hbg_eq, hL_eq_cr, hL_rep]
                  simp only [mcoe_cons, Multiset.coe_replicate, mcons_eq_add, add_assoc]
                  rw [← Multiset.replicate_add]
                  rw [hL_eq_cr] at hcr_card
                  congr 2; omega
                exact branch1B_M2_odd hd8 hp2 hpq hpqd hb hc hleaf hb3 hc3 hbc hl2 hpw2 heven hc_form

private lemma branch2B_eq3_star {d p q : ℕ} {b c b_pool : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hblec : b.card ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hc4 : c.card + 4 ≤ d)
    (hc_form : c = Multiset.replicate (c.filter (2 ≤ ·)).card 2 + Multiset.replicate (c.count 1) 1)
    (hc_card_eq : c.card = (c.filter (2 ≤ ·)).card + c.count 1)
    (hc_sum_eq : d = 2 * (c.filter (2 ≤ ·)).card + c.count 1)
    (hb_card_eq : b.card = (c.filter (2 ≤ ·)).card - 1)
    (hr_ge4 : 4 ≤ (c.filter (2 ≤ ·)).card) (hs_pos : 1 ≤ c.count 1)
    (hcnt3_ge3 : 3 ≤ b.count 3) (hd_ge10 : 10 ≤ d) (hq_ge5 : 5 ≤ q)
    (h2B1 : ¬ (p + 3 ≤ q ∧ p + 1 ≤ (b.filter (2 ≤ ·)).card))
    (hb_pool : b = 3 ::ₘ b_pool)
    (hbp_pos : ∀ x ∈ b_pool, 1 ≤ x) (hbp_cnt1 : b_pool.count 1 = b.count 1)
    (hbp_w2 : (b_pool.filter (2 ≤ ·)).card = (b.filter (2 ≤ ·)).card - 1)
    (hbp_max3 : ∃ x ∈ b_pool, 3 ≤ x)
    (h2B2 : ¬ (q ≤ p + 2 ∧ q - 2 ≤ (b.filter (2 ≤ ·)).card)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := (c.filter (2 ≤ ·)).card
  set s := c.count 1
  set w2 := (b.filter (2 ≤ ·)).card
  have hw2_le_b : w2 ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hw2_ge3 : 3 ≤ w2 := by
    have hsub : Multiset.replicate 3 3 ≤ b.filter (2 ≤ ·) := Multiset.le_iff_count.mpr (fun a => by
      by_cases ha : a = 3
      · subst ha; rw [Multiset.count_filter_of_pos (by omega)]; simp; omega
      · simp [Multiset.count_replicate, ha])
    simpa using Multiset.card_le_card hsub
  set m := w2 - 1
  have hm1 : 1 ≤ m := by omega
  have hm_lt_p : m < p := by omega
  have hm3_le_q : m + 3 ≤ q := by omega
  have hbase_de := subdiv_to_dual (core_dumbEven1 m hm1)
  have hbase_de' : HasDualCore (2 * m + 4) m (m + 3)
      ((3 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
      ((List.replicate m 2 : List ℕ) : Multiset ℕ) {3} {2, 2} := by
    simpa [mcoe_cons, Multiset.coe_replicate] using hbase_de
  have hbp_sp := toDesc_drop_eq_ones hbp_pos
  set wg := (toDesc b_pool).take m
  have hwg_len : wg.length = m := List.length_take_of_le (by
    rw [toDesc_length]
    have := Multiset.card_le_card (Multiset.filter_le (2 ≤ ·) b_pool); omega)
  have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 (by omega)
  have hwf : List.Forall₂ (· ≤ ·) (3 :: List.replicate (m - 1) 2) wg :=
    forall2_cons_replicate_two hwg_len hm1 hwg_ge2 (fun _ _ ht =>
      toDesc_take_head_ge hm1 hbp_max3 ht)
  set bg : List ℕ := List.replicate m 2
  have hbf : List.Forall₂ (· ≤ ·) (List.replicate m 2) bg := list_forall2_refl (fun _ => le_rfl) _
  have hbp_eq : (wg : Multiset ℕ) + Multiset.replicate (b.count 1) 1 = b_pool := by
    rw [← hbp_cnt1]
    have h2 := hbp_sp.2
    rw [hbp_w2] at h2
    dsimp only [wg, m]
    rw [← h2, Multiset.coe_add, List.take_append_drop, toDesc_coe]
  have hb1_card : b.count 1 = b.card - w2 := by
    have h1 := congrArg Multiset.card hbp_eq
    have h2 := congrArg Multiset.card hb_pool
    simp [hwg_len] at h1 h2; omega
  set L2 := Multiset.replicate (b.count 1) 2
  have hL2_le : ∀ x ∈ L2, x ≤ 2 := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]
  have hL2_sum : L2.sum + s = d - (2 * m + 4) := by simp [L2]; omega
  rcases greedy_basic (M := 2) (k := s) (by omega) L2 hL2_le (p - m) (by omega) with
    ⟨SP, SQ, s1P, hadd, hs1P, hsum⟩
  set SP' := SP + Multiset.replicate s1P 1
  set SQ' := SQ + Multiset.replicate (s - s1P) 1
  have hsp_pos : ∀ x ∈ SP', 1 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h1 | h2
    · have hxL : x ∈ L2 := hadd ▸ Multiset.mem_add.mpr (Or.inl h1)
      have := (Multiset.mem_replicate.mp hxL).2; omega
    · have := (Multiset.mem_replicate.mp h2).2; omega
  have hsq_pos : ∀ x ∈ SQ', 1 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h1 | h2
    · have hxL : x ∈ L2 := hadd ▸ Multiset.mem_add.mpr (Or.inr h1)
      have := (Multiset.mem_replicate.mp hxL).2; omega
    · have := (Multiset.mem_replicate.mp h2).2; omega
  have hSPQ_eq : SP' + SQ' = L2 + Multiset.replicate s 1 := by
    calc SP' + SQ' = (SP + SQ) + (Multiset.replicate s1P 1 + Multiset.replicate (s - s1P) 1) := by dsimp only [SP', SQ']; abel
      _ = L2 + Multiset.replicate s 1 := by rw [hadd, ← Multiset.replicate_add, show s1P + (s - s1P) = s by omega]
  have hwg_sum : wg.sum + b.count 1 = d - 3 := by
    have h1 := congrArg Multiset.sum hbp_eq
    have h2 := congrArg Multiset.sum hb_pool
    rw [hb.2.1] at h2; simp at h1 h2; omega
  have hRW : SP'.card + SQ'.card = wg.sum - (3 :: List.replicate (m - 1) 2).sum := by
    have := congrArg Multiset.card hSPQ_eq; rw [Multiset.card_add] at this
    simp [L2] at this ⊢; omega
  have hSPQ_sum : SP'.sum + SQ'.sum = d - (2 * m + 4) := by
    have := congrArg Multiset.sum hSPQ_eq; rw [Multiset.sum_add] at this
    simp [L2] at this ⊢; omega
  have hb_eq_de : b = (wg : Multiset ℕ) +
      (({3} : Multiset ℕ) + Multiset.replicate (SP'.sum + SQ'.sum - (wg.sum - (3 :: List.replicate (m - 1) 2).sum)) 1 +
        Multiset.replicate (bg.sum - (List.replicate m 2).sum) 1) := by
    have hrep_de : Multiset.replicate (SP'.sum + SQ'.sum - (wg.sum - (3 :: List.replicate (m - 1) 2).sum)) 1 +
        Multiset.replicate (bg.sum - (List.replicate m 2).sum) 1 =
        Multiset.replicate (b.count 1) 1 := by
      have hwl := list_forall2_le_sum hwf
      have hsp_ge := multiset_sum_ge_card hsp_pos
      have hsq_ge := multiset_sum_ge_card hsq_pos
      rw [← Multiset.replicate_add]; congr 1; simp [bg] at hwl hRW ⊢; omega
    rw [hb_pool, ← hbp_eq]
    calc 3 ::ₘ ((wg : Multiset ℕ) + Multiset.replicate (b.count 1) 1)
      = (wg : Multiset ℕ) + ({3} + Multiset.replicate (b.count 1) 1) := by rw [mcons_eq_add]; abel
      _ = _ := by rw [← hrep_de]; abel
  have hc_eq_de : c = (bg : Multiset ℕ) + (SP' + SQ' + {2, 2}) := by
    rw [hSPQ_eq, hc_form]; simp only [bg, L2, Multiset.coe_replicate]
    have h22 : ({2, 2} : Multiset ℕ) = Multiset.replicate 2 2 := by
      rw [Multiset.replicate_succ, Multiset.replicate_one]; rfl
    have : Multiset.replicate m 2 + (Multiset.replicate (b.count 1) 2 + Multiset.replicate s 1 + {2, 2}) =
        (Multiset.replicate m 2 + Multiset.replicate (b.count 1) 2 + Multiset.replicate 2 2) +
        Multiset.replicate s 1 := by rw [h22]; abel
    rw [this, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 2; omega
  exact realize_dual_star_bundle (kP := 0) (kQ := 0) hbase_de' hwf hbf hsp_pos hsq_pos hRW (by simp [bg])
    (by omega)
    (by
      have hsp'_sum : SP'.sum = SP.sum + s1P := by
        simp only [SP', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      have hp_eq : m + SP'.sum + 0 = p := by omega
      have hq_eq : m + 3 + SQ'.sum + 0 = q := by omega
      rw [hp_eq, hq_eq])
    hb_eq_de hc_eq_de

private lemma branch2B_eq3 {d p q : ℕ} {b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hblec : b.card ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hc4 : c.card + 4 ≤ d) (hc_le2 : ∀ y ∈ c, y ≤ 2)
    (hbmax4 : ¬ ∃ x ∈ b, 4 ≤ x) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b, 1 ≤ x := fun x hx => hb.1 x hx
  have hcpos : ∀ y ∈ c, 1 ≤ y := fun y hy => hc.1 y hy
  set r := (c.filter (2 ≤ ·)).card
  set s := c.count 1
  set w2 := (b.filter (2 ≤ ·)).card
  have hw2_le_b : w2 ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hc_sp := multiset_filter_ge2_split c hcpos
  have hc_filt_eq : c.filter (2 ≤ ·) = Multiset.replicate r 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun y hy => by
      have h1 := (Multiset.mem_filter.mp hy).2
      have h2 := hc_le2 y (Multiset.mem_filter.mp hy).1; omega⟩
  have hc_form : c = Multiset.replicate r 2 + Multiset.replicate s 1 := by
    rw [← hc_filt_eq]; exact hc_sp
  have hc_card_eq : c.card = r + s := by
    have := congrArg Multiset.card hc_form; simpa using this
  have hc_sum_eq : d = 2 * r + s := by
    have := congrArg Multiset.sum hc_form; rw [hc.2.1] at this; simpa [mul_comm] using this
  have hb_card_eq : b.card = r - 1 := by omega
  have hr_ge4 : 4 ≤ r := by omega
  have hs_pos : 1 ≤ s := by
    have hc_ne0 : c ≠ 0 := Multiset.card_pos.mp (by omega)
    rcases exists_ne_of_gcd_one hc.2.2.2 hc_ne0 (k := 2) le_rfl with ⟨y, hy_mem, hy_ne⟩
    have hy1 : y = 1 := by have := hcpos y hy_mem; have := hc_le2 y hy_mem; omega
    subst hy1
    exact Multiset.count_pos.mpr hy_mem
  have hex_c : excess c = 0 := by
    rw [hc_form]; simp [excess]
  have hex_b : excess b = b.count 1 + s + 2 := by
    have h1 := excess_identity b hbpos
    have h2 := excess_identity c hcpos
    rw [hb.2.1] at h1; rw [hc.2.1] at h2
    omega
  have hw2_le_b : w2 ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hbd_len : (toDesc b).length = b.card := toDesc_length b
  push Not at hbmax4
  have hble3 : ∀ x ∈ b, x ≤ 3 := fun x hx => by have := hbmax4 x hx; omega
  have hcnt3 : b.count 3 = b.count 1 + s + 2 := by
    rw [← excess_eq_count3_of_le3 b hble3, hex_b]
  have hcnt3_ge3 : 3 ≤ b.count 3 := by omega
  -- Also d >= 10 (since b has >= 3 threes and gcd(b) = 1 => sum b >= 10)!
  have hd_ge10 : 10 ≤ d := by
    have hb_ne0 : b ≠ 0 := Multiset.card_pos.mp (by omega)
    rcases exists_ne_of_gcd_one hb.2.2.2 hb_ne0 (k := 3) (by omega) with ⟨z, hz_mem, hz_ne⟩
    have hsub : Multiset.replicate 3 3 ≤ b := Multiset.le_iff_count.mpr (fun a => by
      by_cases ha : a = 3
      · subst ha; simp; omega
      · simp [Multiset.count_replicate, ha])
    have hsub' : z ::ₘ Multiset.replicate 3 3 ≤ b := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases haz : a = z
      · subst haz
        have h0 : (Multiset.replicate 3 3).count a = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hz_ne (Multiset.mem_replicate.mp h).2)
        rw [Multiset.count_cons_self, h0]
        exact Multiset.count_pos.mpr hz_mem
      · rw [Multiset.count_cons_of_ne haz]
        exact Multiset.le_iff_count.mp hsub a
    rcases Multiset.le_iff_exists_add.mp hsub' with ⟨rest, hrest⟩
    have hsum_eq := congrArg Multiset.sum hrest
    have hz1 : 1 ≤ z := hbpos z hz_mem
    rw [hb.2.1] at hsum_eq; simp at hsum_eq; omega
  have hq_ge5 : 5 ≤ q := by omega
  by_cases h2B1 : p + 3 ≤ q ∧ p + 1 ≤ w2
  · -- Branch 2B_DumbEven1_outside_q (m = p)!
    set m := p
    have hcore := subdiv_to_faceQ (core_dumbEven1 m (by omega))
    have hbase' : HasFaceCore (2 * m + 4) (m + 3) {m, 1}
        ((3 :: 3 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
        ((List.replicate (m + 2) 2 : List ℕ) : Multiset ℕ) 0 0 := by
      have hW : (3 ::ₘ Multiset.replicate (m - 1) 2) + ({3} : Multiset ℕ) =
          ((3 :: 3 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ) := by
        simp only [mcoe_cons, Multiset.coe_replicate, Multiset.insert_eq_cons, mcons_eq_add]; abel
      have hB : Multiset.replicate m 2 + ({2, 2} : Multiset ℕ) =
          ((List.replicate (m + 2) 2 : List ℕ) : Multiset ℕ) := by
        rw [Multiset.coe_replicate, Multiset.replicate_succ, Multiset.replicate_succ]
        simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
      rwa [hW, hB] at hcore
    set wg := (toDesc b).take (m + 1)
    set b_rem : Multiset ℕ := ((toDesc b).drop (m + 1) : Multiset ℕ)
    have hwg_len : wg.length = m + 1 := List.length_take_of_le (by rw [hbd_len]; omega)
    have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 h2B1.2
    -- First 3 elements of toDesc b are 3 (since count 3 >= 3 and max <= 3)!
    have h3_prefix : ∃ t3, toDesc b = 3 :: 3 :: 3 :: t3 := by
      have hlen3 : 3 ≤ (toDesc b).length := by rw [hbd_len]; omega
      cases hdb : toDesc b with
      | nil => simp [hdb] at hlen3
      | cons a1 r1 =>
        cases r1 with
        | nil => simp [hdb] at hlen3
        | cons a2 r2 =>
          cases r2 with
          | nil => simp [hdb] at hlen3
          | cons a3 r3 =>
            have hle_all : ∀ x ∈ a1 :: a2 :: a3 :: r3, x ≤ 3 := fun x hx =>
              hble3 x (mem_toDesc.mp (hdb ▸ hx))
            have hpw := hdb ▸ toDesc_pairwise b
            have hge_a3 : a3 = 3 := by
              by_contra hne
              have ha3_le2 : a3 ≤ 2 := by have := hle_all a3 (by simp); omega
              have hr3_le2 : ∀ z ∈ r3, z ≤ 2 := fun z hz => by
                have hza3 : z ≤ a3 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 z hz
                omega
              have hc3 : b.count 3 ≤ 2 := by
                rw [← toDesc_coe b, hdb]
                have h0 : (r3 : Multiset ℕ).count 3 = 0 :=
                  Multiset.count_eq_zero.mpr (fun h => by have := hr3_le2 3 (Multiset.mem_coe.mp h); omega)
                simp only [mcoe_cons, Multiset.count_cons, h0]
                have hne3 : (3 : ℕ) ≠ a3 := by omega
                simp [hne3]; split_ifs <;> omega
              omega
            have ha2 : a2 = 3 := by
              have h1 := hle_all a2 (by simp)
              have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 a3 List.mem_cons_self
              omega
            have ha1 : a1 = 3 := by
              have h1 := hle_all a1 (by simp)
              have h2 := (List.pairwise_cons.mp hpw).1 a2 List.mem_cons_self
              omega
            exact ⟨r3, by rw [ha1, ha2, hge_a3]⟩
    rcases h3_prefix with ⟨t3, ht3⟩
    have hwf : List.Forall₂ (· ≤ ·) (3 :: 3 :: List.replicate (m - 1) 2) wg :=
      forall2_two_cons_replicate_two hwg_len (by omega) hwg_ge2 (fun a b0 t ht => by
        have h1 : m + 1 = (m - 1) + 2 := by omega
        dsimp only [wg] at ht; rw [ht3, h1] at ht; simp at ht
        rcases ht with ⟨rfl, rfl, _⟩; exact ⟨le_rfl, le_rfl⟩)
    have hwg_gt : (3 :: 3 :: List.replicate (m - 1) 2).sum < wg.sum := by
      have hm2 : 3 ≤ m + 1 := by omega
      have h1 : m + 1 = (m - 2) + 3 := by omega
      have hwg3 : wg = 3 :: 3 :: 3 :: t3.take (m - 2) := by
        dsimp only [wg]; rw [ht3, h1]; rfl
      have hrem_ge2 : ∀ x ∈ t3.take (m - 2), 2 ≤ x := fun x hx =>
        hwg_ge2 x (by rw [hwg3]; simp [hx])
      have hrem_sum : 2 * (m - 2) ≤ (t3.take (m - 2)).sum := by
        have hlen_t : (t3.take (m - 2)).length = m - 2 := by
          have := hwg_len; rw [hwg3] at this; simp only [List.length_cons] at this; omega
        have : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) → 2 * xs.length ≤ xs.sum := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons u us ih =>
            intro h; simp; have := h u List.mem_cons_self
            have := ih (fun z hz => h z (List.mem_cons_of_mem u hz)); omega
        simpa [hlen_t] using this (t3.take (m - 2)) hrem_ge2
      rw [hwg3]; simp; omega
    set bg : List ℕ := List.replicate (m + 2) 2
    set c_rem : Multiset ℕ := Multiset.replicate (r - (m + 2)) 2 + Multiset.replicate s 1
    have hbf : List.Forall₂ (· ≤ ·) (List.replicate (m + 2) 2) bg := list_forall2_refl (fun _ => le_rfl) _
    have hb_sp : (wg : Multiset ℕ) + b_rem = b := by
      dsimp only [wg, b_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
    have hc_sp : (bg : Multiset ℕ) + c_rem = c := by
      rw [hc_form]; simp only [bg, c_rem, Multiset.coe_replicate, ← add_assoc, ← Multiset.replicate_add]
      congr 2; omega
    exact realize_face_bundle (b_rem := b_rem) (c_rem := c_rem) (S := q - (m + 3)) hbase' hwf hbf
      (fun x hx => hbpos x (hb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h1 | h2
        · have := (Multiset.mem_replicate.mp h1).2; omega
        · have := (Multiset.mem_replicate.mp h2).2; omega)
      (by
        have h1 : wg.sum + b_rem.sum = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_sp
        simp at hwg_gt ⊢; omega)
      (by simp [bg, c_rem]; omega)
      (by
        have h1 : wg.length + b_rem.card = b.card := by simpa using congrArg Multiset.card hb_sp
        simp [c_rem]; omega)
      (Or.inr (by omega))
      (by omega)
      (by rw [show m + 3 + (q - (m + 3)) = q by omega]; exact Multiset.cons_swap m q {1})
      (by simpa using hb_sp.symm) (by simpa using hc_sp.symm)
  · -- Remove one 3 from b to form b_pool (still has >= 2 threes!)
    have h3_in_b : 3 ∈ b := Multiset.count_pos.mp (by omega)
    obtain ⟨b_pool, hb_pool⟩ := Multiset.exists_cons_of_mem h3_in_b
    have hbp_pos : ∀ x ∈ b_pool, 1 ≤ x := fun x hx => hbpos x (hb_pool ▸ Multiset.mem_cons_of_mem hx)
    have hbp_le3 : ∀ x ∈ b_pool, x ≤ 3 := fun x hx => hble3 x (hb_pool ▸ Multiset.mem_cons_of_mem hx)
    have hbp_cnt3 : b_pool.count 3 = b.count 3 - 1 := by
      have := congrArg (Multiset.count 3) hb_pool; simp at this; omega
    have hbp_cnt1 : b_pool.count 1 = b.count 1 := by
      have := congrArg (Multiset.count 1) hb_pool
      rw [Multiset.count_cons_of_ne (by omega : 1 ≠ 3)] at this; exact this.symm
    have hbp_w2 : (b_pool.filter (2 ≤ ·)).card = w2 - 1 := by
      have := congrArg (fun M : Multiset ℕ => (M.filter (2 ≤ ·)).card) hb_pool
      rw [Multiset.filter_cons_of_pos b_pool (by omega)] at this; simp at this; omega
    have hbp_max3 : ∃ x ∈ b_pool, 3 ≤ x := ⟨3, Multiset.count_pos.mp (by omega), le_rfl⟩
    by_cases h2B2 : q ≤ p + 2 ∧ q - 2 ≤ w2
    · -- Branch 2B_DumbEven1_outside_p (m = q - 3 >= 2, b_pool has >= 2 threes => R_W >= 1)!
      set m := q - 3
      have hm2 : 2 ≤ m := by omega
      have hcore := subdiv_to_faceP (core_dumbEven1 m (by omega))
      have hbase' : HasFaceCore (2 * m + 4) m {m + 3, 1}
          ((3 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
          ((List.replicate m 2 : List ℕ) : Multiset ℕ) {3} {2, 2} := by
        simpa [mcoe_cons, Multiset.coe_replicate] using hcore
      set wg := (toDesc b_pool).take m
      set b_rem : Multiset ℕ := ((toDesc b_pool).drop m : Multiset ℕ)
      have hwg_len : wg.length = m := List.length_take_of_le (by
        rw [toDesc_length]
        have := Multiset.card_le_card (Multiset.filter_le (2 ≤ ·) b_pool); omega)
      have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 (by omega)
      have hwf : List.Forall₂ (· ≤ ·) (3 :: List.replicate (m - 1) 2) wg :=
        forall2_cons_replicate_two hwg_len (by omega) hwg_ge2 (fun _ _ ht =>
          toDesc_take_head_ge (by omega) hbp_max3 ht)
      -- b_pool has >= 2 threes and m >= 2 => first two elements of toDesc b_pool are 3 => wg.sum > 2m+1!
      have hwg_gt : (3 :: List.replicate (m - 1) 2).sum < wg.sum := by
        cases hdb : toDesc b_pool with
        | nil => dsimp only [wg] at hwg_len; rw [hdb] at hwg_len; simp at hwg_len; omega
        | cons a1 r1 =>
          cases r1 with
          | nil => dsimp only [wg] at hwg_len; rw [hdb] at hwg_len; simp at hwg_len; omega
          | cons a2 r2 =>
            have hpw := hdb ▸ toDesc_pairwise b_pool
            have ha1 : a1 = 3 := by
              have h1 := hbp_le3 a1 (mem_toDesc.mp (hdb ▸ List.mem_cons_self))
              have h2 := toDesc_head_ge_of_exists hbp_max3 hdb; omega
            have ha2 : a2 = 3 := by
              by_contra hne
              have ha2_le2 : a2 ≤ 2 := by
                have := hbp_le3 a2 (mem_toDesc.mp (hdb ▸ by simp)); omega
              have hr2_le2 : ∀ z ∈ r2, z ≤ 2 := fun z hz => by
                have hza2 : z ≤ a2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 z hz
                omega
              have hc3 : b_pool.count 3 ≤ 1 := by
                rw [← toDesc_coe b_pool, hdb]
                have h0 : (r2 : Multiset ℕ).count 3 = 0 :=
                  Multiset.count_eq_zero.mpr (fun h => by have := hr2_le2 3 (Multiset.mem_coe.mp h); omega)
                simp only [mcoe_cons, Multiset.count_cons, h0, ha1]
                have hne3 : (3 : ℕ) ≠ a2 := by omega
                simp [hne3]
              omega
            have hm_eq : m = (m - 2) + 2 := by omega
            have hwg2 : wg = 3 :: 3 :: r2.take (m - 2) := by
              dsimp only [wg]; rw [hdb, ha1, ha2, hm_eq]; rfl
            have hrem_ge2 : ∀ x ∈ r2.take (m - 2), 2 ≤ x := fun x hx =>
              hwg_ge2 x (by rw [hwg2]; simp [hx])
            have hrem_sum : 2 * (m - 2) ≤ (r2.take (m - 2)).sum := by
              have hlen_t : (r2.take (m - 2)).length = m - 2 := by
                have := hwg_len; rw [hwg2] at this; simp only [List.length_cons] at this; omega
              have : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) → 2 * xs.length ≤ xs.sum := by
                intro xs; induction xs with
                | nil => intro _; simp
                | cons u us ih =>
                  intro h; simp; have := h u List.mem_cons_self
                  have := ih (fun z hz => h z (List.mem_cons_of_mem u hz)); omega
              simpa [hlen_t] using this (r2.take (m - 2)) hrem_ge2
            rw [hwg2]; simp; omega
      set bg : List ℕ := List.replicate m 2
      set c_rem : Multiset ℕ := Multiset.replicate (r - (m + 2)) 2 + Multiset.replicate s 1
      have hbf : List.Forall₂ (· ≤ ·) (List.replicate m 2) bg := list_forall2_refl (fun _ => le_rfl) _
      have hbp_sp : (wg : Multiset ℕ) + b_rem = b_pool := by
        dsimp only [wg, b_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
      have hc_sp : ((bg : Multiset ℕ) + c_rem) + {2, 2} = c := by
        rw [hc_form]; simp only [bg, c_rem, Multiset.coe_replicate]
        have h22 : ({2, 2} : Multiset ℕ) = Multiset.replicate 2 2 := by
          rw [Multiset.replicate_succ, Multiset.replicate_one]; rfl
        have : Multiset.replicate m 2 + (Multiset.replicate (r - (m + 2)) 2 + Multiset.replicate s 1) + {2, 2} =
            (Multiset.replicate m 2 + Multiset.replicate (r - (m + 2)) 2 + Multiset.replicate 2 2) +
            Multiset.replicate s 1 := by rw [h22]; abel
        rw [this, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 2; omega
      exact realize_face_bundle (b_rem := b_rem) (c_rem := c_rem) (S := p - m) hbase' hwf hbf
        (fun x hx => hbp_pos x (hbp_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
        (fun y hy => by
          rcases Multiset.mem_add.mp hy with h1 | h2
          · have := (Multiset.mem_replicate.mp h1).2; omega
          · have := (Multiset.mem_replicate.mp h2).2; omega)
        (by
          have h1 : wg.sum + b_rem.sum = d - 3 := by
            have hs := congrArg Multiset.sum hbp_sp
            have hbp_s := congrArg Multiset.sum hb_pool
            rw [hb.2.1] at hbp_s; simp at hs hbp_s; omega
          simp at hwg_gt ⊢; omega)
        (by simp [bg, c_rem]; omega)
        (by
          have h1 : wg.length + b_rem.card = b.card - 1 := by
            have hc1 := congrArg Multiset.card hbp_sp
            have hc2 := congrArg Multiset.card hb_pool
            simp at hc1 hc2; omega
          simp [c_rem]; omega)
        (Or.inr (by omega))
        (by omega)
        (by rw [show m + 3 = q by omega, show m + (p - m) = p by omega]; rfl)
        (by rw [hbp_sp, hb_pool]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel)
        hc_sp.symm
    · exact branch2B_eq3_star hd8 hp2 hpq hpqd hb hc hb3 hblec hbc hc4 hc_form hc_card_eq hc_sum_eq hb_card_eq hr_ge4 hs_pos hcnt3_ge3 hd_ge10 hq_ge5 h2B1 hb_pool hbp_pos hbp_cnt1 hbp_w2 hbp_max3 h2B2

private lemma branch2_c_le2 {d p q : ℕ} {b c : Multiset ℕ}
    (hd8 : 8 ≤ d) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hpqd : p + q = d - 1)
    (hb : Branch d b) (hc : Branch d c)
    (hb3 : 3 ≤ b.card) (hblec : b.card ≤ c.card) (hbc : b.card + c.card = d - 1)
    (hc4 : c.card + 4 ≤ d) (hc_le2 : ∀ y ∈ c, y ≤ 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = {p, q, 1} ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpos : ∀ x ∈ b, 1 ≤ x := fun x hx => hb.1 x hx
  have hcpos : ∀ y ∈ c, 1 ≤ y := fun y hy => hc.1 y hy
  set r := (c.filter (2 ≤ ·)).card
  set s := c.count 1
  set w2 := (b.filter (2 ≤ ·)).card
  have hw2_le_b : w2 ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hc_sp := multiset_filter_ge2_split c hcpos
  have hc_filt_eq : c.filter (2 ≤ ·) = Multiset.replicate r 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun y hy => by
      have h1 := (Multiset.mem_filter.mp hy).2
      have h2 := hc_le2 y (Multiset.mem_filter.mp hy).1; omega⟩
  have hc_form : c = Multiset.replicate r 2 + Multiset.replicate s 1 := by
    rw [← hc_filt_eq]; exact hc_sp
  have hc_card_eq : c.card = r + s := by
    have := congrArg Multiset.card hc_form; simpa using this
  have hc_sum_eq : d = 2 * r + s := by
    have := congrArg Multiset.sum hc_form; rw [hc.2.1] at this; simpa [mul_comm] using this
  have hb_card_eq : b.card = r - 1 := by omega
  have hr_ge4 : 4 ≤ r := by omega
  have hs_pos : 1 ≤ s := by
    have hc_ne0 : c ≠ 0 := Multiset.card_pos.mp (by omega)
    rcases exists_ne_of_gcd_one hc.2.2.2 hc_ne0 (k := 2) le_rfl with ⟨y, hy_mem, hy_ne⟩
    have hy1 : y = 1 := by have := hcpos y hy_mem; have := hc_le2 y hy_mem; omega
    subst hy1
    exact Multiset.count_pos.mpr hy_mem
  have hex_c : excess c = 0 := by
    rw [hc_form]; simp [excess]
  have hex_b : excess b = b.count 1 + s + 2 := by
    have h1 := excess_identity b hbpos
    have h2 := excess_identity c hcpos
    rw [hb.2.1] at h1; rw [hc.2.1] at h2
    omega
  have hbmax3 : ∃ x ∈ b, 3 ≤ x := by
    by_contra hle2; push Not at hle2
    have h0 : excess b = 0 := by
      simp only [excess]
      have : b.map (fun x => x - 2) = Multiset.replicate b.card 0 :=
        Multiset.eq_replicate.mpr ⟨by simp, fun y hy => by
          rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
          have := hle2 x hx; omega⟩
      rw [this]; simp
    omega
  have hw2_pos : 1 ≤ w2 := by
    rcases hbmax3 with ⟨x, hx, hx3⟩
    exact Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hx, by omega⟩))
  have hw2_le_b : w2 ≤ b.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hbd_len : (toDesc b).length = b.card := toDesc_length b
  by_cases hbmax4 : ∃ x ∈ b, 4 ≤ x
  · -- Branch 2A: max(b) >= 4
    by_cases hp2_b4 : p = 2 ∧ ∀ x ∈ b, x ≤ 4
    · -- Branch 2A_Fig8_outside_q_p2 (m = 2, p = 2, max(b) = 4, q >= 5, w2 >= 2, r >= 4)!
      have hp_eq2 : p = 2 := hp2_b4.1
      have hble4 : ∀ x ∈ b, x ≤ 4 := hp2_b4.2
      -- Since excess b >= 3 and max(b) = 4, b has at least two elements >= 3 (so w2 >= 2)!
      have h2_ge3 : 2 ≤ (b.filter (3 ≤ ·)).card := by
        by_contra hlt
        rcases hbmax4 with ⟨x0, hx0, hx0_ge4⟩
        obtain ⟨b', hb'⟩ := Multiset.exists_cons_of_mem hx0
        have hb'_le2 : ∀ y ∈ b', y ≤ 2 := by
          intro y hy; by_contra h3; push Not at h3
          have hsub : ({x0, y} : Multiset ℕ) ≤ b.filter (3 ≤ ·) := by
            rw [hb', Multiset.filter_cons_of_pos b' (by omega)]
            have hyf : y ∈ b'.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hy, h3⟩
            obtain ⟨bf, hbf⟩ := Multiset.exists_cons_of_mem hyf
            rw [hbf]; exact Multiset.cons_le_cons x0 (Multiset.cons_le_cons y (Multiset.zero_le _))
          have := Multiset.card_le_card hsub; simp at this; omega
        have hex_b' : excess b' = 0 := by
          simp only [excess]
          have : b'.map (fun x => x - 2) = Multiset.replicate b'.card 0 :=
            Multiset.eq_replicate.mpr ⟨by simp, fun y hy => by
              rcases Multiset.mem_map.mp hy with ⟨z, hz, rfl⟩; have := hb'_le2 z hz; omega⟩
          rw [this]; simp
        have hex_eq : excess b = (x0 - 2) + excess b' := by rw [hb']; simp [excess]
        have hx0_le4 : x0 ≤ 4 := hble4 x0 hx0
        omega
      have hw2_ge2 : 2 ≤ w2 := le_trans h2_ge3 (Multiset.card_le_card
        (Multiset.le_filter.mpr ⟨Multiset.filter_le _ _, fun x hx => by
          have := (Multiset.mem_filter.mp hx).2; omega⟩))
      have hcore := subdiv_to_faceQ (core_fig8 2 (by omega))
      have hbase' : HasFaceCore 6 3 {2, 1}
          ((4 :: List.replicate 1 2 : List ℕ) : Multiset ℕ)
          ((List.replicate 3 2 : List ℕ) : Multiset ℕ) 0 0 := by
        have hW : (4 ::ₘ Multiset.replicate 1 2) = ((4 :: List.replicate 1 2 : List ℕ) : Multiset ℕ) := by
          simp [mcoe_cons, Multiset.coe_replicate]
        have hB : Multiset.replicate 2 2 + ({2} : Multiset ℕ) = ((List.replicate 3 2 : List ℕ) : Multiset ℕ) := by
          rw [Multiset.coe_replicate, Multiset.replicate_succ]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
        rw [hW, hB] at hcore
        exact hcore
      set wg := (toDesc b).take 2
      set b_rem : Multiset ℕ := ((toDesc b).drop 2 : Multiset ℕ)
      have hwg_len : wg.length = 2 := List.length_take_of_le (by rw [hbd_len]; omega)
      have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 hw2_ge2
      have hwf : List.Forall₂ (· ≤ ·) (4 :: List.replicate 1 2) wg :=
        forall2_cons_replicate_two hwg_len (by omega) hwg_ge2 (fun _ _ ht =>
          toDesc_take_head_ge (by omega) hbmax4 ht)
      -- Check wg.sum >= 7 (since b has >= 2 elements >= 3 and max = 4 => wg = [4, >=3])!
      have hwg_sum_ge7 : 7 ≤ wg.sum := by
        cases hdb : toDesc b with
        | nil => dsimp only [wg] at hwg_len; rw [hdb] at hwg_len; simp at hwg_len
        | cons u rest =>
          cases rest with
          | nil => dsimp only [wg] at hwg_len; rw [hdb] at hwg_len; simp at hwg_len
          | cons v rest2 =>
            have hu4 : 4 ≤ u := toDesc_head_ge_of_exists hbmax4 hdb
            have hv3 : 3 ≤ v := by
              by_contra hlt; push Not at hlt
              have hrest_le2 : ∀ z ∈ rest2, z ≤ 2 := fun z hz => by
                have hvz : z ≤ v := (List.pairwise_cons.mp (List.pairwise_cons.mp (hdb ▸ toDesc_pairwise b)).2).1 z hz
                omega
              have hfilt : b.filter (3 ≤ ·) = {u} := by
                rw [← toDesc_coe b, hdb]
                simp only [mcoe_cons, Multiset.filter_cons_of_pos (v ::ₘ (rest2 : Multiset ℕ)) (by omega : 3 ≤ u),
                  Multiset.filter_cons_of_neg (rest2 : Multiset ℕ) (by omega : ¬ 3 ≤ v)]
                have hf0 : (rest2 : Multiset ℕ).filter (3 ≤ ·) = 0 :=
                  Multiset.filter_eq_nil.mpr (fun z hz => by have := hrest_le2 z (Multiset.mem_coe.mp hz); omega)
                rw [hf0]; rfl
              have := congrArg Multiset.card hfilt; simp at this; omega
            simp [wg, hdb]; omega
      set bg : List ℕ := List.replicate 3 2
      set c_rem : Multiset ℕ := Multiset.replicate (r - 3) 2 + Multiset.replicate s 1
      have hbf : List.Forall₂ (· ≤ ·) (List.replicate 3 2) bg := list_forall2_refl (fun _ => le_rfl) _
      have hb_sp : (wg : Multiset ℕ) + b_rem = b := by
        dsimp only [wg, b_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
      have hc_sp : (bg : Multiset ℕ) + c_rem = c := by
        rw [hc_form]; simp only [bg, c_rem, Multiset.coe_replicate, ← add_assoc, ← Multiset.replicate_add]
        congr 2; omega
      exact realize_face_bundle (b_rem := b_rem) (c_rem := c_rem) (S := q - 3) hbase' hwf hbf
        (fun x hx => hbpos x (hb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
        (fun y hy => by
          rcases Multiset.mem_add.mp hy with h1 | h2
          · have := (Multiset.mem_replicate.mp h1).2; omega
          · have := (Multiset.mem_replicate.mp h2).2; omega)
        (by
          have h1 : wg.sum + b_rem.sum = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_sp
          simp; omega)
        (by simp [bg, c_rem]; omega)
        (by
          have h1 : wg.length + b_rem.card = b.card := by simpa using congrArg Multiset.card hb_sp
          simp [c_rem]; omega)
        (Or.inr (by simp; omega))
        (by omega)
        (by rw [hp_eq2, show 3 + (q - 3) = q by omega]; exact Multiset.cons_swap 2 q {1})
        (by simpa using hb_sp.symm) (by simpa using hc_sp.symm)
    · -- Not (p = 2 ∧ max(b) = 4)!
      by_cases hcond : p - 1 ≤ w2 ∧ p ≤ r
      · -- Branch 2A_Fig8_outside_m=p-1 (m = p - 1, grow fP from p - 1 to q, leave fQ = p fixed!)
        set m := p - 1
        have hm1 : 1 ≤ m := by omega
        have hcore := subdiv_to_faceP (core_fig8 m hm1)
        have hbase' : HasFaceCore (2 * m + 2) m {m + 1, 1}
            ((4 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
            ((List.replicate m 2 : List ℕ) : Multiset ℕ) 0 {2} := by
          simpa [mcoe_cons, Multiset.coe_replicate] using hcore
        set wg := (toDesc b).take m
        set b_rem : Multiset ℕ := ((toDesc b).drop m : Multiset ℕ)
        have hwg_len : wg.length = m := List.length_take_of_le (by rw [hbd_len]; omega)
        have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 hcond.1
        have hwf : List.Forall₂ (· ≤ ·) (4 :: List.replicate (m - 1) 2) wg :=
          forall2_cons_replicate_two hwg_len hm1 hwg_ge2 (fun _ _ ht =>
            toDesc_take_head_ge hm1 hbmax4 ht)
        -- Show wg.sum > 2 * m + 2 (so R_W >= 1)!
        have hwg_gt : (4 :: List.replicate (m - 1) 2).sum < wg.sum := by
          by_contra hle
          have hwl := list_forall2_le_sum hwf
          have hwg_eq : wg = 4 :: List.replicate (m - 1) 2 :=
            (list_forall2_eq_of_sum_eq hwf (by omega)).symm
          by_cases hm_eq1 : m = 1
          · have hp_eq2 : p = 2 := by omega
            have hb_le4 : ∀ x ∈ b, x ≤ 4 := by
              cases hdb : toDesc b with
              | nil => dsimp only [wg] at hwg_len; rw [hdb] at hwg_len; simp at hwg_len; omega
              | cons u tl =>
                have hu4 : u = 4 := by
                  dsimp only [wg] at hwg_eq; rw [hdb, hm_eq1] at hwg_eq; simp at hwg_eq; exact hwg_eq
                intro x hx
                have := list_head_ge_all (hdb ▸ toDesc_pairwise b) x (hdb ▸ mem_toDesc.mpr hx)
                omega
            exact hp2_b4 ⟨hp_eq2, hb_le4⟩
          · -- m >= 2 => 2 in wg (as second element), so every element after first is <= 2 => excess b = 2 < 3!
            have h2in : 2 ∈ wg := by rw [hwg_eq]; simp; exact by omega
            have hdrop_le2 : ∀ x ∈ b_rem, x ≤ 2 := fun x hx =>
              list_take_drop_ge (toDesc_pairwise b) m 2 h2in x (Multiset.mem_coe.mp hx)
            have hex_rem : excess b_rem = 0 := by
              simp only [excess]
              have : b_rem.map (fun x => x - 2) = Multiset.replicate b_rem.card 0 :=
                Multiset.eq_replicate.mpr ⟨by simp, fun y hy => by
                  rcases Multiset.mem_map.mp hy with ⟨z, hz, rfl⟩; have := hdrop_le2 z hz; omega⟩
              rw [this]; simp
            have hb_sp : (wg : Multiset ℕ) + b_rem = b := by
              dsimp only [wg, b_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
            have hex_tot : excess b = 2 := by
              rw [← hb_sp]
              have : excess ((wg : Multiset ℕ) + b_rem) = excess (wg : Multiset ℕ) + excess b_rem := by
                simp [excess]
              rw [this, hex_rem, add_zero, hwg_eq]; simp [excess]
            omega
        set bg : List ℕ := List.replicate m 2
        set c_rem : Multiset ℕ := Multiset.replicate (r - (m + 1)) 2 + Multiset.replicate s 1
        have hbf : List.Forall₂ (· ≤ ·) (List.replicate m 2) bg := list_forall2_refl (fun _ => le_rfl) _
        have hb_sp : (wg : Multiset ℕ) + b_rem = b := by
          dsimp only [wg, b_rem]; rw [Multiset.coe_add, List.take_append_drop, toDesc_coe]
        have hc_sp : ((bg : Multiset ℕ) + c_rem) + {2} = c := by
          rw [hc_form]; simp only [bg, c_rem, Multiset.coe_replicate]
          have : Multiset.replicate m 2 + (Multiset.replicate (r - (m + 1)) 2 + Multiset.replicate s 1) + {2} =
              (Multiset.replicate m 2 + Multiset.replicate (r - (m + 1)) 2 + Multiset.replicate 1 2) +
              Multiset.replicate s 1 := by simp only [Multiset.replicate_one]; abel
          rw [this, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 2; omega
        exact realize_face_bundle (b_rem := b_rem) (c_rem := c_rem) (S := q - m) hbase' hwf hbf
          (fun x hx => hbpos x (hb_sp ▸ Multiset.mem_add.mpr (Or.inr hx)))
          (fun y hy => by
            rcases Multiset.mem_add.mp hy with h1 | h2
            · have := (Multiset.mem_replicate.mp h1).2; omega
            · have := (Multiset.mem_replicate.mp h2).2; omega)
          (by
            have h1 : wg.sum + b_rem.sum = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_sp
            simp at hwg_gt ⊢; omega)
          (by simp [bg, c_rem]; omega)
          (by
            have h1 : wg.length + b_rem.card = b.card := by simpa using congrArg Multiset.card hb_sp
            simp [c_rem]; omega)
          (Or.inr (by omega))
          (by omega)
          (by rw [show m + 1 = p by omega, show m + (q - m) = q by omega]; exact Multiset.cons_swap p q {1})
          (by simpa using hb_sp.symm) hc_sp.symm
      · -- Branch 2A_Fig8_star (m = w2 <= p - 2, r >= m + 1, s >= 1)!
        have hw2_lt : w2 + 1 < p := by omega
        set m := w2
        have hbase_f8 := subdiv_to_dual (core_fig8 m hw2_pos)
        have hbase_f8' : HasDualCore (2 * m + 2) m (m + 1)
            ((4 :: List.replicate (m - 1) 2 : List ℕ) : Multiset ℕ)
            ((List.replicate m 2 : List ℕ) : Multiset ℕ) 0 {2} := by
          simpa [mcoe_cons, Multiset.coe_replicate] using hbase_f8
        have hb_sp := toDesc_drop_eq_ones hbpos
        set wg := (toDesc b).take m
        have hwg_len : wg.length = m := List.length_take_of_le (by rw [hbd_len]; omega)
        have hwg_ge2 : ∀ x ∈ wg, 2 ≤ x := toDesc_take_ge2 le_rfl
        have hwf : List.Forall₂ (· ≤ ·) (4 :: List.replicate (m - 1) 2) wg :=
          forall2_cons_replicate_two hwg_len hw2_pos hwg_ge2 (fun _ _ ht =>
            toDesc_take_head_ge hw2_pos hbmax4 ht)
        set bg : List ℕ := List.replicate m 2
        have hbf : List.Forall₂ (· ≤ ·) (List.replicate m 2) bg := list_forall2_refl (fun _ => le_rfl) _
        have hb_eq : (wg : Multiset ℕ) + Multiset.replicate (b.count 1) 1 = b := by
          dsimp only [wg, m]; rw [← hb_sp.2, Multiset.coe_add, List.take_append_drop, toDesc_coe]
        set L2 := Multiset.replicate (r - m - 1) 2
        have hL2_le : ∀ x ∈ L2, x ≤ 2 := fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]
        have hL2_sum : L2.sum + s = d - (2 * m + 2) := by simp [L2]; omega
        rcases greedy_basic (M := 2) (k := s) (by omega) L2 hL2_le (p - m) (by omega) with
          ⟨SP, SQ, s1P, hadd, hs1P, hsum⟩
        set SP' := SP + Multiset.replicate s1P 1
        set SQ' := SQ + Multiset.replicate (s - s1P) 1
        have hsp_pos : ∀ x ∈ SP', 1 ≤ x := fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · have hxL : x ∈ L2 := hadd ▸ Multiset.mem_add.mpr (Or.inl h1)
            have := (Multiset.mem_replicate.mp hxL).2; omega
          · have := (Multiset.mem_replicate.mp h2).2; omega
        have hsq_pos : ∀ x ∈ SQ', 1 ≤ x := fun x hx => by
          rcases Multiset.mem_add.mp hx with h1 | h2
          · have hxL : x ∈ L2 := hadd ▸ Multiset.mem_add.mpr (Or.inr h1)
            have := (Multiset.mem_replicate.mp hxL).2; omega
          · have := (Multiset.mem_replicate.mp h2).2; omega
        have hSPQ_eq : SP' + SQ' = L2 + Multiset.replicate s 1 := by
          calc SP' + SQ' = (SP + SQ) + (Multiset.replicate s1P 1 + Multiset.replicate (s - s1P) 1) := by dsimp only [SP', SQ']; abel
            _ = L2 + Multiset.replicate s 1 := by rw [hadd, ← Multiset.replicate_add, show s1P + (s - s1P) = s by omega]
        have hwg_sum : wg.sum + b.count 1 = d := by simpa [hb.2.1] using congrArg Multiset.sum hb_eq
        have hb1_card : b.count 1 = b.card - m := by
          have := congrArg Multiset.card hb_eq; simp [hwg_len] at this; omega
        have hRW : SP'.card + SQ'.card = wg.sum - (4 :: List.replicate (m - 1) 2).sum := by
          have := congrArg Multiset.card hSPQ_eq; rw [Multiset.card_add] at this
          simp [L2] at this ⊢; omega
        have hSPQ_sum : SP'.sum + SQ'.sum = d - (2 * m + 2) := by
          have := congrArg Multiset.sum hSPQ_eq; rw [Multiset.sum_add] at this
          simp [L2] at this ⊢; omega
        have hb_rep_eq : (0 : Multiset ℕ) +
            Multiset.replicate (SP'.sum + SQ'.sum - (wg.sum - (4 :: List.replicate (m - 1) 2).sum)) 1 +
            Multiset.replicate (bg.sum - (List.replicate m 2).sum) 1 =
            Multiset.replicate (b.count 1) 1 := by
          have hwl := list_forall2_le_sum hwf
          have hsp_ge := multiset_sum_ge_card hsp_pos
          have hsq_ge := multiset_sum_ge_card hsq_pos
          rw [zero_add, ← Multiset.replicate_add]; congr 1; simp [bg] at hwl hRW ⊢; omega
        have hc_eq_f8 : c = (bg : Multiset ℕ) + (SP' + SQ' + {2}) := by
          rw [hSPQ_eq, hc_form]; simp only [bg, L2, Multiset.coe_replicate]
          have : Multiset.replicate m 2 + (Multiset.replicate (r - m - 1) 2 + Multiset.replicate s 1 + {2}) =
              (Multiset.replicate m 2 + Multiset.replicate (r - m - 1) 2 + Multiset.replicate 1 2) +
              Multiset.replicate s 1 := by simp only [Multiset.replicate_one]; abel
          rw [this, ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 2; omega
        exact realize_dual_star_bundle (kP := 0) (kQ := 0) hbase_f8' hwf hbf hsp_pos hsq_pos hRW (by simp [bg])
          (by omega)
          (by
            have hsp'_sum : SP'.sum = SP.sum + s1P := by
              simp only [SP', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
            have hp_eq : m + SP'.sum + 0 = p := by omega
            have hq_eq : m + 1 + SQ'.sum + 0 = q := by omega
            rw [hp_eq, hq_eq])
          (by rw [hb_rep_eq, hb_eq]) hc_eq_f8
  · exact branch2B_eq3 hd8 hp2 hpq hpqd hb hc hb3 hblec hbc hc4 hc_le2 hbmax4

private lemma h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro d hd8 a b c ha hb hc hacard ha1 hleaf hb3 hblec hbc hc4 _ _ _ _
  -- Decompose a = {p, q, 1} with 2 <= p <= q and p + q = d - 1
  have h1_mem_a : 1 ∈ a := Multiset.count_pos.mp (by omega)
  obtain ⟨a', ha'⟩ := Multiset.exists_cons_of_mem h1_mem_a
  have ha'_card : a'.card = 2 := by
    have := congrArg Multiset.card ha'; simp at this; omega
  rcases Multiset.card_eq_two.mp ha'_card with ⟨u, v, huv⟩
  have ha_eq_uv : a = {u, v, 1} := by
    rw [ha', huv]; simp only [Multiset.insert_eq_cons, mcons_eq_add]; abel
  have hu2 : 2 ≤ u := by
    have h1 : 1 ≤ u := ha.1 u (ha_eq_uv ▸ by simp)
    have hne : u ≠ 1 := by
      intro hu1; subst hu1
      have := congrArg (Multiset.count 1) ha_eq_uv
      simp [Multiset.count_cons] at this; omega
    omega
  have hv2 : 2 ≤ v := by
    have h1 : 1 ≤ v := ha.1 v (ha_eq_uv ▸ by simp)
    have hne : v ≠ 1 := by
      intro hv1; subst hv1
      have := congrArg (Multiset.count 1) ha_eq_uv
      simp [Multiset.count_cons] at this; omega
    omega
  set p := min u v
  set q := max u v
  have hp2 : 2 ≤ p := le_min hu2 hv2
  have hpq : p ≤ q := min_le_max
  have ha_eq : a = {p, q, 1} := by
    rw [ha_eq_uv]
    by_cases hle : u ≤ v
    · simp [p, q, min_eq_left hle, max_eq_right hle]
    · push Not at hle
      simp only [p, q, min_eq_right hle.le, max_eq_left hle.le]
      exact Multiset.cons_swap u v {1}
  have hpqd : p + q = d - 1 := by
    have := congrArg Multiset.sum ha_eq; rw [ha.2.1] at this; simp at this; omega
  rw [ha_eq]
  -- Since 2 * b.card <= d - 1 < d = b.sum, b always has an element >= 3!
  have hbmax : ∃ x ∈ b, 3 ≤ x := by
    by_contra hle2; push Not at hle2
    have hsum_le : b.sum ≤ 2 * b.card :=
      multiset_sum_le_two_card (fun x hx => by have := hle2 x hx; omega)
    rw [hb.2.1] at hsum_le; omega
  by_cases hcmax : ∃ y ∈ c, 3 ≤ y
  · by_cases hwle : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card
    · exact branch1_both_ge3 hd8 hp2 hpq hpqd hb hc hleaf hb3 (by omega) hbc hbmax hcmax hwle
    · push Not at hwle
      exact realizable_swap_bc (branch1_both_ge3 hd8 hp2 hpq hpqd hc hb hleaf.symm (by omega) hb3
        (by omega) hcmax hbmax hwle.le)
  · push Not at hcmax
    exact branch2_c_le2 hd8 hp2 hpq hpqd hb hc hb3 hblec hbc hc4
      (fun y hy => by have := hcmax y hy; omega)

end OMA.H1_aist_zieve_three_branch_points

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.H1_aist_zieve_three_branch_points.h1_main
